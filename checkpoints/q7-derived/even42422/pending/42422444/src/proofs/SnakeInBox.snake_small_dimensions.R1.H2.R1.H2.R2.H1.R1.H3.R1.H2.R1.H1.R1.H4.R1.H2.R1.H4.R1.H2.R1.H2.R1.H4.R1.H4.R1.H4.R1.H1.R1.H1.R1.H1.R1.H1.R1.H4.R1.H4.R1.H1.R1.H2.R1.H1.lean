import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s31027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200743947) (lf 57349) (lf 57349)) (node (lf 1279039888305586188) (lf 13422477384) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217821735768159698950) (lf 828744804740546580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 127557845188676) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 110511187435657) (lf 918844284206678088) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773096719422698307588) (lf 8634031101774372962380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124496039062568972) (lf 828753601236353050) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1693419988264583272)) (node (node (lf 5435957257) (lf 774704903586414620) (lf 5435957257) (lf 5435957257)) (node (lf 11068532857727317475340) (lf 7674539163777948139528) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65426780905495) (lf 104465954013220) (lf 65426780905495) (lf 65426780905495)) (lf 3326245)) (node (node (lf 100615985488019) (lf 8053768232) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1071931485487398920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280612) (lf 1044931877553078320) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067))) (node (node (node (lf 1597573) (lf 9060401192) (lf 1597573) (lf 1597573)) (node (lf 6375596055) (lf 128657088397396) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 104465953882132) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927759) (lf 8781650089261079969866) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143932933) (lf 1053968765970890854) (lf 42333143932933) (lf 42333143932933)) (node (lf 88859811084653856798556166) (lf 1026940568519524438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 828753601639006240) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 1543675923) (lf 8486403079600620503068) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 828752500516749320) (lf 7449468971) (lf 7449468971)) (node (lf 1558295504352788506) (lf 8560081975002093977638) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178801)) (node (node (lf 88520954929289) (lf 11543707692) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 5534689831825006821388) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798886) (lf 108863999754308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 12482723851) (lf 1409392645) (lf 1409392645)) (node (lf 2214830105) (lf 15704457322) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476249747592) (lf 972891878654083092) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1908945)) (node (node (lf 7527046280383705464964) (lf 112160387203096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727649128487) (lf 127551201411140) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 118759605141536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293453)) (node (node (lf 46731190542357) (lf 1053936877918584872) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055115281) (lf 7305676339897124077576) (lf 26941055115281) (lf 26941055115281)) (node (lf 14967062734) (lf 8191246172719034187814) (lf 14967062734) (lf 14967062734)) (lf 3440961)) (node (node (lf 6789122479188201341064) (lf 8412670155297269645356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2621488) (lf 8781316788803793485836) (lf 2621488) (lf 2621488)) (node (lf 9076870068535266394310) (lf 1044946176573243466) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 918836586618650682) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 1044936278686892054) (lf 129207314800843) (lf 129207314800843)) (lf 135255098540210)) (node (node (lf 1433739) (lf 8412634115505134338072) (lf 1433739) (lf 1433739)) (node (lf 102815948431523) (lf 828743704423596040) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916691) (lf 8560181050895361425440) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 954848892909928580) (lf 109956934729768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 118759604944904) (lf 1499191) (lf 1499191)) (node (lf 6913024035) (lf 7453376411968333201450) (lf 6913024035) (lf 6913024035)) (lf 3195211)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 8560081960708442816524) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 118760813346890) (lf 66527500509225) (lf 66527500509225)) (lf 3359103)))) (node (node (node (node (lf 548869) (lf 83571944390680) (lf 548869) (lf 548869)) (node (lf 88521223348365) (lf 13422755912) (lf 88521223348365) (lf 88521223348365)) (node (lf 927851487757353094) (lf 828750302298767380) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857655943338) (lf 8781560015069509140550) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 900803497552822404) (lf 1053952273028038728) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125905692565637) (lf 981896877006602316) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362968260748) (lf 999900282681540634) (lf 114362968260748) (lf 114362968260748)) (lf 25502318700)) (node (node (lf 9731940489) (lf 112160655638556) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 6493974564656153624584) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307448473) (lf 1044936279626416164) (lf 119311307448473) (lf 119311307448473)) (lf 3260711)) (node (node (lf 819742003801809030) (lf 125352379449384) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653868811560468630) (lf 8191246156226359771144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 127558718603428) (lf 972891880533131312) (lf 127558718603428) (lf 127558718603428)) (lf 3539291))) (node (node (node (lf 1204363) (lf 128652189450280) (lf 1204363) (lf 1204363)) (node (lf 14966595743) (lf 15435874390) (lf 14966595743) (lf 14966595743)) (node (lf 119311039013063) (lf 999900282278887444) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943823) (lf 8560289163674697580624) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 7526974227183351070744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338427555) (lf 1035953265466703958) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966989007) (lf 8560036935707285307424) (lf 14966989007) (lf 14966989007)) (lf 3547567)) (node (node (lf 5570224147) (lf 8634031075386093895708) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 8560027915313891016712) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 909828290939273254) (lf 120410684874907) (lf 120410684874907)) (lf 3326257)) (node (node (lf 119307280507017) (lf 7527109346167288709164) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466155454618) (lf 6124985642184786214924) (lf 104466155454618) (lf 104466155454618)) (node (lf 131407277777095) (lf 122058139484228) (lf 131407277777095) (lf 131407277777095)) (lf 3441003))) (node (node (node (lf 4630683653) (lf 13422911560) (lf 4630683653) (lf 4630683653)) (node (lf 270361) (lf 8633977046484216512566) (lf 270361) (lf 270361)) (node (lf 58829979623499) (lf 828750302432985110) (lf 58829979623499) (lf 58829979623499)) (lf 130857454665904)) (node (node (lf 253963) (lf 126454038577176) (lf 253963) (lf 253963)) (node (lf 57727112224777) (lf 6493884492663606050824) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432081) (lf 891817190561988640) (lf 14027432081) (lf 14027432081)) (lf 3244303)) (node (node (lf 10182981044251920580612) (lf 14227767336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 855780695350837256) (lf 11879686289) (lf 11879686289)) (node (lf 14966964382) (lf 972891879862042662) (lf 14966964382) (lf 14966964382)) (lf 3457347)) (node (node (lf 7969822190145161576584) (lf 94566053756972) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 828750301761896460) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 122060287705182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 918844283200045128) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478226456714) (lf 118757322686486) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023543)) (node (node (lf 1695879) (lf 1026904284635775000) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 972858892499451912) (lf 129205167022243) (lf 129205167022243)) (node (lf 1744981) (lf 1044953871544025120) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 30238650343447) (lf 954875276826345512) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396180759362289686) (lf 891817188951375880) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15369789635) (lf 999917875941326890) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 120409073868947) (lf 128655075131446) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 909828289194442764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 127557845893224) (lf 15638257893) (lf 15638257893)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 981870486713761803) (lf 286739) (lf 286739)) (node (lf 86321998758028) (lf 125358016593996) (lf 86321998758028) (lf 86321998758028)) (node (lf 1035941177349128326) (lf 972867689397911572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742765) (lf 999917877820375110) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 1053954472319729740) (lf 221195) (lf 221195)) (node (lf 125355399856260) (lf 1053954471044661324) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 999917874867585050) (lf 5436465227) (lf 5436465227)) (lf 25636487262)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470540) (lf 7305631303900850290696) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311240331416) (lf 999917875538673700) (lf 119311240331416) (lf 119311240331416)) (lf 3162411)) (node (node (lf 13745439023113) (lf 109962706092076) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630936) (lf 972891877848776712) (lf 12416630936) (lf 12416630936)) (node (lf 1892455) (lf 12752191556) (lf 1892455) (lf 1892455)) (lf 3440993))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 126458467762266) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125705) (lf 118757188468756) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411994831) (lf 8781695136252470034526) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112710479126669) (lf 10200875032) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583015338118) (lf 128650914381910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 7305703374689027883040) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 14161191059) (lf 981870488727535644) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 747672309497905160) (lf 16040452267) (lf 16040452267)) (node (lf 120410617757850) (lf 1044936279760633894) (lf 120410617757850) (lf 120410617757850)) (lf 3522871)) (node (node (lf 119307817394325) (lf 8486403088396713525292) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911309487) (lf 855765302456254476) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608413863) (lf 936857586492899398) (lf 128108608413863) (lf 128108608413863)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 13691347020) (lf 11074084997) (lf 11074084997)) (node (lf 725166411895472272) (lf 918834387595395126) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385855918090) (lf 8560009908611962896406) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987)) (node (node (lf 647215) (lf 819738700836945944) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 7674476113383164837896) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 936836688792551456) (lf 5839167571) (lf 5839167571)) (lf 3178773)) (node (node (lf 86321931657349) (lf 15704342568) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691405347) (lf 7674638242969750470664) (lf 3691405347) (lf 3691405347)) (node (lf 193520355377184) (lf 8781650069469870669862) (lf 193520355377184) (lf 193520355377184)) (lf 3342661)) (node (node (lf 85231410240267290920763402) (lf 981879284820557868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97322144410151951708749891) (lf 972867688861040652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273498697) (lf 1071984267011932264) (lf 57731273498697) (lf 57731273498697)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 15704342539) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476983971) (lf 1026930672914841672) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 972891878788300822) (lf 44535388921925) (lf 44535388921925)) (lf 8121147447)) (node (node (lf 7600842271574581133446) (lf 10469310492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 5903633718300100444168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307530389) (lf 7305658340891777351716) (lf 119311307530389) (lf 119311307530389)) (lf 3375389)) (node (node (lf 47832447049751) (lf 1053954470104891432) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 999903580008464392) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007331) (lf 891813893100847152) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 116560715481146) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 891817189219811340) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 118760543928388) (lf 128108541542600) (lf 128108541542600)) (lf 85770966892555)))) (node (node (node (node (lf 1106053) (lf 1138728) (lf 1106053) (lf 1106053)) (node (lf 2214846487) (lf 14227783764) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 8560036929110215540756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8781650087062056714310) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 9060679766) (lf 1269899) (lf 1269899)) (node (lf 56628540153895) (lf 981901275053113428) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 7305649331493499338784) (lf 5302214727) (lf 5302214727)) (lf 3219847)) (node (node (lf 14027071633) (lf 7379517370382741323804) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 8191075019440519381000) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 828759099599880230) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 88520954929301) (lf 119858310889516) (lf 88520954929301) (lf 88520954929301)) (node (lf 172627285393434) (lf 1044953869933412360) (lf 172627285393434) (lf 172627285393434)) (node (lf 56631493189671) (lf 14497071288) (lf 56631493189671) (lf 56631493189671)) (lf 3424613))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 128658162139236) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 972886381095862292) (lf 128107132035209) (lf 128107132035209)) (lf 16040927409)) (node (node (lf 112711552835717) (lf 94568200896536) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663461) (lf 936823497136144392) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 101165807730720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178765)) (node (node (lf 12013756563) (lf 900814488306286632) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 972868788104249352) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778331) (lf 936839987327434790) (lf 778331) (lf 778331)) (lf 3522875)) (node (node (lf 101715631349897) (lf 8412634126500250615852) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015844192414) (lf 7674512144379207122956) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805726941383) (lf 1071965575314260038) (lf 135805726941383) (lf 135805726941383)) (lf 3391859))) (node (node (node (lf 738671712145571973) (lf 704523) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88521290481808) (lf 8634103147273783115830) (lf 88521290481808) (lf 88521290481808)) (node (lf 129206509478091) (lf 101165136642070) (lf 129206509478091) (lf 129206509478091)) (lf 2023603)) (node (node (lf 1302673) (lf 8043681219631762702360) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 5534689829625983565832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 7453376406470775062560) (lf 5839151171) (lf 5839151171)) (lf 3211543)) (node (node (lf 702645114753925252) (lf 1053942375476805672) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282388627) (lf 104465953783816) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 101166478819370) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 102815008792731) (lf 1035922480349102124) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 7305676342096147333132) (lf 14161633475) (lf 14161633475)) (node (lf 57731273269289) (lf 909835989131280454) (lf 57731273269289) (lf 57731273269289)) (lf 3441021))) (node (node (node (lf 79791760605869319544422404) (lf 900819990092513334) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15235113123) (lf 8634103157169387765832) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162629) (lf 7305631313796454940698) (lf 59928820162629) (lf 59928820162629)) (lf 7986798679)) (node (node (lf 3288473613) (lf 1035913683047612444) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 7674521149379438624776) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295908500) (lf 828759099465662500) (lf 14295908500) (lf 14295908500)) (lf 3490077)) (node (node (lf 84023517546408279848181766) (lf 1035944469373550632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 936823494653018120) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930430971973) (lf 891817191635730480) (lf 59930430971973) (lf 59930430971973)) (lf 3473749)) (node (node (lf 15944730714125) (lf 128655343566906) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535279146) (lf 118761215098948) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 126452897726475))))) (node (node (node (node (node (lf 90117) (lf 900803497418096664) (lf 90117) (lf 90117)) (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (node (lf 127007083520195) (lf 7305586274501646270484) (lf 127007083520195) (lf 127007083520195)) (node (lf 129207851638955) (lf 130856380121156) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 684626317392527492) (lf 109960223178824) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88255274378863047984037892) (lf 1035940071327055948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082829) (lf 101165405077530) (lf 114912724082829) (lf 114912724082829)) (lf 1693419988264583272)) (node (node (lf 3288604689) (lf 8486276978811053899804) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786243596) (lf 972862191034384392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104422856248672326) (lf 936849888569327652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162407)) (node (node (lf 6715326495144419672198) (lf 1035947767908483112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7453376393276635529224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076771388835266596) (lf 7674737344151785357360) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835))) (node (node (node (lf 1204359) (lf 125353386082344) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 14228062292) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 891813891221798932) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 8781695125257353756746) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 126452897874022) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 1035947767908483158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449862223) (lf 747685503637438496) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 1812111379) (lf 900805695434719260) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 7305649318299359805448) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066955) (lf 104465954029606) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 101715631349911) (lf 7527091331768779194412) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911211163) (lf 5682263784414951669772) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214755541699262988326) (lf 111063023042628) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 13422362631) (lf 2483134469) (lf 2483134469)) (node (lf 2214830097) (lf 900819986804178998) (lf 2214830097) (lf 2214830097)) (node (lf 1044953874296258696) (lf 999917874464931860) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1908913)) (node (node (lf 253969) (lf 10201251864) (lf 253969) (lf 253969)) (node (lf 57727112241161) (lf 1044943973053694022) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448525) (lf 999900283084193824) (lf 14027448525) (lf 14027448525)) (lf 3326221)) (node (node (lf 46731190509573) (lf 94566053412904) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288670225) (lf 7453250292487068925960) (lf 3288670225) (lf 3288670225)) (node (lf 122610177917086) (lf 8560181054193896308774) (lf 122610177917086) (lf 122610177917086)) (lf 3506497)) (node (node (lf 7969714099905612644488) (lf 981879282807259180) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2621472) (lf 828747003226963980) (lf 2621472) (lf 2621472)) (node (lf 9076870068535266394278) (lf 118761215950928) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 954865383637680186) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 118760007712790) (lf 129207314768067) (lf 129207314768067)) (lf 991349)) (node (node (lf 1695883) (lf 8486421091800106762264) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 666607516205088776) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 972891879459389472) (lf 14698569923) (lf 14698569923)) (lf 3424537)) (node (node (lf 954848893111279748) (lf 1026930672914726952) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 30239992635415) (lf 999900281473581064) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181459523) (lf 7674737340853250474026) (lf 7181459523) (lf 7181459523)) (lf 3244363)) (node (node (lf 102815008776339) (lf 12214517814) (lf 102815008776339) (lf 102815008776339)) (node (lf 55530505183301) (lf 104465953816588) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282128667113555558440) (lf 118761216000080) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 10470088732) (lf 155659) (lf 155659)) (node (lf 720662262378037388) (lf 116561923440716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486430125394151096454) (lf 7305631310497920057364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207784521898) (lf 972891882009526342) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 900803498022609030) (lf 109960223457352) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 94569074278532) (lf 8486529206778466173004) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758972044) (lf 1044936278955327514) (lf 13758972044) (lf 13758972044)) (lf 210014640652382)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 828750301493461000) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564360392) (lf 118760007827492) (lf 14564360392) (lf 14564360392)) (lf 3309863)) (node (node (lf 819742003734659206) (lf 1053968763756265512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416630936) (lf 8560181037701221892104) (lf 12416630936) (lf 12416630936)) (node (lf 127558718603428) (lf 999917876343980080) (lf 127558718603428) (lf 127558718603428)) (lf 3318163))) (node (node (node (lf 1335435) (lf 9060679720) (lf 1335435) (lf 1335435)) (node (lf 10671579287) (lf 15704342614) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035271) (lf 1044936278552674324) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943791) (lf 1044957173837004894) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136196747268) (lf 8043483061248158040088) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875298467) (lf 1053967664244621398) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 7305676353091263610912) (lf 16040730831) (lf 16040730831)) (lf 3383707)) (node (node (lf 10134659219) (lf 981870486714236956) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 6494001586253917896712) (lf 16040468655) (lf 16040468655)) (node (lf 122060489244874) (lf 936849888703545382) (lf 122060489244874) (lf 122060489244874)) (lf 3359031)) (node (node (lf 119309428007063) (lf 7527172396562072010796) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466155389082) (lf 6272559594774731063308) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407277777063) (lf 127555697705028) (lf 131407277777063) (lf 131407277777063)) (lf 3457387))) (node (node (node (lf 4630814725) (lf 13690830855) (lf 4630814725) (lf 4630814725)) (node (lf 270353) (lf 900819989085880374) (lf 270353) (lf 270353)) (node (lf 58829174300739) (lf 7305631311597431685142) (lf 58829174300739) (lf 58829174300739)) (lf 974947)) (node (node (lf 647179) (lf 128653061865496) (lf 647179) (lf 647179)) (node (lf 57727649128457) (lf 630578719186059272) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027399313) (lf 118760007794720) (lf 14027399313) (lf 14027399313)) (lf 3260687)) (node (node (lf 86321931657363) (lf 14630469672) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409680) (lf 792708305771692040) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376005665) (lf 999917875672891430) (lf 6376005665) (lf 6376005665)) (lf 3178821)) (node (node (lf 7969822190145161560200) (lf 8412697176895033917484) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4765294659) (lf 7305631306099873546252) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 127557845844072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553))) (node (node (node (lf 1630343) (lf 15435874315) (lf 1630343) (lf 1630343)) (node (lf 11476967587) (lf 8634031099575349706824) (lf 11476967587) (lf 11476967587)) (node (lf 8634058123378647646346) (lf 1044917583901917206) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 991351)) (node (node (lf 1433759) (lf 1035911484024733720) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 8191020976244990836744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 8781650066171335786528) (lf 46734814781461) (lf 46734814781461)) (lf 3244315)) (node (node (lf 47830836387863) (lf 112155958018088) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 909831587460890632) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789603) (lf 1044953872215113770) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 6862900449933387776138) (lf 12214796342) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 936849886958714892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659657) (lf 130856380776558) (lf 128108608659657) (lf 128108608659657)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 1053928081825431563) (lf 548883) (lf 548883)) (node (lf 87971467526284) (lf 126457528238156) (lf 87971467526284) (lf 87971467526284)) (node (lf 1646665) (lf 6494001592850987663380) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1044953874094161990) (lf 7315693645) (lf 7315693645))) (node (node (lf 352267) (lf 1026937269984591883) (lf 352267) (lf 352267)) (node (lf 1026915284114751620) (lf 981901273039814740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1044953871141371930) (lf 5436465223) (lf 5436465223)) (lf 3162371)) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (node (lf 95119165653132) (lf 7453205256490795139080) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564262040) (lf 1044953871812460580) (lf 14564262040) (lf 14564262040)) (lf 3195179)) (node (node (lf 18143619768329) (lf 112161729380396) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515672) (lf 8191291192222633558024) (lf 1515672) (lf 1515672)) (node (lf 61029942616135) (lf 108864403341382) (lf 61029942616135) (lf 61029942616135)) (lf 3490145))) (node (node (node (lf 1597603) (lf 900814492534374444) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 128657491050586) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147913) (lf 1044916484390289428) (lf 128106595147913) (lf 128106595147913)) (lf 1076488969238724782)) (node (node (lf 112711552868493) (lf 900803493189976088) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981061849222) (lf 8634112179761805312100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 972874287273082912) (lf 14966972615) (lf 14966972615)) (lf 3260681)) (node (node (lf 10403111059) (lf 1026906485001322524) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 7305658325498614562824) (lf 12819226791) (lf 12819226791)) (node (lf 999919527894007962) (lf 1071957877524906022) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035)) (node (node (lf 101715094446217) (lf 8633977040986658373676) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309471) (lf 666609715228344332) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143526599) (lf 118760544862278) (lf 131407143526599) (lf 131407143526599)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 725166411895472272) (lf 1026920777310191670) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385788735498) (lf 972867689532129302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13651122103079349665842)) (node (node (lf 81605370723245044590002182) (lf 7527172385566955733016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 972854494452875272) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107603027) (lf 118757993775136) (lf 6107603027) (lf 6107603027)) (lf 3195157)) (node (node (lf 117108525703317) (lf 983080) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840787) (lf 972874285662470152) (lf 3959840787) (lf 3959840787)) (node (lf 193520355377184) (lf 7305703380186586021930) (lf 193520355377184) (lf 193520355377184)) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 8634103141776224976940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 6494001588452941152268) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 111063425695812) (lf 57731273498665) (lf 57731273498665)) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 1106040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013854883) (lf 1035937872303800392) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162635) (lf 1044953870872936470) (lf 59928820162635) (lf 59928820162635)) (lf 974951)) (node (node (lf 1187857) (lf 900805692213231644) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 828744803935240200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14497259730) (lf 972868789983297572) (lf 14497259730) (lf 14497259730)) (lf 3391773)) (node (node (lf 84022336846697872777953286) (lf 112158239719464) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 1044939576282251272) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442819) (lf 936849889374634032) (lf 15772442819) (lf 15772442819)) (lf 3375445)) (node (node (lf 1286173) (lf 12482953274) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 118760007630860) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 999907975236206660) (lf 1925227) (lf 1925227)) (lf 9060024331)))) (node (node (node (node (lf 1138821) (lf 109960223064104) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874311) (lf 8781397857995132813332) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960551) (lf 8781695123058330501190) (lf 7449960551) (lf 7449960551))) (node (node (lf 1400971) (lf 1026940568519524363) (lf 1400971) (lf 1400971)) (node (lf 30239724199971) (lf 8634112170965712289876) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 972867690203217952) (lf 6375989323) (lf 6375989323)) (lf 3227907)) (node (node (lf 14027202705) (lf 7379535384781250838556) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 8560009900915381501960) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275530) (lf 7305703377987562766374) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326251)) (node (node (lf 84122774184073) (lf 125355869110316) (lf 84122774184073) (lf 84122774184073)) (node (lf 172627285327898) (lf 1071975467697684488) (lf 172627285327898) (lf 172627285327898)) (node (lf 61029808136231) (lf 122058542874718) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 1026915282369413164) (lf 1409359877) (lf 1409359877)) (node (lf 2214846493) (lf 15301804132) (lf 2214846493) (lf 2214846493)) (node (lf 128107668906121) (lf 8191246162823429537812) (lf 128107668906121) (lf 128107668906121)) (lf 1958097)) (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 666609718516678668) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 891813892027105312) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 14161240211) (lf 918828887084204072) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8191102041038283653128) (lf 1450033) (lf 1450033)) (node (lf 778327) (lf 1044926379994939430) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 119307817394313) (lf 8486421102795223040044) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015844126878) (lf 972858892767887372) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805726941351) (lf 936859785516154954) (lf 135805726941351) (lf 135805726941351)) (lf 3424627))) (node (node (node (lf 1105927) (lf 14630838362) (lf 1105927) (lf 1105927)) (node (lf 88521156264080) (lf 900822185827434554) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410282221763) (lf 891813891356016662) (lf 120410282221763) (lf 120410282221763)) (lf 1859795)) (node (node (lf 1433745) (lf 8412616101106624823320) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 5903624711100845686792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151123) (lf 7674737335355692335136) (lf 5839151123) (lf 5839151123)) (lf 3227927)) (node (node (lf 7822122132367603810436) (lf 1035930175722176552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 101164197117960) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 118759605223466) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 120407194837147) (lf 1053936878858616876) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 972870987395973132) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 936857586895552582) (lf 66527500738633) (lf 66527500738633)) (lf 3473789))) (node (node (node (lf 79791760605869320014209030) (lf 100061329932299) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8338730055520019054755) (lf 1026930674257133640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 972865490777276442) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 5435957261) (lf 85769960357916) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 972859992011096072) (lf 24741897609229) (lf 24741897609229)) (node (lf 14497259668) (lf 7305703376888051138596) (lf 14497259668) (lf 14497259668)) (lf 3522845)) (node (node (lf 84023517546408279781031942) (lf 119852807929896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 118756383162376) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731139018789) (lf 118760007925808) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 18143888187405) (lf 12483231802) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 8560181039900245147660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355929156955920744490) (lf 999913472794427460) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 702645113813434392))))) (node (node (node (node (node (lf 155653) (lf 83571944112152) (lf 155653) (lf 155653)) (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007486189767) (lf 972862191839690772) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857656139978) (lf 1071978764487606340) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7379382255801213173892) (lf 981894678989979720) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10773348923200854310916) (lf 1053954470104973388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13960323274) (lf 936849887898239002) (lf 13960323274) (lf 13960323274)) (lf 206716307161204)) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 6051252706886319079432) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672278) (lf 118759605174308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211559)) (node (node (lf 711652314142883974) (lf 1035953265466703912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076626847213796245654) (lf 7674737322161552801800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474425509) (lf 972886382974910512) (lf 128108474425509) (lf 128108474425509)) (lf 3440987))) (node (node (node (lf 1335431) (lf 125353654517800) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 14630469718) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 936849887495585812) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 999917878491463760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 702645107438092312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952419553286) (lf 1053962166686400598) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448523) (lf 7305658338692754096160) (lf 14027448523) (lf 14027448523)) (lf 3449251)) (node (node (lf 1812127763) (lf 8486421093999130017820) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 7453223270889304653832) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 101166210383910) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 119307817394327) (lf 8412535047308448284716) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816351084699) (lf 5903624713299868942348) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108608643271) (lf 114361557975108) (lf 128108608643271) (lf 128108608643271)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (node (lf 270365) (lf 8043681236124437119030) (lf 270365) (lf 270365)) (node (lf 1044953874766045320) (lf 1044953870738718740) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 15638077617)) (node (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 5460866824533992112136) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448521) (lf 1044936279357980704) (lf 14027448521) (lf 14027448521)) (lf 3162383)) (node (node (lf 10182728842672787832836) (lf 13422362664) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215841098488869093392) (lf 7674611221371986198536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967062686) (lf 8560199068592405823526) (lf 14967062686) (lf 14967062686)) (lf 3522881)) (node (node (lf 7969822190145161576596) (lf 1026915279752052780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 21475229728) (lf 7305604284502109274124) (lf 21475229728) (lf 21475229728)) (node (lf 8781695141208057757862) (lf 999913478834339920) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633))) (node (node (node (lf 1122439) (lf 15301640203) (lf 1122439) (lf 1122439)) (node (lf 3422871587) (lf 8412634141893413404744) (lf 3422871587) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 891795194289618966) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958565)) (node (node (lf 1302663) (lf 918817894920978456) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 7305577260705321746440) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569875) (lf 8191291205416773091360) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 1237015) (lf 1035937872303685672) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1044936277747367944) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504023779) (lf 8560181056392919564330) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 120407194820755) (lf 119858981978166) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 101164465553420) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757367775272) (lf 1044949475510779984) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 10469212171) (lf 286731) (lf 286731)) (node (lf 87971467575444) (lf 13690912844) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035937878814244998) (lf 972865490374623252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742821) (lf 8191291226307494019142) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 1026932871938015243) (lf 1138699) (lf 1138699)) (node (lf 125355869642914) (lf 8634103159368411021388) (lf 125355869642914) (lf 125355869642914)) (node (lf 13960323212) (lf 891797393312874522) (lf 13960323212) (lf 13960323212)) (lf 25636552814)) (node (node (lf 11879456909) (lf 10469687324) (lf 11879456909) (lf 11879456909)) (node (lf 96768634470564) (lf 855771899257683976) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311240331416) (lf 7674737337554715590692) (lf 119311240331416) (lf 119311240331416)) (lf 3326247)) (node (node (lf 1253401) (lf 126451891093544) (lf 1253401) (lf 1253401)) (node (lf 1515702) (lf 7674755336560062316552) (lf 1515702) (lf 1515702)) (node (lf 15369781412) (lf 1044953872617766960) (lf 15369781412) (lf 15369781412)) (lf 3375457))) (node (node (node (lf 1597579) (lf 11543085063) (lf 1597579) (lf 1597579)) (node (lf 12819095707) (lf 983126) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614601) (lf 891794094777991188) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 1071978771601277022) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 8633778871607937433624) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 125352379449430) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 828759099197227040) (lf 13893198023) (lf 13893198023)) (lf 3178761)) (node (node (lf 10403094675) (lf 1026906483659030556) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 828753600028393480) (lf 11745452199) (lf 11745452199)) (node (lf 122060489244826) (lf 118759605190694) (lf 122060489244826) (lf 122060489244826)) (lf 3408183)) (node (node (lf 88520954912905) (lf 8043681230626878980140) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816283967642) (lf 6493920523659648335884) (lf 102816283967642) (lf 102816283967642)) (node (lf 135805324288199) (lf 130854232637508) (lf 135805324288199) (lf 135805324288199)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 13691314252) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 8043699250522946633782) (lf 88521357631641) (lf 88521357631641)) (node (lf 99739700883462732043010058) (lf 7674566193072293806102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974899)) (node (node (lf 385055) (lf 10201530392) (lf 385055) (lf 385055)) (node (lf 10920940892388331913224) (lf 7305541231908302716936) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 941365585509941392) (lf 999903581619077152) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293455)) (node (node (lf 117108257235091) (lf 15301640232) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 7305703361494888349704) (lf 1466419) (lf 1466419)) (node (lf 23623090256) (lf 1044953871946678310) (lf 23623090256) (lf 23623090256)) (lf 3195205)) (node (node (lf 1269787) (lf 8486484153190006341676) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 972865489837752332) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 130856380727406) (lf 1908841) (lf 1908841)) (lf 3539321))) (node (node (node (lf 1122313) (lf 15704342535) (lf 1122313) (lf 1122313)) (node (lf 12013838499) (lf 954873080219074632) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 7674737329858134196246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147495)) (node (node (lf 1695903) (lf 83570937479192) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 8559955857719852957704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287650685304900) (lf 6494001601647080685604) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3277083)) (node (node (lf 47832447000599) (lf 1026932871938015272) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 936853185225162760) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772475619) (lf 104465954111536) (lf 15772475619) (lf 15772475619)) (lf 3211601)) (node (node (lf 8043492070650799079562) (lf 109963645616186) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115941660810297348) (lf 118759604977676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 909835981346619460) (lf 15638257865) (lf 15638257865)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 1105960) (lf 548899) (lf 548899)) (node (lf 1302559) (lf 128656551526476) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 828753600833699860) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 1071975471858434118) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 1053958870097805396) (lf 614411) (lf 614411)) (node (lf 125355869642884) (lf 1026937269984608340) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 1071975468905644058) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 14026940553) (lf 128653330300956) (lf 14026940553) (lf 14026940553)) (node (lf 96768634421388) (lf 7674566185375712411656) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311240331416) (lf 1071975469576732708) (lf 119311240331416) (lf 119311240331416)) (lf 3244331)) (node (node (lf 18143619751945) (lf 116559775957036) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 8560226073697495678984) (lf 1531963) (lf 1531963)) (node (lf 61029942616103) (lf 111063426596938) (lf 61029942616103) (lf 61029942616103)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 918828887084204039) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966841503) (lf 14630715482) (lf 14966841503) (lf 14966841503)) (node (lf 128107668971721) (lf 7453376399873705295892) (lf 128107668971721) (lf 128107668971721)) (lf 1958121)) (node (node (lf 95118293049477) (lf 981868287690604568) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652230) (lf 1035953266674679908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 8560081971703559094304) (lf 16040714439) (lf 16040714439)) (lf 3293449)) (node (node (lf 12013723795) (lf 1035913684256079900) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 7453232278088559411208) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 118760007843878) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 119307280490633) (lf 918828887755554860) (lf 119307280490633) (lf 119307280490633)) (node (lf 860289795624386718) (lf 7305577262904345001996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 999907981276201030) (lf 131407143526567) (lf 131407143526567)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 14227767307) (lf 11074117765) (lf 11074117765)) (node (lf 88521290514584) (lf 100063611895862) (lf 88521290514584) (lf 88521290514584)) (node (lf 113813212455107) (lf 828753600967917590) (lf 113813212455107) (lf 113813212455107)) (lf 2023651)) (node (node (lf 1187979) (lf 7822320290746845429784) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 8559919828922833928200) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 999887084515262496) (lf 5704933443) (lf 5704933443)) (lf 3227925)) (node (node (lf 117108257235077) (lf 1026920777309929512) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 8191147077034557440008) (lf 12550856883) (lf 12550856883)) (node (lf 23622975520) (lf 972874287944171562) (lf 23622975520) (lf 23622975520)) (lf 3211591)) (node (node (lf 85232590957989897410068490) (lf 1026915281094344748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 828753600296828940) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 14497071172) (lf 66527500755017) (lf 66527500755017)) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 983051) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235080355) (lf 981894677983346760) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1071975468637208598) (lf 44535388921869) (lf 44535388921869)) (lf 974935)) (node (node (lf 1140957193) (lf 85767678656540) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 675614715459846152) (lf 1417261) (lf 1417261)) (node (lf 118761551708308) (lf 8560036937906308562980) (lf 118761551708308) (lf 118761551708308)) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 116554004594728) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 891787497708224520) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772442787) (lf 118759605272624) (lf 15772442787) (lf 15772442787)) (lf 3391829)) (node (node (lf 18143888236565) (lf 125356808634426) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 891789696731480076) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 1044943972181000260) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352395)))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 7305703368091958116372) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 999917878088810570) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 1053962166686400523) (lf 1663115) (lf 1663115)) (node (lf 56628540137507) (lf 1035944470581657684) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 8191093047033168429088) (lf 7449731147) (lf 7449731147)) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 8043681221830785957916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 6125057697579801018376) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 972874287675736102) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391789)) (node (node (lf 101715094462613) (lf 126455380754476) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414162721943142426) (lf 8560289124092278980616) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65427854647335) (lf 127556101013608) (lf 65427854647335) (lf 65427854647335)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 1053936880133685292) (lf 2483101701) (lf 2483101701)) (node (lf 270367) (lf 128658296356966) (lf 270367) (lf 270367)) (node (lf 1044953874766045382) (lf 8560181044298291658772) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1958065)) (node (node (lf 6346382602072256233604) (lf 102264782405656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727112241189) (lf 891789699885613068) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 909828290536620064) (lf 5436465225) (lf 5436465225)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 1026915279751708712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 8560036922513145774088) (lf 3288719401) (lf 3288719401)) (node (lf 778271) (lf 7453376409769309945894) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 119309428072601) (lf 8633995055385167888428) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015575691422) (lf 8191020978444014092300) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143297191) (lf 118760813297738) (lf 131407143297191) (lf 131407143297191)) (lf 3473779))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 1335331) (lf 900822188109135930) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 118759605059606) (lf 129206375243971) (lf 129206375243971)) (lf 1859763)) (node (node (lf 1695889) (lf 7822338305145354944536) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 6124985639985762959368) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698586323) (lf 972886381901168672) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 954848893111279762) (lf 918844280247222312) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824083) (lf 891813890416492552) (lf 12550824083) (lf 12550824083)) (node (lf 7181492323) (lf 1044936280029069354) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (node (lf 1017928978064261315) (lf 7305703363693911605260) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 66527500738601) (lf 118760544911430) (lf 66527500738601) (lf 66527500738601)) (lf 3506557))) (node (node (node (lf 84122371432581) (lf 1026922976333217803) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351717) (lf 1035937873511891016) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 8191075029336124031002) (lf 59928820162573) (lf 59928820162573)) (lf 16577781943)) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8559964864919107715080) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 972874287541518372) (lf 47834326425623) (lf 47834326425623)) (lf 3178789)) (node (node (lf 100615582834835) (lf 125351037157416) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 999873890375729160) (lf 135802505322647) (lf 135802505322647)) (node (lf 59930162274341) (lf 936845484885573680) (lf 59930162274341) (lf 59930162274341)) (lf 3359063)) (node (node (lf 1279039888305635348) (lf 112163608428616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217821732469624815622) (lf 999917873928060940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164155175485482) (lf 1044949469739221060) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 83571943735320))))) (node (node (node (node (node (lf 286725) (lf 1035911486239457304) (lf 286725) (lf 286725)) (node (lf 86322065875085) (lf 128656283091016) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173379) (lf 6125039689778361270292) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857656139946) (lf 8560199086184591867974) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 900799099506311300) (lf 1035937874518523976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125905692565667) (lf 8634058123372137234508) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362968260748) (lf 118759605092378) (lf 114362968260748) (lf 114362968260748)) (lf 206716307144808)) (node (node (lf 5436219409) (lf 109961632350236) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 6125039683181291503624) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419007622332438) (lf 999900283352629284) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943)) (node (node (lf 819738705199775878) (lf 1053967664244621352) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651826838) (lf 972886380290555912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15571132642) (lf 8560181059691454447664) (lf 15571132642) (lf 15571132642)) (lf 3490139))) (node (node (node (lf 1597575) (lf 126452897726504) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 15301640278) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874249) (lf 118759605043220) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943847) (lf 1044953874765250640) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000833945388945089052676) (lf 85772107743256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 119854821228630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 972868789714862112) (lf 14027448519) (lf 14027448519)) (lf 3514795)) (node (node (lf 3422740499) (lf 918820093944234012) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 7674584199774221926408) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 891813892429758502) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 101715094462601) (lf 8633895976193365557292) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155454634) (lf 6051198665889813790732) (lf 104466155454634) (lf 104466155454634)) (node (lf 128108608643239) (lf 14497022020) (lf 128108608643239) (lf 128108608643239)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 13422362635) (lf 2483200005) (lf 2483200005)) (node (lf 2214797329) (lf 8412616117599299239990) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 8560289130689348747284) (lf 1663051) (lf 1663051)) (lf 1712305)) (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (node (lf 57727649128485) (lf 6124949611188743929864) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432137) (lf 104464342614048) (lf 14027432137) (lf 14027432137)) (lf 3211535)) (node (node (lf 83418980732527781374738436) (lf 13690830888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 828759097586614280) (lf 11879702701) (lf 11879702701)) (node (lf 122610177917086) (lf 8781559997477323096102) (lf 122610177917086) (lf 122610177917086)) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 1035922479141011500) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 21475229728) (lf 972862191302819852) (lf 21475229728) (lf 21475229728)) (node (lf 9076843046387410583718) (lf 1044949475108126800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251))) (node (node (node (lf 1237127) (lf 15301959780) (lf 1237127) (lf 1237127)) (node (lf 6644097059) (lf 8633995070778330677320) (lf 6644097059) (lf 6644097059)) (node (lf 8634004080183119200394) (lf 936831191234412566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 958549)) (node (node (lf 1433735) (lf 981868287690981400) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 7674512142180183867400) (lf 129205167055019) (lf 129205167055019)) (node (lf 981901281160872082) (lf 999917875270238240) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162395)) (node (node (lf 30238247673875) (lf 109959216431144) (lf 30238247673875) (lf 30238247673875)) (node (lf 1396180759362289702) (lf 1071957875511640072) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15772459235) (lf 972888581595545642) (lf 15772459235) (lf 15772459235)) (lf 3457357)) (node (node (lf 120409073901723) (lf 125356540198966) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 891813890684928012) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757233557544) (lf 122060287754334) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 900805696441352220) (lf 548875) (lf 548875)) (node (lf 87971467575436) (lf 119860458373196) (lf 87971467575436) (lf 87971467575436)) (node (lf 1035941177416278150) (lf 8560009907512451268628) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742797) (lf 8560226107782356140102) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 1026932874555457612) (lf 106507) (lf 106507)) (node (lf 1026915284114751620) (lf 8634112166567665778764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 7674737332057157451802) (lf 1695823) (lf 1695823)) (lf 25636552798)) (node (node (lf 14026940557) (lf 119857237147676) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 720650711733633032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564360344) (lf 972891879727824932) (lf 14564360344) (lf 14564360344)) (lf 3375401)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416630936) (lf 8560199052099731406856) (lf 12416630936) (lf 12416630936)) (node (lf 15571132580) (lf 1071975470382039088) (lf 15571132580) (lf 15571132580)) (lf 3408225))) (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 125358956118106) (lf 14966579355) (lf 14966579355)) (node (lf 128107668906183) (lf 936830091722784788) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 1071984269159415912) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 702645112806801432) (lf 95118293082253) (lf 95118293082253)) (node (lf 819750800901554310) (lf 126451891093590) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 792721499911225376) (lf 14966972619) (lf 14966972619)) (lf 3211529)) (node (node (lf 12013707411) (lf 85769960734748) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 855775197792616456) (lf 12819226795) (lf 12819226795)) (node (lf 122060489179290) (lf 999900283486847014) (lf 122060489179290) (lf 122060489179290)) (lf 3424567)) (node (node (lf 101715631349909) (lf 8412616112101741101100) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 828743704692031500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805324288167) (lf 909835988728627270) (lf 135805324288167) (lf 135805324288167)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 13690830859) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 8486421108292781178934) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291179273090748661770) (lf 8191075027137100775446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059)) (node (node (lf 647199) (lf 7527091320773662916632) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 7453115184498247565320) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 891800691847757856) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 117108525670547) (lf 15435874344) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 7453277314084833198088) (lf 3959873587) (lf 3959873587)) (node (lf 23623090208) (lf 8560289140584953397286) (lf 23623090208) (lf 23623090208)) (lf 3227973)) (node (node (lf 50031738724379) (lf 8634058105779951190060) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 8191075021639542636556) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 1044957171689521246) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 15704580202) (lf 40134926016521) (lf 40134926016521)) (node (lf 15235063971) (lf 981894675970048072) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 8560181045397803286550) (lf 1679437) (lf 1679437)) (lf 8121147479)) (node (node (lf 1695919) (lf 8486529178191163850776) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 8781316786604770230280) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531287650685304852) (lf 828753601907441700) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326235)) (node (node (lf 47830836371475) (lf 1035940071326973992) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091735) (lf 118760007598088) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 101166881472560) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 8043618172539944263818) (lf 112162668904506) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681115943860034904068) (lf 999900281742016524) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241481) (lf 936857579513495620) (lf 15638241481) (lf 15638241481)) (lf 83571943604235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 327691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846491) (lf 13691191372) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 7305658332095684329492) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 8560289158177139441734) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155211) (lf 126452897726550) (lf 1155211) (lf 1155211)) (node (lf 30239321546787) (lf 116556286312532) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449747535) (lf 828752502127362080) (lf 7449747535) (lf 7449747535)) (lf 3195139)) (node (node (lf 11879587985) (lf 10469965852) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 972865489569316872) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 828755801064947750) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 1261025489527668744) (lf 11543429164) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 172627285393450) (lf 999917873659625480) (lf 172627285393450) (lf 172627285393450)) (node (lf 57731273252903) (lf 114361961480272) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 1089541) (lf 918828891312324652) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119311039013001) (lf 7674737328758622568468) (lf 119311039013001) (lf 119311039013001)) (lf 16040927441)) (node (node (lf 112710479093893) (lf 1026904284635398168) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 1053967665184194660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 104465953980448) (lf 16040845519) (lf 16040845519)) (lf 3326217)) (node (node (lf 14161207443) (lf 819749693805658152) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 7674593206973476683784) (lf 16040583343) (lf 16040583343)) (node (lf 6376087639) (lf 891803990382641190) (lf 6376087639) (lf 6376087639)) (lf 3440955)) (node (node (lf 119309428007061) (lf 8043699245025388494892) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015844192430) (lf 7453151215494289850380) (lf 105015844192430) (lf 105015844192430)) (node (lf 127008828350631) (lf 1044943977549987910) (lf 127008828350631) (lf 127008828350631)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 1106006) (lf 11074183301) (lf 11074183301)) (node (lf 88521290514576) (lf 8634058111277509328950) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410416455883) (lf 104465953898518) (lf 120410416455883) (lf 120410416455883)) (lf 2023635)) (node (node (lf 1187975) (lf 900803494129762328) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8781280757807751200776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 1044923081460056096) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 117108525670533) (lf 1035927976698888232) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 8560081958509419560968) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 104465954062378) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 87421711769747) (lf 8634112148975479734316) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 8560036924712169029644) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 127556100358212) (lf 66527500754985) (lf 66527500754985)) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 1138808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12013887651) (lf 8486529204579442917448) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 828750302701420570) (lf 42336231399437) (lf 42336231399437)) (lf 974903)) (node (node (lf 2214731789) (lf 1026906483658653724) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 7305586267904576503816) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708308) (lf 972870989006585892) (lf 118761551708308) (lf 118761551708308)) (lf 3473693)) (node (node (lf 84023517546404981246148614) (lf 1026937269984591912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 909801896486141960) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 1044936280431722544) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 18143888236557) (lf 126456320278586) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 118756651597836) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164705535475786) (lf 1071965570347876420) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 9060401163)))) (node (node (node (node (lf 1335429) (lf 112159514787880) (lf 1335429) (lf 1335429)) (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 8560081965106489327636) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 1044953874362597450) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 1053967664244621323) (lf 1155085) (lf 1155085)) (node (lf 88858040197222780681601030) (lf 1053958869091172436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 6494001599448057430048) (lf 6375989319) (lf 6375989319)) (lf 3260675)) (node (node (lf 1204243) (lf 8412616103305648078876) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 6493992579054663139336) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 8191147093527231856678) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522861)) (node (node (lf 119307280507029) (lf 128654404042796) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276715) (lf 8781695088973470040072) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214782563847118798918) (lf 130854635896942) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (node (lf 2214830105) (lf 15436021862) (lf 2214830105) (lf 2214830105)) (node (lf 972891882211819656) (lf 8781541973183208931348) (lf 972891882211819656) (lf 972891882211819656)) (lf 16040730801)) (node (node (lf 7526974222789667537028) (lf 109961363914776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663433) (lf 101166210785318) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448841) (lf 936849888300892192) (lf 5436448841) (lf 5436448841)) (lf 3260685)) (node (node (lf 1220629) (lf 1035922479140667432) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 8781397851398063046664) (lf 3288703017) (lf 3288703017)) (node (lf 6376087639) (lf 7674737338654227218470) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 119309428007049) (lf 918828890037256236) (lf 119309428007049) (lf 119309428007049)) (node (lf 860289795624386718) (lf 8559955859918876213260) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805189808295) (lf 999910180299456586) (lf 135805189808295) (lf 135805189808295)) (lf 3252619))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 2617548835) (lf 8486421110491804434490) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 999900282413105174) (lf 129207314784459) (lf 129207314784459)) (lf 1728691)) (node (node (lf 1302667) (lf 918817892639277080) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 6493920521460625080328) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 8191246169420499304480) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 954846693886673028) (lf 954873077803057192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 837769598262853778) (lf 936849886690279432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6913024067) (lf 118760007876650) (lf 6913024067) (lf 6913024067)) (lf 3162443)) (node (node (lf 120407060603027) (lf 112162400469046) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 972874285930905612) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139051561) (lf 1044943977952641094) (lf 57731139051561) (lf 57731139051561)) (lf 3539325))) (node (node (node (lf 110511187370117) (lf 1053944574500093963) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528357437477) (lf 1053952272021405768) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386380) (lf 828752501724708890) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16577773750)) (node (node (lf 3288473609) (lf 7379472334386467536924) (lf 3288473609) (lf 3288473609)) (node (lf 11068262641749675245580) (lf 7453178234893030866952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 8560081973902582349860) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 100615985504407) (lf 126450683002920) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 1044909887320522760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076773038304280644) (lf 118759067516976) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424599)) (node (node (lf 1279039888305635340) (lf 116561655005256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217821735768226848774) (lf 1044953870201847820) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 122060286967876) (lf 131407411962059) (lf 131407411962059)) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p31027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2234c09d08d13dde02e80d30d8a1f3c3568077000e3d627bac34901e13bf60698efd02e93dce0868f7088db02742364f7180d20c9c078428f8aee0a3a7b7c03901513db635887149ebb03fc24c8f5c9ed3124402e83cf1ed13dae02e8f69883a0fea7b3c0ff093e165c7ae46c981a61b2435880768d9f1b3c0694f6580ba064c0ba4f638bd20a427b0c5f508a53d7e358876e9ebb0b2c20f869d80ba1a727adc6c501a53d6614a82a08f731f5c3dc86529eaf017415d803d00e53c1e35887249dc3064c07e82bf06360042385c05d007e109403a401180ba3c1c3c5870b053e00440038ee09e0f017435a86df1e0d3bee77d82a49eab1b6c3754ee3802e034c77186969ea704ac7a8418780ce061a7a8c067046606123a7c7bf0e9d3d3e13583108ebb1cec3ae4ef79dee034a7a6c05506123d2e135828a8d8f1b1c06946d38076017407e81f500ea1b4c0a24f499e6e0f1a7a3c2690f5d3d160d783929e87017407a80a500ea3d0635886bc9e7f135c29b851c9d9b01a47664f3d86520eea16bc09305ad3cb63318f2c9e771f9439ac7d70e691c663b8873b0d851b0638c878b0d813ce6086830b06953c5604b810d06163c5279bc7c50e813cd619382ae8d071a0c799c6890f861f5c3ea4f0581b203947824f3180ce04ac0c346a78d4e1dea766c3271d993cbe74b854e9e5b19ac3414eb78fca1e0e3eb87828f8b1f1c3e246cd8d9a034a3bac7d70ee91cce75b87329e5719d429d868e877f08b41df4f29869e0e623f0c7e30fc23afa369c6d30fa21aba793c1110342020a792c4ab01e13c8e25b85468e070424381471385b2034c77187128e231f3c3884e8d80a23a32790c2630b360a9a383c7bf0e0d1ac63df86b09e33018415f8f189e3f017c0698efd02f53c763f187329e37046412c47238e261c8c1a241ad809e06b278cc03b00e51aee3e886ba9da73b4c1a24e578ca61a2472b87b68d571aac3474f178cc61aac75f4f1580aa02f2785c09300c2098c78582d90e0a3c4e3e887129df73bec3834f1180c23c2a77bc6c50f9e1ae2381c097009a02f2351c04d009e0842350c75d01a61a8c36746958e061c2c34a86a10d5a1d6c77b47578d92034a34ec0d30d8a1b2434a869d0d5a1d5c77bcef700ed3c3e3df87569e1b1c2c3c5875a9e17098c1504f09879e13fc2004f0780e600140b94e6b80a239aa391c7d10e453c1602780829e070274780c4a501e13bfe77e80d29df33be406946db8f7e1b6a77ec6db1df71efc3644ef98d9639fc0b947278d421c9a77bc00907f53bd602a828a9de7186c4ce46d78f9e1b5a778c4030bda170234cc05f0d313bbe0c680829ddb017c01e80fd03263bae0398ed181a63b4435647af866601a41b682ae8ddb1ebc3764edd9dba1c0a774c21d02e53b9e3e787029dcb019404146e98fa21ba23a9c7cf0ea53b8e3e886c683df02640f7470981b20d2a34cc12501a61b1c36486990d3a1ba436d81d30a6e05d236ec6dd0f5e1c22770c17300e63b7e36b8edd8f9e1ab276dc7d10da539de04e8e769db31a843854ed78fca1e9e3eb87a6852b1c2c06986a10d990a36146801f05293b56131829e9da7034c3908ed18f9e1b12767c06906663b3613482ae811301940444ecb8cd61a34764ce430d013b1e010803305153b163398e478d1a1aae3f086ab0fa71f4c3444731897612120f8c09903e10ee63358e46876f0ee407583b68d531aa43984ec384e609d433046a78d4e1f2a760c66d0baa1a0275fc66b0d1d3a9e75387328d4b1f14352874107813af619d83c08ed71a543b584c09d7719e41fb85029d5f08d41dd80ef0a91154634485511d5e1f523a1c7930d4e1d0c1e14eb984de00d275bc6ab0e793ad633b868e9d6709241e1472b8fc61caa758c54d0eea3abe3eb878e9d5b09141e146858cc61a1270ac3f71c291eee3dd86528eef1f1c3bb47818f021f8c37846e58d4e1b92755c7e30f013aa63c08ea78fc61f02752c11706951cbe352872f06d11df63f1877c9d470ea41d5835b05d93a8619782ea9d3f0cb41764e9d88be121274dc6811d33153474bc7c50f8e1e4274ac66709a213b2749c26d04d60eb2748c3a9075a026c135832f05d93a3e032811301053a36032843b011139961e98e649d17027425683d308d93a265c8841b170d3a1e0ac802f05210006003800106360a84742c3450e061f3c3904e8381b203742a1440980d610220d6c065022206b40424e818eb239fe3d786dc8b5b102c2d2c5a50b5a198273ec0e301d200d273dc6890f321f1c3ec426f84da09bc3304e7980d612b42044e77895e11b273ac065023206ec21b80849ce712dc0784e718262139a737c2290a8539b608880650372020a12dc0d701ca095a12ac25b01b20952735c0650872021a734c0eb04ad399e0328113010d399604e84ad08c9151611482508a83151407685409cc712a42a34e61894e10b42044e5f8d120f043ea87d70e7d3976224860f1cb7146c72cc6890f02395e3f187d29cab0cc41774e5384e20baa728c6630d061604727c7c30f2f1f5c3cb4e4d8cbe195c115822d0705392e22485209c9316f471a4e478d0639163468e438f8239063f187e09c7f198c33786849c7b04ec0f646878cc617843434e3b8cc619c43424e3989be138401a4e37869e0e5a71ac271065a0ada719c53709ae146a340c6630d01) (ReplayFast.packedGroup 6 0x3b64817c757001a0a82816c095093a1e52815c097021603c2814c01d0515409e02b8290a04b1aec3aa5023879e107c810c3fb203f1dac03b45258966088c2928542a03b08a408c8f82a037017c27f87db1d0205ea80cc04100be03dc80b87d10dae1ae280bc1fb0149405601f80ff0596109403b50138ada1812808c0f908ee0114785500f807e10641fd900d8ed601d2805c04d017d3e860998fa08f6308ac09981ea8e6f149471e455f8b26189226ac32906950b6e330826f006a15a41494149857e0c7c131805d012600ec78c81210d5a1abc3498ee70e223b6c76a8f1105b619ec1b1855f0732052439b84d50f61402607d804508f602a2803c1eb03de04ec295500580a210ec043500384120952800c43701153e8e2ba8fa29fff145c2a14ffd895215227fdc031025e04c420885b38b6616e43304ff99f52082a1ebc3d707aa19827fbcf1305b53b7676e82a09feb129c2054ff386523a927f8c25f1eae3b7414f4fef886202127f6c4950f293fae033823101e13fa601c842308f601d47f3cf41014d3f9611981829fc711ec2604fe1803a3b927efc5670b0d3f767ec83ba9f27019c7c94fdb86421d5a7ecc3bd1faf0d541d64fd5865208d47c24e73846a39ca7e9c3cb07f13f4631480f09f4f08c40338fa69f9f12cc20846538636165431243d187a2194a739c3371ce53f36259840e9f97159c3054fc98daa1af2360c03901ea1b027e3c47b014d3f161b083b49f8700cc1484fc1894e10227dfc5a908213ef625384cc9f771ab478c4fb98f2a1b3c356875d00ee00241fc4fb786361654742ce8505413ed627f817a9f670e540e84fb18d6201da7d7c0511dc93eb62cb8fab87960fea7cbc4a708213e2e19b8f89896a03c27bfc42d0d953dbe11881889ed71b5c7744f67872a0ed2360c0a50d820b627b2c6891ec31d141e14f5d80e63b7c7744f5b892e1302391c33707791c5618c82f704c21c8c16c428185021bfc38a4f59809e3b927a1c11909993c9e09581849e43064c77443878826144a1bfc37f0cb20e1a786cf0d07f51a6610f86989e17023c7934f0980c23d6277dc0611df516b603585ac9ddb02547ae4ee186363d9a743c4991efd1a5603186948fc7086477647df812a3d823eec0631e411f6e24d8f088da7048c36947d9811e3d0a3ebc0571d0d1f4610c8f968f9f01ac7c547c780d63e223dfc2191ec91ef610c8ee08f77124c7b547b5811e3dba3d9c31f1e1501de02e807680e70174039407980ba01e203ac05d00e901ee02e807a8b0719942c141d18122074214fc061053d02a604780a88157023c05542d981260b620e9c09103a5075604881d487fb018c1fe43fb80c60fea052c08f0149113e04a844e87f3018c1fc440180c610021ffc06307fd0a8e03082a2854f018415342a180c20a82152c061054905ee02f817a82eb017c0ba417780be05da0bcc05f02f105ce02f8172889b02542264451812a1142053c08f014d13be33384ee85b7024c16d4453812a114a276c66709d915fe332857e8b0319942c0408380ce020a3d8c7c70f751dfe3e3877e8dc71f1c37147998f8e1e623d6c7d70f791c763eb871c8de71f5c379469b8f7e1a6a37fc7bf0dfd1b563df86d48f2b1f3c7ad46938f9e1a4a3afc7cf0f591d1e3e7875e8e8b1d1c3a247398e8e1ce238fc7470e3d1bee3a386fa8f271e543c947878f2a1e1a3bdc7950ef51da63ca87688df31e5437c43d18f6a0f423d5c7b50f551e7e3da879e8ecf1ed43b3479b8f6a1e6a34fc7e30d3d1e963f187a48e771cec3d947a38e761e8a3b8c73b0ee11d4639d87508f171e2c3d847a18f161e8234bc7d10d2d1d363e8874c8d131f7c34447d58fba1a223dec7d50d111ede3ed86888e931f6434446538f7a194a34fc7b70ca50f463a483d0802f1a7c00b469b8d36005a34bc697002d1a4e34980169dab018476a4ee9824a017c7744fa9821201347724f3580d23cd274fc09b1d3d3a8604d8ea09cc301ac7304465813a1192060c097018139260348e48855f01a41574467813a119a235c09d08d50ade03482b6856701a415942b180d20ac215ac06905690bce04d82f285d7026c17542ed81360bb2177c09b05dd394e04d8e5285e3026c178440b80d6102a0c1c0670305062e033818a810b0194042408b80ca022a05fc097017d02f604b80bc830b019c0c2408780ca021a71ec0991c7907b604c81ec83d702640f5440d80d61032207c06b081d39e61e98e789ccf01447334e6b822a39aa71ac0691c693e9e19b8f249f4b15a41ee4fa38ae600d278cc0ff1e31062603381889f43019c11281a103053e7e15c83449ddf013408480651ddd104603584109f3b08a42a449c38a76270a3b2c73b0ec93a3e0288e8e8107013c0414f9b898e1212373c7cf0dcd3e6604780f905fa010c0524f978242063c0b94f95813208bc7c24f93844a03c27c8c26905213e3e0be813c9cab026c72a4f8d866218ca365c06500a2021a069c6cb01a539b60288e6c9f1710cc0434f898236129c0784f8789ae397272bc4d11cad3e1608d8f83895203c2793cef70151066e0d08067030a007479340838336020a7c0c2f506891dae3a986ac8d8b034c3b586c49eff017404a86a11ed13df674585ca9ec30f3c7b04aa58a762a9277dcefb01a53b5618f8ed49ef7046c7bc47618fa21d827bcc09b064a)) (q (ReplayFast.packedGroup 6 0x19403591791711462e2938546a31302ec2465187837a09628c2c41d082a03a407280650a922df28c1c1b70a2546061e7844ca1df08748774c4981ca035c0c68259189145fe0538fc99f92051a810c015000e4082603c06b00ca17641fb8b8a8ff7008c00c815f2132008c00c815f0ff61ffc1228c06a2fb0fac771c74d0d5d2b8e0358ae3083a108c6164ae380d60194572841515c5312603380651891059e0b481671dc545ee20e84231b41403e20e841b1739346e1e5900e99e301ac0348065166633c41628d1a9e0f3c1c1a2517981d245de0728548a2eb1d341f4517380ca2e5a624cc0118922b8403380651c63063c5794c4980ce30040328b0a980331240c9819518013126604819118911b7615386dd02f535460c98cc29a9f039406b825896e301945b84d419c62353c6a085931aa138c67188e170b2a3862718c5970b3638c284bd0970f1945c675a83c10e8a1fb2896c2b916ad2c261248802960f2c1c1608b08960b01a40328b0519522c6a582c06900ca327c58382bd1609327e16182cb193d303e182834a8fff44b43ff4c0780d201946078c0705862b6a60fcc1f15be0b0c609516f80d6019c0328c5b16ba064c65d516d857e0aec67c4d7180d601945ae82bf1ae145ae00c8025052145a621d808aa2cf1acc3ac841d07f2002403a51658c02180c2e05163863640c28b0c31b1e111a5634a82a0a2bf0bcc8aec3550751456e1159159835206128abc25f22ab0c8c1504fb19f621dba8a9c04d021202128a8c4b5081532d62d890f4995332d415f8ca8a29f18c42b685c0a29b037406d8632a2970c7407c8756a2933b0c15741d58a3207528a3c09301222d141d18b00a28b0f6c3304199833206128a1c5271cc9450618f82a6a27f04dc0c5513d840e058a89dc109010d44e6031859b068302542fa826306820a8489bd1370e190d061a0871b85b21c6c89bc73b0c490d061a09109a212189289ac2492267412c79645ff896217fc1ed8466a2631edc3d585f6a25f231c4888141143944b6405814110a544ae03482b1005603c23c0c51d0f0207fa7cbc66d0d010f8e30983e28887110c7cb844487c70f8c2ed857ea253089c85f51278bee3b5c345512588be122a88ac5652229448e22c84888a3714e428d512181760c42181c61504fe0cfc1814dad9b5a2d9c20c8db8a23f14ec6cd511d965a349420c8d26a237345c69485f51a65446614c8d309dbb3b7403b51178cc6410288ac5eb0b0d444e04e80990a5d444619d8302a21f43042a7472f8c2e1cba41ec6190d1920ee04e809b0c26183c41d8fcb1079443604b801b013600ac14883129ca31774728510b812e026c18851098f161b32397c09d0136184430a872ea20f134c2774891813a02644485023812e0264107489189ba14c2447c49920451cbe4488fcb111d0da633883688d531cbc3f3436986d21a1435487cca20b14e428e5103807201d47a087b4979b07e45e65101865a09c415850ff884a0b242bd8962a1fb1c2c76f8172a1f70c9c87a497792ee25a41f1895e9d8b184430d8ec4a1f309dc13c8660a1ef38cc29b87830f1e153a87ac269056143ce030825f0d2543c62cd83fea1df049477e50ed812a126c3ca50eb859634c2874c10d060e0302873c22d074607aa872c5f305d9438e339868ca1c3045c86fc22701e1437608b90db845203c286ccda70846370a86bc4b5081d435619290d4851f0bd414750d5860a09ac17550d38fc21f02868c5d51c5e35342cd8e128b07156c2c150cfa17e03c404c83aca19b11d42388bb2a1973ccc71d500da01a0fe275bceb70a39432608c810b1771407e249841d203e0ffa60dc31b063a306a38ac5f50e29431e02b815e8d7f1bb435f80a6a18b087409281d09ebf3d7c26050c39e820292860c7930fa942fe04d832f01e142f63038e8aa1770ccc15750b9824204945d150b78d2e1aba77ec05f1df93d5610e81d11eaa05d27b6cf6d05ad42d617c90b384c60b5a858c26105f60b5a857c11103760212856c56f215719f433050a981660c42853c31904c20bdc16c50a58942164c1fd50a381de0374158801f010d428611581330315421e25690869dff086477f8178a13f0e8c75043a187760e847ee509d821a030284dce3b1c861a3a84cc0bb0425425e720868aa12b1344277509189a24242849c54f0f261faa848cf2b09de1ddc3f3508f8bba1a020b1c12d03d505760b1801d02b94236379878ea1170cbc1de508989ba13ca843c3d30815421608780c0a087183482150838ace42062f78586a09f02ec827507f81760784108507d89ba13e22fcc7d30f4a17e283dc53b0a9d41e63db87ab0bf541de32d8586a0eb0784839c45f0a6141c629a8ebea0df0b941d6506d8a6a14b2835c5670c0941a622f852aa0cf1e3c2a6506583c214b2831ce970d09147e29c851ea0c31f2c342505f89a61e143bb84eea0bb19ac342505b865e0eea82cc1df0069415e0ab84f8a0ab15ac2b48034a0a712ec2a6505189de04fc827c213091a08e425d8554a09b13742954f75868e3dd2825cf3707851bc678e86f0a0930b943035047836e0832822c26b05d9410e04a809320691ea63e287a8a0833ccc3425037a06e1bd281fc091011e40f612281fea0773cfc81cc785206f1f1434250358ab617ea819c4d30a410efe19783a3077d40c6030875b1e1e) (ReplayFast.packedGroup 6 0x10545af438782ce0e1a3fbc06b00ca2c3c58a841516210906035806504822dd45c28421171509061208b7f082a2e521c3c7f7070e0ee2573c415166d2b46568841515952b8e5a5841516a12b0e033806515ea105457c4241883609023fbc06515c62b9a0b3c3b9082601ac0348ac302ce349c8c18c1682cf2b0c1dc841302ce1fdc03588212306302a3fbcac3077201ac61191991975059e074816701ae104c2668c2d007e109456183b9019601ac11c87f71b5e35c48b7863717ce36e23fbc21b01fa03a406b84cd00d6019c02d9183180630f40c987f70c6e191461f8c1d09460afc03986ad21da1e5461a808f2341059e616842315860ee40358db102ce30da619c2fd015130b60358ac31b420ee46168387836e0e1a617c5650b0d2b0e617818d158530be20f841d0832032c24f806b00d2019402d8c3b044213fc617919b1b5e349431b86451b5a35bc2cd80ff057e458c62d4c2f8772106420e841f186606dc6174c338196106420e841f187613fc4024c2f985e19046194c3b80ce319c5c6c64118d52ba63228d6e95870e1c1dc438f831a0d841c74821837a144a3fbc06900d6305c18d8323183a18e461f47f385aa38da1dcc0cb187620843f98ae90772039406b919717190ee63f987f700d6382c1dc854b19b91fde0348067083a35246388d8915861fda410cc3b0196316432088208fef127c02d822109fe1fdc62dc0ff057e0c6c3ca8efd0d5a0014039482180d2019c62d841f1b1a35344108c7298b701ac60d482189fe0afc4104c5980d601945c3864118732e6420b8b7a95d301ac5748c39083a3102574c06515d11fce03587f31b6610746e14c3b80d6019432386431702099c7448b8a97032d9c5c04c1b9be210947094b9f8832107c7004b8d80ca2c5c2a58b90970301ac0328e8917312d9e20e841f1c4d2bce1318f0895df0c7c7884aeb85763fc256fc33b057e33c2560c36107792ae68698f2c8fe701945b047f185724582382c1e122b91b8e667841d19a11a1e672841d19bd049e0938b648b9315248b943b981ca035c8cb42679c16109c709426584ce099434f40cb80ca0ee4065917915d51676033806515b208640348add00d62b9402d86450c6e2b7c5778c1b020612842cd85990802003c0098efc8b331d647878e7f0eae002c0ba40cb877201ac03280cb16ba059c5c34241882e2de2094cb9f082e2e02065c12901960e4a094d17f077201945af81290c822d92065d17f0772032c034806504822d7c5968b2102522d9431b8b670b3630ec2f4916a84830ee403281b722f22e5a094c0650772049e20b8b5a81970ee48bf80cb00ca154c3c887c50dc6065c093812916c206c45854129836e06bc58b41278ffa1a1c40440cb8772032c093863b0196191c034806b0b8a01940948167048220ac45185d907eb44b459e424180d201ac2e2806521a22e6459c82bd104d059e0db8392825301a40338065165a2bcc5b38b4704be0864250859b0572040c3f99160824f0ee432080cba2fe01945c8806522fe2e4c5af81b716f20f2c0258417172a04a4065864316a1032e033806515f208640348b3704be2ae415c81030196049a094c065011e02443f78ad11602090410387f0824f0c6c02d86c70d9a458434b8ed90b3a16640938129053e1a7c0b387c10d022022065c06900ca2cdc18d806715f203a4072805b01960fd424c82a1171a1c1434b812523162c021dcc5c90772104c8c18c5887730ee42e6917f18b62b02623d02d0d592b0e0338c7101ca035c0c6819304b2338a560cac108320ee42e4917f188e228c5618df90c6e380a623c069004a17a4813882b188e0aec1628d490c8a3472623ccf31a1e0afc3228cfc958701a42cd86411a912b061dc917f00d6190470543b98b9231648bb919d188e4674034806b0b8a186403381b7158610646358ac1230e0ee466b4ac380d201ac2e2861900ce2b0c637918719c20ee60c983b910114676209841f230603a4072806b0a9238428bbc5c918b2039406b806b22ee4674212919f2346465c66e51a380d6461c667519f884a01ac03391a3036e31940c9919ea34710940358df0a33f20242ea8806a33b104c03591831c2545de2e48c590826106420f91831c01311e07491771c5530ee62d88a28b9346742e4841f22f2311a2e4c0e901ca01ac61d45c58b9219542e2519da2fe467c2e6806b186e191460e8069182e0afc8ce51a189062ed28cfd17f08321904617518781ca035c8c3519d9056316e74c8f2c98b345fc0358c59184a308c20f86411855316662c8c5b233306c46a74c5ba2fe01ac62d86411b85316e6d9841f1b9531660338c5b22de106462c81931971316e0358c5b1b5f36bc21284191b6d36be6d0841f1b55316e035917f233601a43228c5b1ae210648cc4c5b80ca01ac209917f233618dc6d680e901ae13340728be70a9236a25f3c46f00d601a4033805b083200fc6938c5b19760c8c07e821900e61ab4357902d0d7636bc2418245014e2f9a8cdcdb1083236928cccd25057e35ba8b1d163001e10026b8c06b00d2349c1618d710c8a36da8c2c14709d2142a61dc549187545fe8c2918f084601ac8bc8df298f307ec8bf4bc5978a31e40fc8bca978b07ec0fa8bc48d4f1a9c74a5197835e09628cac06b00ce312c0c88c0aa32719ac345519188be18128c7d185231b))) (q (q (ReplayFast.packedGroup 6 0x7ec0fa8bc681a7005c09480d309fe2262069c0170252034c0658191083a04fc03380651012070c11c87430aa50ed61498ab886cb08e42aa4129802e034c20e841f025213fc2808e9a8253032c0698191002e107c20e813f00ce01944028f2d03861f2c11c87930aa9034e0658017027e019c032812901a6070c1b283f310090d960948065019604fc03380d303861fbc58b8017076a0d9461c43b580ca2c5c5668b9086cb086403480651672048407480e50c8a2d4c18d81031dfa13fc2e440d3802e31645c083df0196048409480651722124c07480e701ca035c02d825703e60d945b783d109b20d841da83950896034c77e86ed09fe45cc8628e6f03c22c0a225c06518b2112c5c844d9802e31645c080651722032c090812909260f4407280d704ae0d941ef805b1df2112e110918e87bf01a40328b3906360c8c5a9863917350f4603281070c862d4a1b2c08f01222b4c1028b0282530194065818f02522c5a093c127019604fc6244129831a353a093c01700ca04a458a801700ca04a4093429b8082023c0908219104603dc35e86b90db61a6c3ca829b02e50a5e20980e901ae1332094c06b1b5e04a407f8017083a190c3208d728253005c20e806b2336032c0948017083201ac0348daf1a4a3c64574412980d604a46d742938442052627f81748253005c20c80691a4a10746d286b50e4e1ab43af8ee701ce01ac03280250c6e19146d68d6f0942166c18e82bf068a3c4431282f521ca356200bc06b002e04a48bd8daf0c8236c2094c129002e01ac0a49187183505260948017082601ac32088211be2108c7054129802e01ac0948149196201ac149864319c10526065806b025201a4652813f002e465407280231e320c6c3568711199205240f9829717962f1487381eb19560e5485a42978196005c094806b029207cc09f919500d2329478c86b50e4e0c6c15f80ff01ae00647c080bc85271094667414980d6019c6258121027e46540348ca51e321ab43578edb0d7603fc01d805b028e052466d8ccf07c20f7c05388a3179632ac7a68c9921e602543fa848319b1052603584bb08461b8a094c80702520a4c00b80cb032a104c035806900ce2b3469f8c6d1b063c640a48e0a85272b34403801700d6190c70784251bdd0526090819500761abc76d91848253201c00b80cb032a03f407280d700d601a4011801903e607ec0fa81291a7e2fe464780bd03d60bd41ca81491e2a0c1c6868d631eae097c18f8f6c8293008c07281eb072a01ac0348d3f1b060a4c78c86ad1bb61c4487390b31ac504a600b806b00ce108c6328017084601ac0348d370432032c09081f30046005c211842715b207d40fd819501fa00ec035805b02522af45fd864317ba0a4c78c87bd0d5a1abc1b2836317e21b5c87387bf17b2024c0a488a30f2a1364225856307a104a600b80cb0252109c211806b0c8637d2094c02301ca07ac1ca842700d60a4c56f829715b604a42488e0695bf039401181ed084601ac293854b1be52b6e14980e5004607ac1ca806b052e04a424b84910c6a382214bc093012a35841d18dd8852701ac011831b063e35e48738d528253035c00c80bd05ea0864090819501fa00ec035805b0f2a1b1c77c86ad1e2601cc78c8129052e0a4c16b8d5295b307d40358c8c900f201c10c801700ce01ac3208c6f084a3192403c0170196104c07480d7099a2b64403846f032a03f401d806b0c82191c56d8425058601cc35786bb10462fd256dc19500762fec6c388231e823c62403c0e901ae104c2668483032a03f401d806b00b61904323863b100e0c8c56d8425058637b4623807295b70c8c0ca80fd00d6016c7038d87205a3eea56cc01700d601a469b8641084a350a403cdf7084a386a094cadf00d633c415d8cfa802f0194035806715ee032c5ae8129100e2c4410c8121031e05d436f87271cfe1b642098017170a2b362a5917e802f01940358b1101d2035c2668017159a01245ba4acd88de1aec032806b00ce2bdc09080691666016c4118acd16ea120c56c8b8316820f344514ad981ae006405e82f500d201ac0328b3305260c1c5918b4d05720c6c0818344904707ec411429381ae006418480bc802f11bc35d806500d6019c57b8b11024201a4599813f01ce016c00c802503e6426444b8acd09062dd45c18049079a228c04a80171682097c1768b23052619047ef48a38126098c34b48978082208e07b80a6900f01ac0329187170d0e1e36a86ea848f010407b8c78825304a4320812900ca01ac5c58247070d1fe62c3859d8cb613e21dcc61120810e1e41585db0baa208c6178826848f01ac0328b8b00d22ccc2f08c070582228c5a6863f0b89059e3208586825301940358b8516ba04a45c381bd1622152c8c6412980ca01ac2098513170d032e209806b00ca032c1dc8167070e2cdc094918315c904a6209806b00d2019c032849f0b3a04a45988af516fe461c11084ff0b2e2c3c1238b4b0c7e171444b42478b2e0b0418d810320621004007801522c104a6209859d093e01a403380650796105c5768afd036e13fc8c3822116362cf431d806b00d201942e2812900b60c8c2cd88070ff2100478782470ead167603380651042460c56c8adb09fe16740c68512966f0e1c0b3806b00ca2d74093c641024d0e1e0b3806b00ca0e1c5ae8b1596b6) (ReplayFast.packedGroup 6 0x7a417983310cce19242e6843f0fa63c743d28b050bf717ec327855b073a27d221fc8150cd62d4a0ffc307013e10fc33381cd059e027422386490b9a07fc01a90f905c219a45a987d30f5a3c743d287c3160a1a042fd855b14752d4e40a86810f861cd4582860d073627d2582c39b13f1205651d860d148107fe4058b4f048a07fa21fc30706122d4419890e70cce02743198635102a00d487c86690b722c1421f8b530a16143c22081bf2082447c5164b05813a2d4c8208917048a331a40ac80b048a2c1440a4b53969e00d487c867d16ae18345208a2b16a627a25adc7c51e592d5e4f38a2714762d4e29d8b4a887f0cc4333843f006a43e417086690c6618d42dc867d087a2d4c1f289dd13da281c500834f0ab6183472b4b53944e14ec6f3443f80ca01ac431843f07ca21125a8c22304ad2d3e431860d10dd2d3618c9138969719dc84d4b498202459a5a2cc9f19512d0e047914a9683175c88c4b3f8202407a59ec2212035157e250855e967312d47fd4b3785823eda59ac1011d0d2b0e3068ac28a0f19bc2834b33808630ca598cb9f1835075610f81d4965f12848784b2781f63f1a592c32921c12c8e0928f54962b010480b4b1381f63fa23efc4990fbd1f7619087dc8fb7018c3ed46d3832a1b4a3ecc0390fb12b8e1398ae28feb12443fa457f845e15fa411c0411045066611281988b0718342c14b118266456a587c2350e451f4602f87d08f6b03d43da483b8c2e20ea586c04d22751cde117873696070cb47294af595ea0304580c01f00422bfe17680ef08cd2bf62cd869495f707842974af983c22bde296865f07592bd606d80dd05da00cc23341ff8d121bec0ff4af183c2201a574c269055d2b9e19382b495cb00bc00e829095c70dac1594adf84d20aca56dc7a90d090a8e81082a295b319742e34ad78ace1622569c0ff0d292b4632f8384959f3b7c03a4695a0421a52566c26322812b2e02b816095870f9c2c1450789a2141a094c129179a31ea55ecc0116c125766698c6920322fda451c67d0aca1702133c2671d1122661d683051d21225e5cc826796ce099a415c3e707ca25723a1c0390e8520860d4843722a52026084900a900f13742964163845e058a402c57100691fde3358ec90d151fd61e6847108991fc62d491508fdf09c474f474381ea430c03946ffa1f2198430182f28aff12bc8c545738ae611743024563822e09622a1c2e50619112e19382b087e7044c8b443df8c2615fa093c6810f721f0a02dc59b22a9005e033801700b6049c1ef841918d10f7e033806515f5049e033806500b6049c00b83df07e6461c57843f3883e019c1f991870c8231421f9c41d00ce461c62643df80b6005c1f98419083e019c5c683de87e7019402d8067002e0fcc5668af887e701940338af50c82105c57e42838d7a1bfc14143df80ce2b0c20c841d18cd0f4620a8b92876b134c276429b8d16390c342429784be1fc202dc12700b60e4a120c6a51e59034e86085548197189c2e2405b876a034c09381bd031a032c0908017082603a406b806900ca016c12083d1052e150c2b18219099a11bc241829b16622d2c565831b020607ec44b86bb07bd0a6e20980e901ae1334241846f04320484032805b0796012420b829b01a2031c25083df0d76208c56a863715ad0a6e07480d7099a120c032844b01d2035c266846f043201a4032805b03f603dc14d83f3167a2cac18e87428ac7019458784170ac51d0e31b8b3e8a87005c06983b507a20a5c1208127037a063406585430e8612640328b0d00ca2d240348065165e048407480e506361b8c27f854916e11d0e0328b6a8a87005c06983b507a20a5c1208127037a0634065812101ce01a4032805b004a150c5898b3516ee2d3c10c83cb0092040c18d83df0dd21aec34b88a304be2d0c5928743213e0bac57f839503ea43123a1c2f50612405c56746e38432040c77e45c9851616322a1c017024e034c1da83d1052e09040de818d0a86032a2a9c48b0999150e090849900ca154c2e482190dc6150c081864116ad1b8e320806900ca2d5c18d8b3c8b9301942b1c6411635150e20980e901ae133423783cf09320394032805b1dfa0f7c27f8761089a145c2a186411739154e07380e500d2019420b8b31161e2d2c2cb821902060b0418d8ac11df50a5e2a9809500ca0a5c2418b77082e19045c74553811e019456584170897190456a43d1802e0ed4032824115c6034c09381bd0fee0634065855307a20c6c08180e701ca01945b6844b228e0eea225c06516f201241e5821907a2048402d83df0d763b6c4518697168a097c2258b27028e0f844118f4d15a10f7e36c83df0d8d154e1da80d3024e06f456687f689b30d841df444b80ca008c0f981f521ce2c021f9c1210f2a1b448c243df87e605d2120c3b50c8e190c12043d180d201945738b30876b0f7c00b841901a6049c0de806919460f4432383df002e107c20c80cb01a6049c0de818d024232bc78c82bf0d5a1b5c1da882a87bf0f4400b841f0832032c0c6805b08960f7c32386411b01112e1e88017083e106403486411a750f4600b841d0832032c0698127037a063403483d11a72106420e805b07be112c3218d7c8897107c20e84191bf90f7e10c80fd02423c6415f831b0d5a1ac436b8ee70f7e0fdc1f9902e87a3106403586e28253)) (q (ReplayFast.packedGroup 6 0x2fe2582cb0505e603bc636c46d07b6161a582c27904d616224fcc2cf088e2dd433389f90de227d45178911039e40cc3c48739073527e64fc8a33122a31b40e787890e722c12636c9f9146624540e7903298d719ac634d039112d319e115813303d9319681b8b9498b338ec4824c2d922a09146164c51848a0802626d05f112d312e72c8896963314fc58c4b7f855e171258cc3f71c312a4e29c853b152515f62ae907883ff04c42be81fe912f134c28d478189a6146c33587808afb12c426180ed01ba15f4183848c84cf099c44b4a9d9c823caa2bece8b088e19242e68257091a15f42f485ef161a2c6254bca6d153a2dfc54b4b199632311e2858c3f188728245168b7f147d30fe33586811d961f0c30d8783145238cc5184c258a162af61c68abc963328cc48a8a070a720914343c687163115f618485cd059e15f2552c539154915f65bb857d162e243c48b8539157107fe612813108da0f6c0ff8c3d8b0e30ee2c68309183907fe170813108da008414881fe9853176c55c41ff888e04c4236802703fe0c5404e82dd016630a40784c399c823ad261bc4d31c763aa428d4c358c3633aa2beca33122a28e429c8245221e32742be8cd4981728cc605891498530b3c614823916ee30b458b890f21ee2432616ca3321ee28aa614cc29046e0ecc1c68c2c9867041c3624c2d96ee0b3c61986f1145e30b44884c339466254451c8a410a72177455c4c2985c20b74167816504620ea48af834d185130b61228539198530a65bb8c290de228ec1b489e6985329041b489e883ff07fc612c307182f191c24641ff826211b41ed82e103fe0c5460b8c238b0e3076320848c983743645b04c17971e11b2605c539048a333258bc6f1145e2c5c5134c079216286458bc24521ed2af60e08b17157a229a58bc1c1048a2af46538b1719660afc4584b8f80420a420ffc13108da07341ed8447013e0c242c681fe8f033aa434041ff859e2ddc3c08b750de228bc0ff89108f032884519891503ff134c12285390f0104c609881fe96d7009407382f2835f015c18a41318176115c22d82cf013a111c0d7813103be076c5b58b5705e62f9c192831505122dd2098c1af01760844107852d02622e3c00f89e102a20bcc601c0eb04b12e3e5f3815f049a2d5a5b5c09d08b6115c0d780bb059e111c0e681df03b62d5c1798be7065e0c9418a82892312131c3208b6a96f33a5c2aa4b6b96d6199c2fd86f1102a2534501866b0bc22d4a5b5c951140e290451c85dd07ca375a5abc02504d63dd418a41af81760b740f0907f041e14b409881990cae197c5bc83a92252089c12c8069077a06bc1c241ff83fe14b432d84e516ae2e3c22d8b6a97f719bc29d8bf7a1a61a125b5c2cf013a111c5108b75178e2f9c13585890b9a17a450f8b6b14452e3e0ff852d09ca196c5c78bd88bfb157430d85fc971f116c167844717ee2f1c5c78bf984d616325fbc6670de224445138bf58a7609145f8d0931e552f9e17980e700692f7679b8eac97b32454515853b048a424c5e747e98fd23caa5e7cf2b14552f3648a8a4113d22f2e1228b9fa09638ea5abc52d0cbe0ea417082dd09ca196c22b845b059e02745bc8b9f16ee027422d8b7908ae111c3788b8f003203c41d98b57178f0a242c64b8f96ee0274223803500ca01ac5c78845178b131c2f78440973f21bc48a8a21145600d48948245212214ec05c8c7d03f22f3a5bcc0b313c12dde33186671445214e2e686808ff7088c078478d80be3bfa0ffc1ff0f1a1fec5c08b5f013a115c5bc8b77170a1ec4429848c95b719ac30d855d15b617f2429c63b098e191c3208b51062a161c32e86550aca1b2c1c490870a160e3455e81c7119a232486888be8f1b1fec5bc848d097607341678447098e19045a88b75088e199c42986f113ea2444122855507363c743c648539472281c5e285db148117ee34487b70e721eac2fd47fb891a115c22d809d074a0e8c4298b9f098e00645af80d700d2019c032864116a2161c32a83890a160e340e18c490ff5211600b8844973f0b840f486ff006a046c14483148f531ea47cb47fb8ff61ff2429c48d08ae02745cf8853178d2e7e2468457059e02742238b9f178f132437f4bc5922a28e4503824507ca335a5cfc667171d2e7629d8a2a96cf3094604854b18511ffe033806503861ffc5b34b95848a07f25c7c8630de221ba5c6c249114d2e2e1228555211a07f25c1c43517052e16138832d05e52e0e21485c49703007c00e82f301d607aa5bcc0db01b20bcc01781ea96bf04b40b049e1899212320ffc45708b6120c05c80b303fd1bfe16e81e701e107fe04e8b77061214a40e681ff16be1ec45bc858d0cba19542b286ff065a0e244f04b7f8c3638524f0c9f11442287c4f086730c363ca479d868c96f30b3c2238b7496ef0cbc873822d004603c25baca1d14422dc633286f096bf02740f482e110a600d2378c60d16bd07fe184809f03fe163c378858c96cf3034620854b18851bc62b282790caa19742e68529039a0b3c04e8b67006a07a409981e50dfe42fc196838904ae04b437885cd0bde0e3404381c10a162af44668b6b11911bc648a8b050de240f25b5c61b1d952d9e4058869207a1bd43e28f9710e52d7e2ad907896bb1ea4796464f8cd6410221fcf331e5907fe1838529039a0b3c22381ff005e) (ReplayFast.packedGroup 6 0x15f42c187ff0cce2af441f8a170c1e1a243e98a6b1c820d5467889eb147e186c346483f848a199c623860f0d121eb406987c3097e38ec535835b06aa0d7441f8cfb13b929ae37d8745048a0eb40e68a6b2079311e33590610ee709143c9854f0a7628322c1c7ff0b061dcc5204b798c2633ca3b9c6671472337c50a45838afa1ffc22387730b0529ae04f8a810621160e3338a3b102a285c3ea87b707ce1da43cd848114d6160a54dc10f017d2a0619d83c48ee715f43ff8abd15ee07343b9489587be393c7964773912a1dcc4884a6b84fa027c189477399c2243454e8772925314ec78b4895848a199c335847d142228343068cd88bf3142c696457d8ffe0b8462385f9059e2af46758cf10afa2a7c5408929112a2a6c1228cfb14d612fc5bc8ec08afb111c5bb8a0b0afa287a2fcc7ff0bf22f6267dc09d0bde161c2c783db051200d25eccabd17b111f612290410d0a1f0c3e586f30f2640f423e855499e7199c3274b7f8c86163a56dc5650bd216222fccc470ffe333417082dd059e111c56d860f0cce15f42fc8cfb19e618642f48b7e99f7183c333857d0bf2186467985e9114533ce4298a3e95b7111c50b8adb142633c62b285e90b0d33ae27281e90a593396252846699c7284451c8a370afb183c2be4ce1921224341f38e9499bf19ac309904099af0d548564c47888e1ffc1678abd16ea25466168cd712a2199c6234951947217744a84c47988e1bc466dc911144e091466cc53b221d335e616866719ae28e450a8613087d335e623843e99a3311c2fc4ccd87a612b42334c9da0f2311e3078b71142130b651d8b7114812e064a7895116bf186c8714abd83c214b457b84e507b20b8423380dd01da39f405a8211041e054412c47ff82622be412dc7ff0262096c6638b5f170203640768c07181608c4236803100420f6c0b0848d0b1a161c6238ecf0bde142c3658abc984b3d843f64b8196be1ffc0988cc717020eb432e835506ba2f1c39183bd02c2036c1a3833304ae0c4432485ef161a062c6124b818ffe04c4663825b1d16111c0f6803108da12c4616848d088e2e04623c6431e2a163a5c0c6490b9a17a42f78c4696bf1ffc0988cc704b60e9c1d5865d06aa0d745c081ed193a2d7c11580eb0b1a12342c38f150bd217bc87a8b0d184930de0f68fd88fff096c3ff8a1b143a288c51085390c1a3c5a605c223044e0eaa603c35507660e9a3ffc25b0ffe04c42238c0b07662f34603860d0cce1f543d68cd10f0e1f0c44b8e3b13c9302e22383a707560d540e68c9d198e302c246809f180e183433386890faa1bec3c39033207a243a603ca2f147630dc4f347ff8262096c3ff83ab075a0d6c1aa83bd01de0d1c2368b8f06191ffe12d8447039a2e040f687ff180e286a3ffc447026230b4333802f0ffe0cec1488313013e33443358ccd121e244429c8cd58c1a1aaa666c245207a33341e24cd1922e28d440a82450a72443a3ffcae506191bd611681ec84b704c437a8cc7013a116c22b8af703d2079c667806500d62f1400c8b5f04b6142c3ff4ccf9eea3324143830c999b1bcc39f4cc78906191c18845818ab6183473d85808deb2ddc37a8b4f0c9e21ca37ac131013a116c22b8af703d2079c66683a7198e2ddc0e68f7519660c4419b809f090619242e686f5207a244448b860d087d1bd637a86fb0f8a1a247968814999b0d6c1aa883f19933dd401a80b90621331e5208a39122a19ac520886f039a079c7ba8311013e40f437a87c5211e254265dc55b0c1a44c2659cf75215203c2632c66b18c9203681f880c9963129427984df09ba11b2657c7c30f0638ca5f3c13f09f126162f085d5130921e643c8be7004e328c1708ca92312027471c8cab89f2054c26385129953027471c84f2994f053c01a4be790f22f9c58b48538cc641e43a485570c961f14429858697cf0b8404e8027194638e427c84f3194e144c0a68be6994f131c2f7848d0612163a652c7ad0fca3caa58bc879194a111c1678b7116a62c5c4884ca590f2111c6164ca3804202e423684c30919327e07683bc993b088c12b81ed01ba00c42364c3d8a762a825f3c03507b630f25c0c01d00422d5e0f680ed08d921e604e84dd08b6115c296887904f202ec0ef81db20ae2d5c5f34b538cc6199451d45fb8bf61bfa13cc4dd0a5a09e42fdc12d09f109e626e852d10f202745c081cd08b60b3c5f386ff04f209ac87c858d088e2f643348b71147624445018663048a17ec5a98b9f0baa279c33e8a3697bb2f743424c9997ba3cb2647c7451d5921e622b845b013a07840f483a3035e137400c86ff00d2019c27984f902b206dc1bf888b002e203c5e588789117005c445483f901621cc5e5883e9113005c4444c8d8cc621ca37fc4f309f214240ac41af83d20b8426e86ff006a02cc24684f9023606ba63ec66f20811e16077846c83ff08b41dd40e98f06419a013c02701d104c6098878503fd31ee7a4868498f30b3c3784c718c1a40d2346c6770d1931be12680f098db093c0af478598761e12626c64b0d0103a6074846c987702ec8c48c1d094a31b24fcc3db08d91e1605d82cf088e2dd433389f90eef134c44b87850f061ddc3c79050960b225c6268783027e1e3c82749f994661bc451741278aba19b409341ff83fe04c44fc8b0518de03bc23683db187531be1798bf984f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb244bccaf0d0122563c5875a8f570abc2e5479b97f20bb20a1c33f078104c6050813102851dde32391888287111c5198c6b148104c6050813102863a2c3b9846d096211ac2618951088e1dda3c0c61b0ef3391434247778cce1d9c44b853918d61e1c51f87eb07cd1d9e4cc8aff14610f9e30d86730d15050e09880a1004e3a2c223825b08d211ac25284b1006600c41ed895119f6161c2e68143146a285c30f8a090a720f8470241438f023cb45078a310f86183c0a1425b84b6028461d413182620284223876710c60f9a3b3c8630cce13b63278a3487cf199c62541318142111c1f3825b02622c1451a4481898e4622098c66b0142111c12d813101760c4c13e8777145e252c306855b1ca10f9e22383e71476285c51a84d309010f9e33584ed0ab631a450783e7112a17744a544ed8cd631a451744818c1a0f9c27687790f361d9c3d58ac3090231c413e809f059e0c4a555c355075a301c0f64a9d83da30dc1d54a8189fe2ef24e9c01f1e69263e06e84a5069619222cfc3f70baa1a143e4879f0b3d242e11c83c290c71834308899a905f2a743e0482d8c3215f675e8648814302842be89951442288c30887e98cd6445a3f0ccbb077318643ea87930d121d142aa843f09761734540864882871e9c1ef40a1828602842be8769122e199c1dc476983c214b432d865f0de33a442c643b98cd623f41dc8914814315f405089a1048a29043338611221e160629d8a2c878b14ec5f840a183e6050c0508ceb0afa02741e286f1179a21bc12283550b021da426382da8ed3281c51e8ec10f961e4c5ce854e8de3184467945818aca2b6c33e83551d2214a433043c5828602842be8245173e263c1e284bb098e19042aa89910b0e1e442b287c51d8226721e2c3550afa20bc0508ceb013a0b6c28589911cf2265c29d854f1c2238943c8841b16b50b6e2f7848d0b0e163c32d865500aa0b6a128c117069603ac1284143878a199c2be8143156e2ac44ed86750a7618543554143878a050c2be84470de2160448b46fb9e5628b2378c667155a275433a853b0c221aaa33dc66b0d0a2aac3e0853b0fc1160657c82cf16e10f162be83c5133e28e430a892914550f160a180a108ae15f422383c50b02156c30686670bff1d2483c87c5059e2be462c45818cce17fa1e2c3c50cf6156c306866720f21604167827f15f223c22c0c55b0c1a0d5483c8cbb0b020b3c30c85cd0bb62be460383a7120e202c1d884c7091a433c08686488cf723f457c8997059e31c43d587e8878b0d54675891110c6078457c83a9065e0ecc17690cf003e02c41078c6d0421050e050857d0286267c51c86150cce193c520414382860f1230fc61b147d0f1633384470cf6183437887490d120b3c3e287450df62bdc0e6861f078a38ec4c741438cce115c223867b0c1a1bc465d8689059e1d1437d8af7039a050c30fc3c51341050e1aa82cf074e0ec460383210c1a11bc0a183c5848a40f417c83c4828720bc41690cf0c3e3c5c81e8b9501e614f40a18f0a8cf7199c51d85ff933619ac1dc40a38cf619942e786828143274c57c80a11216028451080a1199a15f422380a30ee6119c25284b112a20a0450f8b770f6d028e050857d088e33340518a2288ff18642e6833b0c91028e33182d1132a282c50e80a30ab632ec3ea87490c32186c3b48799143e11fc1f184bb13fe17b432485c508820c9c089834a8143274c57c857d0142199c6668447121223f448a860f0bfe1dcc23384a5096225443db89128bff2454223890912220f9c30786670faa1d2437887690f32120417d8ac2814315f405085fe8e3f0f648a245ff8cce111c50a899f0c2e336434487d50e3e17fc5204aff8c221ede3db8a8d8f560f7a4a8c5e915b6171432488a31d990b463068ce08143199c4e9857d01420b4414086890df6285c4d08af701462a32168c2810cce0b4434487d50e3e17fa3b9c0330042337a2ffc7690cce111c3b980a308fe12ec21f85cd0b0e163c2ff827d22221922168c2810cce1f543c982d087bf157430d85f685a309142a7853b132d0a06308860f13250286050857d088e28ec49386670faa1da450b83e70902028c4d040a193a615f42238951124e0e5457f82d107ce156c33387d50e9232ec3b487990642120456183df0146028413090b10bba0a02168c92715fe111c4a880930cce264c1688cbb0c3e199c34486fb10962bdc0e68245221e034c29e903d087e03ec2ed86c495ff199c508899b01461a2437d8af7151b073481e49d3888e15f41678aff160232745ba49bd93a6185430989bc93a7274c30b8a8c99c3184430789b8993b33842be8aff16022bd43f782cf0cce33342238c9d133e285448a861703c208443ea852d027e1dec26784ee993b199c6688c9d0de218642ab891119c607842e586570a5933862be8aff1602111c167895099b3199c66c495183e6254257fc02f00622bfa66cc99f1472285430b83e701461f543b4848096032c0466c803319bf0f6c2e44cd988ce2fe473e4abd80aa02fa3ffc92f077915f62be8a210ffe2af42be890b0ffe15f45bb8a0b0c1e323e647868897b3173c7cb49278c1e1834508457d8ffe2f643ff8abd0afa249a497c0db01de0d1c2338311004202fa493c667188e249c30787d31c823cac4974c478cd61a1441fc7c11c82160e795890c8afb) (ReplayFast.packedGroup 6 0xd21f3c58f0c860c52100c0a100322bc467584dd0a5a08042fd84f909e612340298159036a06c473c8915140e28ac122853b0d0d080605084dd0a5a006457884f9027e12ec0e68b8b1229065e29c8c3c803300641008197088e28d450b860f0a720f9c51f8cf116a63e1c5164201832e0064050851b10f2331c8c48cc7146a14e448b83af048a13e4246813f013e153c84682008a37065c00c8a350a72028422389a10c220f9c51f86e50df2133c28d87870faa33c45a946f9946a14e412d8b530f5a1f9475a89eb06aa0f7c4c746e5946a111c0d78b530fa63aac7198a2c8d5713e42adc1530a25115629c8eb484b7059c492835b04b50f7e33e85710cc1096e3c284f9091a081c1d641978032115423583d9004200cc23484b1094a009c74580a1088e065c1ef8ca909f2054c12d855b19ae144c2f68a8d0c91156e3358a31119214e412481fc87bf156c306846b006211a407680ef0cc6111c37c41978d56006422a846b07b60f64018803308d212c425280ed01ba009c74580a10dfe13e409f815304b20f7c4a881970c1e283c4608a130a72092461a43df945e231c29c82490a9e3a5c82e41978cd6111c4a88cfb0b0e173434087c30f961e9c37283df140a23244a7824900e2065a37fc0191d16115423484a5096211ac01880ed01ba03bc54e82570dfe183c4938a0f121225441228539186a284a37fc4470dfe33c440746ff859e198c2238ce3059e111c42946ab88aa0a043f4445580321154017803308da03bc07684c30d560b848c48a9c8d57006422a803308da130c05088ff0d56111c1ad860d006611b425880ed01de198c745848d0dfe133c32b865b0f021d9c72c851a8dff0d6c22384f9040e31e41d646ab8cc619ac37f8863145e14e435547818b961e043f787a88f03196c32b87808dff111c678856b0b0e173461f445581420064013809d102a328c71c8455017632a4655848c88ab028404e8019004e20546518e3910f224bc30684f9143a115423680310dfe19ac4804a8d9e6a1712480c6630d061eb42ed87c3120124be04e8027194638e4546891109f2091450e892e951b331c04e8027194638e4678848d09f2027c09f8a1d08aa11b41ed85870b9a3cb43e187c10de62a346288912951b39045af4a1d86aa2aac09683ac902b006447f89251029263e013809d06aa263c4e48a1d1c7229ae05b848c943b12344eec20709f127261d683a9065e0bb24c7c4a5196211b41ec8caa924b009c0b387730f0a2494246846d06aa02dc22a492582ce1dcc3c2848d08da0eb405b81dd1cf9240e0778c9e920338ec4ee48ff803206bc40ac8630fd1203e33187d31d5628bc7198a268deb12fc2a643af8cbe13841d786f50759202e66391888fc341743dbc7c502611e6e2b8867d0f011e163b987850f351e0615585ca8df32a7416790788d07198c34146f78c1a1fa21d7c65f09be13845ab83ae8b3f19741d341fd9e5e1a120d7c1670ee6123423680ef01ba03b43cd80bd003a2a7200cc0a109ba14b40e68af1088e07f400c81af122e285c3078cf10fc2167c51f41af803207f405084dd0a5a07346758af1013a111c22d845709f233c409f8873122e28fc0d789a10c222e542cfca8d0ded09e629d89c8803300643f441af83ce06bc66740198c22028426e8af10a5a1be42fd81fd19e213e409f81cd0032319448188ff0aba19b430d859f1201006605084dd15e214b422b845b03ce33ac04e8279199e17fc00c46f983fa1be40508af10f02111c678891307ce14ec48647818c1e33c4492866b0f011be6050866b09ba14b40e690370fc10ee673c85c483fb028457884dd0a5a0ee40e68917102a2d4c3ea82450df22f9c0fe45ff8cd62f721dcc6630772028426e852d15e2218c40589110e921f1433585ff0bf6241c2ed86808bff028457884470f6e244c3318cbb0c321d243cc855b121217fc1f189068f6f198c3db45ff8142198c26e8447101e119c66b85fe901f17b4077898e90170ee4431880b014117ee2fd84c709f2014c246480b8cc61f5437c84dd0a5a07343f0cbe717290ee63f083b908ae116c05084dd0a5a079c6758af1013a2c5c5a9881510e6245c3448cc906b629aa00cc019002e17ec40747e18772028426e852d03ce2bc458b87e08fff0d541d883a68fc3115c04e87e1101624447ba860d0ab619ac186827d1ca223c23f0c66308ae027422382450ffe28743f08cda943b1834497cb9f13cd1ffe1aa8a6b074e1a241d88b4f19651f9e28484f48f5712c432443b9999a0284578844716a6249c1dc8c2d1476245c1678689197624bc53586190c3e196432e835b06aa1eaa1dcc0a115e22d4c26e852d0772249c0f38cdb199a111c3d68cbb16e21cfc30c861b059e24bc3ff83a70cb219741ad87ab1d5a244a1dccb5306aa249c0508af1088e1f9c1dc4a1b89ba015c27c47e786aa2bc43e9868916e239041678a6b0b050ee649389110d12091453582cf07723342098c5390fce3afa050c131014228820b3c4a508da0f6c0b347a9877a0e9a22ac09d01de03b422a8035077a0d741d3425b8c1a0f7c2e787a8814302840988a1b1d16111c29c8a1d15ee096c3b9899508da184426184b115852bde745844708d2282c25284b10c1e2b0e4a883e7143d287609880a1143614e4511866b16ee335450e43e787be3b5c1f34aad8c2a)) (q (ReplayFast.packedGroup 6 0xd061918340853719ac14d4a6d80c2316a239c7eb0f2639042a684bf08e629b433387d298d312fc2aa4c658bae221a62cc68f1e760e6a33dce2d1a22362c70e8e111a962e5c712849d0b360ae407f867a98a30b1415c8b2c9007005c44591351005312e5b28d77057e34c20ebc1d702960934105453f89ae14fc75d4c499c7200d40a784f495ff285c5118a351412240457f4a638baa25124f8c9f114c52a6651a8539153127c653083e114b927b64f889ef07c227b261fc24d046d30f605d84888e872d843a18bec9203240451a4b479a3245b45a346778cd619da61dc0dd01da096261cc3590701093e043824f011130b61278c6e97ef089c1dd49c1938234641618b4697cf142c1338b990fb22ffa54cc7f71412288c50b8aff14692a2629c8a9914ea20cc5444b5b87ee36d2419c4bf10652a5603380e507760dfa4e5c4e50a59249e1c9892693830b041658b2c933704fc105483387c237e23eac56705ca1e0630386350b0d1dee00b88328df7078429846f78cae13ca33dc41d0d2919463398aae8c9f0e4c1bf44ef81b603641de44ed82da317223ec3290779096e33e85c2840313b432782010cf62ada100c6f70c9e13b410083550df5080637b82010f02096c3f486f684031bdc10087e904b7184433589c317ed0806276864f03c2096c30889c1138a424410083c484b707844e4802508fa0ea41d983b116b6133c1d684ed0c9e1bdc33187d5152a1dec277813f041a096c11c8c2d15f511f623e87810dee193c276865088fb13b432786f708fa19463f48611134a27144e586511c751bee5f3899a8def193c2768a3a88ab390422a464f8dee1994520864f133d1bde37b86fa900b15bc40246518a7e434a28ec6510a3930de332864e986b0414362464f8c2a193a5afc249173d11f60f0876908fa2d7a616c535221d301e22384848cef19dc4f546fb97f219943d687e50df52fe630a860d13b52fc61d1838897cf198c30890cb13cd2f7608384c08e63041c18e8ed281d31cc40744bcd899619225c5c67509ae14fc75b868e96eb02dc109415f84b2057a5b8d0970a9d270e29c89c291cf14e429d88e696bf02842974b5b83c24194298847d10dd2a566528a9487cb09fc45843b587ca0ed25abc19d034608325a7c4b10e3e11b24dec06b1f110b4616889bc96330f5c2084b01803e00bc580415f841a083c029815e962f13fc59f4b098cde40ea582c0ed099911a625784689603057c57b4aff87c212fc75883b4902b21bc2984769875a422c1d446f1837a411a276c81509da07843b486f10cbe14c43b98687895e119a276c8150d0e2ddc14084ed0d0e2bfc5118815142e2ddc2698a411202397257fc8150d0e2ddc140864e952315942c549259d321a12378ca910de10a061408925133d2bde10682110216030257ac56521552b0e2248c6a9557134c8824a9f80ce312400b81c110052a762b5828a952f0d6c1d34a918cba15ac4e44a8d8cd61de2519ca09147e17644a94815902a1da40f0847d145f28542a44a1d8a162a5c54f447d81be11f250ac4a908ae12124f4ce2719d2152c71549dd90160e9a4c7c4090b8924be04c80df01c20ef447f48158d0e150440a80a11f3520562a08814924f06141bf45c9806600842b485c8902b1a1c28580a10916121404b80b70c82161c2c7865d0ad615a47488815040e081403280670386005c58483c5110503a679f853701d1240629b8a2c8d571aac27946878f021a1a437c4af0a9121a629d85391449216e3d383a9109b089c106443f8cc610fa343c54119e21a1c48085ef0b0e163c32d865d0ad615a427c8e9108d6053c0ab8099006a39f4073885b109a21bc43486330a72186c2248e20920315043438cf1124e144c48084f2924f15043438cf102a613e4480c4cf0cb6197c26f85870b1a3a4420685cd0c6a07344808a41146a28b430f8a09163228fa480c6631e5a1f0c3c187ad12020a04492c617142924064cf89931c962662343c0190d0d23fe1d483ab0136202a43cc09901360eaa429c0d501be09648114815901600d40ee89c8901f332c6f1854b1bcd202e1ad835d00691ea604c809704211e9e1068211021609623c2c32505d91e0626e889115e2078429884af08fa15223bfc53701d238ca3b3c7670c1e18444df476793b6185c54846ff82a61be628484fa8dcb19ac5fb4687890a122c32085870b1e196c32e89dd1d2117ee2e385c30a4312d4204447d81d608d475143c78a761fda1d7c26f05150b6e0e6852084b708441068af508ae40aa100c13f026308e410640278f5a1cfc1e340198032290400c8131142a009c51c8613040228cc331844704b5009e1d78019026228541008a3308d60f6c018803308d2129406e80271d1633ec2c68a070d960b6a1d7c019040204c42358773137a111c51c866504b628ca16dc4bf0a7206be6fd8e0d08322e4a098c2010032028422381311466290451c8b5305b6267c6518879035e0064405899e85b7185412dc7d31d5638cc515416798721f02098c019014208040b38a410262328c8c48879035f0ebc48a84f9048a28745cf89e8826328cc29c816719e228f45208027013a06bc492825b005e0d6c26782db026228ac503877f1d750ebe013809d075e0b8471c420184020064520801901422bc448a8a1509ba14b40e6866b0cc611f228dc289050e) (ReplayFast.packedGroup 6 0xa6e32080b104f21f54678829b0b1a19742b4856b0a1602d458680970ca2222c01a81dd075a0c1c880867b18362d1c4b3467b8726052c5494651816a02ec17a8b0d012e19446d38b611982370c60d805d01fa19ec10383ad190e190c31a91010122085c6ba8dcd168e0c7424b8ed28cf733045b081cb153e309c01a819519aa234c46a88d908e231aa328cb0d012e0e4c1c686510296333a328cc510386172603380348537173405882790faa33c4285829a8b03186c443429b86122c342c0829b16c2330460d81cb184e065445f458186160c2458682070b020eb47968355071a2b7c5b08c1b1aea34b415f89668b031f04720830b0612081c1d68355071a2b7c5c0847396c235d415f8d2c85370e4c1c681c306aa0dbc1d3427999a20802137c9cf0c362732133c6750ca1076e0d5838882bf0ccc15840b199a2057c2e4826719e211cc02a828b0ad6161c3bd846f01620a6c24184570c86421c02a828b04d209b47a6867b161a203c0ed86570a52142c2e68b0d04de199c13c82390412089c3d3818d078616047128d8b1c222e5c6ff8d4b1c5a125c62145818e821f1482e858084f3142c13c8e251b1635a47088dff19ce38b46488497020e0c740498063082a085c3624667866e18ca13cc66704f2267c765466786fa2874333853b15623b14557437d9e5a050e3e087cd1c821d140a18b8086730e4c6cc426f9b320e4c1c68b570711076e1348b0d012e09bc296820503b603c431a83390cfe0dc41be83610a16331a407c2690a4609bc285867f0a923abc1b0822904662a923bdc055051609a47a680c101b20374085810d19464534233840b0a1615246f38deb0946332c6bd8ddd1abe34d45a68de088e733c41338cd10cf6057c2e480970b1a163c2b58473016e0a6c22b80350cb6077c296865d0a163abc2a48233027a36640a583928cf732343bd44738cb611cc295852d08ce08140ed80ef094a0eec40744738a6a1a1c29885cd08e6073455c89d91962254a0afc9d10cf6015466885c904ce33c4145856b0b0e01541458269005e02c45868641090a421c23680ef01da123c258834b077607c40af818d0a16378c6bd8d351baa37ac6ee8c4316dd2bde27f90ee93a319ec02a826719e22c3406080db01b2042c0868ca321ea0a2c01781f115ee2c042858d99071a06741b08aa48cf719ec668858f0b1a02dc2b585c919e219044e84a93993e0e4a4e8c6550cba12144fc80ef01da39f415883bb18721d9e1c6850b0d2119ee133858f0b9a336467882670b9233442c6858f0ad6173431a864108d62c344e88caf19b608e411383bb01de0c5c199840b0a1619ec549866707861cfc3a087c520ba1d9c3d64cdb994603040298cdf03fe0832657c2350a8e03bc1dd49d199c2336c11c82f10a1644cc6f38caf13a1338666d880e99bf036c07580c1003a014c0f8820c901f142c4074cdb85e214d4239850b195d336619d810d06960ca407780eb0a8e142c1208cd79202379a668c5670b1a161c7a68c958c6a181a636c9a10286254a62dc56720d6182c1358c948b93099c2e44b3b88b61212552cd351af62dbc66587bd18c52a66231906a853719042424267954a159c2b58a99016a02ec04b826719aa333a133caa50ace15ac32a865d0cb62a6405a80af017633c4586809708d6335c2e6858f061633642858c5b16aa099c26680ef01da0ac41dd8cd084cf142c2e6864904ce1864637829b18da2cec4b34b559cfa00d426680e716a92e1e20b8b8699af02ec5528567153211ac32d8cd70b0a0c2c2858c5b10d238aa66ccff522a2192266bca99154a159c2b586550cba33c42c78cd70c860c3266bc0b5012e44041798b6b065e00d42858cd198720e346cc4aa58b1a0c243c08587050e2a6405a80bb012e2a942e68cd1111600d466ac4e503be2bfc343853099a32ae429a8aff09ca333e422803495ff14ac296846703be39f254cc5690b1a0c243c085870b9a02ec6788aff07a60f5454c413182620f0a57fccf10ad2163418485870f022a94271864115fe0f72552c5cd1549310e083859b1a352a9605d8aa495ff18d484385cd0176142c57f8c4314812bfe2858ab9106714ec50c8a0d10662802552caff10d22ae254cca991f9a14aa54cca99154a187c5204aa595722a9429c861b14612a667658a9890b731240a781dd027a08340d2885a9993220c58488849037005c5a3881a998f31745b08d751a5a1ef46604939928624e265dc5d7136117ee32b85fa853721a414d4cb38cfa2e6c3304cb193f61cce0a1873307352d1e5a38b2122da33ba657cd7b1a160bdc6af4cab870a32a609b86609947036c06c83ba991b323400b88871d8a22224ecc9fb05aa29024a1c9430bc2276264ece17201e38a261ccc3907120e4c0998b5693b3175449f494393b217644a14c958c1618ac1754c758a760a6a5cdc35719392a5603480e71529267e779899e93b7270c6e44691876e3662339cd151b1e2e6c64a8c75007a03fc1628f5c88e711cc55c89db0c362762239c7f713b626fc4ec86910ece15743398473224d327e1c68c5182fa070a093c663024d274629c89d0968f31445a34c9d86b200d263cc4a909992d563198648969b086c5a64b3b96aa347c1658b3a96ab0b041618b5498e3005c40d4c6f866a0ac2636c53914e9316e2a0853103b6152425b84a90c91))) (q (q (ReplayFast.packedGroup 6 0xa1c28d8311013644040d6833901d106b60f98211041e2a540d684730e8503a60e681e103ba150401a8019002e220c07488848a370bd40f986470a36172461e478181a608f42c745c9814215fc54a423d8c8246220cec18d01a60bd405881f3033a193414482870a1608f47ef824f06220d1c87d851b071a2a5404c81ff0b0e197432a8569187217241c4424fa1aa0bcc06d80ef0662093a11ec0b101a606743268287031a07cc11e85850c860c422c2c50b05e6036c1978641111108f628580b101a6067432685850b9a0a240c682f50f020b7c167910121aa206c5f68d2d1aea018418d823c90372a540e681ff1e5a1f0c39a850b1baa0e6c4f6424f899a19220cec18d01a60bd405881f30faa142c1f38289033a2fb428d83111aea44046968061063608f46e582c10e86021c8a681150c9108f607c81f30c8218d46e18da71b9a125c022847b16263c2c5b0824f047a330228dc6431cce43ec6e58b610e860b0c696419d81a602c41f3828705121f540c682f5071a2a541aa809903ba206c1889101074606742c386550ad20e24033851a833b02c40698a9505ea06343ea850b07ce0a24143809903c211a42a0881b06220e8c88082dd071a0d540f985850c8218d444086f1033a103c06e88898d9637545f98de316262dba0cec3dd0972195c6168389033a084a440c0171112378444284491101206e0f986430c8e399c2c385690e66103400b8c7118ca2f9a3b9c3bf077a089c1074581802e206c2c088888e67202c01a81dd113111a623480a08de300d40ee88fe8c9b0c4c18a858d068e15ac2b382f28a370d541be851b06aa0df4189858d05c2440432d86550c9a00d40ee867382963e3a326c35502a201640dc81a717e2082a30fc313062a0d1c17943398ad2308a14dcc01161638c4570426f89be13e2069ccf101a5050e313860681a70ce40698c6d0e7a390451f8a410c3e438a069c33901a60a6c0a1826e8c531934347426f927209ba19cc0b10ace308c544856701a602c42c686290ace16342c381f30c8218d4303906b1e96055c50d80510422084c27d83390afe0e8c61d81bd1b2206344808dc516c62c4c5f746298536316c314833904d619ca1bec09901360eb2069ccf106fa034c4d08b77147e3b1452040d39fbe02c460e856701a619ec02b8f4b1929034e378856716ee0df40588211042618d40e682390c0e0b3c4d0873314ba298430b84bf01a51cce39989528de3159c1be80b10c8218d4303906b05d21dcc3788a930b191bc604d888b03e60844109857f03ba078401a8465187606342c680510a161bc24cfd14d0c91250e2a3857f11b308d41d4437d99e22a241be89390287050c82e437d951208041be88d90162250c544905d0f8239044cf8a8c9287142c6c68bff05fa0be468987ed1ad524e64a18cbb12711eae26187aa85f727346aa8bdf05f633f24e6c9cd05ee0bf45ed49cd97a20be467b499f9de62f3a137cf2d0f82390455c8539139a09bc871437d951217342f48a8d06fa267a54ac20f1e8a0842544ca891fbd2a4e02b8f4a9513173479687cd0e8a159c05886350c0e16347a580571216084a52bc467143b15a42c348d991b2276e0588c1693a3191c24448d9901e2364384833b0162273c4e8907713b608e47a4905c93b708041078213025a07c429589d98a6a1b924e8c33b0b9a09024e5c1df1395273e3b98466901f03bc40748d98ace190c2c348d58a2a0e446cc48d381b22c12443c22b0309206e765888a8e1303ac384480f81ba0d2a401c045164d1fb613582f08ef719742c34741805e40a2378ca8917fa2e5c6ff8b131c4919ee2b3858c8ce703bc1754651824205d2314c5670c0e182c31483398ee6119213cca4d0c1e295a098c32f05e503962fa82d8816303940588279016a025c0988f4d050e1aac32f84dd1c720eb400b888b039a3322072c0b10262039432f86aa82632c3404b858d0b1e196c2b4856b09f2054c0ab814f0c860e4c01a806910350396058809700aa3d34098828705360e8419c820709f2138471c80e503e10e862b38780867304c41858287015e02ec02a80b119e2025c19c85870cb615a427c814f16a90ce60588131050e015404b85cd06720edc1d0851302a61bc427c8a951c710e8627984fb1c72054c401433980aa025c1d0888b03b738e435541319e9a0154058828b005e15ac13485870c6a0a6c0ed86070261076e5868205040e07c427c84fb045a08ac32b851303b60702098c0b100aa0a2c14d8cf10ad6161c19c813119e2099c51a85390d1e1fb43a28c6c8263173479687cd0e8a32bc09885cd09f6054c1c9837d13b50ce61d0829b0a820ce428986f11202366a1d0c5cd1e5a1f343a283390263144c0a98130867313ec0a983388537137435541db83b60e32058c0b104f2194414d850b04f2194431a86430c82081410485cd05ea33c458686731b4e2d846e18c1b1aea3734643805d007e040424b831d01220e8468282c51da6259c29e8ab8874308246138205190e048c048805d016a025c1438309075a0eac6058d5b06ba0d541d087a71d9e039c0c68d2d006a01d413183c9216d19ce3ea80b5161a025c1c9838d16ae06341b08355075a0c24170858d0ce6196c2b4813d006a222400b85808ca31f5405a80af017633c404b85870b1e19742b4856b06120c2c1d681dd16a9) (ReplayFast.packedGroup 6 0x33b256cc65915b1331e5d3857b176532ee04d80991fad32c604e809b0c1532be04e80990a5e327e07180df0a910d7e019803106bd326e30787ac992b324417089dc992300d40f488fe991b026c04e8fca98ef3e4c0e34c718a4e39ba0bbc12102ed1dae3b5889898db1ab40394c6b8ed601e2632c7530e95316608086c098a700642954c518c32464a627c183005e0ada621c67d0711148e1ec852308d930e61c08385046232ac0c241638a62058c2954c2385c20eb22c0c4b70b012ca622f8afa91b308bc46c43f598460fd45944c2398460afc15d8cfe984733d41628d20983b087410b821f189d28f64ce89f705aa28f260dc025003e2772606c53923252f3e33785371d35030602680c0828715b40a143af981a0ebc5e74c178906014c8424c118c4e404a606c1fb179d302e6c985971a45301622d83dc95fb128457e4c03807e0f3423b917d180303d403b4bf386620bca5f8c4a7081d2f9e5ef8d091aee0ae46984bdf97be0b1c15e8d1897bf33e41608cee97b72f6c6a28e070b36388a5edcbdb1a7a164c6a34bdb8b2e16547044bd79f8200840434bd1977630140fb8c0c979f2f240fa8bc28de3098c25086f0875f07e463b427f84fe28ea141c051075d010e02182fd05061dca5c3c2bf17ad2cc601e8b3097030b2c03d4b7f807a01d25b5cb61032631721bac2b505620dd47614b57824a05d25aac12503a52d3687c82ea969308b41d19006966709c42d582b096630b140394b27879e12641fd4b15807201d2582c18f175d1b0e3a886c2960304548004ae380a2161c1484ae18a76230a569c22504b1247629c891c865b09c419682ae955b2ba402880db1dc91e9e3d382250419221e0998886954b12b41e98410953f16548ab870d0f46178a54cc00f002a3c224dfc6110c49225644a8624937303fc78380768a9f14dc2a7493b937e24ec2eb85dd137633c44dc468b89221302336c66d0c361a2a1edc65b0a5a14c41ed8686952b15b42e14a9388c614aa353c6a720b92a2603388ff026600d2530c519190129762cd85951b6d28ce18d8ad293e30b9c16e820093db088c04c81191e011b2602e86c893b73b0c15941f18076048c0fa80fd03a607c403a49cd95c6104458c803306ea0aca49cc11500ca08d47c1492f81360cb4078489989320f3c1fc488b8246085c0e9488984423ed2442c5670c0d21ce07f807690af215c43948838e9e0faa440c56d2091216e82e87cd0e8a3aca354c6750d523caa42bd05d0f823904795885689b7048426d8504908b317c6a88b628fcf054c3f348338c2624a240dc34f06cd16762ce858c8f7f18f418a47818b7a31ba374c18f0dd11dde05d848a8ee703e4599474381ee2c520ccc12b03311cce02f8ef88d33024434c459980be1662378c59b1e1a016a374c2190ca11b06211803f00e919360c98b49083a39fc3df8013000a40322e4c6651559171e2b78408810b013c0424585a0961a022c0c32b21b9146e122854e8a2b309c5b0819118b911ce64d8c1117a2406462944698c0e2c0c2e543e7812e027424543a181320274298426796622dec5c38b9881830424060423d8cba19541c141f18dd21aba0edc66b04cd034e33e85c68163202c11e401799e2005a050c4dd09c207c200bc84501a602c400b864d050e0284127828903b5093e3d4819d82a6214a00bc0a101a6067400b835506fa077c2c78587051215a4422823d9c72216c01a41df8ad60a1c2c44017833a034c3ea80b1002e163c399858705120a1c1888569125e1bc416e8772802f222c00b8c7118ca16020cec5cd01a61f542c080b101a602843218311062a0a243ea85cd01360b840ce8e390a2613ca0cec15309f2160471c40a199e20282074c6270c5e0bca050c0d3016203a4050819d0c9a077c14387770622093c234419d81a602c411e83e703be067418885c9099209640ec822704220ea409790c6833b0c146058562814303a41c980d301620284326828703be30ec0ce8311074211a617980db18050e8607480a10ace161c05880d30c9a211414481df1876214c143863520d60e8454c80351f3a272a1d0c1df08ca00c48638211035b088c0f8419d81a60a2404482f5016207cc18290fb0c8618f41d08a5703390286074839301a602c40f987d507ce0a24143808901420c4488081ad03c20844863803119a906b623481ac83bf084c107812d218d0286144808905ea0c1487d86430c7a067405084af14ad067628a819c835b14541c98dbd17da11cc6d38477128d06766ad8dbd1a5a2fb45b08dcd063e098c2fa86c081d302c4069819d111606b4074864d049e0a1c144851b0622026c17980ef0916123432085870ad227e401a81df02960842127c567184506b60ce818d01a60bd405881f30a360c4418a910104d61d0c28581ad04ce1e042c2824e8f030b3c0e680d30a160b7c7ef81ff0c8237544f8883318b11d0e06980b10a360c44880819d031a0bd428581ad03c20e8c2a08cd68a3706740c680d305ea02c40f98b7f1cce190c2c385690c8e103428d4733850e0a2432185870cba15a41be87328a3728cc5f3419d831a034c17a80b1033a03a43268289050e146c188809b2202122c24684a50a1606b461185690ace27e45b590588b9330f432487ab0c023e3228dc9db03390ce6261912281d3063406982f501621f5428587810512)) (q (ReplayFast.packedGroup 6 0x32a609a8ca88fc701743f187951742085c5d18bb106f242826d6c11b177200f42d88bbf084e34dc2c8827d0d5a1ad477387a11b5a2ea42d88bbf0592109c66385e29b5b098418f82bb05412bae08d8bb91b5a03cc0898ac502362ee408b8ba515d62ea406d8db5176a36bc1584db5822e2e940898ac502362ee407980dd01b2193427f8db18a922ef26d7c03301ba10426d6c491092636865db8aa517692bae0498193063e0aec57587e306c2363e24a84971b132ec45de8b0f1781361e0c681931b07060c5d042d786320bdc7b382d69a7b13fc69e4c4f8442087c10d8ba117462e947d08c4f158936063a98d0f1c9238d45da85910b560ffc20f8bbe9afb10a45dd4d7b846a15226bccbaf1e8e2e9a6b9c431177535c62cb8639177d35be032811301e135ae0d18bae9ad30c6c18f8bad1ef62eaa6b1c4ab0a9135861eb8e609abf43244dfc493092a2ed44df8bbc9ab30f4c7304d55807e2eca6a9cbaf06e62e826a3c2150432085c5d08ba3035204cc0c24825904a351c5d64825977610ec4128bae9aa318e45e04d479a8e353e2a58bbc9a8f351c646c219042e2e845d18c8d110d35266718e8c9a8f2ccc03180950922041436387611776338c21d808b1766036406e8d459ffe1fd2599c31706320c6c18e8bab17522ccc5e04cc98a962e92627cd1f00c62eb408382c5007a01dc3568ee7189e2ea418d825f166e0a7c5e08361096e12c45de8bb721da088410f8cc91741313e68f8bad020e0b1401e80770d6a1c9c35687530e5216446a18bc1096e12c45de8bb7113213fc5d08bbb034a344c6274d43975a0b14083831d22020d1417b8baa9a7f04448648ac51a3e0b1401e8d369a7b062c5d0493d84e209a4189430f97562e9c5d6830f05ee0b1c49e4d3b881203740434a819ce62a023d1c49f0f462ef269cc2270ac5066e112819a9a6f040403b4d35977606ec690c393175d347e20a8bb29a3b0bdc7cf4d1586662ec2689c373175d1ca639487ba93a7274c043471b86421c6a291c4af0a4534461968d0f86da2eba686ce7917692c165c2839507462e8c85c81d51dd243145de818d160a07cc2a28ba495e7024c5794cff86c233f65d583bf174533ee10a821b19f33ff45de4cf7854a3bec773800318d933d616082b9057e2efc5d38ac5183e39ac5dc4c1f8abe2efc59b8ac5175e307c5dd4cf39776338e0df8bae966f041c19182bf083a2bf22f2c0511cd62efc5d884a10bca2ef459b8ba51cea2eea59bc10304360e7a49cc637177d1e8e24c8493176e2ee404e89388bcb08d42af8ffd177111fe061859505822bbc386873b0bca17cc2fa8bb708fe3a2a2f2c59505820c6c32984a3177a08d43d1826317560cbc2f28ac105491e8e2ca82c106360a842f2c70d0f461b942f2439f8b2a0b0418d839f012602440068bab17462cdc15083a3065e0bd438682ef0e7617cc312439f8636018478486cd1da60974131878b05ea2eac312909f1d4217cc1cf89c8964316546708b2088ff085423f84bb19da43245d282170436338a676c4ad00d6165416090bf1756098c5778b371dce0bdc3568ba7176640547bf8ac499c72ef42938ba299c3000c0068edc99bf02542488f76937f08a425985488fa711bc5d884af0186033410a8667077617cc300839509822eac7fb876c8abf157c16082c70f4b2ebc5d48ba70e4b3d1c5d8455f8e4a164c20d831d020e124c0318abb068a1ca41fd875b1e1e1e843c585e30bca157c4df85c90fa61f943d290430eae14f475f472987962eca392c59308360c7424987250e421ca4787875f0ee242941ff855f17ba0f241e7853b0be611bc5db8687177906ae5d781ab177533268508ba28fbb32340458ee5086600745da87dd030532360d38bae9897166c1e584a10801307e0df8e8c983302bc1094c09875e3022609c1011f621a2a5f0c3cb21492f6e2498fe297a712d43c085bd006610425c9c01f017d2e1e2518794968b03d48814b2b89821db43b0844e8fbb0d843ee468b88e21a2a590c32305863dda376c21d1cfe1bb40ba853703a52c7e25a8410955f2abc2ee897e8e331c642604b1d89461f8a58dc8d900312a563138a94960f004c1fc4aed95aa342469882bb16c92b5656a82c3057a2c8256accef05922cb2564c3ad045a0e9a563cad515da2b241608ac695db0b0c1658bd295ab2f845c38ad4938327046254add968a2c1c58d48a58492091445245478a8e32bc0784867837e2c0242fcc1f10be2bb415f8c1883d704e40f5485f98260b0456e43f587ea219c664885f07ea219c6648b1e91430454042486787ea0b1c16482bd1655217e1608b1c8603185c18048498c2626aa412c113037e022a40fc4211c1520665c9841f1c1917de2fb8818903b038406f8cbb077a21e22fbc8770bc217dc433881d103e183c4288cd91091207e6468cf1114120763f488768bef21dc2eb88670aee209442f85d5103a336440f84490c1e157401580e10b220ac433180e3013a00b42e687d30f4a17dc30c841117b5335e2e6858e90bf32bc42f4bd18cc6335a433c87717a2219a66dce3b1d4e38da66cc4c7199d2f462ee8818825304a45e84825905232344124cd78cd6391a013c663004d33461c98382984b309475a4ccf813a025c2434c1385860b2c6094ccb8cb219742e045e78072179c60087a30d6d332616182cb0592) (ReplayFast.packedGroup 6 0x2a9458f840d09662edc5e0809519c62ea4663827117560c841348ba7177a05d45df8cc9158a0b2401e801304422e842c58bb0999333245de4ce389662ef46638bbf0b322b14664cd35199116662ca8598998f10bc5dd4b338bea2eaa58ec42b1f8111f6004847d17612b3e24b84a1093a2ee45da8bb7013a1f1a439c2bf10e52a060c68258866b34d45d28597177e10ec19a8d4e90cf0cdc412c00907791cc61958f248c73069478d40e5a2020ac45d5825d0642039219acd35174a20945db84af013a002419a8bad02263dc431c8ba90b362f0219ac591066a35245d382b9175e2ea40df808b0112036c6d643359a6a2e946a388671666164469a8ba5104a2edc249817500c6019419a893d17561cc45e0859b22022ea2398c60122990cd6257809d0926018c00480f1066a2ea42cd8bc11ce62ec219ac009125e0cd45d58bc101260bdc398493d81260bdc76948679a922e9a3c0c42317651b0673f86b30ca71b045d943fd975a35445df4175820204140ba4179882a3f4a0a4c41308762efc7d68bb2801300245dc8a81174a2ec411a8d4e801300245628867175d00260048ba900c208540a48bbf1762089c118822d046a194c5d28ba1174642e45de80fd01221e040bc8bb507fa19145d68bb306360afc01f8eea87fb128c24d8bc107fa2eda0bccbb1045a2e8c0488235177a08c45d0865302922efc0048ba9042a127c27f8a6d02f11e06209842b17662ed401f8acf05250ff61e987f08293052407e8b1c829300245d482c307fa2ed420f8bb10ca6052476f807a87fb37b41fe4653844e08c45d2819317410ff63c08bb7012a00245d482c307fa2ef466382150ca62f0449e870b176524f60048ba900c2085435690ed063624f2590c2c306462c82663c3fd15d32ef424f8bb509362edc3c0cd7d1cf1004e21380128e77040c07f8175974a34d45624149842a08c41168235174242e40a48bbc801333b400440cd8c7e2ee2004c0091b8a1e02012c5b10561002658e8ba100122eea009c4950d910026562801301fa064c0128bc1001209a45d3803d00e61ab436b8bb1042a08b406690b902e90096562819301fa004c10a8cdf004a2ba40018005007a1ccc5d3831d06422ec45d6873b17552ba66f6801301fa00947ae8ba3045a2ec23c0c0d901d60abc00f87808027371406c80eb055e007c009818d1dca37b4562401381d60abc00f80d900261e066798ee482f319145d6401381d6004c6e282b4802737743c08bbf0b562f042d88bb509422b14037801319c501be1c68bae80272ed427f8bc10b2208541b081790dc21d74187840100de003c0098733064234445d84781958a03ac1648ba7175e36dc574400981d60ac42d58bbf0f022ed415783610b22085406c8bbb0012331c562841f07fa2ef424f8d13174213fc1878def9d0205e2663cbbf1dca01445488cc7116d002607582af02fe2e8400484ff19c72ef41fec2351761002607582af02fe2e845df83610562164410a81790dc239fc3ae86b319c62b1420f807900120ff26f6cb1d032637765d08ced84622ec266fc4a1092e12745da8bb9176e2cd62148e78963b2e94540c22717610c3e27f83fe804b18641b080d901d60abc19682b504d22eac5d3809306422ec41878025158924f631f8bac8fc70d84157473b9d9a0ecc86a465380ba0c8c2ca8f090f2a001c636447f80d617dc07890bf062e0ccc1948bab17522eb404982630fc60a8407f91610e1a11fc39d84270ca62ee42fa8ced176d166619182c30966129c2568bbd17722edc21381010a7a337a2c5c02f06f23772187c227046a2e9458e8bbc804b09c413483330ae200945da85b1177e162c663893d06960c3a012c01f010e104c772827117562f041908093055609a4199802f00561644250802507fe16646ee8ba08b331d6473f818d1a6a2e9410c859902ea040c08290b9175a2ee411684c51ee100960178ddd1742009427f8235177905be5d084ff177a0aac1998235077900965d38ba1177613fc5de825d0056009400f80f1095212bc5dc8bb702de2b146718ee482df0f3c031803d1ed22cd43aa816f0d2d03361388bab04d22e9c01580251bda16f40668a81176937b61388bab04d22e9c019802b004a2c7c5da84ff177a12dc739823515d63e746b1811c9bc30c845e08319175a03345754ddd8462062a6ebc5f71762375c688cd111755375e18c8321175a2f0408d84ab1ee12dfe1b0849302022dfc3568ee7054636dc5d442a3883e0b0c2cb82a296ff1074080818d170201ec5bf8bad05862e9c5d482691bad37660c68173177608640de8ba49baf0404193818d09260ac42c88d1b176537165d78db786da2ec2433c86717750dce69b82c9174e2ebc1b98ecc9b6b12441e6844e9b5b007c1584c8d974e331c54f4b3f884a2eca3f1c5f70b2e16545da8f8b17811b76005800d0db90d0624e8340819b024c2de8bb500c616ac5df80f301ba036406d80d5019a2b1408a81111ade2ee45d28bad09260c6417b82c7191a3b4a066c5bd176a16ac5df80f3007a107c16480770d5a1ad40668727175a16ee18c82f70689033608d8bb9019a124c24b8bb50b7a2f02066c117174a046c5dc80f301b21b5c3a9803d0b22024c6d68bb5167e1eec00987e3019a0c845d88bc10b6a16ec6d78ba1032613fc0b98bbd06c22c3a6d7c3790316))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8411080c7176a13fc1328ba3027604e40ea811f005e2224370875d08fe3c7c0498095001e2eac5db8401074616445c282b70c060dec330447f805e1f3c1c7c591056105260a486cd176105260a48bad018e2ed41c78bc10b3611fc1478ba1044213fc0ea811f0f9e1b7478f46cd82922eb423f800915810e3e0a48bad06560e3c267c265174600c40178093012a2eac2678bb6871f05245d6832b19c60a3c5d08221018e2ed427f81d5023e3c7c1b08867176105261478ba10442031c5da84ff00be075408f801d0e760e3c562876517821b3477e86cf031a1d74044cbbb02920222366c02f012602545d58bb70d9a18045f947658e760a3c5d08221018e2ed427f81d50e1f166c67a82968d9b09945d183a317610e3e39d828f174208840638bb509fe09945d181d5006200bc15f82970b362f041c78093012a2eac5db8331099f12c430082f303d211b21c7c28f174207541108baf018e2ed427f811f1dfa0e3c78f4297a0622a642004265852e09945e0828f1742087404880c7176a075408f8023005200241958ce3099e03c46b7811702362b145d28bb90326124c57b8733177a0d843ee44cf84ca2f041478ba1043a02440638bb500be075424784b1096e12ac3678bb7177a2ee43ae83cf09fe347c1fc4297899e2ec41b082971049133e5d68297073e2ea40638bb5051e2e84011802900122ec4267848f09261e8c07890c9158a1ef45d244cf975a1cec1328bc1051e2e8410e8091018e2ed40ea811f00123c7c27f8bbd059b12dc2a442978eca09961cf8ba9051e2e8410e8091018e2ed40ea859b094209941668bad052e2b145798bb0859b11fc132cbb1104a031c5da84a1073e2ea42cd828f039a2e8410e809100be075408f80230052002455d836106b204f426787cf0d9a1b3c3998f1f1df63b643ae84ff0a0233d41538bbd175a005412f82651f0a0fec3878bb900e2106c16647cf818e2ed41478ba1023e008c014800901e605d40788bb9095212945de8b3d176d0e7e0178bb106660dbe68782ae818f3234562836f0b22031c1b0828f1742075401880230052351c5d48bb10f9e030c1108219043a05a45de8ba5174612cc1df8b2517562eb413182bf05423b9c356839e8f9f031c6a38ba91762323456287cf06de16441b081d500122bcc1de4d4999c23dda579c329065e2eb45d5873b057e2bca6a3c0c706c200bc663cd15055d32366b98031003a34ea3e7c0c706c21f3c6c78bb8964312546c447dd961e2ec23e7c031091e1f3a3d0c02300521e821b7c03106de10423d0cfd517611bbe01f8175182613045db846f22851b7e1d18baa86df031c1b0828f174200c401780ef091e12cc25384b5056e2ef45dc8bc1175208840ba836f081916b60c98ba486df104c6b98ac517762c842178bbe818f0a3c5d0805f03aa00c4063848f096612b42538bbd176e2ee4110809502ea1b3c3b8836f081a104c3458bb286df031c2598bbd051e2e842478221094e2ee40ba811f03aa12b45db809517761ccc0c684050a25031e01884090dde39fc3598d73158a031c5d485ad175a2eec217836f176516b601780090b5a0c9c3d040c79ae62b143778e7f0d661b7c76c841303aa21cc3ee8bad018e16b23eec41303aa1f741618cc7177d1f763ee807690e70afc43987dd800e0a7a377c28f17421f7411086ef17791f765d88413051e2e840ea811f0062008c01481731ae6104456285911776064c214842f174a2ee45df8b2502ea26fc3ee8ba9183f16f432447dd8586338477d45ad88fe16b23e7cd7d081116b61478ba103aa047c01880230052002407887c71ade03cc08b8bb9158a2e940c9821902e61ccc73f809100061acc5d18075027204ec20984270b5a2efa3d0cacf178216f4158436fa02a2efa147c36f051e1d965e085e5866e2ec2147c36f051e178e5d6847f86522ec2147c28f175234541b7428f86de036c00e828f057e33d41608ac5176a1f3c5df42978e76166c14b8ba7183e17945dc439f80f6104c204428f8e760754018801d005e0e7c24b84a1093a1d945dc8bb5176e16447e08d59163a104c5d98ac5177e405464686b50e4e1e841a2828f0bc50e7e030873b1a8e0dbc0998ba3012204dc09a81d500621b3476c8bb10e7603bc06d8009065e0e7c5d58bbf04c61f7402d8ac508fe2ed26a3c36f01de036c0998ba3026e04d4018802300520024067821f042e2ef45d28bb11ce634d4592833317822b145d68ba9057e11fc5da8b37177218e45dd447f801211fc5df85a50821344e5db859115492bf668f8afd15890dbe5d88009077a0dbc5d74d1180120b041618bad1ade2b12676c52d08d9338e0118029001203cc0ba80f109562ee23b2c4a1093a3682377c0090a9111462db85bf0cc107560ea8317005e0abc6e281d482f705ec740889883ab0c5c0118029005e00245d4831b063e2eb45d58ce303aa3dd417641d59762338c0ea8d7b177907565d4831f17560c8c5e08601176e17cc5d88ced07462e8c1ca802319922ee4068811f0a3207543778765219a1142676cba900122ec418f905b1755338e5d48bb1062e00241dd8323178212c45db84b7177a008c6648bb9063e2eac5d8811f072a0e8c5d1851903aa1bbc3b287f5176533261918bc1001212ac6b4458b8442087c10d8ba117462e9409980091ad60612009c0330822) (ReplayFast.packedGroup 6 0x2b14012806917520b0c07380cd00ce2e841b78ac50012133c3fe40cd8cfa01ac03485cd15b2019c1c285c5176a0dbc5628b7f0199039e0128bb101ce2092012c36f158a009416182c90f4901de5d38725175d00960ba8bc10bee00240128265175100961518175178217dc1b78ac500123dc42478025176a0c9c5dc84a50952375c5db8bbd080e3b345d3828f00ed101e1b78ac5079e04e43ae86b7012a107c00482a708fe1a7403c80fd031a158c5d2432786de2b1420f8bb306f600fc3ae86b71a6d009600784ad080e2edc01280371cfa0aac23e402586de2b1419385f700121f1c5dc842700490a8e1518295852a2ea21ffcec3056101de1b78ac5083e00f4247800f0012223c03b8bb70d5a12bc3a98bbd07fe0c3c2cccd531a790a8e0ba8bc10bee0024132c2a31ef203c45d5826515de3b9c356836f158a2cfc1b78ac51aaa01da151c32306de2b1424782a306e616645da4373883e1a52151c36f051e2b120bac5f700120cac07880090bee01c45dc836f158a12c45db84b5176a3da43ae86b70eb63b64247842702ea0cac1518ba908fe0dcc03a8ba1031a133e2b185ac88ff0dbc6aa8ac485470dbc562800905462b045d844338012152c6d843f9863a1d5a1cfc4330b62428c207437b892610547d5436f99e6348219ac33b178212dc5de806302ea123c1348271174e2eac18c893d01de00241538c4e85772eb439d84b5095a2f045db82b104d209c45d38bab058e1c52153c2211aa500966098bb28027004c01242a597760a947e68bb3154a10bc01f8bb7177e0a545d682cb18250a962098427177e16c47e642978326354a14acdc515cd0a3e07e8ba5051e2eec0de8bae851f002407e8ba501e60962132c73b0bc505c6193836e81cb1c44004833302e22eac2fa80e5176a16c465a8ba7214e2eb4158802b00261f1c5dc41718dce1b5c24e8619088e026c196910106c20db41bc901302e22e840798b0483ab0c5484f4171866601a43a98095001216442d885a70b5e2ed403183cf0f2a0fec6d78ba10fb608645de8ba51a3e40745dc40e586660f3c03187470ea61c4424e80950fbe17d4072873b214e1e545d390f51d9e16441bc8401174208745c540e5893a17d43af8bad01ca164431240e586661c4487a8ae701ca2e9c1bc82f517422bac1a54139883e4292063c21b21d902260118ae880e3046c39840238012123c2a4400f818e2ed41328ba3001e127c24c8bbd0afe2eda007c26517460a3c5d081d5023e008c0148009001e2ef40388171052a2f0426784b701e202245dc90c91f2a04545d28bad158a064c3714089827202245d24139852e05c414a8bc1099e003c5de813900e20e7c5d480c7176a0a3c5d0805f03aa008c0148d350b02347c5628bad1f720a943ad875d1db21adc439816900f50a960638bb5073e2ea468f802900460a545e0800f177a16045d682971a6a2b145198591051e2e840ea805f00e205c409c84cf1f7212dc1328ba3006222641fc8bb7002a149c3e98464852f0a545e0839f1752003c5de8023005202245d28d350b022b1415f8bac811305c414a8bc1099e003c5de813900e20e7c5d480c7176a0a3c5d0805f03aa047c00e82190c9a3bf43ab8ac5031a3c3c0444295801e2ef40b8813900e209945d180c7176a0a3c5d081d5023e0074011802900120a545d68f9517720a5c5d282190c9a2b146b78113095e3b945db818d012a3bf214bc29702e2003c5de802304ca2e8c14a8bad1f2a2ee4038839f175207540638bb50b3600a469a90dd1a3e2b14257880f165e0aec5db875b174e1e2c1828b330c490a5e0b8800f177a008c1328ba3052a2eb47ca8bb9018e2ed41cf8ba90b3604e4038828f1742075414b8219174a34d457e4295818e2ed41cf8ba90b36003c5de8171027201c41478ba103aa008c0148cf5052e08645d28d35203a2b1459b8bb882e301c41cf8ba9018e2ed42f28bc10b362ec4194832f175a2eac67a8aef0e1a1d746258bb280e3003c5de807102ea1cec5dc87a1175901c60638bb5051e2e841cf8ba9001e2ef41328ba3023e008c0148071043205c45d28d3502922b1409d8bc1176e166c1e78295203a2ee459b87bb175a1d6486e8e7f187637645d7429581de3e72038c39f1752031c5da8bb100e20ca41978337175a2eac5e0809304c6166c67a916080e301c41b08825176101c65d880c7176a2eec1cf8ba9001e2ef4011802900120a541528bc1099e12dc6b181491ce601c45dc8d71066a0472038c28f1742075408f8733031a017c3ab87071e1e0e7c5d480c7176a00a477d82a71a22005412f8bbf07f62e9c0388e8d15890a9614a839f1752003c5de82651746031c5da828f1742017c0ea811f0046166c15287570e663bec7878707031a33d41538bad002a097c7ca83fb174e2ee420e8e8f15890a960078bbd04ca2e8c0118029001202545db84af0a4e3a0c0784295801e2ef41328ba3001203bc14a809523162eda14ac295175a036c1cf8ba9051e2e8402f81d5023e00743ab87330e0e06341528bc106622eac76a82bf1dca2b12152c0c7176a07542cd8cf505490a561cf8ba9018e2ed41478ba100be0754195832517822eac2cd8093052a2b320a4c4b71f3904ee2578c708273008c014800901e605d407884a91771003e017814917522ec419987e302922ea45d88333051e)) (q (ReplayFast.packedGroup 6 0x2ee4864811b174a1ef45d640039762001c5d48003000b343c0728ba1002603cc06d836f158a0abc15a8ecf174e0b141648bad177e046c08b85b117722e945da816f0c99000e0038ba91762000c0c68baf06da0e2a001c0e51742001414b800500d61ad439386ad0ea603945d0821d17462ec40038ba90006060c5d6800b06ee00345da8023174e019c5d5827103a9019e00980f30b75008e00990c901b609a45d9838f06f5003600990c901ca2e841108bbd043a2e8c1b78ac5054a1494228400b8026001403586ad0e2203945d0821d17462ec40038ba90006060c5d680db00120efc5d58d7904c20b5a002cbb1000e2ea400180e51742004c079836f158a01747758005007a1ccc5d3836100cd000e0728ba1002603cc06d836f158a002404980910192000c0058bab174601cc1d186ad0dae3f140b94007804603945d0801306de2b140038193174a432400686ad035500365d8836f158a03945d080070046004c079805d1dce00343ca8169043a3b545d18bab0746328a006c093012200345d58ba309b20a7a003c295175a008c5d880e51742004c06d836f158a00241518007043a088410c8ba3177a2e94864806b0d5a1adc773877100f62ed459b8bc1161e0d841dd8ed50dbd01ee00980e5174208645d290c904422ef410e8ba300460dbc562807b0dde2eca03dc01301ca2e8410c8ba521920dbc3c08ac480d7004c0728ba104322e9403590c8800f0a545d6802301ca2e8400980f301ba0dbc562805d0f2a1d5c7758a6d0d5a1c1c003807b0542104c1fb8591081e2ed2151c0e51742004c079836f158a024c04880c917562e8c26c8010852b008c5d880e51742004c079836f158a045c5d2821900220d840c18093012233f20c1c0e51742004c08b8ba5043203cc1b78ac500ba35547754023976203945d0801301e60dbc562805d057e2eb408d811717722e940c9821900461e543568182804703945d08013022e2e9410c836f158a064c049809119fe008a0c1c01300d703cc1b786531589019e1348cc6804b036c15740238026046c5dc80e5174203cc1b78ac500161b040b9401380ce2ed401180130966162c5de401380ce2ed41b78ac5004a004c5d482bf1762002403590bf17560c6c39d81830d5a1ad4773872715de0d1468e859105ea2e9c76384108307060c5dc836f158a00940098ba9057e06ae0d58bb28047060c5dc802300ce2ed4012801317520c6c1b78ac5057e1cec5d9803f08461b2467080951a2506ae01f84231a6d060e0c18067176a01ac2538009127217dc2f280f0830706ac0338bb5052a060a14bc2191749060e0c18bb71782019c5da84a7001201ac5d890bf175617d40098ba90046009418d836f158a0afc89b8aee852b16445f841ab80ce35f45da418380ce2ed4552801303062e0c5dd418380ce3432011cbbb00ce2ed4035800919be2f040118bbd092a126c5dc8bb708523c0c317908681cb003c004818280cf003c0048067019e03940c1c1ab030905a61b0800f001206340b48d8280cf019c5dc81831776003c0048cfb174a09945d08221177a0a3e2548f9c84cb06940c2418380262ea40338bb90306009418d836f158a0afc39d800f001203940c5818506c2063467b41838b36165c49c8bc081cb019c5dc802500262ea418d836f158a0afc39d80e50b22060c5e0893906e601de24f8076830700940098ba91742019c5dc831b0e760024250870f09fe33e2072cba1004a004c5d4831b06de2b1415f873b00ba03945e0859b09421c3c4358f091df61e54003816d18d903960338bb9004a004c5d4836f158a0afc49c8597083e21ac5198ee100ef008c5de406780262ea41b78ac5004a0afc18d84930e76107434a8597177e2cdc31a8bc080273454034802506de2b14004801317723c0c5db80e5176a01dc03340e580262ee40348009094e03c401685f7177e16c42158ff480cf004c5dc80690012111c0338bbd095224bc0788bab0bee24e45e085f50bee24e4304882880cf004c5dc802506de2b14007800900ce107c49c8bbb17820394153821b04422e945d081a50305039618e83cf0932025439d836f158a017400780090eae3c3c07287db0b321002072c31d0e760dbc562805d205a1ab400780090b2243d45d38b31031a3c6c5d282971b0d019e24c809500262ee403480250e760dbc5628067177e24e45e0831d01ca1a743648591007a43d45d340e586de2b140078009054e08845d88ba101ca060c356818d00f5019e012836f158a00242fb80f109562f042c9831d0b163bb2009c069004a0cec1b78ac50012004c5df85f70596109c078826505762ed42af8bc1066a12dc25882b7177a2edc1b082a71aa613fc0bd8899000a1d7435b806684cb2efc01284bb0676099460f8bb484cb16441b78ac5084e009439d80090abe2f0425b84b1177a2edc7b4875d0d6e152c5c08a811749004e012836f158a004c5da82650b220a3c14a8077858a01da14ac36f158a3554033428f86de2b1435687530e5109960098bb5004a0cec1b78ac5001243d45d3803d058a019c35a87271a860ac419a912a802716c400941758bea1c6a012c0251759039e1928c0e819b0cb4766831280cf107469b4025804a190c5df4025804a164414a80250bee00242ca859717822ed419589bc804b0dbc562802500d22ea4161882706de) (ReplayFast.packedGroup 6 0x19456f82b102fa0a44070905515c508f611e8ae28f7b1e643de47a58f3209a43e984370f7609a43d247d38f3209a43dd826902be318a3ccc5ef0f311f4636084f68f9f1984272c4e509c600d23dec2690f770144148856515c517ae0288ee501b643d413485eb0f6716ac2da8ae28bd717ac1cf87b28bd72ab40288ee501b643d413485eb05211ece0288ee501b643d413485b715c51e962258c6f0c911e8e13488a305211e8604980951acd1e660288f908f2f019c25890488f23015414842d984c60c7c16c478b81ba03642a447898aea0b8c303478785ca0c422f5c5eb11451e060f484e50279000618d80ff000226e2165c0ff05963c1c80a47659c76390c346475f803241323adc75b11f6173c47c475b8ba6177449a4025804a021a39dcdd114ba34c2398c3b710161da220cc4191fa600fc63546e38bde1b8a394c6590cba170a393cbf913aa184455b47258c2a184c49d4715864e172a389c3591f1d1c46167839a8347068c12a470f82221b2a383c707140a17844a743e38bb6184c1f142d78a720b5a386c4b108c91c1e2eb8a628c531e243c387390fd618a237dc1f700051bbe18d810718b20afc78346e38dc6161a0b0c03100420582371d0550dbf0a242c742d7839e0b5a314c62907311b7612289108da30e4c19946cf839a41b2366ce1d1c4a2ff45cb84751689140e306868289af135c29b85028d93183421f46c1829a055401a41f1842e07c235fc2351ac50c3e24f830e8d6b08a412c46a9892e2f72300c02f0c0117ee32d85fa8d430afc875469d893246022ddc4290b7510ce284843282f3124c0bc46958226274a003c1b5000d18e6112863884cb08941324693812e3dca329c0f51629193601c8c008c9707d4445406980d224ba085c209021505a621b81688c4b12bc4a1460386b232aa300c01d19a917ee27185fa868301841a043df86ae0f7a2f2c5db1309178e1ea84f88b77129c7a145b18a7629ba2d7c0571d7116b610e8b568b4f0acc1588361062e1cca2ccc5271ced162e19886012089157e20b8be08a4b195c56841d58caa19740ea451d82ae053c40243e38cc61d2434187990c960f8a282c6f50f1e1e443cb87c5189a0f8a0fecb9d03f913661e18f3720b907f65158a41053a136452081fd1455136612488cb048a245451584d90dfe281a26cc53b09b228e46148a4089b3091448a82491196136451084db82a61be400b44d99456290427481fd8a7607f2267c4bb180d130632d9080892328742c3865b0ad613e482b8ca6891f10bc3f8416d82da123a14ecf2f1c7d07f65108a2b09a219bc43688710d0a07f43e187c10f96092412287750e561df43c990951d2a141428184db0a9a01241e581450da21d4c36b869306f61f4414e835106cd123e1a786a888ff13743f3447d848a3092219c15509ed09ee155827a8857206c3d98e36880f314432444018eea425215bc2b71c6a0e9a1fec21b15710fe630b87ac87db159c840801687c3024c389435f86be0f5a1c7c49718650cce1c1838506660ffa1c5cca118aa064c59642b786660ada1b9c6710d050dbe24984c08047008c32d907282e3018c0b8400d801a170a1a2c28d1e9e0a4219acfa30c150c9621083248657124c32641f1832a07c20b1c4dd08be058c27c42d79d7e1f9439a87830a3a0e6215dc2bb05ae25b2193c3d708110c9623d857b14c90b5e4bb82bb07c2258a15dc82b12ed05064898a1f0282232215ac5ef0b110a9e164857b00f23b8c1f642a5894a1192151c20f00a60832150c05700aa084214fcf8d0cce0e9a14bc12d03d90a560298a9a8217042c105c053017d07561eb840c835714e45b841838aea008a0b8cbe109421a820b7c04501ee07dc35f81d282d306d445041498c261834543411d9822050c732916481cb189c44040d78c563f42068c05700a2071a067c09d095e436a064c53b154502de1aa8382811303f487e407b8cae197c1c14077910e0e0a039cb6b198101be0ee83ad0612082a035d0650df62364437406785ca182a011c45f0c15004e71c84f880231214245810f0179003e05b848a801b197432a838080170cdc86f400982060fe2003c04f1fdd00160828fec8007000c1b0806e8007002c5d480e517420dbc5628009174a064c001801301e6003c0028bad023a0c7418c800717822eac5d88bb5127209c420f8b81001a1ab47b58ba2800b002c5d4800301ca2e840098bb1000a2eac6f08ba704d205c2002cbb100162ea400280e517420dbc5628009174a064c00980f3001e09c40068ba31eba00dc01e8ba7060a0a2a006d0e71832427a005c009174a004c00180d719922ee406e8432800b000c00980dd01b603540028ba906360c8c68883fc800b2ec400180d1000900260018013022e2eb45d8831917560c745e0831b175203440728ba106de2b140038bb500121ab46c084ff02922ef2004c013022e2eb40038bb500062ec418d8ba91a7e35e2003c00317620c645d5831d17820c6c5d48d0f1c91000e00980031abe000c1b780070026022408e4007800e000c00980db0012046c5678b211771001e0018077176a033c0728ba1002603cc06e80db01aa0dbc56283611b8a2ea4003849709222f045db83d30016045c5d28193002234447df8bbe8017000c1b08dc51752001c25d801306de26fc08e400781ca2e84009836f158a))) (q (q (ReplayFast.packedGroup 6 0xaee33e85cd0b8215b415d857d09860bea2bed05d0f9a1d142e6857c85f719f42e685c10ada0aec2858d9909aa0d2c1b582ab055a17dc26480f10c8e0bec3c8879917091e46186879106211e66264856d00320ea40f185530172201217dc56d0a160a343f78d0b1baa246c2bd8b0d05f6379c29d89c48577142c6ea82bb0bba17845388a790f3224a2366d05d0f9a1d142e685119f8215f21a5c18d0cfa17dc2e685c50e52170c1c48e790cb615bc0be81a7064e3f04295880501de0374324834b05ea2dbc6ea891b084a01542d886cc89ab27642e683930a2224543c684d50cfa36641bb837918ba235c1eb891c91af0e4c6e4905d0f9a1d146d984ff1d66235a48ece791f82121226ac67d0b8a1ca473c83d7064e3f041c080dd0c9230f426a478d84aa330445285dd0bc21e32431c86303f9246e6ea8b6f21fe342a48ac3931b4e0aec2ee85e114051e663cc860f14c924464a285dd1405243616887ac91ff19ac29c892491f716bc27c48d791ae176c47448f98c5a10142e248db848a243246ac4a7064d232e11a80f08d4f19bc88b85790d4d228e32f90570fbd223e0ff83bb17ee08d40e4852d00fe1392444c14f0025220630c8a8c853b14ec14e45ff9e5629c226cc53915e226b21ccc4d9073217fc82e86e5111e1f043e688810e8a3ab448e439989b217fc33886850f9a1d14444818d111e3ab41cc488f9796246a444c3b711a917fe2ff89188d33118c30244d99112136434c45b18a7216c234ccbfb14b513660f9885b07330d3c71d8b4b0eca13641b487c30f9a128c39a87451c6e0e641e083190d31222e05d820e91132fec52148819c823c7475a85351e520734403469982061a621dcc32d077118c6318914f095a404a2e5c5cb20250bc687c82f090e7319c1c4487189660c9a437c5d714ed21b62898cc090cf315c5ac8d9b1b2e30846c9803b162d215e06d8e68909b213442b847508e22f9242bcda308f62fa2426cbeb1b7611dc6d241ad835a0842424c51309f520ae3ef83848f4f221c3d347158cb6197c38a417b844204840bd4829845a2132032c85700c91f3e42b87ce89cb215c27247d190ae1f422d7c8570b5d1b0642b86c08dc7215c371473190ae1cc228ec8570a39124642b8490866b215c19a40cf90ae033a402c8571009035e42b80d6904f215c781407190ae01c2005c8570015004e42b8012904b215c64a481f90ae32ca405c85719211ff642b90548ff7215c4ee47f190ae27b22c0c8570b011fae42b8c2c8163215c05847e390ae31223efc85717351f7642b880a8fb7215c47f47d390ae2c923dec8571ee91eee42b902a8f67215c73940f190ae03c201ac85700691ebe42b8e388f4b14dc14e47a38a5e138c67245cb9cf2172a3d0c61510911e66309860d14cd1e3612488da85b702ec3bb8211088e0b6a37dc6150c1a26ca234c56d08d11a8e05d831285cf17742e789648343215c83981e720d2117c74e84c90342035c17386088d2b215c83981e920d2117c1d183350c1239cc26485df815a12222cfc2e50b3e019a2ecc85709ca2a4c01a45d390ae3e8a0d6c1ad042517461d181ee84b70aac12d45bf995206122dec3cb07d1151e64b8d070a96340a273cadd03f62b1a239c0c300e9112e307843e875f464432d9068874b0b9483783ab0cba0d5411a872320910e7e26e8e3c864b19841d28b4c837306e416841d183a20c9455a85df14f90c962ec85d314f507464b389890ba226320dcc6050c160cc45a641a1898613242a340b78ad609a42c4407d88ea1ed2001c40901ba398404384b301da03bc001807d0d46000c730840901de037407684b3073e01f42de8649010e013c01b801d161a1a54012818d0b7a39e41558649081212cc07680dd01de3044548852f04ae203c189861f22be0e541aa837908a2139c27480b7183a2d9c0d08123028e0e1c0e841a1875e1bec60440b7890e2f0c6418c7f19160c94642407d8b7a0e7c3248087009e007434a82ab161a009473c8c110b7e2a4403e81ed209a142c2438da717da372c6e183251a0901f6324821306960684189861f074602da032c0990ff5000e69d801f0f1a1e6432f8d3b003e1ebc03e8b0d0b7a0e7c01282ad0006050c1d3861f06963f0432440039a76007c1b087af037e069c0dc81b30b7a01945868025073e2a4417a83150c8e12342258473000625742bd8a030842378a001c00318820c9461847999a76007c228836b0f1b0abc077840880cb1fbc73c9012804b01441348065010e036c87a8025073e1eea2f5c417103d169e7008e13082a389a012c05104d2019404380db21ea1ecc012444b98e633a45ff901918890c3e7088e25083638aa11ec47b008a10541e5837b18ca0faa012c05100ca021c06d90f504d200943d1805100ca021c06d90f504d23d8a0fbc22109fe37bc187417399862fbc0fb8c8880cb17ac0b2826900a21ef456f82b102be036c7728065200a06fc11e406584d21ef4637910115be014415880db1dca0a44442818d01de03841b0815f089617ac0b280650f3208f47368ae30ad241544e6811f1bd610f4158831701de03ac0af9101098e33942a487a10f1a379c11084a30b4e05cc370875d0f4a040c6c2855f1afd1e9666e855f19a51e366c68e2b19d2384c27f84a302061e320bdc4ff02f517ae13485eb0f321e943dd826900a2) (ReplayFast.packedGroup 6 0x1a400685090bee1734044863b010205fc0c2843c8103000c034800d011218ec316862f0a1217dc2e680f1010211120c2c40317a6310c32f84330fbd06062e0840303d50226006800300d2142433e85f70b9a0604001800d00d2022415585090bee100c3cc418183ee170202cc2ab055a100c20285b70d821ef43498d6f00b207aa044c67d0bee17342e187290cb60e24219817d100901de782844080e73ea4246400d91022764001839300d219f42fb85cd001a03bc07684c5080a18c41b58ccb0f3600641dd8383030a00740958012801b19ac2e6800d0b8d013e14d88e6801b003400180690726013c1bc82ad0cfa0d842fb85cd08a20854113822d100e01dc2e08073086e21a462f8b631b5232246618845011101ce40381811e0a01cc4738dc88303196c27b410d8cb601ee28e84f880ef10b4214807311ce317c5b18da919120224661404f8cfa17dc2e68a950b861ca432d8571070a221c11881850256013c3248f3d0f7a2722027cb8309ed003600180690cd60e4c33e86630bee173400682ab032e192403b8ccb0b820e0c32d856d0ade221c67686851f361f0c48687bd030200d4220804f09f101de2fb867d000601a42e68393001a065c324833b055619ac20185b70546095408687090d0a1f0c39a807702860b9416785bf070608dc1a681cd073a144445e4077800601a42fb82ab080616dc0f5867d07260a8c03b8b850b7e01ec27c87d700a60c4a2dfc66b00d2221c40386e511ce14461248c7a83d71ebc40f41b9888a013c27d410d8bee19f400180690726173400682ab032e100c2db82a3055a192433580f10f7a16fc1c1807b06aa07ac5a68807217a04340dc91168547228c33083830f5e221c2df82250545065e2e6839300d219f425d851119960e0c4438807032d1446001839308523662006c67d001901a64ec806888a3131426580f080d301a42be43658a221922034c069000611441b2837906da0aac156867d0bee173426384c509960d04352856d0c4e193c08e46a583fe12ec2fb85cd151a065c30c83db0c9f223c21485c08b8f0e04324436586ca15f22dac6a50d090436324810d091914a62e38aa086d718b420284b886cb000c034866b0d0a1f2c3c984c7098a114415685f7099603c40bf867d097616d40cb82ab0b9a193c2b68627182217042148d9906d619842948365046d193e5c2866b0d0a1f343a287e907820b4419d8790832f19ac0cb86038a7624920cbc8ff124a065c2e3c5dd12f516d600184c508a20ab42fb84cb01e212ec1aa85b503ce0ea22dac66b10d22492228c4510afb173427a85118cd60e0634287cd0e8a3af20d3c381034e0e2227ac8810c9113560de81a50709114644085cd0cfa2a5400184c70b86171432d8ccd0a560f5e43486e480b30a3402c4069800619f42e68069098a18b420288f90b82143c26a406988a2143c034836b0af901a6287845100d2000c27a85cd09aa35ec33e83d689eb11441568069000619f42fb84cb1af603c41198cd088a301a46bd85490466193a034c0030cfa17342878069098a18b420288f909aa1702034c0690a1e000c33e85cd0726114427a8a9488a3143c1c980690006114427ac5cd09ea2f4c21e44f58b9a370c6e485f70c9236643e9854b198113562db843c88a3143c1c980691b86372433e85cd08a2170c301862f18720d542a58cc117ee0dfc112892688a3372433e865b0cba15bc1c2888719da14cc434434187621352034c0030996131c287867d0b9a0e4c1a0856d0286189c6088a95023a01a42e08d591b4e11442be8b610cfa085415683610cc239346438d9906f22fdc62e8cc100e60226092808888a30d540f383b307510d0628783931b92000c26584c7082619f42fb8451068213d415680f10a2215f61bb8d988a23143c1c98dc90cc239343d1886889eb132c26384130cfa16442fb85cd0b86034c696862f0c7e10b466680f11aea2d844e08dbd042a03fc18d849b1a910d062c8865d0ade33946de849b06822e142db85b51ab636cc6e683210bea225459343418cfa16441c083851a5a221c1188fa7190e3cf482d8dcd043e35d41a08d5a88a319f422882ad00ee13561d980f088a30d541c0838507623faa17dcfa90881000e440800283ef15c42884003800617340fb865f0e52332c1bb836b1cf20bec259834b8a821524193c22f0a610bee826834b1b3507de001867d0bee173417d81f705561144289832709661352193c5cd0cfa07dc155832688a317342fb84510d9a12cc2be44518bee17341c9878d08a221c42e044518cb6147427a42fb800619f42fb85cd08a20bec15584d51cf241342e343278bee0c9c26ac5c10cb615bc26a42fba0ba1f343a2867d05f51e6636084fa8d9b17dc2e685110b82102426f84f288a3000c289845121120d2a2e3c34b0dc915f62e085118cb615bc3e844d58d8213e2228c3930a2637221ebc393070608cc2df40039102000a0a8c15116e90d2e2d885db032d0aee244852b015a139203bc35500ee0ea2001c9d9000507de2e285c30966171a001c50b09aa063433e859106c2173482e87cd0e8a0aec37282fb055a0ddc1bc836d18ba000c6d984ff03ee17842ed897c800739e41eb832708a2000c06e80ed038e07241dd8e7115f6095a17dc5c50b8615bc28842bb8a16135433e8d9906960dac15d83d70d99)) (q (ReplayFast.packedGroup 6 0x1fc01385cd07062a3430c8433067619245c1832d061a09a43c84433800619dc2da439d91b21da21c2cccb0b8a0cb4564438180061a143e08e41070a175c2e7838112a90e1651b85dd129d0e0e001869085ab07f44f989970fe6278a151c5cf11d107260e4824511ed09e62fb9081010e196c03987fc819314e4064407f870601fc100838500060e74335802705aa1a143f482790f820a8c720838084f313144e784bb0fd2130449288ff0a6a14ac13c4385870601fc01385cd098e163c5358a9d21010e0e01380030b9a0e1421943818d1a069e30d81fc80ff0e74335807f073a009c00185cd098e069c1c043138b9e17740e48b9f12ad01fe3f484430bae01fc4b8861712810a8e18982a285ab0e7400185cd0fd20e0c16a85d70626293a0d3c48d034e163a16ac66305aa25647628936834f01540d34443862601fc547439d873a33c4219c2d10fd1101e3248ecd0b890e7600185cd004e44541c2c4c707030e0c1c087e8870738ec3e68745105a1d921c0c381134a18344d343818c22185452c41b3898e3e6c84481b28627185c30789d685472a3c1518a4e804f009c38342a393760a8c52f42d59316255c49f82a312b501fe331868500fe1f0a0e3c1c70619009e16a8381004e0e0c18985f70b9a077c0438a1d01610c4e189891087070c4c0018398804f009c2e68c2e804f173400182d50626009c33891170d0a1f0472085ff0c1a07f2013c399148e292448c860d048a009c29a85390ebe29121c0ccf106260e0400183990402198c1c185dd191e23ca1c1cc8f123d0e0637d89af0c2229e2189ccf106250de6434919286ef1fec188834707790dd62428b3b0a820062189c5db06250dae36e8b9e85ab33c416a436583fa18444ca42d5800619dc16a83650d0a1f0472085fe86cb0b54189c5e112990b562ee85db12be176c3538a0085470b5466d428380aa015c10941ef8fd6084a0e2c5570b0d06ce745843c8283262c4b78983158625e2043c01d19ae173450e85f70b0e196c32a88fa80ff1eb464d8611127501ce0a784f88007000c2e68fdf00fe000c04380730bee0d9437180310c020f5a03fc2a3010e000c03f81412102196c32a81b3062613e20d9c5cd0ef61b420a0c07f0546143c0e240b78a12050203fc2a30006021c05b81ef0cd601fc07790f501ba01cc55e80ed0b9a17dc3bd85870cb619542b481b305061b8c0be813d07120eec1d1838106210a0e262880f050619241a6cb1f088101fe1518003010e02dc0f784c50b9a161c2b4834d00fe0a24220880f163e19220f7ccd7000506de0fe860f141502de04385f700060dac371817d006200742e682a300e61dec2c38fdf0b1e196c32a80b708ce06cc09e81b70712199c11681ef0f7a2f341a041b786ea06dc06d80be83df08b40f78eaf0a5506de88090fb062106ce0db81b308850d96335836486db283430b899686d7173400180870cd601cc7ef83658502445a1a6c5f70b9a02dc0be87fc8667183c0fe41a7817a3c544cf4073834e420432a865b0b9a131c88a877b0da20ccc287807308890cce2fb85cd0ff2124418941a7a102195432d85cd1fbe131c2c791150ef60ccc222843d004a069c141848d0616192425a86668667420426385cd0b1e44542fb8333016e06fc5e28aa509090cce840856b0ad2131c88a817d035200d45e28055154a121a0d1c24518d1021e04382a30006005c335868503461f2c3c983330bae29cc0948920866723cc0948960862704ac0ac805719ad068e33585e10baa068c301897e838f2af418841a38bc2175425f896e8283173450e85f70b0e196c2b587d0816f197405b4087810e068c1518003002e0e4c2e68003038e0502173cb61184e065466041c7a0ee13ca05bc655016d07161c9814184aa05746138cc10282175c45241a3810e144a068c1c70e1e071205bc385016e0e0a043c2a3000617342c381d50caa197432d82e70a16005c2fb80d10ffa05f419981a30626021c08489e0834741743e587930366099c5008907025314ec28d40d18546000c2e6858703aa196c7ef858f05ce142c335818d002e015c02a80510512099c0688313034605fc0948a2f0a8104a6285834d0b62319c5cb8dff17fa24940948b12869b14ac29680190f610c4e82e87cd0e8a242c0e140d180a2015c2fb85cd01a2072c0bf885704ae3a940af899e85cf17dc2e682c9943a1fe42c382ad8ad61b020afc4c9098603c205bc0b702bd0a8e6788002846f03740768256832f184c3d640278cc61eb42a880270fca12ec19d8406800719ac00186190ef1000e2e6800306c9061634287cb0f2606140cb82490aa906160e4855481132494044853b0309022629d8088839309143ad40038cd6000c04084c7097606ac0e481f78b9e1774309896e8393180c0c241ab835624a40c241ab925202220cbc8b70bae23ba0c2c97d0bae2aa20c0ca8b0bae25b2044c5cf155d02062f282e70bca21bc4b1406996b20b246804059835622d2006c4dd0cc1000e0018069001a020444085090cfa17dc2e6805902fe089c04481f70372096c0c040898a1219f42fb85cd01120ddc1b681c9038a358403f814d100a1702044c5090bee173404440598a1206142fb85cd08a219240cb80590879065e2e685f70a120614228864911f235bc22241858cfa17dc2e682ad011307dc2e140818006) (ReplayFast.packedGroup 6 0x184362846f08f611d46668dd280b30164317800300fe000401b83b7004e44541c68d011b2e164431e82f51ada075c2228107058e348c12e81ca80b3000c03f85cd000200dc1db8025004e44541c68d010c920d240278059036614246c88ee50af601a442d88b680b3000c03f85cd000200dc1db838d004e365c6cf84970c920d242c885f703ca022405f87bd1a462f8c10a8323057a097c04780fb1e11013e1a38d9f1a0244542e6801f009e3cd430f8d950b8a02e4666403780fe009c00185f70b9a016401b8ecd11f20e140ac8728806f016431e803682b318f402c403780fe01641a385cd0002009c001810d006e3e6c1ba81f6806f00042e6807f0006009402c8347021a0d241c680270bee079404487bd0b8a2b2446c8ccd060e0b843af803702b21ebc1c181e305861f4c7f580e71dca05ce4348844806f104c01b81b90a1210c412a8aed114a32f465f8b0b182632e202cc07f00020094013911500061734324862f03ae05cc02c81b31f36142400c87d70a4613e202ccae50b9a192430c80030bee01640ac834500660b8455e84ef0ff501665728003071a17340dc805100ae286c28489c100b105ce001807f00021734324862f03ae18b4012838d004e17dc18a830d17be0b840b98f9b016602e41ce80f082e718642fb85cd02e605643d7835d0b660b0c17d41739012000c1c685cd003a06e4029850920fa016633b8255114a061c14d8058821b197c32c91490e510006013807f004a000c2fb85cd0002043488a86470c7605cc0eb832d05521e420b9cb830dee170a000c6470001013e00f82f31e6a36446ab8d230af617d415e89868003000c027807f076e009c88a838d098e132c2c884130b9a00040b9429585823a12000cabd1ada0bd40e38345065a01444e0800082e7000c027807f076e009c1c68d6d098e132c2c884131a020b1c0b941cb86363a120b9cd6d05ea071c18a832d101200060008d22809f009c26284cb004a01fc88a804f0c8e18ec0b984f505220d147498269040e2e0c27d41738c76191c2fb810d061a0c5416e82e1016a05cc228404f80fe009c0128003071a191c26284cb098e44542fb85cd038e0cb416e82e103962b94148805100ae286c4e0804e839717dc26584c7038e0cb4262831517be0a5405f880920fa0074027c5410396229412a8187009e330a0e5c50918ee072a1cec01906ea1f7446c41598f5e0b0c0ac80128587142427941738bee173405887af08060f746658b1a81cf239c0b98dbf115222ac22488ac804b009401380e7090201fa0fbc0190b320e720c0c1f70302183c4c385d7156509ce00183b71a460b046b64025804a15f20ecc32d055e09cc56441d7865a0abc134830c82eb17dc56481d9060e10cc3e9820e8113173432485f700fe1ef41a3859105ea000c19682af04e600cc12e8ac908ce0edc6cb8d951b3e355c24b8174804b18ec2e6807f004a077c001802701ce17dc3718031098a119c1c68cf105660074265841301120d1c3de858f1e720c140eb8ee50822143c6d98dbd16c237346968d5b079e0b0c378414186ba0e12044c5cd00fe00940ef8003004e039c2fb86e3006218042628cf10566132c66b808900060edc1c680270b9a1a4421484371382302c0a04089806200741c181dd06ba1cc41d682270612083a012c025097619ac04440258c8e009c03f80e711020092222cbf30f2100060008b5886f339041bc40258b9a000c1c68445004a0bd427b83b71ada2d646cf831d0596364227bc5cd004a131426582f50bee13d41a2829106120d6c1348ac9170603c46ba8b611b4e0c5c16544f5803e0a84141879113e20192222c2f500061734186832d170611142e24025885a00942e240e781ce01fc01384cb0b9a0d2427a44bf898a1eac24240e781ce000c01384c5046e03bc07683bd072b000c1c686e5196e152c6cb438190d2146a0f2c4c501de18b447c8649055e2e4c066415d83ce0574297865f11b105760f3853081cf01fc01380030bee039c1c086e3003a0e44772815d03ca0e0c1ae8f6f0f02143c28a88e70dc907961c08cf103c90e0607380030722143c12a8cc1114a17741c043858f7a0c14564438182ba44bc61340e7800619dc03f80270bee039c371838103ca0e0c6bd80030bee009c03f86850f8239041c686e3006210442e681df05662a343478ceb019216542c98d26870700c400e87fb0fb60b740f180f083cb000c33b85cd004e01fc34287c11c820e341db85f70dc600c420881df05660074546868f1816186429a80c909ca079432484c719ca14aa0f2c5f70dc600742e681df09ca00c41a387bd0706079423385328707131c2c78f3909190e0667880e7800619dc1c0802700fe17dc2e6838301ce1ef4078862f05ba19241868311098e2af2073c02700fe0e0c00186770d0a1f04720838d01ce20f417a85cd070a19241ca8445885a37346ba8da716c20c741654395870a10a432440e78706063431e80e7072a000c1c68d99045a08c41138bfb190e317466082451645039e1c18003004e17341c284290862039a221c0190a5d10ce2fb85cd08661ca41d440e78706039c6bd822d0dca2fec00c85390a5e14a2073c0270b9a000c1c284030bee039c219c32d18363cd2073c5cd01d6000c1c6872911b22b241d48d9101ce01942a38aed0af625321c1c003071a)))) (q (q (q (ReplayFast.packedGroup 6 0x2054296427389ce217a0c5c18b04e610842118b9884e72e442128e2684bf189c60883b90285096e313846883ef02046e541d583aa2cb20f2c1e50b2a165c6dc41e59a4e164c69941d9828622142f841d59a4e107469541d196fa0f445c441b98c0e182404e85d2831738046fc842716f5062670d8e070bea35920b2cdb91a66165c6e84161a15a201440f413f848a0004899404b809607f2093c3e70b3a16340a681550ff9012e09f8127009600040eb8c99120904fe02580010cc63cb43e187ad0c1a279a093c001009610fc30789de81a319dc340404b809607f2037d107027e0b6a030cb0d1659016e3718016809707440c581890096016c00083730c22265c678812680b7420426381590ad63bd4246404b831211bc03781d1031619c400086810f961e4c3e0877d0f861dd403082f50372142c1c68dcb0bd2369c0258adf1a5a016c09f80d102ca05840ea8913145228141228507082a15520eac299179623c20b0c9490532287a02dc50b184e05842068db300b62e7c84a88da80b728644ff83f7143d012e68285e90aee16346d3865b0caa075402589db1b6634b41e5825f050a1bf43808ee70ea20fac20a8dc30c6e19146e68d750572016a0dcc2f50ce2000434087cd0e8a1f04030818d0cc617bc88a9081098e05641c685571b56371c56f8dcb1a6206e461581d909d61a7c1b183c118c21bbc0d48b6483b325245a08a1e837306340da8b650dde0f020c4c1d1031600040c481d90a160e346e585e9089606e20c4c001031107660c585ef0002077c678838d05660dcc30789471682284a037c18b00de075e0eb8016824f19c400086810f821df43e4879f0c220d944ce81271321075e84084c702b215ac5359189051501be0c5806f002d06e633886810f821df43e4879f141628344fe8127142501be0c581d103ae19c400086810f961e4c3e187750cc617bc1b9860f0502282c4288a0d141e425437181b90a9e04fc1a782390b1e01bc4f741d7819a005c00083730c1e0a0442886e283a3062c000806109b6074433886810f961e4c3e186f30702137483e813f0a361b3c5ca41d18ce220fc34041cb9e5624b20e4c15306fa1b041ad82e1038b0eb45648296837313440e287b880c307f4030885b1175061e3e2818680c301840dc82550722061443641b9831617bc0308001072209540c28cc483130a041b94061800219c434087c30e6a062c0dc82010392072c0308201000219c434087c30e6a0e440e882d50a2606220e8c7ed000217bc88a8d5d15be2d0451e41c98392062a0e5cb5f116106e60c58853000206e41c880170bde00da0e4c159002d06e600b85ef02b21b8c0ef82891111062e0c580010ce21a040d9c7c11c823cac513419b858a26e20c4c39109da06248508f3103363fe20d5c0010d91062e00086710a05049e26886710aba049c1fb85a306c6141a0c4c4ed03123cc411282e6830f198c3a44185848a2e32014c0290705020604081d0830319d426b41758bb614120b9c0fd065505662f7858e828315c412d4107845a1742073c1190d6903360188600817f0174775403d807a0a9a05bc1250dd902be18e838e80df0d74037400584360012044c3191a39021e43c880a80ff21e45444077857e28ca034c8791049018645c87f31179016632b8714809f000421f40378a1e372a013c56f0806138c602402586164272000c027004a00dc13c80010b9a013c0308058809f00040138025006e09e42638058806f000401280270b9a00dc027806183663e6c284848d154a0bea027c003000201fc2e68037004a009c2fb80610dc6287405b858f003a095402783471e7201a41db839480d30c1400e814101da0dda027ca1d0c924534772834c806f191c0348027098e132c001838d009e2af40008adf004a01fc17a841304e601dc05b828904aa22947728cad17922c2c6508cb9008a00da03bc663030207247b240698c8e01fc01384c70996000c1c6804f157a131401285f7038e0b8416e845100d21b8c84080b7010e078c1ed89f904aa3b9400985411e6205cc0734069804e131c030c00100b306040d5404f8c8e000433580270996131c25d802500fe173418a820b0b1e13ec2848184806f0c6c4dc400180fe000401391150b22000c1c680370c5e013c1db80be809f00dc30c802500fe009c88a804f000618f402c829100c23a4c116872280c30d141488309152d016633b8a1b0d0a0de43e04037809e00dc03f800100060e340138059076e0182027c025006e01fc0008003071a009c88a859100ee0edc083800300fe00040138025006e01dc1db838d1a02104c6cf804f1a460af454f857b1b21013e001807f0b9a00040138025006e01dc1db838d1b2e367c24b8649009e0d241a3859105ea0cb415780cd0d46355c017803304ba15c4044871b01da10142fa818b0b82365432b846b0d0e1f9c2968ee5227a01a443340778b9a17dc02c862d0c5e18f43df830d016a02bc17080f101621ebc20184f90fce01da02cc5cd0bee19241a3810d00b223e42e287bd080605d202cc1d9065a0abc1de8a96806f01fc0008003071a009c88a8591006e0edc02c8061020f18bc05fc63d1b2e0bd46b681d7088a041c691825d06360a52030cd970b9a104c2fb8649080e367c1a383491e720c147668405092e03c45f18d571a46085404780fb0642) (ReplayFast.packedGroup 6 0x41f2007c00f0cb6093c03d400f801e030426386aa818315dc006918910c610fa007c00d0aee197c0078a6b199e03243d782ab01a63e6c06040d3969e3df2060ca6b199e1ebc61e820105de0a3413d400f89be197c00684c711aa130c236800f01820f9c3d740c181921e6c155863701a500362b681431962097c33e814105d20d54330800d0f5e03041de84c714d503060a1814105d215b4658825f0cfa0d5433087af02ae0b940068c110c4e39e42e0864114d613ec2a08513018210fc2bb82a70c2a0d940d7414184be30440a081ad07b2118c1de86aa835b050433e856d196206b4451800d077906b62b68cb105ae19f42b68cb10c4e13740f581ac828315b465886271822050c8c8845d028207ac58182d70bda0caa16bd05706b507ae2b6878903d50506608845d0ada189c8c88cb105ae05040f5c14b03d5097e1e881430c4e097c19680c9152a1ca41a2865708fe01ac1c883b71b390f462f6862702860cb4355832b8cae0caa1dec5ed023a19f41a240779c5a38746a58e111b162e5c24e859b00ed0ee614683b921060ed21dcc2010fd90ed600b828c80cf41bc32e8066860b15b4303830505190eb62d490d686df10541b743a18e8e1fd21cec6d70ea613fc24f8b070525062e0c588d504cd0e56213841b16d10afe32b82be871f349c24f8d2e8707000c76541d185c209ea0d7c1d1035d0e060ef86df006907460e8841d084637ca1b9c65b178e1eba05ec0bd00aa163a156c5ef21021be450e82ac85530aa464e4127824e04a21a7c56723210c4e02881a910550a760af848c832f19940cb41cf8a720a740e7862885af19f40a18b0315290b361f288b8858b1c7c23541db83b61a3a15fc65b0cbe30e2121c887069e090a12dce7909150936268853b1d7500a61a080288487137413c41d9859a08020b0c35502c106b612d8c1082a30b8c191414b816a06b2068c0eb01da18ca064c04b02c6032405d80d10f0e0d1c31e82bf0cba4122068c3b706e6131c1cc85db0c820542064c04b0aee0dcc26380c90b9a097c04040c982c6012c1b984c709920344166881d09760764323863b01920e440458b651aee0e442bb828d1a120b1447f894a819315cc16684c90986131c1c0824d0296090c205865b0cba1aac312850b1c5e384c7158d4d0b3603220ecc64106e503461b984c70732176c06883b702a30e346ce40d186e6131c2bb81630096130c31b85f103b20cb406880590d5503461b98637009615dc26385f10ada46441cc85db01a1052e302860913e21fac0a581510ba50936189824d05ad03461b984c7073203443e187750b920e3a1b9c37302c6012c16683d6870315b40a1862718220c4c4f884590fd50dce1c6804b1d3a0edc2a088691b350da616f9120859b41d432d82cc862705440a583128647272c1b4414b83ba052c10643138ae6181c174803485af181c30289f106450b3622f91911652057416642c180662e3a14ec1cf155509d676582c11571090e159910104ea181a0b1c2d702c6173402583730626189c2b680e52322090c263864906760a7443491708487012c0b185cf0bb617cc4c889071086211c30a824286270c4c0b142d786e6058c14e8c470096176c1cc839d0b9e173426382d70c4e1924434833b22e10b5e51882d713ed058e0b18c9915722fec29c892a82c70e0c1b9804b0702058c0258373072a0e762638e9c872b0dcc025838307021d9a15fc2e5057d0e3e4ca83b513310e1664c88fc870719ac34087cd0e8a0e0c75688fc8707185421f4381995e0dde22f80670b3e196c34a437386ee0dca044c12901120de65fd8a2686d72fec529433d86d6279a044c33d0112000c79687cd0e8a3ab448443758c2610fa19ec33d01110d6e2b6881e867b184c11dc003087d02261ba838d06ee1774025866b1e5a10fc3e187c10f9a0d6c39a8e410e561d144ef8eb50d1a0f041e18909109e212c251833b06860cf411d85430f2a27bc1db87211c6e206c0448d0086ef184c1ba85dd087d0dd61ba8bfb12d50dd630983750cc6323a1bac92911e90dce5fd8a0c853b2414122829d13c5090e3318f651cbe08ec1218bd11e2e0c74251910886670ccc508427b8ae209ea0f7c7a903dd0aee06a82ba82e3105c0b84369a226176201ec425007905be10b816e86cb184c1b1c539136d0d76033879708c9096e73c825a86b71854309899286af118400c434990d23afa01bc393006d04a60ac801702510bc67958a0c825319ac1a486810f961e4c33d868305e207f4307812912110bc60fe860f141906b600e8157035909ee1ab827a85df19f43f782ef1caa0bc40778714818306d4060434f8466201a1a6c87307510ad615a80168693173456b8000868b189c0a18c11065a39942e243358ffa1f3a195c56d0b950c8e22c80f0804b0154012431b848a24ca185c5cd1fbe0002107c15f0c9107fe0ff8bf7041d0b9e1738cb0860f00d42318334837306e404d85d30d3200d217dc5590b410b9e32d83a085b70d3c1b442d5898e1232163c0eb05da2b22161ca7f14d2112453a42c18a6a18641d742bf874e2b241de42bd848a22ba15ccffd09090abe0f084e308c614c2060c0c10376084a154c819084e403c5c4429b8536169a153c7a114ca185c4d7429b8bd637e420d8df0852f2dcc6f2841d1bbd0a56397883b106d0a1629d8ab084f3)) (q (ReplayFast.packedGroup 6 0x17423d8045011e01646508f0f0d6219340899015168e010c60a805700a20354693819900ba3154696842f022202bc1d68d32822305ac50040d5982a0164650818d0796124c1fd85bd02f20fac33c84e902b60664200820318aa1e74640821d015e0bea028cc1500ba00c4095812d18aa34b4640821d015e34cc2478d270796124c1fd85bd02f20fac33c82fb08021e72021c059194206446968c550086349c217813504ca00c409b85a50819010e1e583eb0aee2b94132401597aa11ec0228111003600740288cef022e34c42bd80d5031e34645f3877300861af400a8882831f063c69384311a5903560c680d4831f11ec022805919420fc41e5823d07d634b40f2874b0b021d4c697817909fe04be1328c54822f0634009808b087634b2088c18d022103ce24b84951a6616046974059831a004c02c8b2d01e631540c78f59182904460098ee481e70164596818d002603cc6964109802603ce7f08f511a5e035421b80a881ab004c045405980da08e41c5805900da08e40ca40598462348a009c78b1a5e016465080130153152c69540598f1634bc02c80dd01b2036c3dd811717aa34640548c1501aa1bac07982f505f208fc68b8c81043e09dc17581f902463eca079c0d50d7a036406d80dd0f762f540098d2b2012349206ac0a9182a036406d80dd0f762f540888b2d00b2042435886530322315409a8d2c8153036406d80dd0f762f540888b2d0072016432c865f0212004c69580d5025e09fc054826d0b5e0f24148828b0aee0bd4692847b20121b0c1f540a981b2036c06e87bb17aa04445968039022e34640098d2b021203cc5a38cef0c9a0bf435786bb03a202a213fc1171a32036406d80dd0f762f540888b2d0212004c6958057168e33bc692864d05fa3d048044135826a099213dc54b1a5d09ce0e9812518a909c60f88c80847f016432e86590cbe036c17a82f9064a345a03ecf9d194101663c580131a56037406c80db1a5e12542a58ca11a5a04443dd8117165a2f5468c807d1a4e08fc138842f075a103c02c85a484e304240098d2b01e63d7c089423f81b2036c06e80131a5634bc2a58ca10f7607445ea407d81b2036c06e80131a5634bc2a58ca10f762f540e8807d1a52036406d80dd002634ac2a58ca10f762f540478111165a017408b8d19021208fc17a82fd05f233bc68b858b1a6614f4057423f81b2036c06e80131a56152c65087bb17aa04445968495021203cc38c87b480fb004c695854b1942045c68c80d901b603743dd8bd502222cb424a8109079e11d411f807d0d7a1ae478787471132097e29b844c847f004c6958475021203cc06d82f505fa0be46778d17208a17cc59541d188f63492089c6a10c99042669680131a56042469884211a49042611f8413075a34cc0098d2b092e08fc20980f301ba036473c8d251a521024211809508e200c40108b2d215e044c0849159194234645ea8c5503a20c7402f82191ded08fe0098d2b1a4e10546924211842e08646408b1118a907ae0d48c5483a31dcc4118cef182a06d474640138026046e31d8d3282331afc691401383a20464650821b021e2f5408a8b2d094603cc08d8d19063a34b4692805d16861ac480a8d31086a03640f5911d00262c7473c8d2920220bd476341eb965a32843298195831a0e2c0ca8f271829004e0478b2d00ba1b1c35d80391a322d1c6778013017d07463c58d2e837317bc00b41af817644920cdc1e105ca066a0d6cf2d22661f0c3e682390e6a1d1444583c1067607343889120833b000c55c4151850e0a2419a40b5862a0c3405a815083370e9457c419385ba0c420c0c1e9060d05fe00b85ef092105ee0e68aaa82c312a4465415781263f6a0a4c5170a8105064a9827f134104760b1895281a713fc63940c1851201a2058c289050e00d2050cadd04e6217c56380411f921d0a03dc07b210217bc2b4856719ca110203dccf1210e420c666407383263162013c063012a12643ab4013847e3e62007c77106dd003600685cd0bee0004001856d02863044313800f152a170413883d30026032408e401389ba415c0398034801f003400086270006050c334800f02ae053c064801303720b8c39291168027003400085cd000603241a2400f8cae13e2006c00d009619f4013907d0aee0034025800f004e01ec88680a1016203040e8801281830034007802700f602d406982108163003400780b101a60a82058c577001a0b04007807b0142443405880d31d250286006804b0182003c013807b0aee13ec886814b028213e4009865f01420aac26a820c82830304006800f004e012c2a0882902fe30fc069c1cd087e1834309814916122a1203dc57700f50306013800f001a012c1b084f920fa197c16288490a821e9c7968393082617b421f8dcf18c21f046158dc10c1a184c0a4817b0efa0604542407b85a210fa013c00d0096009c27984df02a6055c1c982bf0556214c3f14027829e055c006804b09e2009c1ef819d0a3a00d4778855a804f00340258157029e13c40138cbb02c1009e0a983930c5e13c42bb802700660b04179807b01b2328c793837f0b56367203dc15302ae3b9431e86ab082617b45b28dab1aba34246bb803f06320bdc0cd402789e2054c42981570a3a207a007c00d001e13744489057009601ec40f80270d5501ee00788910a3a) (ReplayFast.packedGroup 6 0x40c18e82cb02e202ba003c039000a004c00384830415001e0028007165a05a46964007800a190401e8bd5000a34940038057007e00f403680050072131c03d8ae480af00f4209800b0ca61ab40188d310ea601b40028039094a34944e08aed098e01ec31f84671a660c142af8aa51a4d001e036800700ae2b2c5764057800a349401e8007159600fe698841317aa33bc2bd84c70112179a01ccd25000a00f42098007002634a401c812b01062cb46968435033e34c401f815b00a6015c0398bd4807f3494009803901062cb401f8d29007a104c00581f300fa2f5432980f508ee3f9a03ec0391a5a04ac0cf8f511a5e34a4002803d0852349c24c84351a62004c0418b2d1a4a002c10482071942320429780fd0a32346c45a81e50c7e270201cc005007a00e421a8d2c8073315469480391a5901ce6778aed0af6300a01ccd25000a00f4209800b02d210a45968d27093201f401c889908322f543ac89c115da39fc0398f1480fb001401e84291a4e12640b48b2d1a62349427f8d2f095201f4052cd27001603f468d811903c90216596800b00f2194c4e08aed1e2a2f52039c207014900166968d2b007a002c03981b1036a067c6508b2d18aa0214693842f1a4a34c462c86ad0e8e152c69780cb000a3202065c4b30afe08bc6a28d28800b002c62c86ad0bee349c10c805d020a004c04880cb000a1e5469784971a661ecc69140cb80260c5c691854b1a5e12cc465408580e6067c62a81b1194234ac0da8b2d02e613fc6978493020a00f4209800b00262afc692803f18b20f2c68d86ad0d5e1adc36b877117b62f540428c81040e15fc242820a810b05cc27e850100ba02440928f210d2e0d442b087b90e5a0d9a039c0070a1d01660da8084807b17e4003c0071a59005647088e50b9e238a003c0151a5613a400984f11a4a0164284803d08de001c7ac8b2c800f001c0058101007e316435786b70e9a1dc42de83e907de349c1e483cd085e34a4698809d154a3d6c2bd8d3319de2ce42dc85ae80b301cc237805880e700546958d25000e13a400580cb036a01ca065c0151a56349400384e90016004c0428073965a00fc62c86af0e9a16f41f48d27079a39e46944007802610542118d27000e2cb201ec03d00161424461403d9a4a005469584e90016016420980731a4e0f2c06580e7165a00fc01e8c5881cf14240098f58819734940398d270a12004c23d847108f22f540858053041632840f982071902032c7728b2c8197085c0058abf18b21ab4373854b1a5e3d4c62a84fd1cb62d52039c5090826349427884e90016004c218842f165a34c4080803f18b217dc35686af0d6e1b9c3a6877100e611ec2388bd51a52042c029820b1cca0f4c6668aa5194207cc103814f0a2e0d6c64088071fca085c1394073801623941f78f5b0002173c699862711c5016669280151a5613a4005801300b2349c0038e79165a34a4211803f18b211c41e6803c80b3349400a8d2b09d2004c20a83cb0a26054c0cf81b1036a082c62a8ca1165a2f5401f807308f600f68ba86ae802b004c00a803d00b23ef463c8d2f209a34b40b4911d0b61016602c8d2c815f349c2168b2c80b300f4278850901ce02bc826403d802a002c00984a5099a34b40b48509086a10a403d8d311a4e00f41528ce5019601641218c5509fe34bc6bd8d22807b34b40b48b2d001613a469280150026129426684351a6210a469383cb007a33bc02b807b1f85039e005854111ce34ba057c3271ff902962d68c8080731dac329401588de005469681b10072328202cc8eb054623b201cc4e902d22cb46928039084a1904698403981fa00e401f800b00ea1abc3a685bd07d2349c1e48fc0807300fc0058413085201d469386af0e9a16f200ac4c711422cb40058d250c82191c69889c1084a22ca005cd2d00b232840c68255001607cc0578bd501e62cb401c80f500ba023c00a8d2b00b232840c681110c6e19146998d19063a044c05286b91e36039c10a8b871a5d044e17a82fd076a33ba088c0f3165a34c408884251a49044600581f300b2328400a8d2b015e0444089825b0b75044e69880f300b232840c685c503ca25944e08d391a4504460578bd501e62cb401c80f5002a34ac02c8ca10c7e12ac68c8f43022611bc7f3400b802a34ac02c8ca1002610d42148d310bee1314088800b1a4504b617a811785f20bf468b83b919dd04466928d271a62104c0f980af17aa03cc596803901ea01646508d330abe1d543ae86bb0d6e029408982f51a323fcc69140f3802a34ac0c68b011a5902be02c8ca1015e082460a80f3165a064462a8d2d002a18e469540f3802a34ac0c6915301ab10dc69640af80b232840c6801304a63bbc5968059194206341128c550322400c60a401580b232840c68255002a0164650818d0026082460a80af165a06445698c54815f3bbc00a40518fa6192200ac0151a4901164438c54808703ec38c80a6802b063400980150826108c0458b2c802b2f5402c8ca1031a005402180df0ac5010e02c8ca101e611ec07d804305ea1c64804404380b23284079847b01f6010c0f987191005010e0c6805904a2328200ac015165a2f5468c80450e9e00545968d1917aa010c022c47b0d7a1d8c3b787b50ee61aa417a82f919de34cc68b826b0b160cc41768d290be636d2021cd19165a))) (q (q (ReplayFast.packedGroup 6 0x34bc00780071a520024693849900c602540028c15002612a4266846f1a4a447420b82111a62191431b8d191a66040c18e86c70d76208c032cb0d17a900f601e8d2e80af001460a81fb008500f6007803d01ee03f40308bd4807b015c0038d290012349c24c83cf001e349401e86af000a30540248063012a002c0098075165a0844363831700ca025c0b08d2280cb004c02b84a9000e003c2a94057800e34a40048d2709320f3c0078d25007a1db469581050d1500f63b080071a52004c01e8d2b095213342378149089900f63b081490fe9003e0038d290012349c24c8d25001e10dc21a8b2d014a34c2007cd25000e34a40048d27001634ac0828471007a10ec5968c59001e1ada01ecd25000e34a46958471020a349c698803d190208bc1b7876f0eda3c3c3b0837b0fea079428b8f22807b34ac0828005182a002c01e81f5024601243b786d5028900f60038d2908e20dba004c0071a5200140058d25001234ac082803d082610c45968c5900a31adc3b8868a807b12cc20483d5000a009627c850a801312cc21484090bc6142a003c005182a34b40128ca100a22f540fd8043166a01445ea80251942001460a81fb008634940248d2d00160024237803d165a4474003405180a2120c6958025194209ec0328d27004a32846968005182a39e402b841308623204596814903e1015e117805680cb00946508051090634ac2378d250186320404882170196022c032809d00260c5c07882351a45032e20a849300c630d2061c065011608bc8c5408b80a2120c695802501cd019602884831a56009465084af04f501460288b2d1012022c01280050afe0832028c0511a56019404580251942001460a857f0da63202045c0251942014413d8d2a80f3042462a40659a4a104c20a8e791a4d01460128ca11a5a2cd40044025800a305469280491a5a002c0328bd500a2129424185bb1e86349c2098437086a018c5968d3101160c5c31d8d33170607942af84a110d6346c0618b2d00163c3c3ae87570d6e03fc03c8d19004a2b52045cd2d00a212940328bd509063d0c20985bb1a4e349404e8005182a002c00980cf0fe23e4c697838f1902315427f812301e60a4a028c09d002634ac0458d27095a014407882271a45014604e8d2d1a56022c69384ad1cf210bc691833700a1022e0058d2501162cb462c86b70ee21ac4080805d00ca2f5469680f518aa09940658225003a320404880fb043e34bc2578f9c81f7124c692809d00261d5c18b80f1096234cc0ab831d1a2e0dbc68c846f21d103d62498d2d01ea002c692808b165a316435686d70d62040402e8013052634bc2bf80cf19020c5c048821d0ead03d60028c15023e0484097408b80ca2f5469681bb1f5101966968005182a019464081f90086021404584131cf24472045c0051a5a30540328c8103f2010c0428b2d1a4a0124005800708de022a042c1bb160101960478d251a5a001460a800b01963154090813b1a5e088403287f1062e0214693838f052613fc3708efd0eba03d407c8fd3165a346420b81bb07e634c2042cb351a59019669680cb18aa04ec6978221000a3054090805f011e3494024800b002634ac02180fb03e6044424a8d27095a39e40328413086210bc18b8ed10109044620a849302170a4c27f80f38dc21d747e940cb82660992057c005182a089411582711941027e3b58074808734b40578d2b01f6001460a8041013e010c69384311cf234a423a80a70d721d1c06540e784f63282065c4311cf234a4695800b1a4a121c3fa85170a8234bc2a58537194206ec46f40439a56001460a80410926349423d8415008502be695800b165a2c4c692408b800a305464081f9165a002c6928b131a5634b42528b351e86349c88e84350796194c69886ad0ea604e408d4083810606946964083844a004c12c4045800a30540fd80410016315409080450daa051c2748d2d086e142a022c005182a1af4022407d800a305437486d90d76011641184771a4900f623784470906020c6928bd50d7a1aec04780f70db601146408d59007901160028c150976002c091816f0efe16b462a81a9160100f601e822f0a4e398a01ecd2700c6001460a800b002634bc1c7821b008a1b1c328831718aa08ac4134009894a004c004808b165900260048d27015e1ab43a984a50026349426684351a62157c699807d007a209a057c0fd000a305401d806d0016447403a40099a4e02bc59680fd000a305401d8c8103ea129425d84470016004c266841300ea07c469286ad0d621dfc3a986d7001216b47e98c5504660e3a057c4a50026022e21b84cc8107001460a846f0906208c5ea40098026209c0048d190652348a004c005182a048c10b86eb03a6145c009882700fa34cc691832f1a5a002469383d308523a2c85e856d1fe9002610b809100c61284004407d866e348a022c4ff008a01ee27f81eb1a5901ce21881bb0115015e259918a807b08b469140399a660c7468c40078ca603d47f34005800e07cc002803d0826002c01c8bd500ae10e43228b2d1a3204b43ec40579a62001401c8bd5000e07cc692803d0826002c01f8d27079634b40b48b2d0ca61f6435682f50ea64294699863f022e346201fc4291a5900e600380050072349401e8c170412081c17a8ca10c82191c64082171a6218ec68c80911a66) (ReplayFast.packedGroup 6 0x79439d4045803232bc22f845708b616646bd87dd0751008e657845f00460ebc0ae82e90c760aec06b4041a0d2314a003c04b15be01041c68a3f00860a640034043809627aa020c04b12a500be025838d02823402011c45f05ce008c0c186090302079c31580d702be177a00ec5270031002e0058caf0082010c01780bb0172007439b834a805f2854021401d8a62197c61184e48017115c021852708be027400e863d068e1ef4321823511b245741d5810d071a0cb40258aa5000a002c51f401d803a116c0218527013a00bc74980b1006a02e450d8791091a0b7426386410992057c31d816111b24574086850b071a07da017c315061a02e41708034803b010c22d8457005e00746bd80868087444c1bb80190086191c2424043890a14ac271911319d6010405c803515f614bc0348b49061a09a414380b30cbe195c826815d06ee131c32084c30c7623542858b0d131e062c1a0807701022804025913f050a034c0c4404182ba12244e8819302bd00f614b83951bb6107c5b6403b8cde0c2c5e784cf112d00e614c8004804f33c40a180271e9a0e4c45888c7051a177407282df226606140ff8d9c804f0e4c458866b02860b3c313880115b6231c2ee86811ba234243e187c10f9a0b3439a8e410e8a039416f88bd07363afc1e083c3072e0d4c71b8d9d042e128c1a1831d07761ccc1188c60804b134c037401380960e34004c009147d003e25a84ab0879002e52e81648013302c6ce40059a5a00142098009165a003c0038d29001610a4695803d1a490016007801308120f5400280251a59004e6928009165a003c0038d290016129c2598d2b1a5e108c62c8a010d5a14dc1d040099a5a003c0048ca1002601ca007c0091942020c69380091942004c62a8027001e13fc6978d2d037615140f98fa9001232845ea80850085003e013800f000a305462a8121000e34a469383cf0932018c0048ca1012a00ec44c80390db21d8435d869d089e145c2f980451a5e1464640804703e608145ea8041014e03e405586971a320bd412e82d30f0a345a023c0091942088c20981ed003a42bc69640459a4e001c6948c55001e00ec01c86d91132104c01380130d9633bc0028c150242002465082290026095c0028c15008e3b6c00581f3028900fe1d181308073001c6948d2718aa003c01d889908260f3c24c8027000a30540908063012a002c0098177052616b41b08d2f1902348c3658cef008e00e422787630d3609841df8d168073004c04c87b3000e00e201dc005182a04840038d29079e126400580130eaa1d643b08e7f089e05dc14985ad06c234bc6408d2301321ecc01cc3bf2235009e62a8d27000e34a40028c1500162cb401d8027223a00e444c4027965a003c62a8d270012328427f8d2f0452009c7fe81d4804f001460a803b000e34a469384990016009c69581011ebe01d201ecc5902020142013c009051e3282007c005182a315409080071a52349c24c80091942002c0078d2b1a4a11dc5ea8027223a042c1478d2e80731d643ae8e7f0d6e11cc3284027801232840268e751a59003e0038d2908e23492004c0090152002410d80071a52001460a800b1a4a012401c8d2d001e104c21b8429165a349c07e80750d62009a007c00f09d217e2007c005182a34940248009000e34a4005800f1902048c0fa8519007e051a007cd25000e34a40028c15001600f411588d318aa04840078bd500ae001460a812100be11bc01c80071a5234941e680090936086c04a800b1dfa1b1c3b0825e807b34b401e80450a15015e07e8060808b00141cf84f8807b026469680090472001c002803d008a41f427c865b0426208431d85250c0a012c480403d8072001460a8d250092001c69480090936086c04a800b00262cb407e80bf007a109488e8d311f7a19147e087771d8e2d1a022cd2d1a4a001c694800b00ae130c5868bd508ee01140d488dc80af001c00984cd161a122a01fc3870c9500e6009805700722cb406a803f17ae349a01fc00909fe01ec03c8d2c807303140028c151a4a01240038d290012126c0058039082601d4356803f1a4e346c1ce8d2d18aa10d402e80651a6234642fb807103c900e6692806d084a00e2036c06d1a5a0c5c0028d25001208e4009807d1a4e129c7e0802d01e201940e0826f0a1901f60058005182a012406280750d5a001c694849b07e2346c1ce8c5500ba346431f81e5007101960038d29045629840574057818a001460a8d250092001c694800b00ae31540328b2d00fa022c693911d013d022e18b8013094e3f040168feb1a4501f60028c151a4a01240038d290012126c005841300ea1ab43a98fd3007e349a032c05718aa017468c80651a2e0c8431f8d3280cb015c62a805d1a320c5c69280071a52001460a809b0c7e34cc69182310f8e349c696882103522f541f984771a62208c812855e80bb004c18c831d1a46345c699809b1f4d015e0038d291a4a001460a80090dd2015c596807d17aa2c340028c150242001c694849b0016104c216810b1a4d015e73f86b3018a3494005870b007334c43228637007100f60038d290012126c0028c150016004c02e803b01fa01d435687530e8e031c18b80f10956129c6998d27079e226459385370c3a114a007c477048d00266968d2f0012003c01e808b00ae01940ea408b807a)) (q (ReplayFast.packedGroup 6 0x3641d9801100a30adc02f404386aa0a1c285851306e6018c0e48050807b06e401e8917048a0f14516403d8372173479687cd0e8a1f047208ead0b0500a64918bf51401008e31e8a1d050e0a248858023038e1ebc3ef80b10d822bd40be813d18de041c1bf4023850e0bd4885863500ca0d5401184e9143a0dcc0588af50726047c0be814d005231bc58f818d055a010409e823709561b2c0e38abd020e028401e89448047019431a83930046071c3ea804319e23e32021c0650c6a0e4c01187d50c7612c425a8043096a11040df800e8087142c14d80328047442c31d8355004605f40148043046e12c436584890a160c240e281c280cb18d4885828705120bd41c9818d00ca13a41568a1d06e601042a085210d961f7c05886c1038e2af408f817d027a18ec074910116a202844a288690551019630c8383144627ec51a81cf122d00560eb801480b7077402d4039871a00e2031c4df1f49014638980b0803f007c0284039947e295401c8980804b00948c4878f20a5017e4808d41147d00ce2d885411c56387400082c2803f21d400f87c3005e21d400f87c30065007e00f8875005e007c43a803380be1a1200fc01f00661bcc4188875011a30dc406817f10c9007e03587830de6018c43a880d0336216400f885c806701940338783109e00cc031808d06ee01ae39a8091012601aa033c06700da20c413e871d011e024c17f833f102d019e033871d011e20c4181881680db2154048873501260e6c04a80910f0640cc43a812900c6159c37982b51082001c81f881080cf1e0c39a8091012a024c449888d2066226c003839b10f9019643a866308de0194036806702520fe441c40678e3a09f4033883080db1cd40318091012621943ea806b87362102033c08f01260c02032c8750c26061a031c1fd00c621d40008b5d2085018e03280630122024c43a804b005e1f0c39a839b10fe1e0c04a80070a3e2272032c8750096018c0488093005e1f0c39a839b10fe0d543c186f3113e000404680950252147c81f889d102606e40f08705019a0804645837102a1018e43a800116ba21d4025806310d6198c0328cf1111a00bc3078f3280cb21d4025806310d633c403287c3005d0196048809501261cd43c1839b10fa001c28f889a80c7025404985fc80bf21d4338866f10f500ce048809510aa40cc42e4015819a016a006c1630096032400a80630066017c61b8063002a058c0328175001a26c42e78ab880cb14d40b183e309b20e6202fcc3702c6012c03180150be607cc064805f1356268c49d86710d021f0c3e087350e560194033853515e20d8a033cc370192017c4d1893b0ce2059c34040658ce220d449d89a919b6206c7948b9f05b6098c16c831f042e44d4125871707c202dc25e892480bf058c03180150192012c019c24f0d56196c27084dd09be00cc1ae814b0069007e58480651c65005600f89e3003e058c0258063002a017c0b180c90dfe20cc52688cf04921e9200fcbfb003d017e127805e803f0054031801f02c6093c0258c37001a271c02f85cf13862ae200fc163002a012c0cd86710d0a1f0422a8a24802b007c4f9801f00c6058c00a86ff10b6234200ac0150c26012c2f98c370cc619c40cb868901461a0c39687390bba10aa00fc833002b058c03180c9002a173c033882f17b1005603180c902c6005400f80678dfe44d446f401f802a19bc34087c11c82018c0648163001a297c52786ff02da007a00ac0630192058c2bb86ff00ce003452f8a4f02da0052033c00d1505018e06480630bba019c4b58e3f0f861dd406485dd0cc61eb42bc8e9512d1019e2ee86630c2631f45bc897480c70dd40648f2d0f9a1d1461b87c11c82019c02581630cee3b2c55c85850782186429a823906761e24031886880cf3cac4da4065839a111c0334063816a0a0c19140618a762ae202fc4dd055e01ac82b87dc80bb248c23e8a4a80af0e3451f884d12e600e45284033806615d417186070e1a182a02ac2490579014e2fb8d9c80a319bc34087cb0f2641ec1e3853b07fa188c3108c350a99013612483c480930d643394045895e0d5a021c5ef097d01061f382c880770c8c57f402f80063cb2013cbfb140100963ba87830049008e50e8380804311bc044401f9e56237a00ec0231182007c466801d118e17bc88a8ae10041008e466801d118e33c418588c91e5a1f04720801d118e230c5708c75007619b430c88c5069e07f200fc01f118e005c46688bf0cd6418c0d188a6804323241858fdf034e1fda00fc8cd003b008400f8ab911ce00747968ab90c321f0c29a83af032e2302010c8cd035607f200fc5cd0b9e009c464401d9d962332008c3410095002e1aa834c800f002c0108011000e007c1aa89c9003a0084008801f0016001c1aa82c7195e013402281d9090a122c26386410986057c05e83410ffe1fbc01182b90081008e2fd850b010237a2010c45f0046057415c4007808a2ddc00581d9195e012c008801f009a001c242848b0c82191c38180bd00aa1c9c3d6873f00420fd408e8048804342ec01740078022008400f804b001601145bb80190a6a16644e4865d000e1c9c3d687e51d6a010a026c0db01b202b414e400799e2001c2c6404986360f0a022c4dd09e641f4022805302aa0b542894045995e13740d08011801607640228010808f) (q (ReplayFast.packedGroup 5 0x5c025802f0f861e0c00080150dc60094260803702f60122004c1b9002e012c01787c30eea000404c802b0136006c0168097013a037c0708cd91fba0a54260800f0076214c0128053220e00240de899a8063093c0bf4029827e00040148f2d0f82390400681ca8053012c014802f0f8239043db802503c241c42214029805200bc3e180310072003400081ad13e900e633187ad001a0cca018c04b005e218c0c34003800600c2006c00d000610fc01c802f0f82390430982f0807300e406481fd0c1a08ea01cc00d00061f84019c275004900c6025800b00530034013c36b036638ea012c031004a28d4013804b07da00a2018ca35004e0032014cbfb1541009e51a802f0f8239041a44025804a243c122802713ca21a423e4027800644ca012c931048a0f1455340238a72009200cc0271411004e1a383688023054c0f7400b807a3f7a002c03d1fbe0012004ce1f1c5614646494005807a077c0028cf105650016005838d009600f467883b7001219fc1af8005147e0edc0048d9d163e16546cf400f807a077c00780eb046a08cc0088019009633c41588012803333c400780ed01be00642078fcf00621b8a00cc03d001e034451f81df01d60ac411a82330022011c1c68013871219542c3400f8022002c01e81df1d5e150464f85491ffa03bc25984b712a20054158800f0cb6195413c87b10712004a008c65d001d002e01e800b0a82001c00880e300161504003803d20ee0044022853103d2006432e865502a2163a00cc1e9007a162450e80b0802341dc52b834a801700f40058586801f00f42c3400b8032196c32e86550ad215941be800f07520e9c16e801100461b8c0f481e307fe002c228802900660c2414e805680670564011c0110cba003c1d382dd0aca15a432a865b07fe008c014c04b0016001c0608128804700f40ef86df147e103403f8069071224041c6803916b60172008c65d001e0ea41be805a801f004448180ed01ba19741be865b003200f42958033095612d4007801704ae008c480802905520c3c285805909f1008e01e8619007e000c021850b024e01040114043807a27a201fc5130706240402a8ce6801f240c01e858f096a12ac06e80ef0aca15a432a90f50882003c7d781bf062500ce32d80190a5600444818565007a00cc2538649067600fc0018240807f24041e0873d1c82076a019c65b0a56240c06e803d03be12e432384c50986005c0e3803f0b1e19741be803d0d9600ca008c65d06fa159432a865b003200f40ef829f163214ac00887bd0c9201441d88341041e11440878115062a0c4401f80338086099c019405180960142008c29f06fa) (ReplayFast.packedGroup 4 0x62d4c000400380062ddc000c001001d000e006817f000a000a000c001000b09141e2800a8003000c000800503f90006307860d0012075c00040058006005400086150c2600140048013017606bc19c80250046001c008801d009a002a00ac3ed0005003e652800a8003000451d400d800221da005c001145900260008a16800f0004511400580022682001c91700030004001800d06f1000e1f6800d000a289c0028003005e1f2c3c9800d0dba41ea002c00b0001000e0018005001a0cf2001c00d000e0cf4003828d004200340048a3710c2000c513800f0826007a007c00d000e289c01787c10efa002451b828d0112000c00080190a7e00ca003c0010cf6000c1c2800100063cb43e08e41001e005c0038014802f000c79687c11c82000462d845f002b009460688ff0c3212ec4428f4d0919003e004800f0032000c79687c10efa005421f86171426282c126836c802b003c00c80031e5a1f2c3c98015004a018429c86f51419005633580010006286c7a588850c3231d41b68682801f420c000400999e20034013819d19e2003429d8a268003012c000802f0f82390409f8582800300a4027800103ae00c40db4001805206e400b804f0012000414081590b0e131c50e87410ad629ac01a40018052013c00484e90372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31027 : (runProg 6 (evenMask 217) (s31027,get4 s31027 0) p31027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h31 h32 h44 h46 h48 h63 h64 h84 h90 h98 h107 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3987 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1791,(R Z7043 u28 28),Z1791,Z1791⟩,⟨Z2761,(R (R Z7813 u44 44) u98 98),Z2761,Z2761⟩⟩,⟨⟨Z185,Z4470,Z185,Z185⟩,⟨(R Z885 u26 26),Z5713,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1949 u46 46),(R Z7322 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4928 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1101 u30 30),Z6774,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2209,(R (R Z7522 u28 28) u31 31),Z2209,Z2209⟩,Z3496⟩,⟨⟨Z531,(R (R (R Z5163 u84 84) u107 107) u124 124),Z531,Z531⟩,⟨Z1389,(R Z6862 u98 98),Z1389,Z1389⟩,⟨Z2582,(R Z7710 u98 98),Z2582,Z2582⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z723 7),(R (R Z5378 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R (R Z7128 u28 28) u31 31),Z1830,Z1830⟩,⟨(R u63 Z2842 63),Z7841,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z265,Z4696,Z265,Z265⟩,⟨Z940,(R Z5790 u107 107),Z940,Z940⟩,⟨(R u7 Z1996 7),(R Z7413 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨(R u1 Z389 1),Z4997,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R Z6796 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7586,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z577,(R (R (R Z5206 u26 26) u90 90) u124 124),Z577,Z577⟩,⟨Z1485,Z6884,Z1485,Z1485⟩,⟨Z2635,(R (R Z7741 u28 28) u98 98),Z2635,Z2635⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4259 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 Z771 48),(R (R (R Z5413 u26 26) u90 90) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1867 u98 98),(R Z7163 u44 44),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u128 (R u120 Z2921 120) 128)⟩,⟨⟨Z296,(R (R Z4788 u26 26) u90 90),Z296,Z296⟩,⟨Z977,(R Z6621 u98 98),Z977,Z977⟩,⟨(R Z2053 u56 56),(R (R Z7449 u28 28) u44 44),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3378⟩,⟨⟨Z453,(R Z5069 u84 84),Z453,Z453⟩,⟨Z1194,Z6822,Z1194,Z1194⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7615,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3616⟩,⟨⟨Z593,Z5271,Z593,Z593⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z6900,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2660,(R Z7757 u28 28),Z2660,Z2660⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4289 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R Z5540 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R Z7255 u28 28),Z1911,Z1911⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z325 71),Z4853,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1054,(R Z6738 u28 28),Z1054,Z1054⟩,⟨(R u121 Z2119 121),Z7472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R Z491 u90 90),(R (R Z5129 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1341,(R (R Z6844 u28 28) u44 44),Z1341,Z1341⟩,⟨(R u57 Z2522 57),Z7667,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3663⟩,⟨⟨Z635,(R (R Z5317 u26 26) u90 90),Z635,Z635⟩,⟨Z1723,Z6990,Z1723,Z1723⟩,⟨Z2686,(R (R Z7783 u31 31) u44 44),Z2686,Z2686⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z689,(R (R (R Z5361 u26 26) u90 90) u124 124),Z689,Z689⟩,⟨(R Z1813 u107 107),(R Z7072 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7822,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z4498,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z909,(R Z5730 u124 124),Z909,Z909⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7359 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z4941 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z6782,Z1108,Z1108⟩,⟨Z2283,(R Z7529 u28 28),Z2283,Z2283⟩,Z3503⟩,⟨⟨(R Z544 u107 107),(R (R Z5181 u84 84) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1393,Z6866,Z1393,Z1393⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7723 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4176 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z740 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1849,(R Z7134 u28 28),Z1849,Z1849⟩,⟨(R u120 Z2854 120),Z7846,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z270,Z4740,Z270,Z270⟩,⟨Z956,(R Z5802 u107 107),Z956,Z956⟩,⟨(R u71 Z2012 71),Z7421,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3339⟩,⟨⟨(R u1 Z402 1),Z5017,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),Z6804,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,(R Z7591 u28 28),Z2339,Z2339⟩,Z3551⟩,⟨⟨Z581,Z5224,Z581,Z581⟩,⟨(R (R Z1496 u94 94) u125 125),Z6888,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2645,(R (R Z7745 u28 28) u98 98),Z2645,Z2645⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4268 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5450,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1879,(R Z7192 u28 28),Z1879,Z1879⟩,(R u120 (R Z2927 u118 118) 120)⟩,⟨⟨(R u7 Z308 7),(R (R Z4794 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z986,Z6720,Z986,Z986⟩,⟨(R u120 Z2072 120),(R Z7454 u31 31),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3385⟩,⟨⟨(R Z464 u26 26),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u120 Z1224 120),(R Z6830 u31 31),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7623 u44 44),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3627⟩,⟨⟨Z597,(R (R Z5283 u107 107) u124 124),Z597,Z597⟩,⟨Z1659,(R Z6936 u28 28),Z1659,Z1659⟩,⟨Z2664,(R (R Z7763 u28 28) u44 44),Z2664,Z2664⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4294 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),(R Z5661 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1921,(R (R Z7268 u44 44) u98 98),Z1921,Z1921⟩,Z3018⟩,⟨⟨(R u71 Z329 71),(R Z4870 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R Z6744 u44 44),Z1067,Z1067⟩,⟨Z2136,(R Z7484 u44 44),Z2136,Z2136⟩,Z3443⟩,⟨⟨Z499,(R Z5138 u84 84),Z499,Z499⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6849 u31 31),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2541 121),(R Z7682 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨Z644,(R (R Z5323 u26 26) u90 90),Z644,Z644⟩,⟨Z1734,(R Z6995 u28 28),Z1734,Z1734⟩,⟨(R u120 Z2693 120),(R (R Z7792 u31 31) u44 44),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z5367 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1817 u107 107),(R Z7091 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2781 62),(R Z7827 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4540,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5748 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z7392 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4946 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6786,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z7561 u44 44),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3517⟩,⟨⟨Z548,(R (R Z5196 u26 26) u90 90),Z548,Z548⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z6874 u44 44),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2613,(R (R (R Z7733 u28 28) u31 31) u98 98),Z2613,Z2613⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4191 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),(R (R Z5392 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1853,(R (R Z7148 u44 44) u98 98),Z1853,Z1853⟩,⟨Z2863,Z7852,Z2863,Z2863⟩⟩,⟨⟨Z288,(R (R (R Z4752 u26 26) u84 84) u90 90),Z288,Z288⟩,⟨(R Z966 u84 84),(R (R Z5812 u107 107) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z7437,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨(R u65 Z422 65),(R Z5034 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z6810 u98 98),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7595 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3579⟩,⟨⟨Z585,Z5253,Z585,Z585⟩,⟨Z1590,(R Z6892 u31 31),Z1590,Z1590⟩,⟨Z2649,(R Z7749 u28 28),Z2649,Z2649⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4272 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z805 u96 96),(R Z5462 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1895,Z7200,Z1895,Z1895⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z316 7),(R Z4804 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,Z6726,Z1027,Z1027⟩,⟨(R u57 Z2086 57),(R Z7463 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3412⟩,⟨⟨Z477,(R (R (R Z5084 u26 26) u84 84) u90 90),Z477,Z477⟩,⟨(R u57 Z1250 57),Z6834,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7631,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3641⟩,⟨⟨Z620,(R Z5290 u124 124),Z620,Z620⟩,⟨Z1680,(R Z6955 u44 44),Z1680,Z1680⟩,⟨Z2669,(R Z7768 u28 28),Z2669,Z2669⟩,Z3868⟩⟩,⟨⟨⟨Z161,(R (R Z4299 u26 26) u90 90),Z161,Z161⟩,⟨(R u65 Z849 65),(R Z5674 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z7283 u44 44),Z1925,Z1925⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1074,Z6749,Z1074,Z1074⟩,⟨Z2166,Z7494,Z2166,Z2166⟩,Z3451⟩,⟨⟨Z512,(R Z5144 u84 84),Z512,Z512⟩,⟨Z1374,(R Z6853 u31 31),Z1374,Z1374⟩,⟨(R u121 Z2548 121),(R Z7690 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨Z651,(R (R Z5330 u26 26) u90 90),Z651,Z651⟩,⟨Z1765,(R Z7002 u31 31),Z1765,Z1765⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z7799 u44 44) u98 98),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z710 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z7105,Z1822,Z1822⟩,⟨Z2825,Z7831,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4614 u107 107) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z926,(R Z5766 u124 124),Z926,Z926⟩,⟨(R u7 Z1990 7),Z7404,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3320⟩,⟨⟨(R u71 Z369 71),Z4954,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z6790,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,(R Z7578 u28 28),Z2310,Z2310⟩,Z3524⟩,⟨⟨Z573,(R (R Z5200 u26 26) u90 90),Z573,Z573⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z6879 u44 44),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2629,(R (R (R Z7737 u28 28) u31 31) u44 44),Z2629,Z2629⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R (R Z5404 u26 26) u90 90),Z758,Z758⟩,⟨Z1863,(R Z7154 u44 44),Z1863,Z1863⟩,(R u120 Z2911 120)⟩,⟨⟨Z292,(R (R Z4768 u26 26) u90 90),Z292,Z292⟩,⟨Z971,Z6009,Z971,Z971⟩,⟨Z2024,(R (R Z7445 u28 28) u98 98),Z2024,Z2024⟩,Z3372⟩,⟨⟨(R u65 Z430 65),(R Z5061 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,(R Z6814 u44 44),Z1177,Z1177⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7607 u98 98),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3596⟩,⟨⟨Z589,Z5262,Z589,Z589⟩,⟨(R (R Z1602 u96 96) u127 127),Z6896,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2656,(R Z7753 u28 28),Z2656,Z2656⟩,Z3835⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z809 u96 96) u112 112),Z5495,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1900,(R (R Z7249 u28 28) u98 98),Z1900,Z1900⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),Z4841,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z6731,Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z7468,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3424⟩,⟨⟨(R Z487 u90 90),(R Z5098 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z6839 u28 28) u31 31),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),(R (R Z7644 u28 28) u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z628,(R Z5305 u124 124),Z628,Z628⟩,⟨(R u65 Z1703 65),Z6975,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2676,(R Z7776 u31 31),Z2676,Z2676⟩,Z3876⟩⟩,⟨⟨⟨Z165,Z4322,Z165,Z165⟩,⟨(R u65 Z856 65),Z5694,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1936,Z7300,Z1936,Z1936⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z337 7),(R Z4916 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z6759,Z1079,Z1079⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7512 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3456⟩,⟨⟨Z518,(R Z5152 u84 84),Z518,Z518⟩,⟨Z1384,(R Z6858 u98 98),Z1384,Z1384⟩,⟨Z2572,(R Z7698 u31 31),Z2572,Z2572⟩,Z3712⟩,⟨⟨Z657,(R (R Z5336 u26 26) u90 90),Z657,Z657⟩,⟨Z1787,Z7017,Z1787,Z1787⟩,⟨(R Z2743 u61 61),(R (R Z7808 u44 44) u98 98),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4002,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z679,(R (R Z5357 u26 26) u90 90),Z679,Z679⟩,⟨Z1794,Z7046,Z1794,Z1794⟩,⟨Z2764,(R (R Z7814 u44 44) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R Z188 u84 84),(R Z4478 u107 107),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z887,(R Z5720 u107 107),Z887,Z887⟩,⟨Z1954,(R (R Z7354 u28 28) u98 98),Z1954,Z1954⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4932,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1102 u30 30),(R Z6775 u44 44),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2210 u44 44),(R Z7526 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3498⟩,⟨⟨Z540,(R Z5167 u84 84),Z540,Z540⟩,⟨Z1390,Z6863,Z1390,Z1390⟩,⟨Z2585,Z7713,Z2585,Z2585⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4166 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R Z7130 u28 28),Z1831,Z1831⟩,⟨(R u63 Z2843 63),Z7842,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z267,(R Z4702 u124 124),Z267,Z267⟩,⟨Z941,(R Z5791 u107 107),Z941,Z941⟩,⟨(R u7 Z1997 7),(R Z7415 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨(R u1 Z392 1),(R Z5000 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z6799,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2332,(R (R Z7588 u28 28) u31 31),Z2332,Z2332⟩,Z3546⟩,⟨⟨Z578,Z5211,Z578,Z578⟩,⟨Z1487,Z6885,Z1487,Z1487⟩,⟨Z2637,(R (R Z7742 u28 28) u98 98),Z2637,Z2637⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4265 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z772 32),(R Z5445 u107 107),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1868 u98 98),(R Z7167 u44 44),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u128 (R u120 Z2922 120) 128)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z980,Z6645,Z980,Z980⟩,⟨(R u120 Z2059 120),(R Z7450 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3380⟩,⟨⟨Z458,(R (R Z5071 u84 84) u124 124),Z458,Z458⟩,⟨(R u32 Z1199 32),Z6823,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7616,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3618⟩,⟨⟨Z594,(R Z5277 u107 107),Z594,Z594⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R Z6922 u28 28),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2661,(R (R Z7759 u28 28) u44 44),Z2661,Z2661⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4290 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R Z5549 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R (R Z7261 u31 31) u44 44),Z1914,Z1914⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4854,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,(R Z6740 u98 98),Z1056,Z1056⟩,⟨(R u121 Z2126 121),(R Z7479 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3434⟩,⟨⟨(R Z492 u90 90),(R Z5132 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1355,(R Z6845 u28 28),Z1355,Z1355⟩,⟨(R u57 Z2524 57),Z7668,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3665⟩,⟨⟨Z637,(R (R (R Z5318 u26 26) u90 90) u107 107),Z637,Z637⟩,⟨Z1724,(R (R Z6992 u28 28) u31 31),Z1724,Z1724⟩,⟨(R Z2689 u56 56),(R (R Z7787 u31 31) u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4058 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z700 u110 110),(R (R Z5363 u26 26) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1814,Z7075,Z1814,Z1814⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7823 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4506 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),Z5738,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7360 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4942 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z6783 u28 28),Z1114,Z1114⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z7535 u31 31) u44 44),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3505⟩,⟨⟨(R Z545 u107 107),(R Z5183 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6867,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7727 u44 44),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4182 u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z742 71),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1850,(R Z7135 u28 28),Z1850,Z1850⟩,⟨(R u120 Z2855 120),(R Z7849 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z272,Z4743,Z272,Z272⟩,⟨Z958,(R Z5803 u107 107),Z958,Z958⟩,⟨(R u71 Z2013 71),Z7427,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3341⟩,⟨⟨(R u65 Z415 65),(R Z5021 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z6807,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7592 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z582,Z5247,Z582,Z582⟩,⟨(R (R Z1497 u94 94) u125 125),Z6889,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2646,(R (R Z7746 u28 28) u98 98),Z2646,Z2646⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4269 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5452 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1883,Z7195,Z1883,Z1883⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z310 7),(R (R Z4795 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z989,(R Z6723 u98 98),Z989,Z989⟩,⟨(R u120 Z2075 120),(R (R Z7457 u31 31) u44 44),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3386⟩,⟨⟨Z467,(R (R (R Z5080 u26 26) u84 84) u90 90),Z467,Z467⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6831 u98 98),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u48 Z2463 48),(R Z7627 u44 44),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3632⟩,⟨⟨Z598,Z5286,Z598,Z598⟩,⟨(R u1 Z1663 1),Z6939,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z7764 u28 28) u44 44),Z2665,Z2665⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4295 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),Z5668,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1922,(R Z7270 u98 98),Z1922,Z1922⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z330 71),(R Z4871 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,Z6745,Z1070,Z1070⟩,⟨Z2145,Z7487,Z2145,Z2145⟩,Z3445⟩,⟨⟨Z500,(R (R Z5139 u84 84) u107 107),Z500,Z500⟩,⟨Z1369,(R Z6850 u31 31),Z1369,Z1369⟩,⟨(R u121 Z2542 121),(R Z7683 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z646,(R (R (R Z5325 u26 26) u90 90) u124 124),Z646,Z646⟩,⟨Z1735,(R Z6996 u28 28),Z1735,Z1735⟩,⟨Z2695,(R (R Z7793 u31 31) u44 44),Z2695,Z2695⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4107,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z5368 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1818,Z7096,Z1818,Z1818⟩,⟨(R u62 Z2789 62),(R Z7828 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4567,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z915 u90 90),(R Z5753 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R Z7393 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317⟩,⟨⟨(R u71 Z366 71),(R (R Z4947 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6787,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7562 u44 44),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3519⟩,⟨⟨Z551,(R (R Z5197 u26 26) u90 90),Z551,Z551⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z6875,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2619,(R (R Z7734 u28 28) u31 31),Z2619,Z2619⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),(R (R Z5393 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1854,(R Z7150 u98 98),Z1854,Z1854⟩,(R Z2877 u127 127)⟩,⟨⟨Z289,(R Z4756 u84 84),Z289,Z289⟩,⟨(R Z967 u84 84),Z5853,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7440 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355⟩,⟨⟨(R u65 Z424 65),(R Z5045 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z6811,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2347 u125 125),(R Z7596 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩,⟨⟨Z586,Z5254,Z586,Z586⟩,⟨Z1591,(R Z6893 u98 98),Z1591,Z1591⟩,⟨Z2651,(R (R Z7750 u28 28) u44 44),Z2651,Z2651⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z806 u112 112),(R Z5475 u107 107),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1897,(R Z7211 u44 44),Z1897,Z1897⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z317 7),Z4838,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,(R Z6727 u44 44),Z1030,Z1030⟩,⟨(R u57 Z2089 57),(R (R Z7464 u44 44) u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413⟩,⟨⟨Z479,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z479,Z479⟩,⟨(R u57 Z1254 57),(R Z6835 u44 44),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z7636,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3642⟩,⟨⟨Z621,Z5299,Z621,Z621⟩,⟨(R u65 Z1698 65),Z6960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R (R Z7770 u31 31) u98 98),Z2670,Z2670⟩,Z3873⟩⟩,⟨⟨⟨Z162,(R (R (R Z4306 u26 26) u90 90) u124 124),Z162,Z162⟩,⟨(R u65 Z851 65),(R Z5675 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1927,(R Z7288 u44 44),Z1927,Z1927⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z334,(R Z4909 u84 84),Z334,Z334⟩,⟨Z1075,(R Z6754 u28 28),Z1075,Z1075⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7497 u44 44),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3452⟩,⟨⟨Z514,(R (R Z5146 u84 84) u124 124),Z514,Z514⟩,⟨Z1375,(R Z6854 u31 31),Z1375,Z1375⟩,⟨(R u121 Z2550 121),(R Z7692 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3707⟩,⟨⟨Z652,(R (R (R Z5331 u26 26) u90 90) u107 107),Z652,Z652⟩,⟨Z1770,(R (R Z7005 u31 31) u44 44),Z1770,Z1770⟩,⟨Z2719,(R Z7800 u98 98),Z2719,Z2719⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4142 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R (R Z5374 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1824,Z7106,Z1824,Z1824⟩,⟨(R u63 Z2836 63),Z7832,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4627,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z928,Z5779,Z928,Z928⟩,⟨(R u7 Z1992 7),(R Z7407 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321⟩,⟨⟨(R u71 Z370 71),Z4967,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z6791,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7581,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3525⟩,⟨⟨Z574,(R (R Z5202 u26 26) u90 90),Z574,Z574⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z6880 u44 44),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2632,(R (R Z7738 u28 28) u31 31),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z761 32),(R (R (R Z5406 u26 26) u90 90) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1864,Z7155,Z1864,Z1864⟩,(R u128 (R u120 Z2912 120) 128)⟩,⟨⟨Z293,(R (R Z4784 u26 26) u90 90),Z293,Z293⟩,⟨Z973,Z6029,Z973,Z973⟩,⟨Z2030,(R Z7446 u28 28),Z2030,Z2030⟩,Z3373⟩,⟨⟨(R u65 Z431 65),(R Z5062 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z6815,Z1182,Z1182⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7610 u98 98),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3613⟩,⟨⟨Z590,Z5263,Z590,Z590⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6897 u44 44),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2657,(R Z7754 u28 28),Z2657,Z2657⟩,Z3837⟩⟩,⟨⟨⟨Z88,(R (R Z4282 u26 26) u90 90),Z88,Z88⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5523 u107 107),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1902,(R Z7250 u28 28),Z1902,Z1902⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z4843,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z6733,Z1049,Z1049⟩,⟨(R u57 Z2099 57),Z7469,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3425⟩,⟨⟨Z488,(R Z5110 u84 84),Z488,Z488⟩,⟨(R u121 Z1279 121),(R (R Z6840 u28 28) u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),(R (R Z7648 u28 28) u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨Z629,(R Z5308 u124 124),Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z6978 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z7777 u31 31),Z2680,Z2680⟩,Z3877⟩⟩,⟨⟨⟨Z166,(R Z4335 u107 107),Z166,Z166⟩,⟨Z859,(R Z5696 u124 124),Z859,Z859⟩,⟨Z1937,(R Z7303 u44 44),Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4919 u84 84) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z6760 u44 44),Z1082,Z1082⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7515,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3458⟩,⟨⟨Z519,(R (R Z5157 u84 84) u107 107),Z519,Z519⟩,⟨Z1385,(R (R Z6859 u44 44) u98 98),Z1385,Z1385⟩,⟨Z2576,(R (R Z7701 u31 31) u44 44),Z2576,Z2576⟩,Z3713⟩,⟨⟨Z663,(R (R (R Z5338 u26 26) u90 90) u124 124),Z663,Z663⟩,⟨Z1788,Z7020,Z1788,Z1788⟩,⟨(R Z2744 u61 61),(R Z7809 u98 98),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4014 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z680,(R (R Z5358 u26 26) u90 90),Z680,Z680⟩,⟨Z1797,(R Z7064 u44 44),Z1797,Z1797⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7816 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z189,Z4482,Z189,Z189⟩,⟨(R Z889 u26 26),(R Z5721 u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7357 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4937 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z6779,Z1103,Z1103⟩,⟨(R Z2212 u44 44),(R (R Z7527 u28 28) u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3500⟩,⟨⟨(R Z541 u107 107),(R Z5178 u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1391,Z6864,Z1391,Z1391⟩,⟨Z2590,(R Z7714 u44 44),Z2590,Z2590⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4168 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,(R Z7132 u28 28),Z1834,Z1834⟩,⟨(R Z2848 u56 56),(R Z7843 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z268,(R Z4733 u84 84),Z268,Z268⟩,⟨Z942,(R Z5792 u107 107),Z942,Z942⟩,⟨(R u71 Z2007 71),Z7416,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333⟩,⟨⟨(R u1 Z398 1),Z5007,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z6800,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R (R Z7589 u28 28) u98 98),Z2334,Z2334⟩,Z3547⟩,⟨⟨Z579,Z5216,Z579,Z579⟩,⟨Z1490,Z6886,Z1490,Z1490⟩,⟨Z2642,(R (R Z7743 u28 28) u98 98),Z2642,Z2642⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4266 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z774 32) 48),Z5446,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R Z1870 u98 98),(R Z7168 u44 44),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u120 Z2923 120)⟩,⟨⟨(R u7 Z305 7),(R (R Z4791 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z982,Z6713,Z982,Z982⟩,⟨(R u120 Z2062 120),(R Z7451 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3382⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1205 u56 56),Z6824,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7621,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3619⟩,⟨⟨Z595,(R Z5279 u107 107),Z595,Z595⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6925,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2662,(R Z7760 u28 28),Z2662,Z2662⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4291 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z825 1),Z5657,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1919,(R Z7265 u98 98),Z1919,Z1919⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z327 71),(R Z4857 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,Z6741,Z1058,Z1058⟩,⟨(R u121 Z2128 121),Z7480,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨Z493,(R Z5133 u84 84),Z493,Z493⟩,⟨Z1361,(R Z6846 u28 28),Z1361,Z1361⟩,⟨(R u121 Z2535 121),Z7671,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨Z638,(R (R Z5319 u26 26) u90 90),Z638,Z638⟩,⟨Z1726,(R (R Z6993 u28 28) u98 98),Z1726,Z1726⟩,⟨(R Z2691 u56 56),(R Z7789 u31 31),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4059 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5364 u26 26) u90 90) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1815 u107 107),(R Z7078 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2777 62),Z7824,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,Z4531,Z194,Z194⟩,⟨(R (R Z912 u84 84) u90 90),Z5739,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7370 u98 98),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6784 u31 31),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2290 u107 107) u112 112),Z7547,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3506⟩,⟨⟨Z546,(R (R Z5185 u84 84) u124 124),Z546,Z546⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z6869,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7728 u44 44),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4189 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z745 71),(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1851,(R Z7145 u98 98),Z1851,Z1851⟩,⟨(R u120 Z2857 120),(R Z7850 u44 44),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z286,Z4747,Z286,Z286⟩,⟨Z961,(R (R Z5805 u107 107) u124 124),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z7434 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R Z5023 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z6808 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7593 u28 28) u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3574⟩,⟨⟨Z583,Z5250,Z583,Z583⟩,⟨(R (R Z1498 u94 94) u125 125),Z6890,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2647,(R (R Z7747 u28 28) u98 98),Z2647,Z2647⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4270 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,Z5456,Z785,Z785⟩,⟨Z1893,Z7197,Z1893,Z1893⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4797 u26 26) u90 90) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z996 u28 28),Z6724,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2078 u112 112),(R Z7458 u31 31),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3388⟩,⟨⟨Z470,(R (R (R Z5082 u26 26) u84 84) u90 90),Z470,Z470⟩,⟨Z1235,Z6832,Z1235,Z1235⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z7628 u44 44),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,Z3633⟩,⟨⟨Z599,Z5287,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z6942 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R (R Z7765 u28 28) u44 44),Z2666,Z2666⟩,Z3864⟩⟩,⟨⟨⟨Z141,(R (R Z4297 u26 26) u90 90),Z141,Z141⟩,⟨(R u65 Z845 65),(R Z5670 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,Z7273,Z1923,Z1923⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4874 u107 107) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,Z6746,Z1072,Z1072⟩,⟨(R (R Z2157 u44 44) u46 46),Z7490,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3446⟩,⟨⟨Z503,(R Z5142 u84 84),Z503,Z503⟩,⟨Z1372,(R Z6851 u31 31),Z1372,Z1372⟩,⟨(R u121 Z2544 121),(R (R Z7688 u28 28) u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩,⟨⟨Z647,(R (R Z5328 u26 26) u90 90),Z647,Z647⟩,⟨Z1736,(R (R Z6997 u28 28) u44 44),Z1736,Z1736⟩,⟨(R u120 Z2698 120),(R Z7797 u98 98),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z705,(R (R Z5369 u26 26) u90 90),Z705,Z705⟩,⟨Z1819,(R Z7097 u28 28),Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z7829 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4574,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5755 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z7394 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318⟩,⟨⟨(R u71 Z367 71),(R (R Z4948 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6788,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7563 u44 44),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3521⟩,⟨⟨Z557,(R (R Z5198 u26 26) u90 90),Z557,Z557⟩,⟨Z1447,Z6876,Z1447,Z1447⟩,⟨Z2620,(R (R Z7735 u28 28) u31 31),Z2620,Z2620⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4209,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z751 71),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1861,Z7152,Z1861,Z1861⟩,(R u128 (R u120 Z2909 120) 128)⟩,⟨⟨Z290,(R Z4760 u84 84),Z290,Z290⟩,⟨(R Z968 u84 84),(R Z5855 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z7442,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357⟩,⟨⟨(R u65 Z427 65),(R Z5049 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z6812,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,(R (R Z7601 u31 31) u44 44),Z2401,Z2401⟩,Z3591⟩,⟨⟨Z587,(R Z5259 u107 107),Z587,Z587⟩,⟨(R Z1600 u96 96),Z6894,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2652,(R Z7751 u28 28),Z2652,Z2652⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4275 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5479 u107 107) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1898,(R Z7217 u28 28),Z1898,Z1898⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),Z4839,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,Z6729,Z1032,Z1032⟩,⟨(R u57 Z2091 57),(R Z7465 u98 98),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3415⟩,⟨⟨Z481,(R Z5096 u84 84),Z481,Z481⟩,⟨(R u121 Z1274 121),Z6836,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z7639 u44 44),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,Z3644⟩,⟨⟨Z625,(R Z5301 u124 124),Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z6961 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R (R (R Z7772 u31 31) u44 44) u98 98),Z2674,Z2674⟩,Z3874⟩⟩,⟨⟨⟨Z163,(R (R (R Z4307 u26 26) u90 90) u124 124),Z163,Z163⟩,⟨(R u65 Z853 65),(R Z5685 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z7289 u44 44),Z1928,Z1928⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z4912 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z6756 u98 98),Z1076,Z1076⟩,⟨(R (R Z2185 u110 110) u122 122),Z7499,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3454⟩,⟨⟨Z515,(R (R Z5148 u84 84) u107 107),Z515,Z515⟩,⟨Z1376,(R Z6856 u98 98),Z1376,Z1376⟩,⟨(R u121 Z2551 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩,⟨⟨Z653,(R (R Z5334 u26 26) u90 90),Z653,Z653⟩,⟨Z1771,(R Z7009 u98 98),Z1771,Z1771⟩,⟨Z2735,(R Z7801 u98 98),Z2735,Z2735⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),(R (R Z5376 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z7121,Z1825,Z1825⟩,⟨Z2838,(R Z7837 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4635,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R Z5781 u124 124),Z932,Z932⟩,⟨(R u7 Z1993 7),Z7408,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3322⟩,⟨⟨Z386,Z4994,Z386,Z386⟩,⟨(R u7 Z1139 7),Z6793,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7584 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3528⟩,⟨⟨Z575,(R (R Z5203 u26 26) u90 90),Z575,Z575⟩,⟨(R (R Z1472 u30 30) u61 61),Z6881,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2633,(R (R Z7739 u28 28) u31 31),Z2633,Z2633⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4240,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R (R Z5408 u26 26) u90 90),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R Z1865 u98 98),Z7156,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u128 (R u120 Z2913 120) 128)⟩,⟨⟨Z294,(R (R Z4785 u26 26) u90 90),Z294,Z294⟩,⟨Z974,Z6073,Z974,Z974⟩,⟨(R u48 Z2035 48),(R Z7447 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3375⟩,⟨⟨Z436,(R Z5067 u84 84),Z436,Z436⟩,⟨(R u32 Z1187 32),Z6816,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7612,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3614⟩,⟨⟨Z591,Z5264,Z591,Z591⟩,⟨(R (R Z1604 u96 96) u127 127),Z6898,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2658,(R (R Z7755 u28 28) u44 44),Z2658,Z2658⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,(R Z5530 u124 124),Z811,Z811⟩,⟨Z1903,(R (R Z7253 u28 28) u44 44),Z1903,Z1903⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),Z4849,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,Z6735,Z1051,Z1051⟩,⟨(R u121 Z2115 121),(R Z7470 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R Z489 u90 90),(R Z5127 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1280 121),(R Z6841 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2518 57),(R Z7650 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨Z631,(R (R Z5315 u26 26) u90 90),Z631,Z631⟩,⟨(R Z1706 u98 98),Z6985,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2681,(R (R Z7778 u31 31) u44 44),Z2681,Z2681⟩,Z3878⟩⟩,⟨⟨⟨Z178,Z4399,Z178,Z178⟩,⟨Z864,(R Z5700 u124 124),Z864,Z864⟩,⟨Z1940,Z7304,Z1940,Z1940⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4921 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z6762,Z1088,Z1088⟩,⟨Z2204,(R Z7518 u44 44),Z2204,Z2204⟩,Z3488⟩,⟨⟨Z522,(R (R Z5159 u84 84) u107 107),Z522,Z522⟩,⟨Z1386,(R Z6860 u98 98),Z1386,Z1386⟩,⟨Z2579,(R Z7707 u98 98),Z2579,Z2579⟩,Z3716⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5352 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1789,(R Z7031 u44 44),Z1789,Z1789⟩,⟨(R Z2745 u61 61),(R Z7810 u98 98),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z683,(R (R Z5359 u26 26) u90 90),Z683,Z683⟩,⟨Z1803,Z7069,Z1803,Z1803⟩,⟨(R (R Z2767 u118 118) u125 125),Z7821,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z4494,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z897,Z5728,Z897,Z897⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7358 u28 28) u44 44),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4940 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z6780,Z1105,Z1105⟩,⟨(R Z2213 u44 44),(R Z7528 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501⟩,⟨⟨(R Z543 u107 107),(R Z5179 u84 84),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1392,(R Z6865 u44 44),Z1392,Z1392⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7716,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4170 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1837,(R (R Z7133 u28 28) u44 44),Z1837,Z1837⟩,⟨(R u120 Z2852 120),(R Z7844 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z269,(R (R Z4735 u26 26) u90 90),Z269,Z269⟩,⟨Z943,(R (R Z5794 u107 107) u124 124),Z943,Z943⟩,⟨(R u71 Z2010 71),(R Z7419 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3337⟩,⟨⟨(R u1 Z401 1),(R Z5010 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1161 71),Z6801,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z7590 u28 28),Z2336,Z2336⟩,Z3550⟩,⟨⟨Z580,Z5218,Z580,Z580⟩,⟨(R (R Z1495 u94 94) u125 125),Z6887,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2643,(R (R (R Z7744 u28 28) u44 44) u98 98),Z2643,Z2643⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4267 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 Z776 48),Z5448,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1871,Z7170,Z1871,Z1871⟩,(R u128 (R u120 Z2924 120) 128)⟩,⟨⟨(R u7 Z306 7),(R (R Z4793 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z983,Z6718,Z983,Z983⟩,⟨(R u120 Z2068 120),(R (R Z7453 u31 31) u98 98),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3384⟩,⟨⟨Z462,(R (R (R Z5077 u26 26) u84 84) u90 90),Z462,Z462⟩,⟨(R u120 Z1212 120),(R Z6829 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7622,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3620⟩,⟨⟨Z596,(R Z5280 u107 107),Z596,Z596⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z6928 u44 44),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2663,(R Z7761 u28 28),Z2663,Z2663⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4292 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z827 1),Z5659,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1920,(R Z7267 u98 98),Z1920,Z1920⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z328 71),(R Z4868 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,Z6743,Z1064,Z1064⟩,⟨(R Z2131 u107 107),(R Z7483 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3441⟩,⟨⟨Z496,(R (R Z5136 u84 84) u124 124),Z496,Z496⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6847 u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2538 121),(R Z7674 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩,⟨⟨Z641,(R (R Z5321 u26 26) u90 90),Z641,Z641⟩,⟨Z1729,(R Z6994 u28 28),Z1729,Z1729⟩,⟨(R Z2692 u56 56),(R (R Z7791 u31 31) u44 44),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z5365 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1816 u107 107),Z7080,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2780 62),Z7825,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4532,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z913 u84 84),Z5743,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z7378,Z1977,Z1977⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4944 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),(R Z6785 u98 98),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7557 u44 44),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3508⟩,⟨⟨Z547,(R (R Z5193 u26 26) u90 90),Z547,Z547⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z6872,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7729 u44 44),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4190 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),(R (R Z5391 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1852,(R Z7147 u98 98),Z1852,Z1852⟩,⟨(R u120 Z2858 120),(R Z7851 u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z287,(R Z4749 u124 124),Z287,Z287⟩,⟨(R Z964 u84 84),(R (R Z5809 u107 107) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z7436 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352⟩,⟨⟨(R u65 Z421 65),(R (R Z5027 u107 107) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z6809 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7594 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z584,Z5252,Z584,Z584⟩,⟨(R Z1499 u125 125),(R Z6891 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2648,(R Z7748 u28 28),Z2648,Z2648⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4271 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,Z5459,Z795,Z795⟩,⟨Z1894,Z7199,Z1894,Z1894⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),Z4802,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z6725,Z1023,Z1023⟩,⟨Z2083,(R Z7461 u98 98),Z2083,Z2083⟩,Z3390⟩,⟨⟨Z473,(R (R (R Z5083 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨(R u57 Z1248 57),Z6833,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z7630,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,Z3635⟩,⟨⟨Z609,Z5288,Z609,Z609⟩,⟨(R u1 Z1672 1),Z6943,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z7766 u28 28),Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨Z160,(R (R Z4298 u26 26) u90 90),Z160,Z160⟩,⟨(R u65 Z847 65),(R Z5672 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z7276,Z1924,Z1924⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z332 71),Z4889,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,Z6747,Z1073,Z1073⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7491 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3449⟩,⟨⟨Z506,(R Z5143 u84 84),Z506,Z506⟩,⟨Z1373,(R (R Z6852 u31 31) u44 44),Z1373,Z1373⟩,⟨(R u121 Z2547 121),(R (R Z7689 u28 28) u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨Z649,(R (R Z5329 u26 26) u90 90),Z649,Z649⟩,⟨Z1738,(R Z6998 u28 28),Z1738,Z1738⟩,⟨(R u120 Z2704 120),(R Z7798 u98 98),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z707 7),(R (R (R Z5371 u26 26) u90 90) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z7100,Z1821,Z1821⟩,⟨(R u62 Z2792 62),Z7830,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z919,(R (R Z5759 u107 107) u124 124),Z919,Z919⟩,⟨(R u7 Z1987 7),(R Z7401 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R Z6789 u44 44),Z1129,Z1129⟩,⟨Z2295,(R Z7568 u28 28),Z2295,Z2295⟩,Z3522⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z6878 u44 44),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2623,(R (R Z7736 u28 28) u31 31),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨Z35,Z4212,Z35,Z35⟩,⟨Z754,(R (R Z5403 u26 26) u90 90),Z754,Z754⟩,⟨Z1862,Z7153,Z1862,Z1862⟩,(R u120 Z2910 120)⟩,⟨⟨Z291,(R Z4762 u84 84),Z291,Z291⟩,⟨Z969,(R Z5858 u124 124),Z969,Z969⟩,⟨(R u71 Z2023 71),(R (R Z7444 u28 28) u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359⟩,⟨⟨(R u65 Z428 65),(R Z5058 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z6813,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2402 48),(R Z7605 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3593⟩,⟨⟨Z588,Z5260,Z588,Z588⟩,⟨(R (R Z1601 u96 96) u127 127),Z6895,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2655,(R Z7752 u28 28),Z2655,Z2655⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5484,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1899,(R (R Z7248 u28 28) u31 31),Z1899,Z1899⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),(R Z4840 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z6730,Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R Z7466 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨Z484,(R Z5097 u84 84),Z484,Z484⟩,⟨(R u121 Z1276 121),Z6837,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,(R (R Z7643 u28 28) u31 31),Z2507,Z2507⟩,Z3645⟩,⟨⟨Z626,Z5303,Z626,Z626⟩,⟨(R u65 Z1701 65),Z6969,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,(R (R Z7774 u31 31) u98 98),Z2675,Z2675⟩,Z3875⟩⟩,⟨⟨⟨Z164,(R (R (R Z4308 u26 26) u90 90) u124 124),Z164,Z164⟩,⟨(R u65 Z854 65),Z5693,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z7297 u28 28),Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z336 7),(R Z4915 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z6757,Z1077,Z1077⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7508 u44 44),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3455⟩,⟨⟨Z517,(R Z5151 u84 84),Z517,Z517⟩,⟨Z1378,(R Z6857 u98 98),Z1378,Z1378⟩,⟨Z2560,(R Z7695 u28 28),Z2560,Z2560⟩,Z3710⟩,⟨⟨Z654,(R (R Z5335 u26 26) u90 90),Z654,Z654⟩,⟨Z1773,(R (R Z7012 u44 44) u98 98),Z1773,Z1773⟩,⟨(R Z2740 u61 61),(R Z7802 u98 98),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4148 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z720 7),(R (R Z5377 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,Z7126,Z1828,Z1828⟩,⟨(R u63 Z2839 63),(R Z7838 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z247,Z4679,Z247,Z247⟩,⟨Z938,(R Z5784 u124 124),Z938,Z938⟩,⟨(R u7 Z1995 7),Z7412,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323⟩,⟨⟨Z387,Z4996,Z387,Z387⟩,⟨(R u7 Z1141 7),Z6795,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7585,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3534⟩,⟨⟨Z576,(R (R Z5204 u26 26) u90 90),Z576,Z576⟩,⟨Z1484,Z6883,Z1484,Z1484⟩,⟨Z2634,(R (R Z7740 u28 28) u31 31),Z2634,Z2634⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4254 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z770 32),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1866 u98 98),Z7157,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u120 Z2914 120)⟩,⟨⟨Z295,(R (R Z4787 u26 26) u90 90),Z295,Z295⟩,⟨Z976,(R Z6409 u28 28),Z976,Z976⟩,⟨(R u48 Z2041 48),(R Z7448 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3376⟩,⟨⟨Z440,(R Z5068 u84 84),Z440,Z440⟩,⟨(R u32 Z1193 32),Z6817,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u63 Z2413 63),Z7613,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3615⟩,⟨⟨Z592,(R Z5266 u124 124),Z592,Z592⟩,⟨(R Z1605 u127 127),Z6899,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2659,(R Z7756 u28 28),Z2659,Z2659⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4284 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),Z5537,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R Z7254 u28 28),Z1905,Z1905⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),(R Z4850 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,Z6737,Z1053,Z1053⟩,⟨(R u121 Z2117 121),Z7471,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R Z490 u90 90),(R Z5128 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1282 u90 90),(R Z6843 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2521 57),(R (R Z7656 u31 31) u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3661⟩,⟨⟨Z632,(R (R Z5316 u26 26) u90 90),Z632,Z632⟩,⟨Z1714,(R Z6988 u44 44),Z1714,Z1714⟩,⟨Z2682,(R Z7780 u31 31),Z2682,Z2682⟩,Z3879⟩⟩,⟨⟨⟨Z182,Z4407,Z182,Z182⟩,⟨Z877,(R Z5703 u124 124),Z877,Z877⟩,⟨(R Z1948 u46 46),(R Z7310 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u7 Z340 7),Z4925,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1097 u30 30),Z6773,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,Z7520,Z2207,Z2207⟩,Z3491⟩,⟨⟨Z525,(R (R Z5160 u84 84) u107 107),Z525,Z525⟩,⟨Z1388,(R Z6861 u98 98),Z1388,Z1388⟩,⟨Z2581,(R (R Z7708 u44 44) u98 98),Z2581,Z2581⟩,Z3719⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5353 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1790,(R Z7032 u44 44),Z1790,Z1790⟩,⟨Z2757,(R (R Z7812 u44 44) u98 98),Z2757,Z2757⟩,(R (R Z3986 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31027 ok31027)
