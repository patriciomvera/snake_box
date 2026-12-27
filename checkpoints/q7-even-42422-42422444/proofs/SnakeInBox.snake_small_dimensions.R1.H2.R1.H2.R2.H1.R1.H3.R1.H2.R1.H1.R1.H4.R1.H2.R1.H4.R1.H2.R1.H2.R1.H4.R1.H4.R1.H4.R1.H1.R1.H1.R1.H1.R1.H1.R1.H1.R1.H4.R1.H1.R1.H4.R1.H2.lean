import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s36927 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 7527136358968959959068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263121064130) (lf 9150611991234194735176) (lf 113263121064130) (lf 113263121064130)) (node (lf 59930430971973) (lf 7010456384819777716246) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 13422362664) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 139653010145376) (lf 7449747535) (lf 7449747535)) (node (lf 136355080093924) (lf 7453250302382673575962) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 8412724198492798189612) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376071239) (lf 1103500669249847366) (lf 6376071239) (lf 6376071239)) (node (lf 991349) (lf 999900283352629284) (lf 991349) (lf 991349))) (node (node (lf 8117414157133615890572) (lf 13422362635) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 9150485882748046737466) (lf 12819325103) (lf 12819325103)) (node (lf 8523620447) (lf 7969786150348663422988) (lf 8523620447) (lf 8523620447)) (node (lf 1153061708850118878) (lf 972886383511928902) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 112160655638556) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013063) (lf 1144026463994593356) (lf 119311039013063) (lf 119311039013063)) (node (lf 61029942616135) (lf 7305703369191469744150) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 737320) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1103473178103300116) (lf 16040845519) (lf 16040845519)) (node (lf 129757540335786) (lf 8560027928508030550048) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1777813) (lf 1116978478823964700) (lf 1777813) (lf 1777813)) (node (lf 1107989973884518550) (lf 1144019866924613684) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120901705) (lf 6124985642184786214924) (lf 8120901705) (lf 8120901705)) (node (lf 2040055) (lf 972878685722574886) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 125351037190155) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 136351925076026) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690051105) (lf 7674737324360576057356) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293443) (lf 1044957171689521246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3506497) (lf 581639) (lf 581639)) (node (lf 10920940892388331929636) (lf 9371972895929856196636) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198019) (lf 1144030862041104468) (lf 13893198019) (lf 13893198019)) (node (lf 135805324288167) (lf 891795194289618966) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879587985) (lf 3228009) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 11543150636) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 101165808181280) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584176538181550126) (lf 7305766425083811184672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008792731) (lf 11543863340) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1144026463994478644) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454554312) (lf 7010438364923710062604) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9187586568371679461560) (lf 936849889374634032) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805829789) (lf 17046683659) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 7674566191972782178324) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293455) (lf 972891874627551300) (lf 3293455) (lf 3293455)))) (node (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 112155286732840) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 15033172058) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755045) (lf 8781587010278994346006) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 109962706092076) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 101166881923120) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 8781587015776552484896) (lf 1007667) (lf 1007667))) (node (node (lf 10478164982626875768844) (lf 1026922976333217803) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356244511) (lf 1144037459110920244) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 8781370831999322030092) (lf 6241820749) (lf 6241820749)) (node (lf 1941725) (lf 8560289146082511536176) (lf 1941725) (lf 1941725))) (node (node (lf 8265006124671624773776) (lf 774704903854850076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 999900282278887444) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 8560262138778398425162) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 9150449837458353291292) (lf 29140078370853) (lf 29140078370853)) (node (lf 126457663250626) (lf 139651399532616) (lf 126457663250626) (lf 126457663250626)) (node (lf 107598678076773038304280612) (lf 6493974572352735019030) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1008918473160097832) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 136354743648356) (lf 6375989319) (lf 6375989319)) (node (lf 136355080077512) (lf 999900282681540634) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1237141) (lf 774704900767711243) (lf 1237141) (lf 1237141)) (node (lf 12819308695) (lf 9150611975841031946284) (lf 12819308695) (lf 12819308695)) (node (lf 6376022087) (lf 1103500669920936016) (lf 6376022087) (lf 6376022087)) (node (lf 2040053) (lf 8560181053094384680996) (lf 2040053) (lf 2040053))) (node (node (lf 4228128799) (lf 112156226453515) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 112162668904506) (lf 140200551866527) (lf 140200551866527)) (node (lf 6376087583) (lf 909828289194442764) (lf 6376087583) (lf 6376087583)) (node (lf 17249067257) (lf 936859785516154954) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9150593979034708475980) (lf 15638012103) (lf 15638012103)) (node (lf 56631493189671) (lf 101165136642070) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 15301640232) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 1103500665894404116) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315693613) (lf 7010555469509138186272) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139169) (lf 116553870016523) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 1008916274136809524) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 7010429357724455305228) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 139646433181707) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 109964048269376) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555800657) (lf 8781559983183671934988) (lf 53332555800657) (lf 53332555800657)) (node (lf 3449251) (lf 1044939574134472766) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13422952580) (lf 3195205) (lf 13422952580) (lf 13422952580)) (node (lf 10994466657705893576714) (lf 9372062967922403770396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132727140427) (lf 9150593983432754987092) (lf 51132727140427) (lf 51132727140427)) (node (lf 127008828350631) (lf 999881586957123606) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 7527109346167288709164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322191048) (lf 792723702625468452) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911023) (lf 891800691847757856) (lf 16040911023) (lf 16040911023))) (node (node (lf 711654513434574986) (lf 116553870114827) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 855787295844155546) (lf 14227767348) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961242) (lf 7674521151578461880332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 1071957878195994672) (lf 1007675) (lf 1007675))) (node (node (lf 15100813471) (lf 837755296490520604) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 126456722931776) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 8560027921910960783380) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227925) (lf 1071978764487606340) (lf 3227925) (lf 3227925)))) (node (node (node (lf 112709673787525) (lf 3342667) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 136347495333928) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 15435874394) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500754985) (lf 828750302701420570) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 134703463465030) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 8560289137286418513952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 1144016568389681163) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705567) (lf 15435874356) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 7453232280287582666764) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 972881985465417790) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 918820090991247388) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 9371900862525073948744) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13060754226330580041762) (lf 972858889278619668) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3522845) (lf 8560289163674697580624) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 900805693421453340) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 8412670172889455689804) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425509) (lf 7969714098252183502870) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302673) (lf 3211609) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1144026463994478632) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 9372063008604333998182) (lf 14027448519) (lf 14027448519)) (node (lf 15906463915) (lf 1044919782925172762) (lf 15906463915) (lf 15906463915))) (node (node (lf 14563942551) (lf 918820095219302428) (lf 14563942551) (lf 14563942551)) (node (lf 12013854871) (lf 139649520484396) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419557378146326) (lf 999917872787210328) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8523817079) (lf 8560289139485441769508) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596059) (lf 13691347020) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 139653010940110) (lf 1044936278015803404) (lf 139653010940110) (lf 139653010940110)) (node (lf 17249018049) (lf 1071967774337515594) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 127005338427555) (lf 1026906483659063324) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 9371972922318135263308) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 999900282413105174) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 16643981352) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 134700241289238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941709) (lf 101165807730720) (lf 1941709) (lf 1941709))) (node (node (lf 50029859676187) (lf 327691) (lf 50029859676187) (lf 50029859676187)) (node (lf 32439015923739) (lf 1117002666804314164) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272277) (lf 7674512144379207122956) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988130267224) (lf 936849888971980842) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 35736342732817) (lf 15033171979) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197630113) (lf 112163071557696) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 8560289126291302236172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195149) (lf 8191291221909447508030) (lf 3195149) (lf 3195149)))) (node (node (node (lf 352267) (lf 3162439) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 954857684640038952) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 9371972926716181774420) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 7969885235038023893014) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570224147) (lf 3359091) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 7527136367765052981292) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322158224) (lf 1103509463061299236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140203773452463) (lf 7674737335355692335136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 425995) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 125351037190196) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 828747003226963980) (lf 1810525) (lf 1810525)) (node (lf 1711434936395595868) (lf 891809487940780080) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 15100813469) (lf 85767947091996) (lf 15100813469) (lf 15100813469)) (node (lf 15235375299) (lf 918844281186779208) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 7010555462912068419604) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227927) (lf 8191291226307494019142) (lf 3227927) (lf 3227927)))) (node (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 12482723880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062963875027697804) (lf 1144050653250650202) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 57731139051561) (lf 7674566195271317061658) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10537312403) (lf 3441021) (lf 10537312403) (lf 10537312403)) (node (lf 1532083) (lf 954857685043019820) (lf 1532083) (lf 1532083)) (node (lf 102762974726246480931749908) (lf 122058139672670) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 828759099465662500) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 1026926274868150279) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405487) (lf 8412580091001303466042) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 7453250294686092181516) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 111063023042628) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476967587) (lf 1026906483658752028) (lf 11476967587) (lf 11476967587)) (node (lf 6912811079) (lf 1117002666804461640) (lf 6912811079) (lf 6912811079)) (node (lf 15369789603) (lf 8560181044298291658772) (lf 15369789603) (lf 15369789603)) (lf 3277089)))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 7822338307344378200092) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 1008918473160212556) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099005867797004452) (lf 828753600967917590) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1433739) (lf 3440987) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1117009263874179112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 792710508485935116) (lf 14966972619) (lf 14966972619)) (node (lf 15235375275) (lf 8191264180520473935898) (lf 15235375275) (lf 15235375275))) (node (node (lf 1319061) (lf 1026906483658555399) (lf 1319061) (lf 1319061)) (node (lf 1107989974287270054) (lf 1144016568389681204) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5973385289) (lf 5534689831825006821388) (lf 5973385289) (lf 5973385289)) (node (lf 1040503) (lf 101166210383910) (lf 1040503) (lf 1040503))) (node (node (lf 10805829787) (lf 14228217940) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 123157785346106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621381278) (lf 891789696731480076) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3187075) (lf 1071971072872398928) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 9150593952646429409308) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 9372062994310682837068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726957799) (lf 7674701301061115166742) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14026940557) (lf 3539301) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 918828887084269612) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632368042000) (lf 1103509462121775126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906480301) (lf 972878685319921696) (lf 15906480301) (lf 15906480301))) (node (node (lf 85231410240267290920763402) (lf 94564040146955) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 1008918473160097844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930377) (lf 8781316788803793485836) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 8781541985277836836906) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10625612834976808796176) (lf 1144039658134208519) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933595480224) (lf 9371900858127027437632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025212113) (lf 828747003763834900) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162383) (lf 8560289153779092930622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1400971) (lf 3293511) (lf 1400971) (lf 1400971)) (node (lf 12550791339) (lf 11543085096) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162573) (lf 139652204838996) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076843046387410583718) (lf 8781559988681230073878) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 101166210834470) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8781541979780278698016) (lf 974931) (lf 974931))) (node (node (lf 18143888187405) (lf 900822184887795723) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 1026943867054456884) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 8781343810401557757964) (lf 6241869853) (lf 6241869853)) (node (lf 2105533) (lf 8781541988576371720240) (lf 2105533) (lf 2105533))) (node (node (lf 12953329809) (lf 1144000075715117084) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021443) (lf 112163608428616) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005126304) (lf 855785094202769428) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195163) (lf 8560262136579375169606) (lf 3195163) (lf 3195163)))) (node (node (node (lf 6346382602072256233604) (lf 3293521) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1116998268757737512) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9371972933313251541088) (lf 1695823) (lf 1695823)) (node (lf 128108608659657) (lf 7453232287984164061210) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14295474325) (lf 3359103) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 1008900880974168108) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 1103500668712976446) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1859795) (lf 101166076166180) (lf 1859795) (lf 1859795))) (node (node (lf 8117288054694580748428) (lf 918844280247222279) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575583) (lf 8265042167208377647162) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034767) (lf 828759097855049740) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304358887615) (lf 127555697705028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013854883) (lf 8264979100320919928860) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 9150593976835685220424) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859779) (lf 8781587009179482718228) (lf 1859779) (lf 1859779)) (lf 3211559))))) (node (node (node (node (node (lf 155659) (lf 3408169) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278210) (lf 126457259802696) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 57731139018789) (lf 7674539171474529533974) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253963) (lf 3473749) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 1117002666804314152) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 9372063005305799114848) (lf 5302214727) (lf 5302214727)) (node (lf 128108541542600) (lf 7674611231267590848538) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1252017190627065862) (lf 3539327) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819308723) (lf 123156845821996) (lf 12819308723) (lf 12819308723)) (node (lf 6376071191) (lf 1103503967784779846) (lf 6376071191) (lf 6376071191)) (node (lf 958565) (lf 1044936279626416164) (lf 958565) (lf 958565))) (node (node (lf 1302559) (lf 13422911560) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 7822338323837052616762) (lf 12819325087) (lf 12819325087)) (node (lf 6510338079) (lf 8560081960708442816524) (lf 6510338079) (lf 6510338079)) (node (lf 1153061708850118846) (lf 999907981276201030) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 873787397950750852) (lf 3424565) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8412724216084984234060) (lf 14027399367) (lf 14027399367)) (node (lf 61029942616103) (lf 7674638250666331865110) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 927837191354318986) (lf 3408225) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1103478675661520916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130857051963562) (lf 828753601639006240) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14564139157) (lf 3489988619) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 918844280247222324) (lf 1581241) (lf 1581241)) (node (lf 53332287332425) (lf 6272559594774731063308) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 999900283486847014) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095707) (lf 737287) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 139650460008506) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018385) (lf 7969885229540465754124) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 1071978769453793374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187973) (lf 3522881) (lf 1187973) (lf 1187973)) (node (lf 1333122667527872548) (lf 126454307012636) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 927853687049044106) (lf 8412724220483030745172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608413863) (lf 909809593067536406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 3309933) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1116987273641361452) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 1103496268653133856) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503584176538181550126) (lf 7674701306558673305632) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102814874558611) (lf 105557411659787) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 116554273030196) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 675616914483101708) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854496202495295672) (lf 972878686393663536) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 106113677910173) (lf 1144050654123114616) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033730115) (lf 8486529200181396406336) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 7969714097152671875092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326223) (lf 999917870841004100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 81000833945388945089052676) (lf 3195211) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 6040223784) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1117015860944044122) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498697) (lf 8560262110191096102934) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004465171) (lf 3506553) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 9150485875051465343020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 116562394103954) (lf 134701986119728) (lf 116562394103954) (lf 116562394103954)) (node (lf 811091) (lf 8191327234213792120864) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 12482723847) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 15301640244) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 828752500785184780) (lf 6241820701) (lf 6241820701)) (node (lf 1941693) (lf 104465953226814) (lf 1941693) (lf 1941693))) (node (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8486457146985404858440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806307) (lf 1044936278552674324) (lf 6778806307) (lf 6778806307)) (node (lf 3391773) (lf 8191327260602071187536) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548899) (lf 3326251) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 9371810766343270563868) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 9372062992111659581512) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 720658408315027478) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 1026932871938015272) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 139653278580836) (lf 7449731143) (lf 7449731143)) (node (lf 16040960227) (lf 1044936278955327514) (lf 16040960227) (lf 16040960227))) (node (node (lf 14563860629) (lf 85765396856843) (lf 14563860629) (lf 14563860629)) (node (lf 16577454265) (lf 9371972904725949218860) (lf 16577454265) (lf 16577454265)) (node (lf 6375923735) (lf 1103503968455868496) (lf 6375923735) (lf 6375923735)) (node (lf 2007269) (lf 8560199067492894195748) (lf 2007269) (lf 2007269))) (node (node (lf 6375612447) (lf 1026932871938015243) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 9371864826031473524794) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 936849886958714892) (lf 8523603999) (lf 8523603999)) (node (lf 17249067233) (lf 972888582535184458) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794660253702) (lf 8412670146501176623132) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107668971721) (lf 9371954907919625748556) (lf 128107668971721) (lf 128107668971721)) (node (lf 65428391780423) (lf 891813891356016662) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5435957261) (lf 3539297) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1103509461987557396) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 792721499911225376) (lf 7315497005) (lf 7315497005))) (node (node (lf 1777849) (lf 6040125451) (lf 1777849) (lf 1777849)) (node (lf 1531963) (lf 1026930672914726964) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987481672) (lf 666609715228344332) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 13872496543863466164312) (lf 7305703380186586021930) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966841503) (lf 1026943867054456839) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 9150485886046581620800) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332555735073) (lf 7969930265536739541004) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 7674737351848366751806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3227973) (lf 1138699) (lf 1138699)) (node (lf 10994520702000933650442) (lf 94561490010152) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162635) (lf 9371954912317672259668) (lf 59928820162635) (lf 59928820162635)) (node (lf 135805726941383) (lf 1044917583901917206) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 837764094731173932) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 134702523777060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 972865486348386336) (lf 17114718415) (lf 17114718415))) (node (node (lf 837756402579759242) (lf 6040223755) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 846779546229620890) (lf 1117009263874179124) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357895706) (lf 8559964867118130970636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007725) (lf 7305766433879904206896) (lf 1007725) (lf 1007725))) (node (node (lf 123708011454623) (lf 864776894657396764) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 136352327729216) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 828753600833699860) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277077) (lf 1071984262045827140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 95118293082253) (lf 3391821) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 139646432870440) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 1144040757645852762) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273269289) (lf 720660607338283034) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801122309) (lf 3375485) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 8412634126500250615852) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 108864000188486) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 918839882200645643) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893935505438) (lf 16643981364) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101304989) (lf 828755799320117260) (lf 15101304989) (lf 15101304989)) (node (lf 69826438225983) (lf 999903583229689918) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422871587) (lf 954848888547082268) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1008916274136957000) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 1071938082557165588) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 8781650092559614853200) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8265042150715703230492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132901) (lf 8191075027137100775446) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433745) (lf 3277145) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 1008922871206674472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 139654620758136) (lf 14966989007) (lf 14966989007)) (node (lf 16040878283) (lf 7453376403172240179226) (lf 16040878283) (lf 16040878283))) (node (node (lf 1515671) (lf 85767946993675) (lf 1515671) (lf 1515671)) (node (lf 12819161239) (lf 918836583665713204) (lf 12819161239) (lf 12819161239)) (node (lf 12618104422856315682838) (lf 1103509466550960216) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 8121147495) (lf 828755801064947750) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 116554273030155) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 9371900854828492554298) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269275294) (lf 7305766414088694906892) (lf 123160269275294) (lf 123160269275294)) (node (lf 17248821441) (lf 972891881070067792) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 10469720092) (lf 15503515811) (lf 15503515811)) (node (lf 1044953874766045382) (lf 126457528238156) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 108203214755541699262988326) (lf 1044936278686892054) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187981) (lf 3424613) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 17046683688) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 1103490770423824406) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941677) (lf 891813892027105312) (lf 1941677) (lf 1941677))) (node (node (lf 50031738724379) (lf 1138728) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 1144024264971190324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762026697) (lf 7969660049559096819724) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303956300009) (lf 999900283755282474) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 53328528777233) (lf 1144037459110920203) (lf 53328528777233) (lf 53328528777233)) (node (lf 7121298999747529801888) (lf 8412670166292385923136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600452128) (lf 8781650055176219508748) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 8191327250706466537534) (lf 3244301) (lf 3244301)))) (node (node (node (lf 614411) (lf 3211591) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 94564040146984) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 126458065109076) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266394310) (lf 8781541974282720559126) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 8265006130714777223212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 1044925281758674980) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712428351662) (lf 7969885240535582031904) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18143888236565) (lf 1138740) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 737332) (lf 12685107357) (lf 12685107357)) (node (lf 6510321755) (lf 7010456379322219577356) (lf 6510321755) (lf 6510321755)) (node (lf 2105589) (lf 972874282441408560) (lf 2105589) (lf 2105589))) (node (node (lf 106113677893777) (lf 1008892084880736284) (lf 106113677893777) (lf 106113677893777)) (node (lf 1017928978064261315) (lf 8265060189303468556360) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9445746397716005191888) (lf 792714902841458708) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277079) (lf 8560226107782356140102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112710479093893) (lf 3211601) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 1116994970222805032) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 8486529217773582450784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500509225) (lf 7453223280784909303834) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408787) (lf 3473789) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 8412670155297269645356) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 134705074077790) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 7969786163542802956324) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682637) (lf 1026926274868150283) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405471) (lf 105565599039546) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008927826794610844) (lf 8191120057635816423436) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 14093884496544365527102) (lf 114361557975108) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013838499) (lf 10469408796) (lf 12013838499) (lf 12013838499)) (node (lf 6912794691) (lf 1144024264971337800) (lf 6912794691) (lf 6912794691)) (node (lf 1892579) (lf 8781541973183208931348) (lf 1892579) (lf 1892579)) (lf 3326241)))) (node (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 918820091930968092) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745221) (lf 1026932871938129996) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008066820260004) (lf 828759098526138390) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695883) (lf 3490139) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 1144030862041055272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 134702523580428) (lf 16040714443) (lf 16040714443)) (node (lf 130857723248842) (lf 8560199061995336056858) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 12416458901) (lf 1026906483658555403) (lf 12416458901) (lf 12416458901)) (node (lf 1107989974287270038) (lf 1026926274868150324) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8120901717) (lf 5682263784414951669772) (lf 8120901717) (lf 8120901717)) (node (lf 974951) (lf 891813892429758502) (lf 974951) (lf 974951))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 125356808634426) (lf 175926222913568) (lf 175926222913568)) (node (lf 139652943691934) (lf 972854491232108556) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195139) (lf 999917876880851032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 9371954881531346681884) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175202411205714526218) (lf 1008922871206723668) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777095) (lf 7969849206241004863510) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 954857684640104492) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 1103509462390210586) (lf 114912858317001) (lf 114912858317001)) (node (lf 1957999) (lf 999900283084193824) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 1008900880973791243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 1026932871938015284) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 5903633720499123699724) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812360920) (lf 101166881472560) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10625756950164884652048) (lf 15435874315) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602264933327044768) (lf 12885639232) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025212065) (lf 828750302298767380) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 1044943972181000260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1663115) (lf 3342663) (lf 1663115) (lf 1663115)) (node (lf 12550758563) (lf 1116987273641295912) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 9372062998708729348180) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 7969930271034297679894) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 7822320301741961707564) (lf 106114751766673) (lf 106114751766673)) (node (lf 745555) (lf 134701315031078) (lf 745555) (lf 745555)) (node (lf 974899) (lf 7969930276531855818784) (lf 974899) (lf 974899))) (node (node (lf 10478164982626875818004) (lf 918836583665713163) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 864795044787617948) (lf 1035951066443415604) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510321749) (lf 6493974566855176880140) (lf 6510321749) (lf 6510321749)) (node (lf 2007277) (lf 7969930285327948841008) (lf 2007277) (lf 2007277))) (node (node (lf 15100813457) (lf 774704901304713244) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397715736690848) (lf 101165002424340) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244315) (lf 8781623065464292442182) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7526974222789667537028) (lf 3342673) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 918844280247222312) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 126458870415456) (lf 5436465227) (lf 5436465227)) (node (lf 136904835915977) (lf 828755800259641370) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461703204) (lf 1026915279752085548) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098999269653364884) (lf 134703462531140) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859763) (lf 891813892295540772) (lf 1859763) (lf 1859763))) (node (node (lf 8117414157133615939732) (lf 954873077803057159) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114341567) (lf 8412616119798322495546) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701915) (lf 7010555458514021908492) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388959) (lf 130854232637508) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15235080355) (lf 8412553052910864777244) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 9371954905720602493000) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859747) (lf 8191327227616722354196) (lf 1859747) (lf 1859747)) (lf 3227943))))) (node (node (node (node (node (lf 286731) (lf 3457321) (lf 286731) (lf 286731)) (node (lf 29139809902627) (lf 8412580074508629049372) (lf 29139809902627) (lf 29139809902627)) (node (lf 126457260597442) (lf 9150620998433449492552) (lf 126457260597442) (lf 126457260597442)) (node (lf 59930162274341) (lf 8191048005539336503318) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 385035) (lf 3490133) (lf 385035) (lf 385035)) (node (lf 103915460059277) (lf 954875276826345512) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 126459138850916) (lf 6375989323) (lf 6375989323)) (node (lf 1117020816129425608) (lf 7453277323980437848090) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237139) (lf 85771235328007) (lf 1237139) (lf 1237139)) (node (lf 12416606375) (lf 9371954890327439704108) (lf 12416606375) (lf 12416606375)) (node (lf 7986683975) (lf 1103509465343000646) (lf 7986683975) (lf 7986683975)) (node (lf 958549) (lf 1071957877390688292) (lf 958549) (lf 958549))) (node (node (lf 2214846491) (lf 1144024264971190283) (lf 2214846491) (lf 2214846491)) (node (lf 17114325179) (lf 918836584605384762) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 101164465553420) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153061708849987774) (lf 1044943977549987910) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 9371864809538799108124) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107668906183) (lf 8486511192379956658252) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273252903) (lf 7969786155846221561878) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 15033172008) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 134702523645972) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 828755800662294560) (lf 1941613) (lf 1941613))) (node (node (lf 1515681) (lf 105557411561483) (lf 1515681) (lf 1515681)) (node (lf 16711688377) (lf 954873077803057204) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 1044936279760633894) (lf 2089207) (lf 2089207))) (node (node (lf 14966579355) (lf 737291) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 9372062984415078187066) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 8781541968785162420236) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326211) (lf 1071984267011932264) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646725) (lf 3547567) (lf 1646725) (lf 1646725)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 936831191234412566) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 3342701) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1144008871808237612) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 1103500666699710496) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 7969849211738563002400) (lf 17114718439) (lf 17114718439))) (node (node (lf 102815008776339) (lf 109955995041803) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 1008922871206674484) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 7305586270103599759372) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 999900284157935664) (lf 1040507) (lf 1040507))) (node (node (lf 123705863954589) (lf 774704900767809564) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570601027) (lf 125357211287616) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 8781370836397368541204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178773) (lf 1044953867785797700) (lf 3178773) (lf 3178773)))) (node (node (node (lf 81000834017446539126980612) (lf 3244363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 123151745187880) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 15301640282) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273498665) (lf 8781623039076013375510) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995960976) (lf 7822338316140471222316) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 1103500667773452336) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 8560262115688654241824) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 12482723851) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956079) (lf 1117018059967332404) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241755165) (lf 8560027917512914272268) (lf 6241755165) (lf 6241755165)) (node (lf 1810621) (lf 891817192172601406) (lf 1810621) (lf 1810621))) (node (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024067) (lf 1071957876316946452) (lf 6913024067) (lf 6913024067)) (node (lf 3440925) (lf 8560262142076933308496) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29139809902597) (lf 7527172387765978988572) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453701) (lf 954875277229064268) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 7305631311597431685142) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723245044590002182) (lf 3424599) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 13690830888) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 136354877866086) (lf 7449862223) (lf 7449862223)) (node (lf 16040960203) (lf 7453340374375221149722) (lf 16040960203) (lf 16040960203))) (node (node (lf 1319063) (lf 837755296490422283) (lf 1319063) (lf 1319063)) (node (lf 12416508055) (lf 126455380754476) (lf 12416508055) (lf 12416508055)) (node (lf 12618104422856315781190) (lf 1103509466014089296) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2007253) (lf 8560226089090658467876) (lf 2007253) (lf 2007253))) (node (node (lf 2080595991) (lf 13690830855) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 954865381624414266) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 972878683977744396) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249067201) (lf 999910180299456586) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 116558702215196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335817) (lf 125358016593996) (lf 14564335817) (lf 14564335817)) (node (lf 61029808136231) (lf 936849887629803542) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 3342691) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1144039658134208552) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 1103472078725873686) (lf 53331750395921) (lf 53331750395921)) (node (lf 1639370194458083372) (lf 7305703374689027883040) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 972878685320429716) (lf 123151745089547) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576115739) (lf 1035937872303685684) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622493385) (lf 7305577262904345001996) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693419988264583272) (lf 8560081977201117233194) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 8265060184905422045248) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 8781587004781436207116) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 7969885257028256448574) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 3260741) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 864785690750451752) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 125358553464916) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 1071939182068793366) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3422724115) (lf 3342703) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622121) (lf 102266124582956) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 1103490771363348516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114718383) (lf 999887084515262496) (lf 17114718383) (lf 17114718383))) (node (node (lf 837755303000948874) (lf 125351036878859) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 855786745484361882) (lf 1144030862041055284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584816600607743361050) (lf 8781325796003048243212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007709) (lf 7674701315354766327856) (lf 1007709) (lf 1007709))) (node (node (lf 10805813393) (lf 918820090991149084) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 139650862661696) (lf 15235342531) (lf 15235342531)) (node (lf 141302345441489) (lf 8191120062033862934548) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326229) (lf 7674755370644922777670) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112710479126669) (lf 3457357) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 102260621656104) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472298815690) (lf 16643981402) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 66527500738633) (lf 7305631313796454940698) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182836931262867980292) (lf 3391869) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 112161729380396) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632900) (lf 134704134553680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007267) (lf 828755800930730020) (lf 2007267) (lf 2007267))) (node (node (lf 88521223348365) (lf 105559156588555) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070832476190) (lf 17046683700) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 7010528436916257636364) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529118) (lf 1071961177267748926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6644097059) (lf 85767947190300) (lf 6644097059) (lf 6644097059)) (node (lf 4899528771) (lf 1026930672914874440) (lf 4899528771) (lf 4899528771)) (node (lf 1876195) (lf 7674737328758622568468) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 8560289168072744091736) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 109961632350236) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 9150539935839179931724) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611234) (lf 828752501456273430) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1695889) (lf 3359067) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1026937269984591912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 1103463281961631756) (lf 16040730831) (lf 16040730831)) (node (lf 16040878251) (lf 7674737332057157451802) (lf 16040878251) (lf 16040878251))) (node (node (lf 1777815) (lf 1008892084880637959) (lf 1777815) (lf 1777815)) (node (lf 16577454231) (lf 102260621656116) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 1103512765085892696) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 828759099599880230) (lf 991351) (lf 991351))) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1026922976333479994) (lf 175926223028272) (lf 175926223028272)) (node (lf 139653010940062) (lf 7453340366678639755276) (lf 139653010940062) (lf 139653010940062)) (node (lf 1157564758855778496) (lf 999913478834339920) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1351813) (lf 3244351) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 8412724189696705167388) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 128108608643271) (lf 1071957876451164182) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 3457381) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 864785690750517292) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 1103500666028621846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676941) (lf 909828290536620064) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738740763) (lf 918828887084204043) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 954875276826345524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564368585) (lf 8191020978444014092300) (lf 14564368585) (lf 14564368585)) (node (lf 141303956185305) (lf 1044936280029069354) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 53330676293661) (lf 15301640203) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 116561118134336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944727638820388896) (lf 6493929535256949604372) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260685) (lf 8560262132181328658494) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155211) (lf 3227975) (lf 1155211) (lf 1155211)) (node (lf 12550774955) (lf 1008900880973791272) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 9371981933915436531796) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394278) (lf 7674755344256643710998) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 101166210785318) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 8191246169420499304480) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236557) (lf 136348770959412) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 136347495645236) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 7453178237092054122508) (lf 6241869909) (lf 6241869909)) (node (lf 2105581) (lf 7674737344151785357360) (lf 2105581) (lf 2105581))) (node (node (lf 123705863938193) (lf 1026906483658653724) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128323) (lf 8412634141893413404744) (lf 46734412128323) (lf 46734412128323)) (node (lf 8302034753247350751392) (lf 7305703368091958116372) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326231) (lf 8781587036667273412678) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112711552835717) (lf 3244369) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532857727317475340) (lf 1026926274868150312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472097464460) (lf 125359358771296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13282196222757368004680) (lf 8560027925209495666714) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117108525670547) (lf 3506557) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 116559775957036) (lf 1466515) (lf 1466515)) (node (lf 1098999269854716114) (lf 134705745166440) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023635) (lf 8191147092427720228900) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 12885426187) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117051) (lf 7822320309438543102010) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826911) (lf 8560054939110678544396) (lf 1826911) (lf 1826911)) (node (lf 141304358953199) (lf 118759604551748) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15235063971) (lf 7527109337371195686940) (lf 15235063971) (lf 15235063971)) (node (lf 6912860231) (lf 8412724213885960978504) (lf 6912860231) (lf 6912860231)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 8265060165114212745244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 13690945612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1099008067021611172) (lf 7010555464011580047382) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1433759) (lf 3539291) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 123151745499176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 1103500665357533196) (lf 14966972615) (lf 14966972615)) (node (lf 130857723248810) (lf 828752502127362080) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14563942549) (lf 10469212171) (lf 14563942549) (lf 14563942549)) (node (lf 1107986675349635222) (lf 12885426228) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288969) (lf 5903624713299868942348) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 909828290939273254) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819112095) (lf 1144030862041055243) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 9371972912422530613306) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 1071933684510654476) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1044953873154637912) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 8486529180390187106332) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1026937269984641108) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777063) (lf 8191210135125922136086) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1450129) (lf 3424615) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 94564040212524) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 1103472079396962336) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 1044936279357980704) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85232590957989897410068490) (lf 11543085063) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 13690830900) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 6272568601973985820684) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360888) (lf 891813893100847152) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207516225552) (lf 16643981323) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 8412724209487914467392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025179345) (lf 720657308803399700) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 1071965570347876420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1144008871808172072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344237589254090412032012) (lf 1026943867054456922) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870067985174806694) (lf 8191291199919214952470) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 900814489514475564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 680003) (lf 1103500667102363686) (lf 680003) (lf 680003)) (node (lf 1007715) (lf 8191291205416773091360) (lf 1007715) (lf 1007715))) (node (node (lf 10478164982626875817996) (lf 954865381221548043) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 15033172020) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 828750301761896460) (lf 6510321741) (lf 6510321741)) (node (lf 2007261) (lf 8191327243009885143088) (lf 2007261) (lf 2007261))) (node (node (lf 15101075617) (lf 7527046286976412385308) (lf 15101075617) (lf 15101075617)) (node (lf 55530505183301) (lf 954873078205808712) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746396616225063072) (lf 891813891221798932) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277083) (lf 8781650087062056714310) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 954873077803057192) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 9371981940512506298464) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899593) (lf 765696603612069914) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703188) (lf 11543461932) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098999269854716052) (lf 134704670638148) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1728691) (lf 936849888569327652) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615939724) (lf 109957203165195) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200686117039) (lf 8486403096093294919738) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034719) (lf 792710504794947596) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204310388927) (lf 909835988728627270) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013887651) (lf 102265050841116) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 8486529204579442917448) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 8560262109091584475156) (lf 1876069) (lf 1876069)) (lf 3260711))))) (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 105563585773596) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663258823) (lf 136352864600136) (lf 126457663258823) (lf 126457663258823)) (node (lf 107598678076773038304280644) (lf 8559982887014198624278) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 112156226453544) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 9371981942711529554020) (lf 7449731147) (lf 7449731147)) (node (lf 136355080093896) (lf 909828290133966874) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302679) (lf 85764591550471) (lf 1302679) (lf 1302679)) (node (lf 12819308711) (lf 125355869110316) (lf 12819308711) (lf 12819308711)) (node (lf 5973270551) (lf 1103509465611436106) (lf 5973270551) (lf 5973270551)) (node (lf 958517) (lf 7969849213937586257956) (lf 958517) (lf 958517))) (node (node (lf 2214846487) (lf 954875276826345483) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 8265060181606887161914) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523604059) (lf 891813890684928012) (lf 8523604059) (lf 8523604059)) (node (lf 1148553160883421374) (lf 1071965575314260038) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1409392645) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 954848888949997596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 123158993305676) (lf 14564270279) (lf 14564270279)) (node (lf 61029808365639) (lf 8781442895090918227990) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2214731789) (lf 3490145) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 134700107071508) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693645) (lf 828759099197227040) (lf 7315693645) (lf 7315693645))) (node (node (lf 1777825) (lf 116553870016519) (lf 1777825) (lf 1777825)) (node (lf 2039993) (lf 109957203165236) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 828743704692031500) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023655) (lf 1071957877524906022) (lf 2023655) (lf 2023655))) (node (node (lf 12819095703) (lf 1138778) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 8265042170506912530496) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 8191264172823892541452) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 891817184522174526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3178821) (lf 1646737) (lf 1646737)) (node (lf 90067113590792198824411146) (lf 139648446742556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 972859988790247446) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 7379535393577343860780) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 1103503965234642976) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 8191210140623480274976) (lf 16040911055) (lf 16040911055))) (node (node (lf 6862900449933387776138) (lf 112155286732811) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 1026937269984591924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961290) (lf 7453160222693544607756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 1044936280431722544) (lf 1007707) (lf 1007707))) (node (node (lf 12953329823) (lf 85765396955164) (lf 12953329823) (lf 12953329823)) (node (lf 5033746499) (lf 9371972915721065496640) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 828752501322055700) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195157) (lf 1044957166320730180) (lf 3195157) (lf 3195157)))) (node (node (node (lf 86321394720901) (lf 3293515) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403964965) (lf 426024) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 1144039658134208602) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500755017) (lf 8560289131788860375062) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 105564995944592) (lf 918828888023990316) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972369429) (lf 16443179076) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 8781623044573571514400) (lf 679987) (lf 679987))) (node (node (lf 121506572230805) (lf 12483387450) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823350956063) (lf 1144039658134208564) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 828753600296828940) (lf 15101305045) (lf 15101305045)) (node (lf 1153055660864929980) (lf 909831590682116158) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 9150539933640156676168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024035) (lf 891794094777991188) (lf 6913024035) (lf 6913024035)) (node (lf 3490077) (lf 8781623070961850581072) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 7822320292945868685340) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964805) (lf 8265096220299510841420) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304034852) (lf 7674566193072293806102) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1187979) (lf 3490135) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 1117004865827602472) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 139653412798566) (lf 14027448523) (lf 14027448523)) (node (lf 16040960171) (lf 8191210137324945391642) (lf 16040960171) (lf 16040960171))) (node (node (lf 12416458903) (lf 900805692213133323) (lf 12416458903) (lf 12416458903)) (node (lf 12819259559) (lf 136350985551916) (lf 12819259559) (lf 12819259559)) (node (lf 12618104422856315781142) (lf 1103503968992739416) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2023543) (lf 8560262117887677497380) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 13690830859) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 8412670162993851039802) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862815) (lf 999900281742016524) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249018081) (lf 1044946176573243466) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 9150539909450900865052) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 9150611993433217990732) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 972878684648833046) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 15435874344) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 134702523662358) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941733) (lf 7969786161343779700768) (lf 1941733) (lf 1941733))) (node (node (lf 1269787) (lf 327687) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 13422362676) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 7453151215494289850380) (lf 136904298930389) (lf 136904298930389)) (node (lf 1693419988264583256) (lf 909828291207708714) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 53328528793629) (lf 15033171975) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695665) (lf 8412634137495366893632) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 8560262104693537964044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 7969930293024530235454) (lf 3178765) (lf 3178765)))) (node (node (node (lf 221195) (lf 3342661) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 918828887084204072) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 9150611997831264501844) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407143297191) (lf 7674737329858134196246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 9150422824656682041388) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 1103500666968145956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773452495) (lf 1071944679626932256) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 837756402512576650) (lf 425991) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559227) (lf 123151745499188) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825607806998102042) (lf 6272586616372495335436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 893021) (lf 7969849220534656024624) (lf 893021) (lf 893021))) (node (node (lf 12953329821) (lf 954848888546983964) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 7822338331533634011208) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 828759098391920660) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162391) (lf 7969930297422576746566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112711552868493) (lf 3490125) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 1026922976333217832) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769868) (lf 17046683738) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66527500738601) (lf 7453205266386399789082) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 9371864818334892130348) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 134704671424600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 8560054952304818077732) (lf 2007251) (lf 2007251))) (node (node (lf 103914654638229) (lf 1008911876090232843) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575611) (lf 1144050653250650164) (lf 12953575611) (lf 12953575611)) (node (lf 14832803997) (lf 7305676342096147333132) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544902529086) (lf 108863999754308) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 1008892084880834588) (lf 11208532131) (lf 11208532131)) (node (lf 5302198343) (lf 13422510152) (lf 5302198343) (lf 5302198343)) (node (lf 15369789635) (lf 7969885233938512265236) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 8781695132953935151192) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 9150485866255372320796) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 9371900864724097204300) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041039229092) (lf 8560027923010472411158) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1302667) (lf 3391835) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 14227767336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 16040681643) (lf 7969903251635556663322) (lf 16040681643) (lf 16040681643))) (node (node (lf 14564139159) (lf 1008892084880637963) (lf 14564139159) (lf 14564139159)) (node (lf 855785096216887446) (lf 12482723892) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288981) (lf 1103509466953613406) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 855785095410728998) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858207) (lf 14227767307) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 12482986042) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621381278) (lf 8191210129628363997196) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162371) (lf 1044949475108126800) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504802) (lf 123155772080156) (lf 126455515504802) (lf 126455515504802)) (node (lf 50033081294923) (lf 139651667968076) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608643239) (lf 7305766419586253045782) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879456909) (lf 3506533) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 900814488306352172) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1103503964563554326) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906676909) (lf 936849888300892192) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707987) (lf 954857684640038923) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957843482) (lf 112156226453556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885013) (lf 8559955859918876213260) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185273) (lf 1044928579018194986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293649) (lf 15301959780) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545760) (lf 9150539929242110165056) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212121) (lf 8559964871516177481748) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326221) (lf 8781623061066245931070) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 1026915279751708712) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 136353669906516) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 8560199059796312801302) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 105564659515436) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 696403) (lf 134702523793446) (lf 696403) (lf 696403)) (node (lf 974947) (lf 8560181050895361425440) (lf 974947) (lf 974947))) (node (node (lf 15944730714125) (lf 139646432870411) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 139646433181748) (lf 12953559197) (lf 12953559197)) (node (lf 6241869901) (lf 8191048000041778364428) (lf 6241869901) (lf 6241869901)) (node (lf 2105565) (lf 7969885249331675054128) (lf 2105565) (lf 2105565))) (node (node (lf 123708011454621) (lf 10469310492) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150531) (lf 8486421118188385828936) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397716005191840) (lf 7969786154746709934100) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162395) (lf 8191327255104513048646) (lf 3162395) (lf 3162395)))) (node (node (node (lf 112711552966797) (lf 3260753) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532859376786243596) (lf 12885426216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472298815628) (lf 9150612004428334268512) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 136904835916005) (lf 828753601236353050) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10537312389) (lf 3539325) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 9150539918246993887276) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 134706147819630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 8560081973902582349860) (lf 2023603) (lf 2023603))) (node (node (lf 6936696433977169445004) (lf 1144019866924613643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575599) (lf 900822186095870010) (lf 12953575599) (lf 12953575599)) (node (lf 6510338139) (lf 8781415867995595816972) (lf 6510338139) (lf 6510338139)) (node (lf 141304358887647) (lf 122058139484228) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476983971) (lf 837755298638151708) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 123158724870216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 7969930269934786052116) (lf 15504007331) (lf 15504007331)) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 8412634117704157593628) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098593321028) (lf 1117004865827717196) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892455) (lf 792716002353086486) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 125351037190184) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1103472078591655956) (lf 16040714439) (lf 16040714439)) (node (lf 130857723052202) (lf 7969732118148251156512) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1515669) (lf 10470121500) (lf 1515669) (lf 1515669)) (node (lf 1107989974287171734) (lf 1116998268757737524) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120967257) (lf 6051198665889813790732) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 936849888703545382) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595743) (lf 123151745499147) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 126456320278586) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690051161) (lf 7453376395475658784780) (lf 53332690051161) (lf 53332690051161)) (node (lf 3285391) (lf 1071975470918910040) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 125354795368476) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980291) (lf 14227816532) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 8781505945485701529622) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1712273) (lf 3457383) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 1008900880973856812) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 134702523744288) (lf 123709085573321) (lf 123709085573321)) (node (lf 1648378493358686254) (lf 855771894694527008) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 87421711769747) (lf 11543085067) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 1117004865827602484) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 6493929530858903093260) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812229816) (lf 909828291610361904) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10625756967207516209168) (lf 16644137080) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 7305631310497920057364) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260687) (lf 1044946171204288580) (lf 3260687) (lf 3260687)))) (node (node (node (lf 42334217805837) (lf 3457353) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 105557411659816) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1035951066443415642) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961004) (lf 8265042159511796252716) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 134702523875376) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 8560226086891635212320) (lf 1007699) (lf 1007699))) (node (node (lf 10478164980977407000588) (lf 102260621656075) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244527) (lf 1117015860944044084) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321693) (lf 7305631306099873546252) (lf 6510321693) (lf 6510321693)) (node (lf 2007229) (lf 8781623053369664536624) (lf 2007229) (lf 2007229))) (node (node (lf 123708011454609) (lf 7822194192156302082076) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 936849887495585812) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 8781587038866296668234) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7527046286980775231620) (lf 3391829) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 1026930672914726952) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 136354475212896) (lf 6376005711) (lf 6376005711)) (node (lf 1117020816129425608) (lf 7305676349792728727578) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 954848892909928580) (lf 3441023) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716796102272647188) (lf 1144008871808548908) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973368903) (lf 134705744511044) (lf 5973368903) (lf 5973368903)) (node (lf 1108019663920054450) (lf 972878685588357156) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8117414155484147122316) (lf 13422362631) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200686117023) (lf 109963645616186) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510338127) (lf 7305703363693911605260) (lf 6510338127) (lf 6510338127)) (node (lf 140203773386943) (lf 936857586492899398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235113123) (lf 9371783744745506291740) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 125357748158536) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930162520101) (lf 8560289130689348747284) (lf 59930162520101) (lf 59930162520101)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p36927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127432e47bf8b3a06f2046c7bf011945ee0898320a2f314ec2ee5177885201228bac0c522e7124c0515171a1ea01928b7c2bb05c91f2e46487caa2db073c1de47b9872606e23ccc08d0f321ee28b5c44509991eee04688630f7544b689681bca2d303148b3486391d2218a8b3c059056a028a8b2c0b722c70adc0515161812a0284170515f8942166a087c321021e0c628aec09505c91f0e3e1808ca2b7024404e82e0906f02343df88c9106e0daa8acc7b9011908861108228a2af06a419048d391de234c374515586ba0c828a9c32f06d545461c982d6a29f169c25b514d87220b9286cc8c9106d1e6e006808d21b21e6a8a5c0a109a1409e2d3847f204d212e46b884aa29307c414c485b9072216a87ad0f50119451e01c8281228b07c410c51438f76023286dc32f011a436c09c5027811a12dc81387b8a28344841cd513f816e0b7289ec03b221144ee0678102a273154c26d85770a9144de0d182b9071d44ae04e912a848f01441235135a22e090440288e0a22f1c0488b5133859e0e6a898c363072944be47e882d91de20b2896c7d10fdd44ae04882e4a2530304172512790f620e43db5125856e0b92891c1dd0bb9448646e883e8f4f1e9c43d511f85120b8288ec72d22371d4446d88ef11d9201646788048f571eac442511989a616c288bc7110e59445647e889791de225a46ec8df11b91f063e0808ca227223c454890090ff23bc43f509f8e0e0bac17e482ba13e20aa3b8c7190b021dc2888c2eb05f5443e330900c91f323ec47c90aea21b1254051510b8942165a879c0b321e544260f78218a193024404b90c8a2031c1c1759100a20f0924404c08d21b22022403c8e7100d441646b87faa20700f4081510185f6424419a50ff91f620aa87ec70705f642b439648179012205c16947b191d21ec2867d0cb05a540463748751202223423d6c7ad0ee122be37490cf115d43ee4748808a1f3075c1de50ed807e43b287bc18502aa023403190f58f72239c3d750f380aa00c403c50f190b61e9e04687a70f851ef63de808ca1df02341fb87bd10ab235c42a50ed83d208a2875c0cf0f3d43a601a9038902f23a440b50e780b6439624780a28f3f1e7c04647d191ae1f423cfc79f0f7d206e211865285ab02343e082d50f471e8c40d50e3807208623e7c8e70f9d1f761078ac08fa723243ee479f8f3e1f4c08150e1831a040a86fc679043d1f6647487d8a1bb12642cd485191ce214286dc7d921b323a43dd50d7874a0e3a86ac7eb0375052e02b814aa1a71f4c46487fca1a31fb43e3c8e90f8d433e47d88d08fff1e8c3ff42218ffe02343d187c08437086c0098220829f015c0a750cd83d2089a0a7c0d9029d432e046881511ce1ee2864c03700f1431e16190c583de08da861cffb0e55430600a8021043142fe3b787ad91f21eb4475c8eb0ea142f605e82e0a177015c0a750b9893a166a7fec7111ff942de04f838ea16b1c342b684f4a123424441541f983f207ec37f47ab8f56238a859c06d08ed42c6099815aa15f1c4484a5083a10620aa856c8db104323bc41047a991ba1ea441f8394a1570b2c1ca47998f3221c425950a98e360fc428650a783560e3c852c0a10b3142663a885b3213223b2851c7210e121e44192873ea14307cc011509f8f5a20ea84ec5af213721fc84cc8ef1145425e0da8396a12b1d143b8482390460e5c3d4883ea12723e4848c8fb103d423e17e904f8ea2413c411472f8e021cba46ac8d50dd1220646f8880912b225447d87e0a11b1c743c1508b913622a4418508990fa421e47d8894a10b2254841c8fb11b14206286887d111323ec444507f8fca41f646f8822a0f715c403681d502f941e61ab8766a0ef0afc12e50758ada1ad4236507387c6003442388e70f2d41c6395906f8b5e134e46e88df11491326264809509a541b638586150ec213d2835c7890e7941a6382851909ae13b213fc1f104fe0972833c49d208541961ba83468ba30f242e85063985a30d43308c32a0c32e7c3348a708e871e3c3a147f785a61fdc4738814a0bf0d441a5505d8122416e04a8592a0b31e3482bc3550ecd415646487d28c7f100c31ac6350c7e1bfa829c09b00454146381860f11671d44459904f91be23c20f9c1f303ea1bfa826c4970801412e38e8590a0932c3c1a88ba0a08f1284051504581ae138a821c19f0b2541063c88742a07f1c7c3a0503d8af616ca81dc56908ed40e62178048a06f1c243a150358e121c7439f50338b8a40c624984d0a05f0b9404e81e0a05b02f4024502b81820b8a814c0c1075a0b92813c8e710e1409638e87230cfd408e15d86d28ba3016c24b84428b9717442e587668b87170c2dc87668b2b124c26880910b2d16462ca809f0b214076248901ca04312442118402a03f12442118400a03b108c268501b8ea20e5447688ef107940662b883590ecd405e2b88766a02b151c809c751112a404647d88eaa01f07dc12e500d8e021cb430488db116323bc458500b8e8e155c355900984e6203e3a8880f119e23ca803c6b9200b15a43b350038dfa1bd40d081a3063540062a985489fff035c06f817a897f12fc26380a29ffb1cb43b78ffb91b23fe647d88f89fef037c0a44ff58a3e3fce28d8c469fe3137c27080229783154c3a3857709b6151a5d3c51f0a422e9a5d5cbc10a3a2eaa395c7010e55) (ReplayFast.packedGroup 6 0x12942d7522f8a4a13bc070818108ee06b425285b4a45b0d443b352118aaa48420ead121072d07160ea81c50145057e074815ea457146c90e522984aa1a72913c7510daa1cba912c8eb05d643fc19c5223a2361caa910c2550689487e1758338a43b446c397521b809e013490cc1b502b9485e89c9213113148560d683b6a4272374397521189b21532907c053090e22a2747c055016a028a71ec011043138163b1876508d901860dc91b700c13806700818d1c7938067028e01032a3a3a702c193031e065c7024e3d8322063c71e520d8f62214a6bdc2a7056635ea3e7c027007a029c90581030f9e1eba905c15900c14826385821ea40f17cc34d4837854a0e4c41b5205815211440148064a40702a4228802911d148062b58180a3ff36a43168d9ea3fb15a40a4801100f547ee018807aa3f3068406c8146a3ef1ae423a51f58c421afa2edc53b0bab176c3ab85d4a3e70ae417051f180c246dc0dd5041a0821d0c0f051ef815600a422b8064a35b1abc8d651ed806a10c402451eb818a0b82164c5fb059147a600f80d501ae1024322c6450c961bfa8f3c56f0ecd47961e683cb0dfd436e02882ab21b5202602882ab065e20221d8d0d322050eae1d883ab0ecd478e2488402a3c3124c21684d0852f0a3414b51df89b2151a8eec0c505c9476e23f88a8a3b3069c05151d787521d9a8eac6b10d41474e3658780a3a317b430a51cf871e0d4c8e242dd85760b728e6c4310259472e2f0860ca39315b43b351c7865e0aac3eb8807238e001c12551c7865e063c09c51c585e20d2a1b9c373014545d615c81ab22e9470e0d591b0a3831b4c8dfc5f30d4146f62d684b0a377007c20051b98376018c8dbc7b10fd946d6114800b07ed46ce24e8408a3630b1c82351af893a101a8d6c5ed0d4146ae3e487b2a353127420051a785d60cca8d2c45700c540e605f9038a2e3124420051598b5a06ea8a8c49109950a3e148828f0ecd435645490d48427180c109514f858e1b4a880c4eb01dd43de0d58592a06b0f041fb429788d601f2149c2970ec60a4a0fac21903ea1a82817c2c70ef20e3a800c77f0b313ff63588766975722cc3064ba7903e421c2a348fb8f661f4488148f78d660a6247ac75110860e5a479c481096523c63c49034902f0a8413081e7102e0922477c8d1114e16ba476c42923010c7e3e890e0862f0c5c37b831e91d301348b84221807e08823d6c7450f59239e05390f68ff700fc3fd48df88fe453a46bc2a522a123563a28ffc919f030481748cd974e2eaa081c1870205232e3a491008a9f1d1c2a7454b8e8e152a2a3c7470a8d182e381860a8c1b1c0c3064139809e04e2113c03f044d0196026806484930144124413b809e04ea09ec04f02790fde02083f680c30134030443b80a610ea116c03f045908a601f8228845700fc115443980a610e2031c04d00c50bfe38382fe85fb1c1c17e43018e0e0c02278c70509e113be38284ee85f71c1c17d424b80a2092a396c7010e591db63a2876c86671d24199454d8e8e15322a4c7470a91231e3a3900086731d2419c43378e920cda19ac74906691cc6380873089db1c14276476f8e8a1dba3b9c7450ee5183e381860e8c0f1c0c30346098e061822462c8df11a922f646f88bc911b237c44648c191de2312435c8ef10d52036477880c8fc723bc3f1479d91ae1e7245fc8d711811fd646b87f48f93235c3e448a991ce45623cbc8e70f2d218647388c6908b239c4304843908a210a419c845106520a642288289027211440947e9908a1fa2453c8a9114d226e454889a911f22a4447488591522212437c8a910dd1f9e45487e69177233c45f486d919e21b242fc8cf10bd22d646788b48dd323ec374483991f622ea356c8390d5917a641c85e8913f20e4466487b907221ea427c839109d1e9644f87a49193227c46548939192224a3f8c8c90fe1212647488488ea323dc3a848d191ea1d42462c8ed0ea1230e4798750915b23c43a846e991a21ba2356c8c50d591e9646186ac8bd322b42f4400d8f4a00323d0c7a100191e763ce800c8f2f1e5c00650e1819e00f4870519d830a4672888c707222144e63a391388ee31d143b8507780b241da835c70920d51d0e3848742a07f1c2481f427f80b209fa820c7092081407605f901ca067030c819444380b6110a03fc05500fd01f602a807c8c2f1c2c30b425d80b20972807c059201d1cee384873a89ef1c3427b407b80aa01ea03cc05500f1185638586148c3b1c2c30e46198e16186230dc70b0c3513f638684fc89f31c3427c44f58e1a13d227dc70d09f51cf6384873c8e831c243a0473f8e121cfa7fbc0571fed052602b8148828f015c0a3414d80ae0532826c3c92099468e01a902ca1d302fc87451a18f161d9a8cfc6b50ecd467602780cb02a604e2164c5f9004505e636682c882ef05e43b28176a00f1e4c1aa9006a2a71ae4236513b831e00fc89d50cd855e00fc0c791530776433241ac7570eca0ed23fdc2af031e0cbc866836d07771fec46b883487670eec3ac83b2a3370fe41e94869907221a28ccc7af0faf239c3eb41038192040a8cbc0bd056e463a8cac29b232702dc1725191818a463e19182e4a31b083c806518b83de087a8c4c1ef0439461e04880950b35461629d859090132024125518386460eda8c0c035009145fe20584b6a2fb)) (q (ReplayFast.packedGroup 6 0x271c4f889db041e278a4f8c209041627c24e3c9c513aa08444e353d784aa0a529eac1cf06ae1e341db53d3856e08da9e8c6a70c0d11762ae845ca79f1784330872d11b622c4469874b0c0d4f362b88180a797155426c84eca79321fc45185b4a77b155426c93bca78f1db47fd872ea373009c8dc53c5889a23ea9e1c87b09694f063d487308b9b16f42c945c98b92173213fc33b04fd4efe431843a8b9b17343b34061814e01829dec87f09d94eee27186fea7731bd437e832091f7009c064818711f64eca9dbc195220505c60b88766a47b1c54286888f24794ece0ac93b2a76b0a0403c53b3814e018a8ccc02d233146e60ac91b8a357009c05391aaa76318549d7c6f909f5475e2f58614875f0ebc8eb47a78f4e12d29d6c35302914eae4148300a7531c5439753a78e5a42b417e422183d208829d2d3070c1d43b615490eca74723e488b43a9875247729d0c71d0e754e7e0c381bca73b4b2c317539b8aaa4bea988d311213d4e6636d82fca72f1a2434385eb0c35239e02788e6a72b1784303465b90420c0232bc65b0de6195a8d5c15923554e4e37386db0a194e462b684faa71f1c443b6538d8d7201dc23b538b86c642ba9c4c8db270f208417d5385841e444298ad3150e614e0e10886a90c1d46ae03191ab01dd4e0643f88a326ff156c2d8506b8e3a41aa992c6a926494df626b90a8a6f71adc82c53378e420c9499b53798d6e1d9a9bbc4d709d94dd698382faa6e73e0c3168fa2a6e3210c481527f86b249fa976c75f25d94d861a88346a33302ac0c881570a8a46948cc9360a6df07941588228a6db15bc27a536b802a006c01093699fe213e2432c84b10c94d9e24f8402a6cb17cc35153638d8e17cc329427d857a09f417053618196055c09d535f8e4a1e0a433c43b0d7e2324433501786a6405a09ec54502794d7601e81950f814d6e1e886fea6b30aa41165357816601229aac89f0d7d4d4e01d861a83ab0754398535183be13142ec534f86b205f490080d321754a0e0e29346912b0d3c941415d912a05729a6c34f0ecd4d2e3918780a68b1a9c9a250578f26415a9a4c6e505fd4bde36c86db25ed4d1e2b585d8a5e71c941bd92f2a68b0f743368606a6871c44395526f8ab649ba934c5ed235a49a434d49558bd62552437c86f116d4d062f6824f0d391186461886d08c111ce3ab8755087a11ca99fc5530af6151a99ec3590d7201dc14c533b8d52082c1678276a37f016c02c91bea6071c1c98153398e3e4cde3c8873ca66b22b483e82faa6671e4429b873ea6631c04294855f24393cd679a8d9104c63d1a997c87d265b2224287532b8e3a4ca629e873e92ab19e430a492192aa03a4490532784d235aa992c20b0c1d4c8e9918d49088e350a991c44d08a23912990c3c70f354a6e94d85b0a63f07741de531d80b601543588474a637221427653198da61a8a98bc6bb0edd36e66dd8db902aa349a98ac8db1042427a989c2fd262320a4472872ea61f015400780590032087c14d530d80aa016414c82930d6e4ba2985c52d09e94c263049307916a209297ec35700aa015c97e5305926619bc4db5303a09e4442980c8db25ff208488852fd8ad6075c0be52fb89b213ba97cc677043d4bde27782fd25eb20a444352f38f1a1e12978c5750a914bbe1aa8055001e016400c905925db482414d52eb918622d430352e9801e006410f52e78e922302969c82925a54b96175908ea5c715ec2a452e1839e0eda96fc05500ae15ac0e8817ca5bb1eac27752db918a23fa96cc099011e0b8291cd23911594b5e92f84eca5ab1c0439588db1162230436e8608a5a7239439652d1857a07dc11b52cf856e4312966ca95150a0f7453e52cb8dae1b8c286426f8e0e2084460826f06014b260fe81ff0dfd4b1e44b88a30b614b16930835900f54b0e2cc92c18122133a95fc0c5099d3f0e7e185a30b5a3b327e1cfc30b4e3b2a95ec0b704f601f295dc7170edd4ae606092b7833a028a95ac0c12567067c05152b1893e101a957c2b505c14ab615a8279255707c412e52a99b22009c6f152a78cda300a952c6670cc22ffa47cc8f911b14a8e94c80a300ae0d2a950c44d088e34aa88ad1150a914a7e35186b108854a763e987b500c54a6e45388d0a20300b4880529980b20afc05152978ba24a56358869ca52703240678d1aa523037485d528f8bea4a3639386fea5170a840f3826104914a26245862107ed4a1e0508095046e004c024528586ba09141a242e7816e01f216fc2e701260b7a41fd07d107d4a0e1b7928185e20d1293fc57100ee060293ec5d70bb214ec266527b96d6299c3378b62a4f349e41de521586ba485293cd1750bb949de2f08608a4eb135c28b84eea4df135c93752738b021dc42d89271914e2402937c5170ee213bc44088fea4db1e443b3526b8fc6228a928d25109e949a6160827ea4cf128436952658172133a931c3290e7d498605c807ca4bf2214468525d8af6496e2a985b0a4b321fc45886070dc613b292bc56107c2117a92ac363066d494e2c0851f0b61494637c8614a49f20bc83e909ea49b095482f523f8a3648fc277524b8bda1a6a924c1d7076d491e1ae8346a48b21fc2c09243914616ba920c57b0a9548fe442923d91c61cba91dc8992473220427752378e221cba91ac2bf071d48ce2f885ef0045486e2af921aa463) (q (ReplayFast.packedGroup 6 0x308c2b28a34aa5b54b46158565147554b62ae855f144927bea968b390aca27baa96c55d0abe27a2a95c03b09f5491e857812f248d3106167901a982f31042ab8c16aa531c2417895278e421bfaa92c70711811ea63d4872caa4741bc9a1552185e20d32437c2cb10dd547e35488c0a6374c6c45b4a4d8422083c52650b38ae242caa8ec16b053552eea5d872aaa3715542b08c1aaa3315542b08b36aa2f232442c55158a2a4b5aa89c1cf030154264149508aa231a9ca87c3e125ad543629183df09d930862aa85611841542e26c92d6aa131b6c17d4c198aaa15842ad8c18aa0f0f84a36550585e20d2ca638148aa071bac3768652a66b1c1c99a550184122a52a7fc20f14b953f62c0876ca9f71c841928318a9f320e446c510f8bc21c4c88750ab86ba42aaa7bc51f188553d69838300a9e71d1438894cea8bb229c44788850e32135c2c0945ca9e30bc4393831ca8d3080ca3454478b02511a96bc70525ad21be0d6839a8c1b1c743c0445f88be21bc30654d98e265362a77c03900fd53b60ee85d6a6b70f3c9ad53aba7561d42a75c49b014553a61a782f106de0d1aa73c52529cb03a4a3b54e3a9c6539450c855d145153962af8565181d538e2b0855b0ac62872a70c03900f5537e0da88f4a9bb1494a3bd2f728ed0e663f48843036a0d4482f8345025e0d7490c839900ba0b2c14c5435a4b250d2a5ac0e925ee52d2a6dc20305f5419637b9064a9b3198439654d7904e20a444287510dbe13c2a6ac38529a71c943c254d1a84613c2a67c70724394e062c0938124e9533628b8c76a9970bc494754c98b024a6a8e2c1492389501ea038784a98f0bc4a62c3830689530e82f94c1868a52fe0d18148a97b22cc30454bb91b6225c5e054b9891e1342a5bc71f0cb952d6a30872ea967016ca58cff109e952be2c38546a95b1c642c387ac89a716c4269872aa9571c4490954a986aa49b2a53c7010e062d92a52c7892851528e9cb861ca69f1c549a754a1857e527e0d1838ea93b1c6c8085243912e490aa4dc12f243d5266292922f0e61525e07082fca92b130c05154938e121e3c3b35141a2821cbaa48c6e705f5523e0e080a2a91b0384097817ea9130e14a44522f8ae2236c471887f114e48baa45c78b269552263928786a12342448d354878e924b9638392e4a1070d8c88b9083234d521644288b6a15b427c8569116a9071c8c32e543fa87e23faa40c52528ff149c5fb547d863651ee0d080d9029151e6101861aa8ef1cbca12c8db104221fca125475818613429c4d3890e6150e63a29438a8e7236c3985399918222b446d907d27321cb2a38c1b502c151be0748a42a3af19dc8eb546da4be13c2a35c383063551a683e8300a8cf3d0475385a71e8951960e38329076d518e29f8432a8c3196c46d545f89b24cfaa2ec4ed0a1a10342d7545b8af64e8aa2cc83f0735515e0588798a31b19bc8c6523f89ae48faa2ad0871141514e83e8898a8a3005410f544f85b60a72936c70924d9513690f90912221512e47c872ea89316042d854478ee249c49bf544587be41a2a21c65d0caa19ec2005441910a238c9a153c98a2e03a40da93c924e948fe0748715247d379610b861a9bb337646f2876b1bc150fe46e9116a87b29140748c56a8771c043828b4aa873230446d9116a86f0d8c465543591b64d0aa19c5230a4a3002a18c2b505c950be46d872aa85b06d40ad542b81d206d46dd54298e3a1e12a13c1b51795506e05890ce998f506c2d185ad198d370e6e18df70b4e37eaa12c4ef28471b9c17e52258e924892a10c7450e224872a0fd11b0e61507638a921ca83733142d38d0ea833148c2928b30a69f147c90e4867890e219a8f8c56b269d436e05391f0831f063c86d4809831e20228dcc0a723714bb63ad92ec85af02c416b52c389264b0a8fac48b23e947a624f91e8a36301548d853d78d664f5a934c76324d104f60c8813ca54f198495351a58156469295cc2b9257147f62b591fca417009c90552418aa6490246fc0af11bd235e05688d691ab1c0446a503d8aa640f2985c567261510e623d843893e306944f85417834a05229d9c02727654e362b8938ca6831acc9a0531d8ad24c72999c329266549d62ad9274a58b02e4962429781720a5a081c03d020545de05e9176a0cb0d3c83253fb8f1a4fea925c6af249550560d293da84ff0afc13f53a18f124e829abc03126ad504e0d28ff6a11b1e24846500f857a403aa08c5530aba2622a07c6af136a2544359893f042201343528051127e09d44098707134a1d1c3a8540d809e014490f540b8942502616080a2a80f1bdc1a25405842209d2a01d0870a9950061788318a7ff1c643b653fd86ea1e0a9fdc37b26bd4fe6332820b0d5249da9fbc01d0022087a9fac44323594fce2f68618a53f4a7c34e53f18dfa0c72884c0352211400625081ab20014d660f49358a7df1e2c3c253ed807603fa50dc5550ac6158450d53eb8ace13da648c71b0e2a1c6464853e9818a03042ea53e78e4e17ac32953e5817a0b929f1c0e924dd29ee1f083df14f54a9660092a517f946c605991b0a7c300c42179356a7bf07941578226a3f702cc8fd50b18ab242c29eec5f70045430e38890c30ed910e61e1844708714d9e31d9366a7b7037c85d53d9805e106430183e493e312642cb49e38d6217e421f869a938f) (ReplayFast.packedGroup 6 0x59465ae8b2f16922cf4b25c5812bb12cce6078b6116662d045a695ab2bb15926101964b2ca2324c63f8c6d174232342bd91110e2e5922b2ac5ed0d661854359916f2c8a080c35d865f0d660d642b594932cae59446368c931742444438c9654a3e30714051806b23e1595e35983590ad6524cb2556558b0e5922b29c7150e59594638a872d11b620848888b972c9f59345d1564bac962daab26c587287d592e58b8b6d163a0d8c46a516f86b20a6c14a806b22dd592640f88291ff223943b6872d1925591e59e84ab165d3f061ed85231f81591638585ed0d66095434e86a10936591c22183cf2c89591e1b985ed0d660954350805b0d3a0d6403b85711bca4cf421f829b0576085417280c10046050c0be543fa87e4e3ab22c25506b20bc4ab9928f229e0d121b9c25511290dc61b8837298431acc2b59056982f308460b56438a422cbab20c1d12c814c261089308ac8313042ed563f89b21554aed53a5a74a0beab1ec66116d1557e108955eac771bd427a56398ba617742c681c4ac6f198c64656358aae57ea8aac71922a958ce336866f150158c63938654ac5f30fc2ab8c12ac5b19bc53b562187c25882b15cb0f04222daab14c4d90aaa15ac0978549242215d421a85d502c611baaedd5db11d5589e38c96110ed9445638c858709b644543b652638f1e14f4931562598da155462b562386a60e240a08346ac430f7c5ed561f87c20f7c5e8561d898245e2ad1c3872b460d12b0dc4c5097a028ab0cc56f09ed4d3e380934eac2f03e4b0ac56f09f54dd69ba8608a7bb17d49ee515591123fe426d85870a1e42540809154ac27161c9235611a226143ab07c6e70a91583626c924791b6236444b8ff9248e1522b05d5f3227158260578798a8971c44a2554ab8ee252ac47f532da65a236290bc51f242d581e21a8546a8e714942ad8703243a2304a85860328e509ce1228272ac0b222446c5603a5ea13c2b00d5db103d57fe1f083df17b157f61ae95faaa630844a9855fb8e32136c2c39115212957e66308555188d2a765448557153957de3c494292bd2164aafac073279953fe10894feabe315bcaf855f3825e05eaaf8d3330dea57baa7fd4ff158957be07c853709ed57b6193873eab97156cae555eb859e2a02af4c789211a1284a1455e78932164aa4ac4bb29293fee1ef8b228edf1cbc7fd876ea42f1c5490b47bb8f7610eaaf2c4a10b25578e3918782abc320f489954218e025082aefc4352421577621a846cabb7421c2a452458a46491483455d987b612ac291909da13a4f2aaebc89911024f2aaeac5752ba70d74a5254db85d2536aae8c3270e79573e35a8614ab9b0c9c3a055cb8aa630faae4c01d0042138aacbc0212b2d571e04a8598ab8b230447e876cab87230447e8772ab830f6c8345577825e55daadfc797108e0f92adec5eb0c3148ae38a922a983315d43c24c0f9832303a7d8c5471f621532837d06f0e5d30ee26c88c6981f303c2ae85531819303e607855718754a3636c92d6a44f1c2c2f5928c97bf2f3c2ae8bdea43b489c41482fb0dc21b6c90e52e389b24b8aaddc5710d6a54fa5f4cc4b0a522fa2adcc2cf07295066a0c8b3116be148c5a55419ab7250642948b24ab732ca42938b44ab6f015c83255b19892145c28f95b0ab673f9477285a71fd9565e00e84e32b2d51fe17c834498933124a3f95b2989331242908bdeab6b030c85952438aa6490aad9c51917f156c628e8be6ab5f1c044605243a27215dc92155ad8932126c3064fb1825e3ec2ad5c5810aee2d5aad4ca670cd22da2a0fc701283d41961a3834900b20be27d8c57520c93ebe02b805906913b1e7d78fb10b5a3b1a7d7c5a50b463b0a7adc5a71eb53b167628faf0b4e3eca17cc2f705f2008aad3c05700aa05fa847c707211d41968329598ab4b0dd41db522791ca489aad1c2c10f0556863aa8782ab3f0d14acec6950dfd566e07790d1037556663c683750f09565e38582f70be21bfaacac537065240daaa9c56f2aa5564e2bb9243178143ae01e90eaab2312ac5f75423a8461522ac7c6770e8156362b780f92b1714d427e551381f2544aac4c51509f9525e26a86e7292d561e17482faab0b082417d53ff8b0e4ffaac1c587271d560632c8655093e1002abfc6b512a955f638586b5202d525ea4b84faaaf707cc10c5579825e1532a57c4db295d554e29b9552aaef06b40bd557585e20e141a3557385e20e141a255718a7e40faa85c7472a1555be41e839aaadb06d4aa88160aad716042d753818a2e4e02ab4c6b50c35559e1089050aacb09a4180460d8f121832ab1c12f29d1558638a94ceaabf445caaed00d11b61b949c353758db64dd2aadc03700f1556644d95578d4e2342aaad4610e61554e07c84fcaaa31c1c3f287e920fa1d4437082fcaa9f4c1c93b542d8abe50b2aa6c4db0a8d552e2ae855318352956108820f14a9307e60f85570aa630a260fcc630aba307aaa4d07d2691551e39385f70dfd5516108820f14b5550e1789505aa0a034c1a555418ada54fe0398476aa7b1c0490e553b895616baa9ccc230aae3172911c701244554de9fb91c4aa6b1bec1a255338e5e080ca304aa384122a8aa98c20b14c94c269848300aa5f0bc41c08344975b14d427b4a03aa5e15742af8a1e940328045d68565140528062ae855f1401274e2b289d2aa5f)))) (q (q (ReplayFast.packedGroup 6 0x5cc624b83c908115cbe15d915d204546f620991bcae5b545c35f572b891a12042d756fb8d5e5beab94c48d0d855576628853118f14dd6aae86d726e95576aae872cae4f03a42b19476a4b715dc92d47ab8f564ea2b92c47b09655c8e3aa91d6ae43157c94d54ab8a3e52aaa20c4d70a36510427752d58e064b5436b86d529795c7e21a86bb048a1a7a96dd2db21295c7624c8442a4db1ac4936571b8ada11dab8cc1c706f20ecab8bc323039e0ecab8ac53b2ca15c4e3808565287149962319264aba715d4ae98396ad97146cb6592369fbf121423f848d1fbd5c4631686231f0943960cc805701864392b87c199028d05c60b98170a1af067486b570d82ca0522b85c74309a14f6622393d8a2e702fc0d59172ae1309740ff869aae0f0364a0b57058782103cb81c4eb07c55c0621680bf0b7a597ab7fc0b9091e118c03d96fd802a110ab7dc5ed0d395b6eb6d883cadf314dc47856f78a7e23c242ec87f10b95bd684f96f3a5ea49d260cc35d18315bc638a9310addf1adc4aa56ed8be648a2b75c47d0f3d5ba63ff822ca9bb156ca6e5093a126427a9b8d3712ce55b9e0db8798adcb157446056e381620e6ab70c69d048a487ab6fc353068d5b7621a869aadb720b4b6a56d9826644e25d6c56f01f22eb2b6bc0d1019213bab6ac2eb06695b4e26b850cada315bc83c56cf91664f42374c74905d61ba2b66c8210e920bac37488c10aa2525a96ed2dd0e555b2e46d96c990fe4dda910c35124415b1e35b93af0c355b1691482552a6948a63599228abdf193cb2e54658f22519216bc2a705ad56963c695a4966701dc59955958ade57baab7c7912b29559635c8de4a36306ac8d853d786a24f5a905c0a7241550a63c494288c2f1adc30b54a78e0e529a9e7c7210f1e0c9c99448378e064f3a3cfc03d0f3d11c60c4883688df11c43b0846e84df09bcab25459a8b2427a137c74b04da09bcab75565918222b441e907d2aca0e6aa8fc7032a3d49c62d7927121295b0e16d82d901455b062ab88acad7f17d420054298e3a1e041639428ad7b1c8c3688782a10b1cb48428548ad7703a484f55c18ac25702995c78b26555ae6858907fa0fe427a9f5c53127d55ade1da92b585764ad2b5ac37f06fa028aa76c53129d956961a795a4a68706d42af85b091f323e49a156b3912a0dbc13c83b8a89f01aca2756b18d3a403c32e56af80aa016c23a52458ab64912adbc1050639473e1a9805700b2025c04c91cf2b6d5ab6059807cad5717bc30a550b8aaa542ab54c02703120182326c64d0dfd5a9e1ab81d724015a960d5838e97bf2f7c2ad856117a55a8e3938658ad4315749a7569f89c242eab4ed235033a068c0be46178be2085430b569b8046050c832569980ae008aaebc58111dd517eaeb945eaa3354645a1855716695a5e1759684ad2b14c47ec420d841a44427aec2091eb9564e2a99592ad271d2458c56918db64252b47c261234d5a3602b805906955a2e3ac8180a64f0d8cadc4f299e524c9c77645978b2e27c4b44c1ab068d5a1e1229254ad0b0d8c19a56838ab616d2b40c2b505761a727adcf5b1d5d469601491a4acff068c85d4e3d803a38f2b3ec5a50ed6168c770567b879e110ab3cc53109f911762f6845c98c7161c2c08c6290470d7441182faa8771c1ca1d41178632045c1905677858608dab3ac49d080559ce1b183969f67424c8884f5dab7220fc8884ee39dc63ecc1c98f5c9ed33da47cd876b1f3d59c6393966facc21bfab36c2cf04e159ae1048240acd308248885667863a036c37f5665812602441c7566185e6598222ec45d0d39598e7f78fb50ed63fb2b30c2f50045597e24984caacbb0b1411b476f8e221dba9e3c711278d596e2ae84ab0b690cde1b19095225e0cda7dcc4db0b0e42a27b0cf611f720e4c77456558ade3fc401180f509ed302e0c0817f038242ea5f4cc0b2caa2fa2b2cc12102ed2d365c991111699595e37e8318a44b1c1c9124c0b9816316c2918c82acab149c2928bfaaca307442ea564b9ed23d0c1c98eb8ac930d8c199549383520c5a3b9c363066644bc3b9548f981212ac61b54538b0e2e3295dc56b292545be06a80d70dfd3f060e6948e966715c48fb4639a602445a22ec6b30bda1854359916f0cbe59542f686b30d42126c1ac870b08ba475c36489550c721e543b385510ade15c4b2896450e161acc1ac87950ece15c42f686a10886007c1e786ff086a0ba42b7855104062ccc14482e50122030485d817701c20bfc40f88292b62421c4728731192652bc6364b3386b21acc9ab829888bb17b435986a109361b4cb2a85ed0d661a8424d86bb0126027415d82c5058e1acc99e84cf0bda1a84b2284430b2e007c1e790bb0bda1acc350933d0ba20d6414c805d0406197c21a96450e165924390867d0dfe0ba459996590aa215bc7e0965708ba30746098b8928be21b6a29911088bb592c17d8825103e21b47fc90872cb612ac22e83db1722314c1b192baacb72f94a2f8beeac972ea45da964b1775595e19396569f8332046048c59186e3f041ed84ab0e723dcab2cc7670e6a1cdc27a8fc12cae16047b58f831f2a3c8c7448f331e8a010423e80b103d22022b2bcbf7177e309c6238b9907b60d8c7b14fc19902302462c8c3709563f02599cb330aa215bcb28cb6d2ca22d4a599c7670e6a13d45a98b33181e) (ReplayFast.packedGroup 6 0x346c08a80571a66470c8de8d3910ea21541fb862d062634828a6d2a1017a604c057804108f6014c2d691bd10e221dc45487f1053e45340de5825b04a061cc13d8071a316096ba2804100a611ec05788a910e2604405798031a655d1614f82a105460a9c6918d212e8a34e2c11c4133025608628585011a320454699581f9a46347c692829304c2608230cc1fb03ee348c1018095017a34941498261303e10a469b86192fb2608611f8a56b03f0084200581d88020254024581b816212da186c30d1a4d6066083831ab02f0c1c693422180a20882c0ac1251a4d604e69998118256349a9aac0ad03161afa3e0d3551a461f048765355893a06ac94c8341017634740c3814f1a311afe311823d05461afc00282290f834d5440046bf854600fc3e088c90d7d603e4648878b01b3fd4558580ba09a34bac04c353279947d63108415054e11f4c0483f710b223248fa5809878234aac03c1131a4d417e92796d486770cec1ac90769d4b0d6403581809c27169c7524aef8d521a9c5774db99aba36e25d9cbb306c62e3a5dbce0f0b46384a58fc35120bd28265db8a0901d22c7ac02c57108d937d6c028df508a234c2c02c457088e34ba666c0ad102d32b66678cad0a0e3332944c3c1251157be24f95eea3171c2c8c555efabde193c0108408b00711f42d68413096d600600a8402afff03243cf5725888e2d7c9dfd3bf10e52d7e2239724968b1c2438697ff168a145c28f8b4a968b5ffc3848b5f16895ffe38587092ffe2d1428d8c77041e2a9abffc70b0e121c3428b851f1601340e54a851b155532de2838501196d32ce6598d031a015ff624f840896bf146c5af57fba24e12cabfcc53d0e75417e82f81a3068907260e485d6afef06940a54469817211a4b2f523b89b248ec2a34a758c062f8252fca5f149a29d2bfac6ab04e957463538ad8a7f31c84ae84a7da7f229f2bebc327062d4c16beb97bd26095fce26b851b09dd5fc635a856d2d5d5fbe2b591a0afdb159c29684fcafd7195453457e980aa01643aa875905355f9e1a7968cafcb1acc8df50198d7240629b2c05b00b24d92a6fc55f29bd47068e0869eafc70b94986532189064c82bf0c4db0a915f7e178968cafbb016402b82f120bd5f6e32f832720d55f6668f86031a555f5e32f89bf0e42023c00780490a7e5732beac05900ae0e14a9053198136026402d805926315f4e0aa81baafa3016402b97cf869e0d22bbec7230be65df2be6c2e505255f2e29984fcaf9319bc1079461222d4ebe2b693af2ad15f1e3a7977b8cde5deabe2c55f0ab628aabe1c1cf01f249fa4fcc55d0aca27e2be0c5ed003e095491491ad2f7f126c22157bd80b2016c8d64de58d6e3792bddc25506a24f5cbdcc29b016e01eabdbc5f1042a55a2bdac3632db659cabd9c49b229d5ebebd78b4aac7b10f434d4ffbac7a2d8a59dcffb16755ec6088831aaf5f0f8459f57ad91624e1e9c386e50c152d66353937483d707940f582fa9603313c1078a98954729945ac820b157d295652a8aa316015eae37282faaf531c2c3848688af4f05644e357a58e1600d410f81f104361d7c3ad935723460a625a2c70b0e1a310c549820f16895cfe23180b92e7d446e88d94d8a85f1aa4a1757a383ae175a457c8af0c0d5e861518228af3f1ec49d94d0b80de0a72661c515198e342c661579d90a2211a685c5a50b5a342abcdc5e125d55e66060829caf2f03a450b5433989e50cc63b499b8a4e266a5facbf528662f824cdc52918852486070875d0ebe1c2438695a71242266abcac6a708c15e4e05b8180af23076c2ee5705805a5c12681c5070a06340a16bc0b105ad5e3e35985f30d395e361078638abd315b493655a586ea57a4a52908d069e1e34ad256b78686504cacf55a5ad6e5692bc5c5f32f131b1434e578781a6505abc2c70d06b2479abc1d16f004550be1089374a4b34964a1757818dfe0c3c32e577f84a2417abbec6c50ca5232e09988caaef7083c9ba57798d8a4fea95ac4a125695dde362860ca86b0f6c2b086a70cda50d2b44c1a52d115dd639186c50ca9557e38886a92abd5dce2bd938ea0e31c542bb9070ac23135c38c87710b02145cb08559b8192061cacd57718ec21d9414c576f8ade52c2bb6c3c3087621941f256ad80625ab2bb5c03924c142069bb84d721015d96444850c9cd309541a4834501ba505a6aed7651cd235723fbc26901521fdabb4c6b50c395d9e3af875d02f55d960ac8d5cacaf1bd4b2b5763831202bc3e157618922101abafd75f1e063d1c11c8f24aebf5d7c11f823b1e295d7e778823d1dd55d763c696b50f095d6e2b684fcaeb3174c06185d6aeaf1c142b188c0aeab45c4ba9c015009135766ae81531aa15d3620784eb141d39a60ab8e6894d35d44ba68ab094b72aac534821114b52d96104820b16c95d46ba88aa90cc22ababa8c6690cde3212ba7c0352af55d366448665191946de3388c88837f029c0ac93b3236e06faba5c6c904ae1a72ba4c35702f95d1e964825cae8b07dc31e8236ae874b2483b57418e521a22b9fc48f09995cf61e3848307ed5cee048809f09995cde2b39736ae730c4c18683b2ae6f14c42ee573580a2013c6a750cb8902122c6d042d7854e432c16b512d830e44b48815733909e1eda8acc035043e086435b86149d8f02bc8ac4ec59d8e3b12892c0bd2249)) (q (ReplayFast.packedGroup 6 0x435c69a86471a5a141c69985c1208544ee89d90d71a6a44b4c038d190102031cc0a8d1d030e47d418acd39062a1e7a8fac13d1a36037c3238d2d003e004400b801d192a08dcb38863723d734dc8c791f51a4944ee86b8d35002e060c6988493227544b600b8183014a4f7c05184931a61435ec038d190c8e142c696431580a2014c69186971a5d04f609e912d1a72601c68c818d009e191c6968081018e005c0c182bb062a435c05180c52dd634c286bd12d1a72601c68c86471a5a1284c18413d9a4a47ac8a690d70c8e34b400b8183027947ae8a6912d1a72191c69681830142435c2448d350d9a166a896d1eb0142191c69698071a32060c2858507225a34d469993df0b9a34c2896c647225a34b28f5c6471a5a122cc038d19031a013c04080c70f3e191c69698071a32005c0c180a527be028c6988493306145a624985cca27702fc051512d8916435ec038d19009e06343efc0c701021e7a09ec47908fa04f4051464d808e02fc1d48d3108fe34d2323c647093a34d4c038d1908f206542488d3127be031c04084971a5e014c3cf4647803e100432387d510f6102cc0a8423084e34746988d2b1a6616b48f5913a8c8f601c68c86470807061c2014647b00e34640639102862b005c0c180a527be028c24a8d308553192432886fe827b02fc6984081855234e418a8d2d0102060c64a82f50c8e1b14363813d01b634642cd98308c8f020414f801d046d0aa615982a91a510c5604098350102007c15998371a710aa6c0b8080827b191c32640819a420a8c6928183002e0a7cc158d2122d234c41548d23054634941578d29056234e4040829f018e060c64a84a11a6a4d7409e90d7071e0bd468e839107421a542d39667062a44b468c413d856234e424d8d2f094234d48b48d310552348c1578d29018e0cac1a08d1b0a8a04f43ef8869087234aa9aec2b10d9634e28b4c2b11a72060c24a91688efb1df4ace4df5890212946978df522760f0c9df50278316409a949c48105661ef28c8c2b5232147ae9ef91eb300634b28f5c40b0b5a4f7c25c84450ba144ee9ef84a51a5e37d423d84b0a21b127c0c182bb3056003c98291771a6d212615180ad03ca08a43fc87ff1092443469a847f26ba014cc05510d893e46bc82684010c7634bc69583bf27b234da869c2bb221925e6a0a978084930ab412443cbb0260ea46968d270226141c68c43a9a35200541d48d37207200548bb8d252e8a605468e80ad079234bc0298d2b0796007c64a8d3108de37d423d98111a6616b420b84b112f221c44549825030a34a468d91af299659fa1d4d1a9079234ac1d4846f1bea34c420c8bd8875346a405f9752861b060c14f82a7305634920cdc23b047a347c8d18d248307060c1d48d311a4e04ac69984171a55060e1d48d31030611ec697913b1a5a066c69981a7884e41320cdc3a91a62060c23f8d35035634a40d48d19033e34740d2929327be16b4c1d912c8307060c69481a703563464c1e8d3483070ea469893df23d6434c0cd8d1d061a348401f8183055e02343f894651a3206a469a85a7037a60ee048809d07220e4c1728d24a8cb0c34690803f075234c49ef90d303060abc3de9105045a001c3cf50d3a27634b404f8053009e34bc68d83c90342069468c8d350a0610042138d3283370ea469893df061a34840c1819b033206748698d18a7bf02bc20151eb8c3e44ec69683a91a62605468e91eb084e34ac69985ad227634b4b9883a91a6234bc6fa83c3277e12c28f5d13b1a5a027c203513ba00e346408a90071a3206a469a85011a65434e6948d1b25260abcc1d50078a0e604a1d4c30d1a4202441d48d37200e08ec68f90d32301401e80390d3885a108c6998d2d0a02141c8698d34a00f02448c083a91a6e5f64b9d976915510ea6c0a8d1d061a348464a90071a4a0a8c05683a8a00f10bc04f8091013a0b848ee84d1200e5cea1d4c42f075234d48f5983f009e346c0d0983d1a310ea61d490d3835234621d4c1a51a3606ac694830d1a4244ec86983a8a3d712248f58d2c875334a41868d2121d2347c0f2842f013a4f7c11682390c3e349c69283a923ba5194343583f861a348401f8183011a4154c038d19307a34d40d581a51a5244ec68d583d8a06604ac13c12b1a6547ae24684851a7234bc1e49366a32309e48f5514d815a100ec0a8d1c861b0c34c0898151a3a100c0968307064634a48c78d25072629da201d827080660fc31e86431a7234b4c0a8d1d013a6104698914d1a5260f40568d2723223492c20c0af307a34a40d59830b07f08cc69b918f1a4a08fc68f9197806a087c2f591588807024404e90c5046e347c00980210092100c69b823f1a4e465c69244038862100c69985071a5960f60c182b30916142c69a81a51a364a4cc1dc04f0f3d60e613c82e0b06f193cbfe5835b02e34a28c7c0bd056e463c693583388f645ce1e1843aa29b0b0cc0a8d1d229a45ccc18c50b1a6940862119753204160b60c3982cb05f0984169582d9a3206241898d28880710a4321928708054536007805b011e4c146978d37009210bc6988429229a34b2c15c0bd014560a6b83920106a6053ac12c189054a22a28b4c2a3055234948b48d22b047479480f58218792407a8a6d823229a6094692514d815e0f1c23d80bd2542608469a914d0312061c0c28d291a32) (q (ReplayFast.packedGroup 6 0xf1c43347ff89b6584a3fec6af23a11fee28d87f989ae0f842b084ec8fbf06ac2cc47c18d66095435047a3817201e23bdc3530e1a479a35fc7470e0a58fa326c6fb0de60c6230cc2c7256d185e069970c85af02b416b45cd86ae0ee22e0c5c11e5a099477b45c184d2098c77743fd8eae5a2a1e6c0af23b50f2e95292a7180d0ea6369849b0d410dae1698080847701541a9823a85a702dc13d92ae847701ccb4d422b887a08a635892068307102c82640c78b7a40c2044c1f9046d0206040877b1a59020604080891a72031c24f8047080d02062e68d37011234e48868d25018e02fc698914d260a020430f864f1a420a8c11e818310322074882887b0452078c0f28d1f006a008c1e48d2b1a5e088620c8b5e8307060c69180891a72443469285cd1a6e193c690823d0546187c06380bf1a624534c0a8d1d300e0b4c68c825f008e066c4248d1e833700d48a24183811234e48868d250b9a34dc3278d21047a0a8c30f80c7229a605468e98071a32061c3268220818f022469c910d1a4a127c2e68d37260a605468e818301460a7c16282c1058e34846918d29047a07a4063861f0452441440c88d6818f605468e80891a720b1c69481890582348c028910d1a4a173469b82c51a4208f401f829f229a031c69888d7102a22a423d8d2f07925ff2044c5cd1a6e4c1404080890c3e188c3108d211a5a031c69893df090208ac68f803503de43140118093077e0f240cd8d2b1a5e102cb92422b8b9a34dc04486211a5a188c690861f0456024c30c82368457173469b80890c3e188469680c71a6212049ef86231a424b4469182ad260a605468e81830336102c2138d2b1a6616b425b8df510f2125c3d191631a4a08fcc17419b80924a1cc0040c7817e4082044c0c71a620224696848b0b9a34dc695841107820fdc42c87ff0336348415880bf0b9a34dc1159359047a08ec6918d251a3e0c3615a983883370c344dd80891a5a122c2e68d37018e34c4695841107820fdc42d80bf0082605468e92d11a460ab4c1687c3229a349415b92cf046e066c30b82e0861b02242e68d370d764c140408657061a00d40f780230bea1c9c329430d8d76173404486571a5a122c69b8d2b08220f041fb88550082605468e8d1f231e34948a6823f126260b416bc2a70f79066e2e68d37018e34c4bec8d1f011234b42458d2b08220f041fb885321f602fc691981f03ce0adc170825f0491031ec0980c71376022469685cd1a6e10549ef848b00824c14c0a8d1d300621d443d885507ee0f1c28085071a5e34d468c85c109320c343e140c7811234b435d85cd0cae17348f540898b9a34dc0448491092e34c469780c71a4a066c1fe91a31a5611bc95095bd2fb210645ea419b8112173469b84911a62031c69282d7302a347424e8d350b4e31ec2ea842703364a1c69042d7955e125c69784911a62173469b83fd23465f6423792a12b7a2a2a063c089092e34bc02998151a3a127469a818b092234c42d393df08f20a9c063892f25421e9a063c2cb012a02842e68d37047a08fc6908d1f07960ff48c040898b9a34dc98280810112031c692823d047e348468f803503de008c1e69158818f02242e68d37260a0c34c0a8d1d030602f48b3982b22c6348c15c8d2100a207a4694803f033606242118d31045a4f7c88292928113173469b93050306022469080c71a4a02f48b140c781123484c0a8d1d018e34d4c0b8d2903120e4c1d48d31090234c4498892f05ad031e2e68d37260a0c34c0a8d1d306a12343b588d70d82218440a40898b9a34dc982830d302a34740448d350316031c69486bf1a4a45341b588d68d7f022469a80c71a521dac2e68d37260a0c340c180bd22ce348c8768801113e5ca2063c48d0b9a34dc98298151a3a060c9aa8d25057260aa044c5cd1a6e4c1418698151a3a031c0448189030a34a43e08d1a818f173469b80c71a4a453435f84811a620ea621183a886d700fc2e68d37260a020440c8815220a483c114936f1a5e078c68f83c9006a008a063c5cd1a6e4c141868183017a459cc158d23057234a487687fd21b202040c1836b018e1fec3ef836c818f0e4487687f921f607a41b180c686d702040c190cd06d61f7e68d832b21751efe151847d082a1894c0d887510aa44148da477bb00e401c68c45cdb00e34642e690071a59173621485cd1a4e601c68c8503304d191e2148643250e101a2e6c3a91a69170668e81830316061469a8d1b093260a42c9440388fa103481a43cb9a4a453411b81ef03ee347c691823f102d0c5623d9724857b17b430d42478d660a7209ec0c521a5020664a801f0c8e34b409e8d1b01ba037c040847909161224241847d1a7234d46978d3108861a4c37f877b13e213041e54081a1ae34d43238d2d300e34640c185071a6602049ef912d1a6202842e64081b00e34642018080818f091c12f82de8103601c68c8081018e0c542e098071a320204063879f0c8e34b415e8d210c5a1aec86b8d35002e060c02880531376348c69784990146461c34c94828b830af469090d71a6a191c69681830142170402880531a4634bc1608d390b361a64316948313751706c0387df1a310af686b8d3522760af4691805101020adc692914d300e346401e82c31a52064c45487eb0142060c2e08d1d0726064c3df85928b8344ecc038d190142) (ReplayFast.packedGroup 6 0x1684bc757d986b22852b6dd6db072d5f4e2ef8814ad0b227444d883312025a12890c3972242445abe5c23725a20adc14957c197121a9c5cd4b1996320c02bdac715274d41fe09980e920fd5eae3649206ac0304ccb00909e866b04cc2ac8334af47212416193f096332c644ff80e917255e361e58f9caeeb044c7085691889a11ec47454238ab2056c3f287e120fa421ca11512fa71644bcb4b5685ad225a12ba9cb870abe27d29dfc55d0aca28da966c6fb25994b962b180e925c92ece5d98c509413282c91b8a08a0ff41fc9df574b97225d164fe80e9162d5cd634c86fe85570abc1558f12a84f31fca138a44a127424c9c55437840650dab99c1532ce5539651f8b63189a53946445729836a5ed237bc6fb0dee19541878782ac0b136c2c3850c98e31c5426d85770e5658142864c6398c631c2b92c0f301f6008ab1bc1852c6d4dbe2f9936ea897030ca25545d8a325172697c2f51a5d1efe11e87beaa1b156ca8654fd8e3253f291dc555247539a61a88e68ae3319bcbc6544f86ae513a0afc56302bd48662af9218ae1f111cc1950218dda4082a42c0c5274950d63c994349a5b1e4ca424d1b898e346a2dcc3271a5911a62dc846885bb031416e570d8ada5f2a8b2c05522c95bae2f99774ad9b17dcba55265891e4992b59c3232e3132463b48c90a39f006c8e74bf38ad22fca8b9c78b22e506860269734829f06840a7569b8ace59e2915c7052455165e24c8596ad170d4cb4d566785ea599a90ec707243951ce3a39472a9af1c14a6b445f8d4e117aa5ac5632969510e38f9442a793158c9e448378e2620da238c0ad08e158fe1aa96b2a80b1aa4a0255d98ab65762a59c56f2965473e00791ceac3b15a4b0e52e38aaa4b8aaa3c2f32a8d4d462b194e697e71e4c9a84beb97e616045f554098d361a8424f940896ab1c043838b54a14300ec8505637814e5f4ab09c1c70765583e2b485dd2bff1d5423643a783464a621cec39d074e1d9a944c41125114fc637a93f0a0431bcc37d9020abe710bc9c65447a1d23e4a330c5e10cc2146ca2352598aba0f842929258a1e32344a85889b21e2151a9a2c8b10e0215749a286a70dba2302af6c5af0a8e129421a9804a4e3160493855bf8a6e57b2acec5e10bce56fa8acc78d22b1566633086a92445446688c93a8a88f511c9bb55918cf64ce242dc85b080555c619393d8a8bb156ca2e510d86ae4432a9dc6bb287d53d69688344a4f308cc10048198f2615ac1ab927910314cb6996872aa9db14c49b654eb8ad24682a6cc5590266576aa65c6b92f094bee26c92fb0a92530e07095f2a95317acab454398e0250e2a42c56b2f4551ae0e89346a8cb1ae491653798e164de2a25c4950c31511ea428606a86b159ca7653df8a4e50d29ecc67b2ae14f1633b9336a77f03a42b1815aa75b536446d96cd11b14e9624a84d097730bc406e970e8fef08e43fb4a0b977203a4505480f80be15944078276a73b08241058b62a6df1b149aed2070d464d66359900e97c31c0c3828be0a6ab1a8434d934985821b4a883c051220d4c8671e93eca62f096c1005307a9ea49da966c31b063a0b0c044526b9e260cbc78b50b1a16249ac92d52cb8e3a4cca844c4db089611542a3908926ed48e63829238a2b345643c252c78d62405a88ec70122394b061ba91592b310af635782bc9a47083c95245a186ba348a2cfd3a30b3e16840ea52b788fa12ca959c517288d4abe01483e32e66018a952c70711861d4445a882925494a9e354821111622084952d7ab0c114a862ef86d7262e1a7294ec363284248dca2588e50b42210cb395249a60248da786c9032129360e0208d829e17193432a4ea18a3e4ea270bc5170ff137261b187709acb37247508d651c2e3c2c9e28f0ca3eb57fc5f283dd182547ae2ae953aa3cf10ac26451db83561dfc8af51d1830e06ea8dac2eb2749463e29484a90b0a548a8b9c7230b1a1b3c3c051638cc21c4c87e48398e36222441c939ca2b31e341db83b5256a1e0a319c71b259618ca19ad0af11fa20b444b960f0669390e243917294ff4c8c7214a7b94f629fc545426380ba098c794514da3ca100289dcb2b16460f845924a7fa59a29ec1ed8a7e94f729ec966512d8f264d32886c32325c144162478442a1e3111c22788eea1a33b1c8689100a1db027c96050d982fa00dc0bd50d780a64c82869c8ad0dba181a866c35104aa5f04b2294c2a1871acca54503581a60522818c03700f540868f28404a01b197432c86bb0cbe430a803c5b128aa151a796c5530af64b1c2a44eefab223072333cc6319050f2e1e58eef0cda199c6424eefac6e322268fc20f1a3e0c026fac5252445360e944848b21e135d601480a702aa4a7409d4d398682505269bc01d0022087269ac6b304aa0d4414d4d33916220849a486089a63083c17590fc9a5f53a444a836f01b24b441904d2d8a7e1c843a04d2b820e0bc4a354d2987c24f42693c6dd201934963ab84769a4709141994d2186b205ea68fd3070c1534762b385dc9a37076c2ed4d19a75a0d1264ac5631421317e02d82c529d52d7e02d8499256517062e08d831aca09846ba49f1898240ea46bcc1d0d4e319244fc58118bd21e6630858118dd219e1a783b690c30694af348498dea1bf418d481dacba1a7240cc79306ae492240bc6b90999205635b861a9003))))) (q (q (q (ReplayFast.packedGroup 6 0xa8401a8e11009202fcc058e5b1afe047c7174d7f825a0c1c1918e3b1c8e10345d442a1806a38440248093218a1c9c05f80950122468cc05831302260454b9c964b1caa1754a238ba9177e10347e14283b08e0a0c728812b1c550a0e70891a330164d5c189810902260454b258def1b463eb476981592d51021e70891a330164d5c043910904be0a0c1508dc5062604547d682a51ead0a8615082a71b4a3f6c76c87cf024237ca150cf571d5a35fc090984c850738448d18087054200d40248093218a3eac31b910905061c9c04a80910a2a367434d885b1caa374415982a71e9537462818fdc9b3b00d47088049012643140f78fab25f236726e2ce53054e38826cec5151c22468c04382a1006a012404990c5011e07bc7d5863722120a0c39380bf012a0244c05918b0d36216c6bd83111ca60acc71b4d7b8a2a3ce437f485b83de00d4708804901264314393980b23160c4c183830f309604b2045c515012a024404782f10dfe3fc4ad885d5230e0e1472a4087a212021c01a8e110092024c862861f017e602c9ab825f011635ec2838dad10b63b9c0908dc501923b3c3ea910290b738449ab980b006a012405f825f1b5a024c862861f10b6047c0908f9e90b737443e781031b3a1f5642d87d49ba302046f594ff080536b67f38ee11b5a04843e78df89af7022c28382a7011600d47088049012643140f78fab1eb20a0c12f86370e4e468cc059357231635ec1878dd11c7e375a6e8c0351c22012404781ef012643147d58f590c6e1c9c8c597811fe20a0c05f809526ae087c33b8541207659ec34d4d7b854e0acc6bd8ea91e9e1f3c0908dd08117384412f80872346022c15982a71c4e387418981151e9d387601a8e110092024c862808f03de3eac31b87272346602c9ab918b1c4a38747048d3f02425e0410f8db51fe219dc01381590a82167486d4e2781160a9c15980351c22012404990c503de3eac7ac828304be18dc39391a33016462c28a8e271c3a0c1c187812d1c7f612c34d4e27854e0acc0438e11006a012405f91a330164d5c18981091af63d347548dd10b5a009c0ac90da811738448d1808b1c4e044c7a4408b84be022c1528fb71c7e0c4c0898f6c9c7f399401a8e110092024c862808f03de3eac31b87270c3e02fc052980b26ae462c7308d4d1c7e104c183830f025a36c4c2583bf1cb229fcc2a92051c993ede08a812b1c69399673283131f6d3d6601a8e110092024cbc790c49e7339547f88f2b8baa56c2150c2a11eb20ab479542a185420a9c79c5857a0065e02761c18703263b0a6aac04d00a63552875c04f21d5612e02d86ff079e36c2c24c4992cf53ef67de84571b49603e1a690baa007400c81a40cf890200f4027818d019e515c3cf80af1d5901867458f791d7a36440c68060af2b04ccafd569196220b3c5e64e57896e603c36040618052055403046c189020a9c3604e1183de384472b5127859e2c3a7f7c47b089a12c4032d12700c93f866d78fef1f6a37f47f080ab05665a42bbad84914594c8e394962ca333159c27e50ef9fe213ea86fc56107c25e52733c3c11ccd375e6c08eaf0f9e375a71dce3b2ee938467088db69ccf010424590ee9cbf5c9427c4e1183de384472bd65d25a200d4b7d821e9cab612c2c943e789d600b41f34e11806a39525dbc5751c2216945db4e119cb6169c7084e4b8f165af2703c1d10ad634826dbc1ef232d352e7258e5f1a96381c6db8e672332395a72ac1ef21bd29fe9918a7f1a8e115c72a58558f661edc42a887b07ee12c472885ad1c19614e35c89f0b0a30e4cb16584f830e440ab48c0272d2161363e78dd4b097166c3c5878285ab0e4c16a4e3b872638eac24ca1b27cf15946094a239432288c50d922a9f5707bc9f3821e9eab3eac28383931ea93eae71c85071f5558b65e2962d179512de24084b6b08f097c8845845806a087ac21c67d0ff961062ee819f0ba560fe2f697ab26a9512e3c593ef0bae512c2e9583d8f82126c914583b8072087a4e9c55d13a560e6b5d8c4c974b1d143a48ba49feb3fd463f851718ad60de63a8581191560d63539224af072ea450a81b517ed598e35985fb04a61a72ad9c35104aa23da68cc7070ac603a49d5434d9a320d329dfd3bf1442157c613422181620882a7fd20d23dd502e02c940aa603102c25951c98126028493e48358122027c26846198eca20d41de81d90c312d862c38b609fd317e42fd97249dd34c043954edf8e1a47226ffc34f06892c16b318daf2b662c1451d805f18552b165628edf0b4656ca6d8c0332f052b162d295b2837f37fc7f68fc71dd236c47f485ad08ae06fa535d4ff14d6082c1078ac4ae2315942b08a0e9f4b3e94b888f24a8af1204a2b52b58f064ad43c25833acfe05daaa7c0c509a135be028804d1add41a635486a715d92a0e5988b81180a2a0c10793850cca553a42ec51920d2217420e4839907222842d7583184064442c17c35914895b6e09796dab05b14d4bad582984a617ec100582783ce441a97ad2f527352c563a387491629607e3b2981b8ec611da845d08b2481605eb4091dca7331c049cc58158f0a229c2ba9342b02710d4a2ac6c5240d168641685a0987730eca2a9342b0230d8c19a580b81764602317c6e50c5d601e38986690e59600e1b19120b0033bfc7a182391e4116863ac86c526be) (ReplayFast.packedGroup 6 0x35942ea8ac514aa2afa045c64f01161d8c13042838ec60a0a045c2a1303a010c045864f0ec20982045c32706460c1c9ab812b0226049408f864f010e191c045875504c109f613e963317fe19cc554427d980e46dc558406588ae0192045c6ef0ece4d64377876704fa193c3288783030213f4ade86fd06560d1ca0985d70552022cad9827d0d621a448a894e324f63f7ca07833d08e229547838e9f30a23bca238cec5176e370c7ad8193007a032415284710f3e02c476d433d97d23124b3e8ec48117175c352808b0d621a448a88d65158a2c1452a94188117175c12f946501164544a71941917d22b14a1c874518ee348c55342a98bae13f419e827d0d4a529c358915129c60c4446088db05510cf63a28be91a210c467b081be855349ecad88dfb1dc62822150c2a1060a0aa2150c75b0507193c130d04d240d04161308d62810f00d40f78e110092024c86280870c8e465a067c4db29b1022e7318ee51b5e1f3c6fe406580ca12d2043ce11006a01240438093218a18f46db408783de00d470880490126431430f80bf014a025404891a330164d5c8c58fab0c6e021c1418105019e010404584130a0e0a841888e1f1c16350c2d6804d1cae409c3b4859b1c910c4620984030b12215469d88750b5a12da150cd4d0b123932045c08b0a0e383a045c727014a025404882a10b264f3c04585070c3e39846a48e45009a103c7338189030a38e44bc8e02854314042838e5c819f00d47088049050602fc04a80913016033c76882a10b3a16942c98fd0854300d47088049017e033c7ea8093218a3eac14185150c6e1c9c04a8091054212342438fd11f9a216c72a42a1806a38440248093218a3eac1418105017e033c727980b1da2061c9ab8da1009a00f404386370e4e02948d1918b11521e7c87587eb01923a540dd939f1bda05447aa811f30ad033e01a8e110092024c8628fab050604149ab8087017e0294c0580cf1a8a357c6d28d99007a061c2d690cb082e12dc43a88710fa222a4001984e819f00d47088049012643147d58283020a468c043980b019e390420b84571c1a394c150804d0b5a0c444bf9456820b145401a8e1103de012404990c50e4e02fc04a8091011e602c1898109020a087c01186771caa4dac79543119c423d44084845723723752150c0cf006a38440f78049012643147d5821f0cee184c1508283006a38440248093218a023c0f78fab0c6e1c9c05f80950122602c8c58e0d06260c446bd42a1819e0a0c01a8e1126ae012405f85ad03120a8472083131f4d0a8620b845717b240ec5fb40cf809a0a0c28a80351c22468c0248093218a1c9c7d58637010e0294c05918b007a04041508ed91d92120420b8457005212cc3cc80cf10e6064c73687b11d82018c183978102a2400c09642a1806a38449ab8049010e02943d382a11be6047c7c342a19c224d5c01a8049014a021c3d382830b5a061c01e804d090222a43d788710542379c20b84b68543047c884825f23de3dba141c2a10506047c0908f8085070a8470893570506368c0958d8685071b041508283010e00d47088049012643147d586370e4e0294c05918b009a214c6df8ed9019212043cf818d032606547368ec1067a3b52429c6c105420a0c01e80351c224d5c0248087014a061c3d38df31bce120422b8029308e23a23d3c187009a032447d879f09023ef2360c2a1050600d47088049017e602c9ab8da11f9e3b440908ded308e1f3a150c283006a38449ab81ef0092024c8628fab017e602c15086c10f4e04ac76d8dab1bee1f5610c825f0f9d1e9e01a8e1100924d5c05f82a11b1600d47088049012643147d5918b3016029405f87270c6e021c14182a10d8201343d38dc11dc20324245879f031a06547618e71067a3b723d3c04d1c22602c01a8049017e02949ab87a70916611c6d647a7830e1e7c0648dde8d83047c090944685430a0c04380351c22012404990c503de3eac30f80a52346602c9ab82a10f4e1f5420684030a16215c42c905511921b0408f81211b191b0632f861f043e020433b80c90206440c6b081930d8223e460347d58f4e38449ab8d9b025636123d3ce11006a602c02480a50126431430f8087050611f47d586370e4e462c02685890f4e048409587d51b7a03243cf818d032606547358ebf1d9a0cf6bc08d39282a461c19e95728fab11f40c3879f0192376a3d3c47d1d96061c3cf80c91bd2047c7ba458988061e9c42985fd0f62462412f91ee854300d415081211ebe3abc6c08f53030e01342068e668543087c2fe82a10102356c6be87d502050a8623e804d0f4e3aac6e981872ffd0a0e01a8e110092024c8628fab0c3e02fc8d1980b26ae0a0c15085891c1234fc7118e25024236d40ac8e1f234a48342014589806a38440248093218a07bc7d582830542187c05f9357043e17f42c48e611a9a39343d3c457005210341e084032f3a0f922c4c0351c22012404990c51f560a0c6bf812b054202fc7168283091600d47088049012643140f78fab1afe087c33b812b0542197c39382030b120c6c17487a7081a38a23d3cc0727122cba2c4c0351c22012404990c5011e07bc7d5821f0c2619dc04382830542010431b8727017e029404a935723165e0426a8ff10a82167481d967b14fe30d45ec8c13183a263c3d38715081a4f2c2c4932e9aff)) (q (ReplayFast.packedGroup 6 0x34ec88d432d80ba05da030cbd917ca2fbc5ff83e11abe018419683310e3a1c24bbb85f3282a069494886fe80c3018437786f50df21bf4196878907a210dcbbb86c528aa4dbc58291e5093a510a21bcbd917ca2ffc1968be1086e2fba196c32d0d121516bbe96eb0ba24dba196cbd90796357c1968bdd17ce2f8c389855711650f4637a967b3092474a196c5610796357c5f08bff07c234ecbcd8c0280c301843b0832d07a217cca2a85d10c550f465ec8be51abe0cb45ff83e106622fba196c0610eba1d5c3b0832d0e4617cc36294550f061744bc0432d97b20f2c0308d5f065a2f8c5f387130aa222ca196c67f07962ffc1f08e9117de2dfc6038c0302661c4c50a87ab0ad62fda030c0610ba20cb4ad6844307a218ac2a28bd88c571c2438e86ff0d8a52dc187908c8a8b2f945f78d5f17fe0f84198cc03176e14549e58883116a4e543328a80865b2f6403085d1065a1a24bbe432d97de155c1e58d5f1a762cb42ab8d5f180e300c5ff91f50cc10186030832d17b20cbc3c4833117de357c1978be10aae2ffc21b8adb17c634ec46188b514f910de2ab8d5f07c234ec5db851524be4f2a19dc6cb0c190cc638486b30d421d9c2ef835917b22fbcb888d5f17c22f9469d84d916fe300c59782eb29390cb60308bd9065e0cb45f7432f8be61b14351432d8aae357c5f08d3b079619fc5ff8b2d0aae1da469d84d907c23cdc2a28e911f7e10dc196832f06623ea43bf86a31f96177c2fc82ad115e59d47dd862b0d865cf2196c3e1170219845be4061848a0cec19687090f121c7484694a525921b34347857504ba1d9c1ac8bd917de5c446af8be1142a018469d84d929b22dfa196c33b16ea34ec3bb832d17a22f6c5e78ad917aa2f5c38985550a365662196c33b17de0cb45bac7230d8a5684a2a432d8aae357c5f08d3b079619fc5ff832d165b2f9c5f1871322390cb626c83e11f520cb474846c3aa2e1b0a196cd3b16fe301c601832d0e261784457477797b21ddc5f786b328aa0914596477797b22fbc35994552fb2357c33f83cb17c22ffc2ab86b328aa34ec3bb8be717c61c4c459cd3b22391dde2ab86b307c233fc2a287670eee1a6c2ef88b31a510cee122833b17b22fbc6af8b7680c32dd40308b2496ef15945bf8061165d2cb66af856517c22cac596806116e92cb66af85651a7613640749507079630045fe871316590cee15f833b0eb61acc39297468a8b3f1c7df85451d212cb6600851b25b92cae5988b25165a44ec3308b2a86770afc19d825d2e1207f43bf86c50efa1c245bc433b84a62ddc384878906752dde5bb86ed0d361dfc3628b79879619fc6838cbb1a2e33fc2a28bed2c3e2f725bbc25306ba091419d878b181e2f645f08d3b165e357c47590ff234e2dec5ba8b7716f251cc5c04d5f8d4e2ffa19dc767067628526adc2552a6a1f0203fc07f00720af26a6d681227d352e5f396211801352616486fe9a8b5e5c5f34d438d8a5bb269fc3870d9a1e0a69dc74717dd3446362934a98ef0dec9ea4c498d661d9a5f4c5f30d8a1a743aa934a97731564aed4bb78d064e825b0c74720291026393840881830304a184b4f846658c2582c5f30d661a8c80794b6958b135c91c4abf9f023c843168f9e954f1a9c4744aa38f260d5c87c44ad895a1e6a53fc55b0af64bea52ac6b30d3928263a3911c92f31c342b391a091f31adcbc248e98e8e5b02464c51f2231216e1ac80770d720a7242bc3590d6e4aea429c78b2bc51eae35392588ca3146c3d585630ca11e9e35385e12d9d1cee2f986c529051b062f2959c8ca3146c9bb464984b60d2a2e0c2f124990d0e37f83432e8d16261a783751f5e4b02299d6b522b112de34d86a105825d1a25acb7f09562e22259c6b50ada4ec2238d4d705fa1b84373946c862319f4299873b0eaa1d5c92842a98e4256fa141c56f09f9098637986f50a6641b20dfd3cd0ae2606a0cbc0330091022e52a8aa280cb47ec879856922a501860999224804b022c324864f010e191cade9357046a009405e912505c201241c8933704be0044019827d032e04540938401013e124424b849d00ca0dbcc19814700c2352a0ced5ab16c22d3a032c35500ca0eda0cbc35504be022c2008647266e0e44328864f0922125c24e819d037e04b42ea8ac506260edc3ab84fd2b623f947da8ee51b5e3f146fe8457032e46e20ced337021a0e940ee81cf063621245dc84f91c02352cad8803d04c1009611a808b010e191cade802506260a0c05d8127033a012481f800f04fa028c24e8f9d1c66140c7d042838466022c3248651010e191cade828302420aa481f82a184fa33d2141c02526ae022c323808722e20c4c14182a11e8e36446f18e331d7a09a43e742a1a09a3592141c64f0c9256f413e93f9209a0192054c0a91b1602c46bc40a9815202ac7a040258c92193c323904d004a4fe4032c7550d3500960438401012a01240198025093a11e480f9357209a0a84323864f0ca2192404595bd04fa0a0c032811506360bc480786a280cb0c445628f791e063d1c6c88f97016209a40324283a6ae021c1418246867b36440ac8ebc855300cc6d8808f00910a86045810d0ca20c6c178864f0c9241349ae42619fc23f92045c3070256044c092811f06460c9c0459357010e191cade912504fa0a4c2e09357209a100480f849d0622) (q (ReplayFast.packedGroup 6 0x75c2e64d61848a4a82696c793263d20660eb92fd103234b2457c571115d2df65be8bfe9abf1b1c36480a29a971b1c9b18497240d2de65bc92069a8b0a640f9983a97030dd41a7872525e64fecb5b889496571c34b6841c98b1e0722509c51f1655205e2f087130e024eb221bc133242d05760ae854c80c3018421b92cb102e284c5c04d0786f64fec191813d07652e0621b8c0717fe2e043818d3b27f61b1488d8c0299770384ac44bd58e4a0c8c8ac4b81886e2df41aa84370f1a01843528edf17a910de40b8437142728542ac8bee886f284c5c093a10cbe01843c484371a762ffc5978a811a8a348a5c0cb2f180e2ffc21b827d285e2edc5704b23af22028a21bc06117e2301c5098817086e2854bc18bf70abe147c5c045a185d64e9a21bc81700c21c3469d856713062dfc5ff8c070e2a28545f784db19761a9459191a1165e341c1758b7d0e5a10dc46d85a1180534bea2587809a0f197c1e59173192932ee2ac870129b244742ba83cb29161c8ca254bd18ab215945e84a139752018465d8bff1a5e1e246a2852f102e1c0c28a8d3b1a0e5e0c5098bf69a8b1a945be8b2306a23b7a697c515102e01846838531180e5e0c5fb855f170134a62ab8a0c9a0f205c50a4cbb80c214dc28a827d17fe2dfc603873111b6208459793851501325636289e308025df23c3c7230d8a1e1a5eacd5f16462f52607c1412d8530162b784f709c2302a600d1f3076d0e963c683a5256911366008c05089a111c6c24c059ee2115c6c44c019b163e242288f7297af42ecba44ad985e20e14b1195f6902f01845f880611a76205c1988ad90d622ffc6038ae117ee2fbc3818b7d0a3e1c542a984db0aee56645b0981318052b660308817066234ec5fb8bff180e2f645be96a0902f018407c8ad906a6205c5fb8c070a3e2f5c93f8bef035a154c5954bd7980e018438a8353102e2fdc28f8bff1a762f64591855d17ad205e07c856f0e1a1e2c0e891a10a62175c2ee8ea50b1a205a5fec20317f303844374ad980c22b645f8c78905512cc61c58e4a965314541414b278aa641c2571d66106392b6613e8ad886c30d841af847f28352b6656c806115bf03e41414ad995c601842b78d3b0a2a03e45ff8b2917fa13845f68b7d15be2cc45fc8ad917e2154c9524adf9a761cc4a0f88db164e4a9c56f855315b92ff6b0b8060965314546038b231a76507c5fb855d17b121be93f886f10b52c9e5948553164d2fb61ac807718152f8612986a095b32b64598466186b219825efd19505292b8e198806095b30844571433181f214c4141406180c20cc41ba8ad92fa20ca4ad24ad995b22f925eec72529d24bcc697858f02912b6656c95b115b21504030833106ea5f441a78bdd22b21c8c812978c97bb0c8c1984b778ad62dda5bac7152239284eb9095d529bd0cc65f2806117c22dd41988a1317fe28545fb8b2f17ba2df45dbc351176d2f760748d3b11a2221493a4331a79e0cc25bac3310f121c240308be11a762f749638bdf17fe2c8c5ba8bd897c7348c5404bdd80c20d4c19892bb17b70e14ab9868f21191fee164922886630cc42a887fb15b256c46038bf72f062e065f78b2b8aee446256cc3310ad215443fd8b8116462f8469d84d715b22caa5c0cbe118022f545f68d5f170223a23fdc3310ae215ac3fd433186622f6c6038a1517ee4d445974bdb80c20cc45ff835317ba2f6c5db8b7c97bb156c5fb4bdb866256c460387151a762f5ea678b2e976f0954ab947fb97fe56c43fd8b238d4e2f623fdcbdf16450cc63fd833097031c5428d921296fb1aa457043318662301c597923f14292b6628d8ad91a765072595c8d11a962cc44428d4509e11fee3c5806106a61fec963875b0de21bacb4696232b462caa5bbc78b2c712caeb0d878b28d6163485980a28ff701841a98b7d17fe01843fd86c52dda2cac28d8c0696572ddc591c4d71a762cac5ed956116452cae69d950e8ff72ffc5f08d3b079619fc8fa8cff23421a943598b2b11a2414444282110ff52df62aa856117a12dee07496f496f3413432e4b778d52574256cc5630ac228323fdcae30ff62b62509c5630ab6284a5bacbf7115a220470b4b2d813e5cec9414b058d72416256dc07724fe4e3459990e502fd2a0e1ca824514fb0b2c99e46d98ac20f843d586d70db24c6c9e848af86b201dc599817f086a55e23bbc5f32d610cc62aa8c9480c3018419888af0eed22ce1ab857124d922be4c188378e3a0d54194837b22b11dde38e926306f657dc377c09d01220b8617096b28d871ac4bc4406197ca0cc4bed833100c22dfc3618bef0aaa2ffc5708b2f0d52084469d92a48d872fbc3c4870920322cbc50a80e9279e0c9c5fb978311e21454858433186622f92330c6b900ee0a6a315c57529b10cc65f7806117fe2dfc198827d180e1aa457086b10c56300ca2a86c52f1e10f41278b2f05d61984a4087312712236c30293bc8cc3260c38a948b274e163c07491f1142918ae26c8b2f086f1c4c17590fd0c0a20da198c27d0aaa13645f0806117fe2dfc3588d3b0e4a1d4441983310c5630142f994550d8a1a7421a824516c215d43c3835d086e0cca315c55509b22f8469d862b0cc25204a0f46618e4a1ac43c58569263a4d7c3c0838b071a15d4b0d95dd16c118ae3628c028663187c1988a82886f0bac59843318aaa) (ReplayFast.packedGroup 6 0x3072755c0b929c13aa65188557143d306e2ac8c1a9d3f4f2c5a94e958dbe13b208ec11d02460eda748c35926f139c6bfe91b30f0139b61c698189c5f4b447174e6bae960c02732ca970cd2314a731c8db2751396e3928e5a83bf5b0c0ef83550771398650d97749cbb036c18d4e5b86460c6272cc0390076060272bcfc10301394e1aa8bd49ca32c8c2c68d2e9c9f03848774e4d8ad61e4c83c4415882a4202725c6b720ad39262b08c1c9c8f5c9c4eb4e458a362a5a4e7ca850aca273a720c561139938fe08493f09c7719a45864e398cd2323a71bc53509e938be11b82b7052938ae04980a1099d37a628d8de8819f033c32f87fc9c3b5c949f543358022387432f96ab0e164c1430a86f90de60cd240ed2d11039311628d851f1889389e11b864c9c4b1d64a7a4c45988a19a45494e2386460de408383169897147c6254a298a3628a2710c1b52cb5387ea7082989c3b197c30e41e1812a027c0f04e178e4a0e342c787849c2348dc472884311b620b41b192492d1e44c2707c6a72dc9087601080150439383696890c50529382e2b28c109c13004403e4a9facd22a7a701c3572a2502264248088988715846214e01a1b201f4ba44dfd83860eda6fdd7090d3d347629881dd1a3937e62ab8a269be70244ae34def8e1a3fc4b384dedad9223f26f5d17b063137a628f8a929bcf0e2c051438387020e0c0514dd786320c741c091d89bab15b427a856d1ba3137cb9284fc8beb17dc37c85f52e4a13da6dfc58713ed195e32b8655093a5afa509c29530760a62339c673142536b600880713065284e3368aac8c571c442a9857b20dd0cd685084fa819f1ca45348335019e1ca413e8a130f2619bc19181dd1b6a219cb0e89d714e22a3455087490d4e159426d862b152e146ca88462b83ba1e4c191886714e21d246da89d70e0218aca1a4a138e520cd4b16827d019e284c93d4bb98b0e6042509c66f0e024c1450989d71b862a5c2b38aa109b615646d68ab31a36161cc088a7105e236fc5dc86a9244229626dfc727260a197c1ae8381070652b405186a51a9536b68b98b311645284e3378dd10cde146c5098d9d8aaa2a825a7c5872715284e9d488db10fe3672067c729019e29a2322d2f309424fea1f5c5531425033e394827d1b7e0cd43378aa51baa2a5c28f81510e4e1c046eb932306465de455987450b020fac0678a710c330bc46d643eb86461c3439393050cbe03ec07993dd0c320bcc1198b4f07d6403426a86448c334c1407d80f327ba14d432f8ff1004642d41fd865309ea10cc1e9849b0eae4afc30c40cfb05a2a3455086a7019d375e2af81b514262a826eac72926a249ea6dfc3350cde2a946df89d69ba71d24a8f4dbf866a1ca46df927a98ef0c8c63b4dbf8a3e1c5439788db10fe19bc6df8dd1ab1a2a5a6dfc51f0ab636769bb86010c0648721f5c7110e4e5a8c32a83eb0d761434889938e9a870a948674b7789b6151219ac729066a29a2407c6ab101d15162ac9600866b367439493050cbe151419181dd1b7e0cd48b98dd104f90cd62a28d9d0f260c8c0ee886717362ddc51f8729191609f40ee87932c3a30b463284db0b0e1d1438094d9066a1aac1ae8b0706aa0eda2a2c72904fa36746e98b3122e64c1432f8b230aa2159c2b48c65189a30b43a3922b0d562c1c6a185449ba71ca413e8b6316ee28fc6458bc51b3a2aa46e98c650b0e60445cd82f109b61c9c32f8dd506ba2ee491086a5191631942c38aa9178a2c1c16f821b273a0b3c3558ef51a9630b42cd982d0982432481d4bb98ab21d1438088eb16c22ee47fc8435025e4e3c1a386bb0ec6481a6eac5870ab257ec85788fd120620844218395072e08fc0a983009ba728fc3948c4d0a36158ca724dd197aa1d94591c53b0f16072425f8b2290cf0dbc4334dbf86ee08d46df83b29b8b1564bca4dc38ac648fa6e0c5630aaa28c268dd1871a3536fe39382b905763c2a6dbc2f52b6d20fe888883f22612dde3948b7714d134be3c58d2e96ef4c146ce8db716621ca45bb827c9b6f3674394827d1b6a2aa4394827d19162f146ce856b03a22d8c63285871b6e2e6c17883531b7a56346264dbd8b0e136c28d8555248e4ea26dbc363212644bc7ae80e1025e34845834db5864614ec40c4b778f1615ac29d8b77039212fa6cecd9d18e936c611996a29b3b2d8c55497511b3a4c1432f87150a3e36c47508b9b11b60bac988882105f60384ac28203160e36d45e28359039e2f5464594ab1b460d7435d910d2e2e5e3c16983fc9b6b3a84472884311b23fe45cd8dc910de15146454db185e20d4c36895752dbe322c1ae94aa8da304bc90b8c648d9f1b4436780a297ab0dec5ea4daf81ea43ba6d0c55d0ab630426cecc75147e3674191855f178a06d428f91190aee31926ced7510e4e36741788da11b5b0dbca3e94e89b4328fc5e281b51b425d44393872904fa367429a8d2b0a3e3ae402381e09b571d1485f4da586f2028a6d1c5810a3e4f1a6cecd9d18e93686be28a3f189a539c5b14d9d947e2e6c21b8c649b3731346ce8d9b18e93676be285631469366e394852529c934a61a896c497a30d749504a1197a234a45084d99a31a2a026c6c0e12c29361e1b8947e95b715c456d4d81844609026bfc55509b2580c84f4d7d8ad217726bdc58717d535961ac8d6380ee15c40be45cd8f26)))) (q (q (ReplayFast.packedGroup 6 0x28a144c03905112a1e5438a9ca5bb304c3558af4a5b71aac5c452a1a5422aa21bec78d06fa5af296bcc330d4e3212964c33924224b061229015886a46b21bfc78d0e461acc36294551a221e0c24c837f0b2519e633c9014a57f533462752bb8d4e304a3d3c3e10f4d4ad63538b88a54706d41f552a18d4e2a3294fca590d562a32543c5530aba2a1a941d34314ed49b63a38749159528e651c8517145d3ebe91c8b0e9b5f36bc7d75195a32a31d2931c2552a0939b63928e6ca4bf4d6c23a4bab8e062eaa875d0eb1869394629d8e50a4b31a8434d86cd2555494637987750d35491e34e869f0bf2110a91fc14b034606943c252398d5630d2902cc750d4e309a577caef24093eb628d8faca45f1b5c88c4fa78f4611b2578cfa70ac6155451949df93be158c2ac8af0a44b04cc2a652238a3e4652909cb9b0d522b324f0cb890ac22e424efc9df0aaa2782906d5cb2bf1481661886ab161547d6381979aa3e700dc89751ef8ac254428ecc5f3252a403c32a51d3887a128a8dec0750045318e6318b0ea36f146451751958d522c0a345c5fb0d154636b4082e2a31717ccbd592ab0d41448e89184fa906b1d943b1847708ea20d48c4c0bf21cd461e0f09474a2f71aa44f2513fa97211d2345c2c90d1601646bd4fe78dfa3f9a829d13f19112fd604980950da51a2e16486950d160264829499b97ea266ca194c7d8e8a571244fc89f18f9304660886a70d522b928a8c3c907f24d5289fc6a7186930bebdc8294982b30546178c4e98232bcc3558c10a2771ac48ea90070d3530be1ed83df185d30561ee83df182913de29b84f70eae1cfa897c4c10d6240ea891c6f926323fc288dc78f0e7d446638194bc84bb09748125113858e0ea2829c5f91af6414c3695109887e475287cc4990d3d10ce88285d1086543ae1f08c56a1bb1d245ce4c6ba0d22c1c3558c2c913f227c2bb8c6a98fb227c63e50d990f23e82631c6a91911199e333857718c5435e3589024a1a710fc8d64ed980aa016c047809b1db1432e8b0954ea17f2a942558a8ca1631ac48445093a09a4ac492550898ada11d283cc56720ad2fae2c88beaa0e341c431186251f0d41c678d86211e4d41467cb8f7908ae3642813c015080940961d4869ca02b413431d924aa01b110434d4beb97d63e6a803c2c104b9400e6bd9023075217e48294d7b8d3a1a7c02d82c897f7193c9584beb9af62fac2bb8bfa9fbb1ad476f48799fba21e27f3c6fb07a53f968d792b10c193f8633b93389fbf12ac61a48799902161c43c4fdd8aee21e2371c705118622d41ef86070dc64b5a42ec3db10b93e9e61f8559145938e671c962e9dc753e43964dc19f4e15947714b43968615942ab89e0968727742ac8ae693db27b42b2855713ed27b65c2855913e927ae5a189ed0aaa27aa5a1c5630ab22d0a61ecdc1187a15645154fdb947e04cc6324fd58e2a147c9114fd1ad2e5ccc84f4fcf8d4e50e27e6d7f1275e55a407980fb24653f0e7e196c69e9f1cb446d88dd11623d3a256d35705390f5e1eb84ac9f971b8c2784fc78aea59427e2d3af2f6e3f0e10b90ee9f7f4e6c7dec0e1115d3eee02c80550535342e68580a29f6f157488e4fb58a3631423a6c74f0e993ebe62e855914693eb62908be49f571ad487989f09f5302b486a4fa793d2155c4f64f9f93e615645a9450981f20d44b468f9f2e49107647188a711c2217c2d7850908393e7e17b825106962c7c81a4f71834a43727b6c6b5272e5da27b0c35900ee3d4a7afd27f0183216c06086609eb703f407a9232956b157ca0f4a4d949a297c1058ab4965b02bcacd4145813a2cb200bc017028907263c581c88dd31c1c37446d98a4a1b625edc76317b53d6638c960498e3147c6384d278daa349a1e7c499079d2c9e28f8b269deb02bc77a4d1d8f2634726adc3511ab5098633e82609c2f1e2c70b45ef8bde573a6aac04f1aa93d5e26f93909eab154caf64f538ab65262137c70704dd3d462ad922e8fef0a8c3fb4f4f8e06434a7a6c74525b50e662af83989e97155c8444f498082435a698c66f1a613ce62a990069beb156c6fa4f378f1e5fe2795c2a728ad349e3a58d2684c70b2c1314f0b815a60921e6c18b07990f3e1e7929e9e0f1accbdd4ef588fa46f2773c74926051176359845c9dcb3ebca3f4ee38ab22cda514c51f14513b86aa595389db707140bd4ed989a211ba6d7c5530abe28c21c4c389070e4a8a19ad3050cbe15bcb5583351b5e008a76ac1d70ad65a9c06997489da703e42b78d209da34e6c92e919d25c539263aa8759052938e62aa8e4885cf38e4559428985120b9a71dce3b14b13b3e626866f152d3aa629d8ece98373aa42b28c1a9d9f1e4c8914ecd8f260774b0e4ecb81c260b23a6ca1b27ce1d326fcc559150d288e51189eb0ac227a2511c5630aca2cd23a6c74d143637e45114ec981d25fca4eac9d50aca2a2a762c9d70cd2290a761c565147d3b0628f8aa49d7f146c6264eb996ba14945a44eaf807613f2705cff11c6d312e28d8c4a828b0d4400f801128fe4194126814501453686a8d8c110aae30f250fca1f1c15310e28d94f6913f161c44f4c239b42310c6114e0b9c1628aa720cc310ac231424e9c9d31512157c4e64a1f8ac6158450f4d87869e361a4e7c9cf0ac6390270fce1f05293ab67568a210aae28ca756c5650ab2) (q (ReplayFast.packedGroup 6 0x31ac429977b139f50bc52c485393de299c63589ce85b306741d982bd18d60b64429942f168649b45ba4853857a31ac6e0860f13aa1c5442949d584162b024e7cac1138b082c30748539b82282453143b3833a0af41d9842515520af46358a0316c62e6c7738209160d10961a797df17a90ece15e8c6b0766109453789d50da31d245ba442587660af40ce8b630e521e341bd872505a648fc3408b9b160e3f6c1048e748767067416cc37517ba0b4e3628852833b033c16c82d3033a0ebcbbd8ab2875f1a9c61b42d985a60af464542d38766067415e82d3149e0b64a0c89cf15190b660ce83b305a627145cc971915490b4e21282d9075e0b4c15e81cf0da23b4a212c9c5057a31d21d7c3b3138a1c443a2819d057a276c5278a4b075e37d42124a4b857a293c38887451f6e1d1488b88db073a3f3cbe38a9293b7271415e8c2318ea30b43888c4d0a4a50e4c1b906f08aa5b2a1d9c2d905a61acc9eb8d35289e015403883b306e260f437d82c9028649324e2c2d3138a0b62212cb872e322a221cec56107390b660ce82bd05b2276c5258425149f1a9c4e792a09497445c46c8ff911b6225c4168a032872481435297c111ae3f6cbb9921f2e3e490250fc2551e0e004400a85cd0df64bec92649db86e60b4a2e6c7c1307a110a212d43928ea274a1cec6a72a490b663c9819d05a60d5415e81dd084a0b64a1a857527460d748c142d98b9a0e7416c89cfae322e222e6d11711b6208450f94392f8260e451f42d9a5420b62212c79303ba09ea1d7cb832e322a121cec6a705b35dec4e79438833b06745b6427b8646219a0cec2bd0e5249ec59e82d3149e17344ed82bd1496067413d86bb1b462d7213dc70d0ade1acc1ce83af05b2598c701827b0d3a5e3c71343b384aa356cbe78d290936303a0cec6b32f0a5fa4353944f06aa0a5414e824f04a601c41d986bb033a50fa1d9d4191fe21c343948a6514ae187c2f98def0e4e481c21286ff08820c1418780a303860eca52bd2d10d020c8cbaf442596b61c9c2f9865d0caa481c82684252965293e16985cd13b6271615e8729138a30824edc9db167a27bc7e74a4b96ba1b645a449db93b61eae38687aa93b7288c7e78b3c938b0c8c6da88198d1233d23d5c6b320f1173615e8b6285a70af440c82d30b9a2bbc067942f2ef62972307cd27245e44722e6cb6d05a720643d589db057a510c16980cf28fa31aca3a42d3819e557c88b88db138a31ac3078a4f2e32083c5648d3306de225407085cd05a65a9a307c357019e557c52c955f222e236c45897c72e32083c699860f01c20f74bf693eb15ba2b1c37e87fe938b557c4e28a4f18d651ca4e2d55f0d4e292cb8989c494971a9caaf947293b7033c88b88dd0e024fba3d5c0cf222e236c3a28819057a1eacaaf89db14ae2a524edc0cf2abe31aca4047ab8f56033c545911711b622c4a4947ab93b6033c88b88db11621c4455c8abb14961a9c55b8db50f55276e067949913b6557ca3986a718225f2407489dc93b751fc067911711b61d14a8f8ab91576276c353975690330af464580cf0e221d1415e949d183631ac40c8ee12239306e15e80cf0e221d146358c1b2239527606782bd18d64d766d094388f571eac1f0808b0c1d2a2e52b8745222e236c5458a952abe299a54aca4f149629442b0952495172a2c54a856126b952664e7935c903314c440c5493a64a2d241f08b3ca9170f845a453df87c2183a55bc3e127be183c1078ab6a9035deca1c8abb0ac22ae2a3fd7c7144551f64e9935ca8eb50e4bbd89eea3d714a48f55473aef650e44ed856515712066a398818a42b485492e5473ad5a047cb534e958ac2149c1ed8e94a8db0d4cab95397a0ba502a717d3971c5d3fbe0558feea8cb1aecb6e4c258a3e3092a2bc6ab1839512e35294a295ff1d1c57f528d8b321f7ca494e958e023a5446d872b0daa4a3274ac87f1d292c8626b86e89417282c5905447b0921a6a85bc0a1216d3d6e37c8f5b2c294b3637c92cca8632254a7492d12861510eb568e02a86715bc00880fd1815380e2b78e029c1338245eb4e0183ae15ac1ab8e00a86351ec18b527985e649e28b6c357064645b276ac6b729452f5e0eb856b1daa2f5a696c3231a5950969d893faa83b08bc812541b8f260dec9fd86451c2e077c54e515986f61c948ac4b2b8f1a2caaa0cc55d2871504e3559438a7df4f745a988e916793a7e74f8b48a7cf507c9eecac10d562cf29eac0e925ee509439553d183ba176a72fc5351cbd4ef65a4939b16a54ec60e381d926314eb60d280a2a743314c1f88be49d2b3a54460539f886a4e529cbd2d1045e2f7a9cac6bb24954d8e3b3818103a21e52834c5272795295e8348a56a6bb1c443a29117223a236c52b951f0d4e293a52bca570d562a2a4fcc9f92ea54b6e96d8acca24f449c55853598e922e42996c71526594d2ea4a84768c6b17cc3618634a447318c8ca92230a4a3132997d0f310694c8e3b287590a625d6298fc08f01325f8a100c2010dfd18d6197863497d3016402a808f01325f32100c2011fe10cbe5f49849065d4c6e36296faa6335ef454e5311871a379a1c5c5bd2c360e2c9f753039c5647725bcc5f316f1449e8938bca8c6b17cc36296eb0c6a520a0bcc38704b205e297ec43d01454be6b9892f8a5f72c7c0a452f9affa1a7a54ec6cd0d96) (ReplayFast.packedGroup 6 0x4bca769c0fd2c293b0e220919a897b1ac421e84bd08d914be29790a29bfb0d5c1bc8dfc9d5b29142ac8c6c8f4f1c0c2b087a69ceb10fc5994e698622595407e84fc9c071aa47014e5b83a25872433c2f106de5ec44334e5786ae073c07b4e27965e30249f18a149c131d14aeb4ded9bda53f245bc2f12441181e45b86069c07084488c47a380721e8a69fd04d08e922de36f8d3f116d380625592449bf314dc8514df598fe3f7c6034de78ada3e9c8444b578e8a2d5a6dac15322712d5e1088b569aeb2d746ba8b169b0710f46fd4b578e062d5a6bac7491fa93586354956696b71aa45ad4a4d8bfa29326adcd5f25290b8e171902b2f250a2e35c828b07a135269ab9181017e11da69fc8852a190e2e70b8725071534ce80e846e997701c4a194c6780ea614a617d78f0d421b1cb3d4c2b8ada2a2c21f828108e930962b581d122f1301607c8c0498470d4c35895411436306e358843f30092b76410882d15b930462b8953e981b10fc8324bdd887e008a5e8c0770d6215c4330885b049e477423b4b838252048c93f4b75898642ca5abc8ad2a92446259cc6b1087a1254c0243fb87f6454259ac0fd2be92c4e7f88d4895ff2b948504af993c64a5412d802281ef03dcafa4ae98d624a5434d825925f92b96010945095bb427ca6196d49437286cb454ac99c02382485d4a6d84360672530c6b1153a58f2528c13325c50e26358835104aa34d403a806f1516015417c8ee5298a0e2454e843d0d3d289e122978a943f080c5114a1d9a6a288c03a82f89437096c7724a198d522b02114c6bb04512826bb99465267d280650085530ab228da500cc610abe28ca4fac25517a127be1ef906893db2bbc30743d1857a0f443688c2c93bb147c63a46d1857a0f4476182bd07a2033c3688715223a1d1c63249cd85ee2aea368c2bd0da20af41e889cd019e28fc38a872d11b6225c5cd92052db2235a4e6c2bd0da20af41e889cd1736033c3a786a507a20af44ee8a3f13da1e2c4bc8715136e1cb42cf8fdb18ca236c26d88970a9215d499149ed96ce0bac38a93a70e5a038446d93eb105a225c63384d50df204cc2a68339086a091435049cd8e22033c39689cd07a20af44f689ef13d22bba4f7c2bd07a22e6a4f6c8d91ff227ec5a78a3093d3236c4728821105a210c7e849dd857a0f443a789d38e523afca7249cd833a0af41e88bc4902f1d1486e46d785e2288a337c78b0b3d16863c587251ca2024c2cfce170e4a2a743c0935f0b1a379a1eec3e109e10f4606783dd0b3e27341e88a1f13b9167e1ee8b3c87a306741ee866f0b422734067859f13de27a4bbd86d70d6627b43a4881713a6507c5048ac70a2a1d5c07084f9184a0f44a2a49e9971630aca9689e88daf50bc36b8ae91592157c4f449ef962627bc59c89e98e924d3a2cfd1172872236c47289ef140227e4410882d10860d8c7e8859f143927361ee866f14420f740ce82bd1762481495188d68cdf16841ee80cf0cde273450f89e8939b0f742d0866f0ace033c4fa977b139a27b43a48df91413507c65d8ac693db27b45ba8747170927d60678add162527a659e89dd8e2a2822337c2bd0da20af457780cf0e2a1cb446d88d910425f04337909e8da3287c635466fa22203842ff86e909aa4faa2d0c3dd0b4219bc2ac8563181919be50d8a188b430f7406782bd0b420bc43688c6b0dae19bca178ac701d22b92337c66f14c11b5e4ee89e88da33c1c9269221002252fa2d0c0cf0b421b5c4fa8a27158e03a43688b82944f2cd45898749245527d64fa89e914321d2456384eb283d16860678a2115de304c5c4871501d21682511d22121564f5a4e8c0e906021814a6843dd9d5a288c35380cf0dae29b415e83dd00c2294456380e12fda50bc4e88a1f13ca2bfc51381b507d62bf2513ca2715f12bfe0ce8ad694a31a9c0678b53144f1d1c5ba4a23944e288c06786a7285e5dec4e88a6d070a0bc436b83e124422942511ca230d4e033ca4586d694db29b42ab8565146529b64e880cf14da033c3538a1f285e50e457f8b7494db1a9ca1c8b750e8e2d5a513c5650aae158451349d18d4e2f74bbd8a6d0aca155c4e84a6d8d4e2f7406786d1019e5dec5ba874714d9303e2f9967097db420c1b18d6097bb37043538b15170f033c5ba4add9b821b4255cc6a7138b0f8436b466f8cde2ae456e89c4968734fc7284ae7848a592236bc7011e9e1b5c36a92ea941350bc5a18a0915cd2e061ee91b496b7084496a49dda85e2772577c9d516c52b7635486a715712b6e0748ac7a7321b5437093a6957717ec98b4ab786b22b6a525c6af14952a562fb92788d8717cc3614a938eaa49421e7c6f9079d2a2e2fc91088623137c85a426184c20c42544c5552c1929be2b58eda83bf023c0ef4a65ab4e395a531c57117d905762ac815c94bb1c1486f44118822360a18ac3c30629295e1bd8e5a949f2e04a744a4b814260fa4edc71924e10b660c28d74833b06743c6837b019e44340ce82bd05b2293c9508a5713a6292c4ed8b7494af067452b82d8949f06749fd82d9057a293c5258a5d2ef6067416c835512a62f5252ec9d52f821b1410782eb22c64b5a52bc3550d66506c02c800f185d293e0ce82d906aa0af44db8bd494970d54bee8bd493b71d2453849d58d4e2cf2429c52727a90ece12a8e69280d0b6615e83b305b2))) (q (ReplayFast.packedGroup 6 0x2084707884306022f64adc80e116492dee0758c09279e2fdc088883b90760e5a53fc15101d64f3c5fb81111c4e4f3c5fb81110d822ffc38180eb181234ec29b90a305522ea43aa81b529be36645be8b7f05e23f7a088c35d14fe2dfc07582f10e421b045ff89831a760c9c9e7940106362fdc088873f0e821d6432f834503ee2dec5f28dd5165e2f64353855d17c52dee5fb851717d504460758c090b021c6408086c117fe34ec28a85370222042c5f2855b09ae2cbc28791ef11162f648e2951f142a2c9693f8ae090cf1c843c8832510ce428a53fc35d01d630241b18ba9165e1e449e78bf7221a37e45bd46c1864e1c849e78bf70d820d7453f8ba90f2244348518df9165e28544338be501d25bd45bf4a7fa79e2fdc0758c090b021c64360835d0e420c9c4c0897f1a760d8c1b2836716fe0bc4a00831b020229fc28a853717ca1c1426b855b0a1e589c445888d10fe2304452937726fe16bcb9584552dcd29fe39f958f1c49276e5d4836316fd1b0694280eb18124f3c5fb898112fe34ec38c877111fa208443f8a7f17520dbc85193c51bf22cbc5928b7f0a2a300c5408be505d6083426b92fb0ab64ddcb6b88c111a6276c22a86c094ff03ac60493cf17ee1dc448188430b020c9c53f82a915022f94adc92b325f649bc3e793570b22363a53fc0eb18124f3c5fb87711202229c47e889710fe16043ab875925722f9428b92b3268606b450a8a7f17dd4ae60758c09279e2fdc3b889031086260c54083972b7206d45708fc31429389e7138be4a50b4f3c5fb832701d630242c085911ed52b6638f9418907720ec7fc877081d72cbc0758b7f250a2ea49e78ad8a50b1c74192858895b32fdc0758b7f05e20e1438e878905520c9c5f28ad911e20c6c50a8111021650aa5bdcbe516f62852075cb2f0f121c8403083272832300c47885152df22f949e78bf715025bd407580e5250a59a48888ae104064c5a942c71b09ae156c382898112fe34ec40f88271052421c37488850ea24ddc360844f17822fba8a8c32522a1458e3c488f89b334dc46e4439d80c230245ff8b2f0e22033c39688db073a300c2f091631b322f621cec061019e3024388872d11b62ffc5978d2515c2260c2f9839d17b201dc94282030c72196c5bf80e1116e60f4ad992b924fd27d65bf971915010e765ff80611812349457086b3019e1c4439688d91ff2236c6cc839d16fe27d445b439d97fe34ec030839d17ca1acc6048bed1c1e2ea43d58bf69b331a9c6cc516397fe01846048b2f1a4a2b840679285040618e48b1865b16fe0ba4070922107022ada942c07700c230243888bff165e34d45bf8d311501471643f88212eae27462b189d0a2e7080c0ce43b3ac8a0eca7e8c8db1c0b080c97f4d25819e557a598d28520110f3ea048bc4850b2bf41678aa082df45cc70b8b31014502d629685670e1a1e2c85a84c11afa5d6c7fe912f0dfa174cc2091f31c0a05bc1ad80b5051e0a147f883cf18be60a258dc843105220cc7e84a3986a209548e24a29842e085401147f781924eda113ca29147107960f282390fee0a8c1134ad58eaa349252fc1e50fee08e4bd046238c4608f45574a4d949a297c58d820915a90ad614d829d056a4f92a3fc7590eaa0b7c8959167053551f65e28a3f036a31d2579caf32a022d1a307c0cf0c1d51d628f94ba9857085435a856d18565c947e24a4ba35a292c95553b5857a17b4abf86b526aa46b4925809509762ce42378039276951ce826976108d9472e10891caa8cb1c2c80253ab8e0e4eaa962c52d2eb50a4601c92c52ed60a442e1545191b6236444b8ff91411507631d92b0903b4b44a0e881ca56f103495b544f867e4a428f2caf5059e2ed2738d1e51ce12de63628b78a2bb02848ae5443a6b6110a802c6b52009446e390911a8da7125436952d3a5a60c02a19c43109e945f6250917ca863033c46a54198cee1cf2a04caa9059e2c1aa03c56321014e660da9682a6bf17c4971930aa69f586c99fc06f20754c8e1288a949f8717c42b780f91f854c5e35b870b0c36045496652fdacee597484652fb97ee584460452eb842e0af22f8c6b70be2085430d52e38df237947f852d5a6ae11ba84dd25d21364e6a951c7092545397672e86fea5471e2480c52798ace14c4a58527193ca2b04764c5631d9149b607c9678a4a33fdc81a93eaa47f1e2c35a859f21671314859522fae625d84c02522b8aea5c528cfc6af1c99466e10182bca30717b481245ef8bde17c4ae751598a3a1aac2558e088bdf17bcb9284b2a2a30d5c8ac50c7a18e4314162908c964b1c143838b24a043408430a513f892e502288ac1ef10392b8e01a811515c544262b8919ea1bf428c3c890df076d437652090dd16cd437e08897d6a1bb03a462850ab8e0a1c1c5a35003ad02400a77bca690d023bda850ce1722b207743b28d071d5141a6097906586a255d2815c2df04fa1a2477b4e0f8e06383a7efc25524420e641ae8fdb92061dc2528c3630af6294409996848bbf0bac38c855f0e8a04cc26d91152db21aec44c889d118a20cc2ef96e08c3350c4393861893cf2bdc07489e696af1aa45ab4fcf8d8a1dda7dbc35522b11f761678ac08417082c3ee8a588417082c1088a669f4f44fc2644f4f8d522962044c7210e12022418b4f078eaa1d8c1de4c919922425276dc6450b26) (q (ReplayFast.packedGroup 6 0x3c6a713c1211c4e40dc3a087572c75389e07980fb1e4a4c140908e27246638fc8364e279e4a29a4b75859110f23c8a603c46f22a643ca601c5ad0b463a8c8338f2297ff04647514affa5d22bfa3dbc0ab2ff6018a0aac457255d029604880b30176359c75180a502a205640aa8bff1b9502960598d67017e3c7c78c845718063c8405d8ea30b5a301c05291a50f6e12e643d84b89c4b141c70fc1091c31300e05f8f1f014a387c78d80b31ace02ec7518f1908ae00a495b88730f62029404893b31806018a70fcc07084e03aa69dc6971e4d301e05f8f1f180e32ae79084171e31300e6018dca980f02fc78f8c071e4a106478c4c079956102ca0e8f27017e3c7c2408cab081602948268f191e3a014c2238127017a02cc08a8ea31e2a359c70c8c07054e00f40c390f4995702fc78f8f1b081a3c62604c1151c31301e9d981211b95300e0a8815517ff40d473b4bf999561d9a5fbc7090f124b1a5f7d0c11c7a138a239c2cf04121d3c46d88e5101a2084239827697d71c2c8844be382fe0914a4d4b7f85d61cc498a938916fe239256ed09f103e43fc17583590cc2216c12282cb0672516409781ad1ac52a4e06793a28eeb06b456e4473ab0a0c0417788432b7244cc0c491ab0ab646e21d5c51926f90de694c940b1ca9074ea1e8b6a81e30de41dc40c186b22f8c06080f1075503061ac857100ee05fc0cc97bd08e617b43858ffd2c8a074c060879518164a4406f86ff0eea2a4c9a0843d1f8111cebde85710e160d647fe81d300ee1adcbf785cb08ba11cc12781c48183074cc21980b01812f963c9910c83a70d640e98be3a4fe358c06983ab857a5ef473a8a2883a715c435b870b0756074c0e1933d049e2ccc873938c8d8359143604bd9ad76207c84390ff24224b0490f4ba9ad02387a5bfc20310862fe25bec7570eaa0d6403597991d492a0e5be80e1213e207c41090ff107a2a0c8d34b7d8ae201dc1ac927f02fe06b4b6d4b7b86c601dc5bd883d104220b484f948d2da92deeb399131035a0b2c6b1885b025e50da238c70508e12d96a4a938c964b22147e54b098e16467a570c5770aa6234494d889b035a582a561c245202a1532544c70725cd2a068df8d5e94ff430415e4a5b9f2e4aa47c78fef1b21289e26c85552752236c43f88971f7a5fca50ac6890541284638190aa93cf05546c8497f93ce2b0a44ac1d3014518664bf8a5a8433396410c436f86de0c8c30c82f12fce0dcc44a82590dde284230cd7170c3128468b0982a81fb03f47f8497f92fe2d94aa28ac293030dbc191861892ff2aac5b28b088f530d5c385878d22110e763c7932882231c7cac740eb8f5203ac6038b2f02222dfc1ce8203222220a44729652873b0e7460482bd00c104460888a1506a60e7460480610e1625fc35797ee92ff0e746048111142a03ac6038bef06a655d4097921717ed0e760888a1501d6301c1ce897f175203ac603911711ba044450a87010e1626045ec8a111c9a1a944748bee942326045ec8b2f01d6301c88b88db10420af4101911116fe044450a8bf70aba5914a098ae0930325fc5d48b2f01d6301c88b88db10420af4101911116fe1c2c0888a150ae21ad48968bf70d6a236c41080eb180e17b45f7949128a125fe0758c07222e23647fc88db112e28444bf835d022228541b18b7f05e25b7c0978bef01d6301c26d95830a9f1aec3b5924b086a153a4bfc111144e16740758c07222e2394421898112fe23549d19121072a0a9c246818b1f51289e0758c07222e23944218bf711b628445978a810e1603ac1c887690f2a23647fc8821022228546038a2715c21adc1ac8bef0af64e2c5bf82f10ef62a245f24a2781d60e443b48795180e044450a870104120b3cadc93272b0a0d745bf82e906a64b1c1a28bd917de09148054a1181d6301c088839d142904460888b2e9307085410b927882231ea40758c0702a204441e8820314221c0469d898313eb1d44a84911c930703ac603815102220f4410187a913ea1c345ec89830d4a1a9c3558bff15c2085410b85ed25c629fc5db872516fe1bfc5f7966102665aaca268a270d0d29fe5ec86ab15c21a9c5ff80eb180e302431c8b7f11970bc4866411181d6301c08888ca8f5303ac0678c06822303ac60380cf02222ffc2b680eb180e0af410187a90a2a13f40708a4f8e2a4b4a3d4c0eb180e04445ff87a906ba0af41018bef0ffa1ad4398955511b60384410975b27220bec37a86fd0a62045c36d868717ee18f4903843528e927d60758c071197033c0758c0717ca158c46549dba122427a465cfad27a91ea64ed8c0902222ffc2f681512ad2573c101865f17de1ea44658b7e8f531c2c0758c07176e2b845278ba90e2a57ac3d449db82222ffc2f680eb180e573c32f8bef0b0e4e8a481c0cf0c72080cab446c18bda5594385835104aa48a43e090d31dca0be4bd9924d163e3fdc607411181d6301c2fe8061019e302488b88d91ff204445fb86c1215e161c5f746c19a7603ac2fe8061180e3024067911711b647145f2942f15c20d743d588b713b5044607585fd00c2301c60480cf222e23647fc942f15c21dc41ae88b713e903ae59793cf17ee04443608bff01d63024540820f1206219c5bf8fb30ee1240e3608bff14fe28545978a81041e03ac60493cf17ee044469d8ba916f606b43b888fd1206) (ReplayFast.packedGroup 6 0x544a0b814b003a004406e807b00f24884233824d06a2470c15c93411425002e0c18f1f1e4205b46b381031e46126478c8417005e372c275802d034a029402d80a305b2386406491010f8a1f34403884f0a0e3c6c2e8844507c6002c12597f702c63a8c2d68b2c84970a7c195825904963c4a16cc16d1ace040c791970702c63a8c0b4814f01b2126478c81a5014a016c05181831e3e3c8401882d9088a119c1df82591436470c6bd43bf882e00bc6e584eb005a0efc1e483e31e36212c43a8ef485b305b46b3803102063c8c0a780d9034a016c05296ad0ff62a748af410383063c7c0b68d671e42168c16c848b02c63a8c0c580af03761fcc43d810311bd122e16c816d1ace3c840178dcb23f6102678c975b09d628b216cc16d1ace060c78f80311e42168c23f805b005e372c052815123f6111478c802d09d6105c16c84b110ea212c280850307c63c6c70c83bf092e47e420496611bad0b660c18f1f1e4202bc751810d1c4d060e66b80a502da359c0c18f2308c63c842e882878a023c6a0c1c46300b60694b8e96ff003e00542fc8169217601f435992290b862a74885416d9e4200bc6e580a500ba009c0c18ea3014e05640b680091e460a1c73b81a521ce3c6427582d91c32566c2ce886085b35c1c16c814f06a64804715428783063a8c0b68f23005e372c0ac80091e4205d40d481970f920a1a0cbc7ef032d060e0c1849700ba3c840868e19209a140c79185d1225e410a21cd0331e450c7e0868e1883073c6c790810d063d05b60178dcb1e420564004850102d905560868ea28207104c0c18f1a815712ac07540099e3e00bc6e58f19234a1ecc3e88009082e3c8409381151d46040c70c40099e3e3c648d287af108a115c0178dcb004e01742478f21001213942458f1b084e018c8268f1d08de049c21c8bd3141a15dc0bb8ee51e4500268d287b30f9202ac0138155001203ba247d1a50f661f2405584eb220200240aa448b88fa115c20687b685b351ecc04814e8427111421a846304263c646b387b50fe20b6473b982109150b660178dcb0a2a129406596372b260b62245c48b034a45a2245cf1b08d7019479142d7891e029421684cc850f00bc6e5815301963c848808f18842700bc6e5844508c64ecc6b34197814a439c247802f1b961f6c8ce81971e2a459c15c926a832f061405290e7032e3c9c05680d703763c5c15f82131e420a1c78d83c908424a5c2f991e2850f0614027804109160b5a109c59d091e16942c98f22832f0aec1638f1501ae3c5a0bac1ad005e1454096416db0423c6a06bc0ad0f710196280850b18123c82031c063024e018c7518427209a302478c8f1f1e3a111c23d80af0b3a00bc6e581872372359c032815123a24f0c3f94063805e372c78c8f1f014a3c840318e19019205b475185d5030e1274868815902a6359c73b81a523fa035a0b6c1d102da018c70c8f191e3e3c8420b802f1b9613ac8268f1d0a06111c7918bcf0b76301a0b6cf191e4200bc6e584eb08523c943a180cf18ad018e08685d5093a06a4031856b01af17743c5859a80c717547518f191e3e3c8420b802f1b9613ac0318a0f08523c943a180cf145d018e0178dcb02a65c1c73b4037a8f639da017c16d00c6065c090801f003a12e478d8f191e4200dc66b81191d46035c78f85d51cea02bc0ba84291e4a47a48d98f270c3e465c4798eeb10ea00bc301884b117e0fa428d867482eb12e478d8197024204642ea849d2375035e0b6801f0972407c78d406381ae035400f84b91e363c640908f2119ae102c20b841b00c505b625c8f1b024200dc0cb8cd702323a8c01980ff0ace13d437a86fd09be0e74c1197370baa34743aa878b093a46cc85c914d12aa02740d5842927ca3c5c79298511e29018e78f8f25092218fa01bc7ed032e018c6b382131e3200dc78f816d1d46059473b81850b3a054405781bb0fe621ec3f58515082e175471f81750ba212c42238f1c82eb120423d8f2702ea3c72109cf19006e3c7c0318d6702da3a8c0b28e77030a065c2ce8151015e06ec3f9887b0fd611140908f210baa583c20b84b109023c9c0bad1b10d2e3c5c8e38f12806f018c6b38175032e02940908f21006e124421181091c32133466b846b0b86140c791403782423c840318d6702ea065c66b8f1b006e11ac14340379e32048479080631ace05b475181651cee06140ba803702a2065c0528cd700fa084c14b82878b861404791421384be16740528cd71e2a02b40dd87ef0fea140479182910926170c77584cd050e00bc2178f131e4a5d7c0f3821280c73c6403180a717fd018e03187ed82423c82031ce1f0a0e3c6c0cb802902a216743f680630f6a1fc48e881d11d451fb622284510ba23c7225cc1211c4a3c8218fc5071c31065e08481211e42386418f81970a0e108c78d431f9e320484790831f1caa3c8a18fcbff1c3e1fb418f97871ced0c7e25c8f1f02423c842d696371ace02bc3f68e75032e0404205831f10ea12c42408f2723620c5a25ccf1f0fda39d40cb81211e4216b4057840b09721fca3f6c1871e3e048479081511d8e1fbc3f687d10f6246946b3816521c239da772c49d034a164a73ac0a5088a115c8188d66832f048479081972b6223c42c88f231e4239560848e278a0638620cbce27014a065a713c1211e42389c2148e3f9c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46e2003c001014a001c00497551e3500260328000800f108c216814a80033c8c00b800b1e3a00042418f1b08f63c7c2438f27000e3c840178dcb08463c6427591af22e2507481f936b1e4a033c5f340079e42102c78c841b0011000678c80071e4e005c79080010816103c20d8f1b001350747924001800e3c9c0638f17002e3c8c0d6802f014a029c0008009055600c4a054001802e3c840058f1d005e372c01e80011c3203bc78f8f1909d6111c01b40ef80823c6c790802f1b96108c8b88f1926d613ac4bd40a79e46005c0d6802f015e029c0568f1f1ace3c5402a813d006306a409640099e46001c79384a1018e3c5c0c480171e42002c78e8053005e372c05287bd228622a442587b10fd600246b38055006203bc0a8815300f639dc22281a501460aec78a8393037a16742d68f1f203a3c6cb828f1881df06240058f1d00a6450c3d888a90fd600246b387bd1096035c7638f151e3e4f8479281031e3100260c4802f1b960564004920b01ae06e412f8f1507220b72003cf19002e3c840058f1d005e372c2758007007a00040208e191e3605546b3813b006e111422391fb1e3e0a0c211897a806f002c78e83c3005e372c01683e3109a1f2c077815102a600da0aac4512355001e0058f1d00a6031c78b8189056600bc6e580070276359c05384512f3e450a09dc40b26ad001e00b8f21018e3c5c0178dcb09d63c8c00380af014e02b478f8d671e2a00c49f082971e4a040c423885125123c6c21191a308d23bac30e84fd14e9040e0058f1d078600bc6e584eb005a0f9c1f18603088a0a24775400780163c74029818905660f0c0178dcb09d600b43de9143241e1f2442590fb0fd60f8c22284511ace00c48fd96ad02a2097c06b91011e2a001c95e82491e25031e0178dcb002e3c8478c84eb1e46002c78e80a5018e3c9c8d891c31ace015c22891ab019639da063c02f1b963c640168f2303560294063849325323c4c00b81ad00163c74156810322ea015c02a8e7702ee36e46b3890508a2239a081c00b1e3a3c4c78c80a51e2a040c21790e91dd64a2c405886922d6390a081cf13055a3c8478c8f250836040c78d842301d5040e94486212e59031e00b8f1f015e32ac0058f1d062a3c6200bcf23002e031c031c00900c5031e7918017014a031a004c02f1b9605640044063a6ae359a00bc53b085a005c2188f1900163c7478f8447015e102c78d8f2500c639dc0d292b710ea215420195e520e1018e0058f1d1e3e111c057802f1b9600b42418cd519b2054c0048d670206018c77586032ed9040e0a981850196111c057802d078e0104029887510e621dc42a87c910961e743ec87f1080603b41f282ed0bc604ec26d871b0c0206ec2d5901080c7002c78e8447014a08844798f151e4e0aec88f4017884e12742008015014a0122005c0171ace018c751802f1b960564004800b04260b5a00bc0171e36069c005401780c63a8c00b8e77030a013c23581550206118c78f84451e32016c052816d053e028c0d58f17056634ec155416d881a11f40209608802f11ac081846708ca002c66b801702d21d9c2df8860802f0554052805b08d6069405194172fee004403c8017070e166a081c10302ab12640aa41038206174478d410382aa002c66b91fb2d5a0d6408185bf0b6e3122081d6ad04be47ec0a8803102063c7c23e804102aa018c75180af005e372c4308e77009e032c0c2859303563c5c0c78f130d2e4af47938f1505660b520aac00b08d6069c78d410385ae002a031c12700173c64031815102ea0f2424b800b1cee040c7918191005e372c065816d1ace3c842818e190886118c78f90d102a9018e0ba816d1ace00c40818f23001639dc790802f1b96029403d84632eb63c7c78c84170b4613ac0b9852b0a061ca40318e19044e04340a98ea282e700bc6e580cb11221f1c880850302a605ca0bac1031e46052e1438f208207040c0b68d671e32118c78f84451e4200bc6e5814b1e365c1442588750a0e3bd40b9c1551c31052e081816d1ace052c03a8077005e372c7908f1909d600b42318f1f082e5d6c2338445001639dc06583c902e63bac0ba9101141e1f34214884f1e4a180c1f441759e323c8478f8417088a013c0178dcb02a63a8c0cf810d1c3200f40c68175085245dc9b38f151e563c9a0bac02f1b96054c7518eeb1e423c64275975b014a3c9430e90410c06033c6274173820605b46b3814b00ee00bc6e58f212eb611940058e77014a335c14788ed02e6054c751819f0b8e41047fa417382da359c081814b00ee00bc6e584091e41052e0178dcb1e4205b46b381031e3213ac01684631e3e105c222800b1cee032c052803100f2054488087cd109e0fa42fe821b005e05b46b381032eb63c640528dcb001639dc065844508c63c7c018807902a2052c751846719ae05c42e3920d1e424404016841709d61f3442783e3078a0fa43e287d70aea10d466a8eeb0c0a2d8409d810d031a3862081c49902da359c05281032dfa01f2081c4992dfa3c640178dcb001639dc065816d1ace3c84052807b02a244043e2814b1d4605cc081414b805e372c790800b1cee032c88087c9030a434478f8197035205d2081c6b302a2126473b805b005e02946908b5f049e3c4c8e38f172386491a005c16d1ace016c05281031e4612640d280a30016) (ReplayFast.packedGroup 6 0x1a459e85570e8e159c386878b0e2a136c0b789f307a21cbca9e88db0d4a4f745778897234248b4118416f8ace1e2c38a80690e021cbc46e816f16c63a449f7416f80d22cf438089d511d101a6394822700d21ac40b781171656532c018416f8d6201a41138b6316da05bc5ae851f031e0d5c1b780cf162e445c46d88d911c62d4c7fc88a70aa618acbb9925d1ba6129435d81ad1582306caa08d632cc649fc0699698831f2db40b78b5d0a3e01a41138b630e1a1ca458e879529964b1c50c929d162d05be4a980690e521ac43868e4d031e2d4c0b7911711b222247fc8227163a069c5a7858709822c5c9d1835d1845069e5978b1d0e522d3cac18fb9162e1aec5b496ed006105be034958d2c8501a61248b5d00d209dc298831080d309245ae8953044e2d8c38a8f9f16a6033c1439643034e1cac5b488db112e0a24034807502de28640ea8b6c85131ac44a990b1207610d4262954d02de161c5b642878a5a47ccbad41a7844e2d8c2f08b5309b61c543a380cf0e02069a13bc22716c62d4c4a9824916ba136c38a8747019e1c0413b8b690bc20a1c0d3cb2f2c860fc439588db11b2234c44493931eb215d45b692f3034e2c72143c6b10ada14b4bad930b0df2042408f85a1103a4fc213bc9532cc209245ae87150d622d4c067856d0be637bcb66823304ee13044f8846d087a2c8c68d8b6d00f2161ca9d966284ef1c9c067964316f21cac5b6915511b1092e1f8969484932d4c067851f0e62236c4718897114e08ee4f9925b2db206d458b836f1639089e1138331019e15b4386872912a60af43fe8f9f0a6259e407d8c2b216a44f48a28fab0dfa590c343863516da084c3984231a4d22c5c21a9224844f2d745a982218e2a033c5939475094a10d483a421391b23fe446d889716a6161c26d9583273e151a0ded7b725c606f20eacf9f019e50e20dcc1a713d62d244f9811712a606b40da8b5d0ad21c54b0e8fad09ae1cbc46d887f112e5fcc0a981d503720e2c2ec41d58bae06e69788b52834f045c4a9856d034e2d740dc81ad0a625cdc0e4961d0622175c6ea84c522e2586c597964316a615d426d923d07e22da436785f50462520a0dcc7251f3e06e20dec531216906e60d38b5d0ada0e4408b89530372590c5a180b483731c544f98117088a253c4a8872f2282236c472889710860e5c1ae82a50f0a15d45a9874709b65534a9e8549247a120c1e386a5026604c476f8b1706a22b0416887ba834f27cc2af81b5022e3a8446488e50aea210c1cb835d29a5045e3c5878d16ba2c7428f80cf0e62238c453811713e6060e9a1857716a5045e3c58b5d0306045a0c6c18d2ae9045e3c58eb91cc62d245a984d90e8e045c3c58eb9241a2d743aa887f112e040c560951f16c61ff432f873111c6229c0cbc5771ea9045e3c58eb9169248343c68b1d16ba11144a7895113e606d438a8ea109ae1944464914111b6236447188e50afe160c43f8889114e210c2779399072e02c4152808d0f3241542068116831f033c5b541838eb21d5c0c181ad01f205ec0c6c12f030b485c5a9418387d62d4a0bac1b503aa1cc41ae981511c505ce1c282f1069905b62f586af26364aac30d414b86aa4c3c5ea413b8ad23b3440c9056822f1fdc288410389b23efa077c57106b201dc5f18660819b1c4c7718630818f3fec5b540a7add22162052c071053101961b19430807b49dc45c882905f61b8495240378ac22712018c0370062086c16f803d079e2c1c5e28aa916c6082477b902b19921c9c032873127124f0477988e105d20d7408b88051b010196583806518ca1c54396911d0aae11ca032c9b718d601946458ebf0ada16844ee406598d614545838209136e20fc89a921304460bc455d8dd51d7d00f601b80310436082c01e8065014a1a240758f030256148478740a595824dd463586a52f8e594c46d88e31162208443f88970cb6229c9c282fb01c2484c37286e705d20334176860b005a029458880a7305a2c0c49e893f15ea488c1ec879d0fb63b4457e40a781c2018c26092c508da2bd421a8afd01d2151c91589e4814b00b43538c6b0d4a2504052919500c61682052c40b127a24fc0529073078231c457e40a5870a236c43f894124e251b45ba83532c463d4412d8a9d13c608ea032c031006e00f41058065163a1f74b2988e1100a090a032c031006e50ba031c5690ad60f4201ec9cf14cd00de0678031961e0b7c893821b0c3240ac018927b1992318ca53962d006e3ab4ac69624806f2ac43a8900918823b9c4218813105209141ae8ba1226609dc18082f102b20d141a98a44806318646448b0f224e2dac55892a71006090a017c3272ded002e3c693fc80131d8c3aa8c011e0d00060008f2100623c7c004800b1e3a00bc6e58f19005a0f0c20b844709d60f8c4268893006e10a479280cf0a5616746014037805e372c78c800b1e3a00c478f844700023c842758417006e4b545e740379e32002c78e80311e3e00047908417005e111c004975b2332300c5e940018002049c751403180023a8c09380011d460c7c7908009084600047518503087100260008ea3021a3c6c0008ea31c32141c0938f20800f1714b2f40018002001c03140018002001c78f85a7015e002c78e8485005e372c20580091e363c6401683c3088e12c443a842710965c0c790401788a2)) (q (ReplayFast.packedGroup 6 0x1e4c10184391566492413d8a708873299c1fa8a971a3a14c42b381dd12660724683413b94ce0fd454b94351a3a124c29885670276275c4998ecd098e2a341e8856504063abc705802103e2361c7738a7087eb0fd421bd3cf15610fd62728e451c8e15ac09d83e90f264f3c55883f515521c2c3578b09269a275c9728a7088070f6c07543f582760fd406789ce87eb033c499941b15663674a1c413b8d4a100c1fa8aa925423d3c8618ab1019e0c8c09d43f59542100c35287930e164d345388e4d086e2acc4eb83f504da2ac42978a96886f100c0d386a50e16393494f85ed13ae1e4c9a68a710e9e2a8409984db2ad2080c92c9111081310d4a01881e880715ac2b3856913ae2a5c9508aa1253e09b41b98a7087eb069c94f85ed12050fa63a38aa084d7157c134826b2ad90ee619483b887cf1c044fa43e3a33644421ecc0cf222d0f269fb8148878b48344298c4687670d541ba83b2877f0e0c45b410390fe225c081416d86f653ea005c6c50e46002c0b643b98f224b821c5c0a108850b8e3ac875705c50c7e385937a862b2d7c9b7917c85bb5a4455940c5a2ba44ac06291dd22ce54ba16ccddf0e7237da16bc56d1f890b56649836317950b461aa8c4885571114368429fa16619ba14cd68123250a5e74589e71d790a262b282878d5622b213bd0c1228a4fd2136c13317b109368388fa4849329ac5568b0b04122d9a11dc619199508c64e3808b036a2932113c3711bfd084e30c8f028373158c9ea41858ebe1bfa0bec24d16c904de6af96ec826b573cbf88f5a822f1c642c084d70a2e1d1438294c9158a38244688c7d0f5a0624057888f09020accbff850e81db1c6c1fa96d280d3253c4a8870100d22d245a9874709b2155408b8b1703722c740be8b5d1d724ea446d88e311ca1f8c43f88971182229c4218e9f277a084c0c28227036e03b42bc854708f616ba076c137026a00b43de87c901d906de0db96e32d05089e034817d1d7206e40678117163a2c5c1af93c1059a299a0c2c17d030a2d72109c133268606d490c92110af215f41cb839b06be09b4901417d80d22d2428d817d0e2a1e2c08b818d0bda1abc58b806916922d4c2aa874712a61cbca9e88db10fe225c74f82bd042627cc0999211086a113c2cf8e1724b22cf4049934e84270634034817d0e2a1cbc46d887f057a4ef4070889716a61d1c08b8b490aaa54f43c586af0e165fbc0e8835924d24f7421a954d242215d4097946b08c605da0eac899105e4b220dcc18d022e05f40dc816d0bda1abc0348b4916a6155426c95a9057a496421a92f30aea151c44c88dd0a361cc20b6c37d02d906e60be8953283605f408b8b1716a606345ae81b90f5210dc4f941b980d20d540c6817d0f1a4de42b98c7702fb045c0be8b6d0e222c5c0348b4916a615543a3818d0e161abc2f681b903aa0d8c58e80cf1612447411393dd086a15a425e913b26aa5724aa341d596da06e40c686af02fa2b0438580cf2862445c35d88e52496210c21a82271c9a075458e417d96da2d4c0c6817d24961aec109417d886a2db408b8b17031a1c2c0dc8227184211742b58b1d048a0d6415e8281019e445cc0188db035a20b40be812f24a9089e5b68711022e2c5c5a98069169227cc0999211113223740c1c0cf0e59045e5a9818d0bda045c91486bb03062db4109c0cf2c99060e5db8117831a1abc034870b0e02060c1a982132fde3ae49d488dd022e2fac9f741178e02045c9f7421380d22d2428d818306a60634357870b16da06e42b587671c9a2c742f6806916922d4c2aa8953246e508446d88e527ba21fc44b8843277a038415e90b3042606b42e785cb072e6014add962906ba3032109c3531cb205ec09781430282484457c8a81086a2ce49aa41b9831a17b43578b5300d22d245ae8eb9018e48da0c1c0691692146c067806916922d4c2aa818d0e021cc447288dd1086060c58e93ef0372084c5b641d5ab72299a0dccac1037244cc5334183831a01a40c18b4916a615543a3870b0f260d3c80293e6830727cc0c685ed0d5e01a45a48b530aaa13643808b5d1d724ea446d88e311ba031c44b88a727de2db408b82bd03062c741a783751f6210d492591ad27620ee48a3919108dd069e3858e4a831b2d8c0348b490a364ea446d887f0ff22cf447188a7112e254c5a9874713de1554075951f1582289c35c823b16ba15a426085a108da2db421a94ae82df3b3407540c789b25142034c069167a031c5ae855d02de0f4410180cf031a27b45b1418d96a601a40c68a67018e069c07596ef16d2601c46d8713019e2cf45ae855d0e021d1c5939475089623020d3cb53018e2d740348b3d019e14a439888e3114e15dc8f5418d831a1d1c5a9418d80d24f740678b3d018e2d742ae8fd482df033c0348b3d018e2d742ae816f27ba35d40b780c706a601a459e8b5d0aba4f74a1c818d16d905be4a9816f1f862d8a0b7c0c716ba147c9d488db00d22cf4ac69345165d031e0348567018e2d8c577926d167a27cc1e885650406183a063c0c702de590c0c7c6af12a9031e5b4871300d22cf45a987470aae031c0b7806912a6590c9af80cf27ba4472063c069167a155c3a3872916d21c4c57780c7223905be5a98069167a1d1c2ab816f16da1c440c78aef2a79063e0b78b6d246e237403482bd0e02254c4c193ee82df) (q (ReplayFast.packedGroup 6 0x1d6427b8ff706960d1c15f859110f2378475d8e8902ae07847478d8e80572a8401b8aa502620d845588a71099a275c2bb841d00562a1c546874914ce1c1c29b828301d613242558fe311de16449509163253d13365338037154a04cc29b90a3055229dc3c497291565107628a841d01d60a0e0988aa1099a0a0c4eb44cd80560d84558813104c24a8401b8a8714e21d245338707154a23ac84396d8883b00dc28e8aa486c300ac5388197006e2a1c53380cf0e92507c39892a102fb236c70282bc805729c43a481310e1a299c01b8aa5126224bc2b6817d1562033c0cb8731262a236c46c88e3104220b445383612222080c01593af1552081c1058b0501de2acc4eb87110abe2ad407185ff0c0a60b437480eb083a13746d19449295612bc8c782b3035e1e6a1b0c13102fa2ac40cb80cf14ce29c41758a772712080c1b084bda75e00c21b0c0370e62239442188e3114e29c45338aa5126224bc12f8b7f13ae157c0da9343212e0e6c1b085b4832f00dc760417d8262299c53882eb006e2a940be820305f6207c7fc8df914ee37240cb417d826237e409893af155229c401b8aa514ee05f47af89d7036a36640cbcbf1156505f601b8aa514ce29c47a7820b1dce154c5504131806e4834533813115622a5c0be8aa526a2275c6f48707019e1cc446d88e311ba225c45384bd05e22a843a384d9115a1a940cb84c7a542433494f44bd9562033c39888db1042299c5388a892222080c25e82bd254112f65338ab1019e1cc446d882114e244441018a7716fe0af4018417d94ce04c45588037154a2a5c9a889d71bd248341ab80cf0e62236c410882d06de29c454491110406073c0ce80ef0ae229640bd8267293504c6098817d04d714fc851417d806e09ac5598a9714ce2a9453b817d13ae06d4074938082fb04c40be9571155d05f6098817d30862aa20beca6704d62acc3a280370262483454b84bd02fa3d3c10584b9254912f654687a70973197c2dc417d86b2299c53b89330ae249fc03b8b7b02fe29c40a0817d267a54bc894426b805e04c654b8a67006e2a940988a7704d6275c0749275110e20a443396bb14e109ae0988a77152e03ac01b8aa504d62acc24388b3151909ae0988a7712664542098caa114ce00dc5528a9701d6148c498892f0aee12e44138841097a275c0da80e9279230ec1cd8397060212bc254813104d6350a25ec037241a299c383874701d612e446886a5006e2a9454b80eb0aee576454684d70a46483425e90a9155e475c55494451e9e21f484388ae897b222c4468897114a3d5225cc037154a2a5c2bb95d9151a135c291920d110a226c453944526862aa44eb86b51ea9129e1158c9487671e341d940d78312035a113d7e7044d02961ac80a4891f1aa48e5448b89be3b0a243c3db1c0112161ac8cba890715bc73443dd8ac20f721fac6f307e911ee386907883bf1e4c0ef40078186001a235c55523bd035606a93ec88d317dc6d842d7afe20b5a233d7f10bdd0cbe361832e88cb01a45b544398346513a115c6c704550f5e25383d6886f14a4941441d8a3a10721fdd6af2695051604b814487eb1bb496643798bf20fea13dc5f30d15077e04881de820314c427a4037954200dc4eb837914e204cc0808ab304f62a5c26d85670e4a156449993cf0a622ac46978715019e15d4842437984f62a5c0808ab31c2e00dc4eb8aa10ab21d1c9e7925115622e1c3c594d50b1a0e1470b87252a4241941bc81db2e6e131494f427b94ce00dc4eb8dc3086d04ee07484d90266151460c905e820300dc4eb8aa10ab204ec53b810114e204cc096c3632bf5040601b89d71542156409d82f1279e2ac41ec88d91ff2236c44b858709b61ffcac1854706a21aec21a8045a49600c201bc27b15660cc49e78ab10e2200dc53380e1019e4e9c8568a7106a60ba42328a96806f00dc0e893cf1562033c1fa853b06622a5c0968e45008a040426b8f9d265a40e47e343f5a79e2ac40e8827b15660f6446d8a6710fe2a840758331152e149c13d8ab30e221ca42aa843913de53cc8c0944b155109ee2b589330f1607441fa827b152e14b42ee84c70cdd09ee01b83f504f62ac4533871503a22a843a3878b0ad6155428d94cf0d4a14ecb0e8c250bae33bc94f83590b850fd6550878b01d60fd4558871514ce119c54b85550a4e1cbc46d882110fe5114ae08aa9151a3db4abe8203222229c2233c13b07ea2ac438a870101d62a843c585210e5e236c46e882108ce1a944748a8d0d721ad4018446794ce1decbc28a7107c600c221cc7470ad6155429394cf28ee1a940708ea521664a7a1fac037265509ee29c88f0806f0fd4533827b027600dc19889330e5200c421c923f156510e635a80cf14b22a5c09d8a7707b2236421c8a7106a60bc4232cdbd154110e67fc8711215a38445f684e70dd109ee1988a97151a00dc94f856b04f60fd61938ab084f7158449980cf28723a5455985a101d500de2b58359064e2ac406780370e16030435b91a114ce0af455982030c72232c5384037864e2ac40678331152e2aa413d8a8d254200da13dc3271562033c1988a6700ee04ec55883590ad607440c080e117a2080c7229554827704ec53383f506622a5a09dd3cf156204ec0758a6707ea2a5c298852104f60f447e6868904fa0c8c7ce427b827603ac2908a6703ba) (ReplayFast.packedGroup 6 0x20cca0686e92b4a0d3c3f48899111a22049068515009e01340af872b137642a448789852bfa0ee2395c70923ae03aca8695c112364b1c4c546d18d9e22644468881128a252426d85772a1a0eac368894c8dd31b3c44c888d110225744ac84d90aee54341d589610da32b644dd46cf80a62f02363c63d2cb91b06104892c890b1be427084df0c16173424280228d1717f433ac7290061199635980308cc702846c145e38ae21ac4c02847700e6178a288c0cf0a2119862608d7c86ef0ddc6d24651810e000227bc4f716b918fe02c805b0132026c8e0463b80ee3e9c9c6461d801e187231acd45052918be32f91f48c57452414e460b8042182a30ec0192f7a17ba305c6b30bf617fa300c0590ba917fe12985d485f3008c17c977e8bef54ac10f45f585f611922f7c761043e3eea2f1c05b17b9175634e97bf0d41173e1058b06896712cc5ae45cb9e7a3d941c98eb28b8f1d44847882905d60c045398209159d1716389872d11b6238441088bb0c5e0bea2dfcbcb18fe51c452245bb994a1d9a2dbc19f208d16ce049914a8b5708241078b068b4f083c33293068b3f083c1048aea8b1b17cc31d85d10d35151628c80ea8a87198c0754539a2b6584a0edc1db098a5cda297c323214114b618084648a571c941a89575070a55cca6a81a5272e1e0a288d42f00d1143e29080ea89ef427c5cc44e78c7646a430644dda25604f2266c2cf1605131e11c8ef8896744445cc44ab8bda29548c18bf5175111661ac87612a39114e7fb84f8886f1784701441f9b6a496a1f4c35918910f7629a976e87b30384130865a86c303a410783011a3e2c944134283976e1b02137c5530af6570a130c20f02cd08861aa8fdc83c31a9c2ae8d22836722c41079386835f15ac74841978bda573a01bc16101aa056c52c8a670216275c01b8aa50abe00ac0708707259614dc999956f15661bd432f8b571552098485a80eb22b22a320b3c0d502c2219c538802b01c2299c01b8aa51bf2065a0b0c15b14b2299c08589d7006e2a942af802b01c22ac4a6e8a97019e2b1ca17929f15523f341018a4e82b703541aa893302b62f54559415b806e2a9408589d702b606cc0d78a670abe00ac0708931125e160438c816115623a84a558da30a3e41bc46c9293262622243e886e705de440c287416182c21ae401b8aa50216275c0ad81ad01aa0d54533879106520edc1ae93e31dbe2a5a0b0c037154a042c0ad81ad01aa0d54533802b01c20584558879106520edc1ae926f1bf22a5a0b0c71907a2147ca99415b81aa299c01580e102b6427c1b78a7082b700ac0708037154a209c442815b24ea2a5a0adc02b01c2042c4eb8037154a157c41387e702b6058441488e5114e207c84380d502ce2a340f0845308b216cc55081330af6150c5388fb115650786546907d14ce1c1c4748aa082cf1c3406a83550ada2c1455995e907b22ac206ac1670e96042c5338a77006e2a944eb81b50abe00ac070893301aa3fa40f08a59253e3d3c1378aa902c255a4a3487e483c30784085802b06a20954aa140d583c2059c3528a67021600ac0708037154a2a5ca6e8ab10e120884559878905060d4491692630ae603541c4428382ce042c01593211e9e0af45544221954200dc5528a670056038408589d7152e537455881e102ce29dc0da857b2136508c29182f1025e03ac92698431e9e2aa20f0c10b14ce29dc01b8aa513ae06d401580e114e25ae45504167806e2a94533810b13ae157c01580e102ce521c538416794ce042c4eb802b01c200dc5528a77036a157caa8816100ba50b4097816714b20d4412a924d1a6a0d2417482031045059e015810b14ce29dc01b8aa513ae06d42af80e107d209ba085c10b03c21e24384828314e20d4c015957502ce2f6c3b341e184422ac2085c10b15660d849508aa90e8a00dc5438a8d005603845338707211e2344373888507ba07821b0cab30e8a00dc0858a8700560384533870706c24a7c456907d083b466c1804361850659145384283806e042c543802b01c2299c3a482eb050629dc84f908f103e4a8494f90ff06c22acc573845c86c30884558810b006e2a1c01580e114ce0bac3a48aa5211e4a7c9509163032d0a0e533803702162a3401580e1154a0d5c07c8a9729ba2ac41dc832906ba145c93792751566220c478906b10be14fc32f80eb07b642fc20f410b806e2a94533802b01c2042c07c8a972dea29c20cbd6f5152d042e01580e1006e065c54b822115622fdc55982f105061c8455283270b0249bc1ae85910636042c7cd4283806e145c552422194ce00ac0708037154a53740f0c0f9152d065e07c802b8262078401581970442585437c84df0b99088601b8aa5005607840cb929f06a604c45338707154215bc3a38b2915c1065e01581e106a604c42b7870d14ce1c1c01b8aa5258e2a843a3819715625c345fb80eb1566136c28e8ae104423d3c55484b30e6a13f2110d27f00ee06b40bf812f1e59065e01b8aa503c22a842a98a67032e033c1108aa916b6296493f81ad07d5088601b8aa10262088455241e180560bc40f08ab1019e00dc4eb8131154a2a84141982d032e03ac39888e3242e15dc4539563086d0a0e5508747006e299c4eb8aa50abe0f44263820307cd07864eb802b026200dc55288670e420bc453b81b50a6e0aa41938d2b11e2)))) (q (q (ReplayFast.packedGroup 6 0xd04aa9920d281e020c12c897500060d4c384805302d6058c3b382e3064e3d9c75a83931e7d04fe0278053027e0c9c743413f81ba1c2400282f10e424d6caa9807d01fb1a64271952881bb00141a9804f028655d42c8832710f23a22041c00501060c9c0278053009a3a1c6c481410c2d020e002807d04b60bc4390870900964d6c34c952922de03f4271407d800a000c19382f106a60d2ca3687210e12014c02680511e5e35ac9ad859702c63ccc06e8eed010601cc88282bd00fa26b4a98893a8107014477680531e5e01346b5808300fa24ec3608b5c81bb01440298f2f009a35ac01c808300fa26cc2c3899e80fb384c7984005800a013c028807d138225d44b28719066d020e231926080fb00144d885811381001600295ad00fa020ca52860d28521a5c1c680858096028c05981a0810701f4002804f00a2020c1938e7a810756b434b90f7211901f6002871d00061c2403e86970c1a423469c974280fb001436887890e1205a40b587670d1a218430640058f12000c3848005010601f40b4816b03461d9ca07920d2d3e565203ec08300060014027805300a23a0483b82bf002602143068dfb0d62417403e408580a6013c0288e810006020c83b81f11ce607fc0fe900f1cf21e2400287090efe1a3c3628e9902e235347378e8504723a1c0428e970b4a24b2042c9bb0f121c74384804f00a639c439c8e930c4a3a6a041c003000a1e24384804f00a6014484680831d023a3480790070d1e1a5473c81f102e235347398e6f1d0a08e41c989248107529400180050f121c240b4816b282a1d9ca0795952419001638e870900a601340288d711aaa0014a52908d282a1a3c34a84b6800b1e2438e804d00a601446b88d550e1241dcba181fd1a72369cbbb8d891ce20c246cf850b1a8d000e3848053009a014406e86e9035604fc6b88d5500065294306967f0872037c3be400382ca037409f8d55009a014c0288d710dd2000c6ca9665074d000e029813f009a03740018da9035617046d3400381ba0134029813f0dd235540b2814f1a8e06ac6d3850b1b3e000c026805300a24d246b84003809a014c00280030106021430f864f1ad20ec411641658dd2037409f81ab0676013402980a11aaa053c6a38da7293e36540b2849f0a16367a0b2c053009a369c2e08da8827f1ba4384813f0142027cad6849b071e06640b2929127b61a64a93413f83561ba406e813f03320d640d082bb06d64cf4895830286d7014402681a1029e34f46b985d10a1635ba181d0bb003e034c894927f08850aee15d88f6833303740d081ab0dd20d643068199226e23da0ccc04d01ba01446bb81ab0c1a35cc2e08d6c827f1c840d586e90d2e1834384813f246a059494893db2e6905960d5860d01ba013c0268d571ab217046a9413f83561ba434b860d01ba0d64027804d02ca15c4b4e813f1aae35640bf8d530ed603841b5413f86b2278cb3180dd0096066409f93cd004600ec5e841658356183437480dd0e1217442219443003e0c0c0a7967f0e2e059422f896e8e2f01346cb8d930a163502181c1ab0c1a0374027804d1aae35642e08d53060635422e0c76b136615dc4d441ab81ba013c02680510b8206940d58d551a9e1a5c84685908b831ba406e95e720961c246aa90bb2522505400e86ff0b26013402980a1094212742f985c113751ba612a80dd0da3013402883271ad517068ff82371ad10dae4b4836b12ad117e4d98363173103762e0845f0f1201dc1ac870901ba1b442b78c488da3483402780510dd21b444c4895f306a252a368c04f00a61d1c36892108dd3013c028898712ba60d44a446d18e06226c3689557128d1b4644e883311361c0ca06955712b503762e0845f0f1201dc027805301ba25844d689a1129a5044a06940f10625e1444d92111329037606e80770da20a0415e46d18bda1adc0278051235a49942e886151cfa3a0c73f867d0d9f103407545c188be03741ac957488bf03744d885c102c90376367878901ba26c40b2c04f00a601444ba89c112ca2694845925481bb037436787890eaa01c40a1813784f61f02096c8331fb503764d886cf0f120374140845d02ca05ac035807100ee04dc4e09411009e117c4b98961025a268222fc60b0ba21e24932845f1376012433d946288bf080c30f91230e2e5044027805108be16044b5833712b504de0358071009605040a181370ff65ecc45b445f80a601342f0845f07c2265a06ec6cf0f121d5402580dd06f301ac03880770282050c12a93d7026e182c13d900281bb012c367816302ca01dc9ab80dd0f1249943aa8379029e518c39b91cc81bb0374724915d088503760b1816b00e20d6438482530d32008c7ff80dd2a4d1b3e0b5870907d1047608e89bd077314f4851411d936204744de436ba49e503208ed0a30096013c02683290a7e14dc906940f0772252c4be899309ae0474ad2895f281a20bc41888810fce5434ae0815f134226243d48912823b428c29b89930a7e25f419487910e12013402889a90b22121c2c0945d131220c4480940d0ee2257c1ae834f202e0ed408e891301d20dac6e643b9a14614dc906940f0a7e0ca43c886d100960ca43c890a30a7e14dc367889d1066503437495a5069e225c451920d0a2a013c1dc899d242a57ea1dcc57709b6012c1948791214614fc29b86cf113a) (q (ReplayFast.packedGroup 6 0x1bbc2c940fd81d2293a065c241222207ac157836d077608b2014c6e71ea5005e794826304ca3bc2003d3571b22001c04880bf017a02ec7cb8f470086032c0908109002e3af47198f9d0b5a36440148151206a0a5a014c18721b600a47bc40cb800e010c07e80bb1d7a02f405f93571b22378c065811d0f9e38ca08ecf97022a3e742d6904d1ef2105c52d40fd9f0a001c05f813481a7104c07540cb9e8e364400bc25f04d23cd48a28f02800f001c7d08017023a3e1200bc0071f420124019935701963e7400b810d0a0638ca00bcf791bc63e746c88ebd031616948dc8017088a17447c740cb809200cc6f1801526ae049c19e80d30801001e0248015000e46a47c24007a6ae012400880330196001c7bc8cf501fa3e5c0ab8f9d024e5c041fe8177258e069485d4157881e03aa065cde31b22054419e8157033e05247454007809200540ae800708023e12003c0490022001ca0b8e8a800f4d5c6c880490026003c7bc80331bc603f47cb80071d7a05748c080cb02be3e7408a97011c66111447d415f8a2a13ac207970b23560aac50b4007824e001c7ce8dd52e99057624e84931f0a04d607e8f96823b14047ce81150a1638ca07ec6cf1ef1034e23c8f791b22125c2488f8f1f2e41441e191a50f5e211421d40cd8c566112061d6f3060101f639095cc80f3124c9d6405381c203ba028d22104aa0d741cc8f0c809f040c9c688a32461012e2c286bd287d000e001804b009b236c0b1404b82ca2544416940d12ca225c410880d009e014c026805102be012c03c820305f61b9c03e816b04ea03f44c4407d809e014c49a8169127101e6025815f000601f446e889710422034380804d00a20af41e8856f292e0574a028935154e24e2025c07d1042047403c82030602038417d86e702be203402680510096030c49c966d1255030e44b880d009e014c02680510a9a1d3c2ac82751211012e2b684fb09c21be4bad8f570d621c341a99017043604d4025856d0e1a00e46088b35018617242158fa6809702141a986b1023a0e44001872900962be450d8779070642cc3ca40858d6210f459c869a80f301f42b6815f1042012c03c8013057a525c04283530906049c59a4085912e20340278053009a014406694051272021448440cd809e014c4d0891b010b15642a640798096208403e81710ada1ac40af870d00f2008400f84df0622278c21f85f907a62c4c6f3846d0c9610849174079809601f42b6815f033201e412d90ef00f2012c12d972480f31b9402581a3010a01e40d080d3019a008a042c04b009e014c0288e8123aa034c1644079809610f4066802301ea034c03c90c9012602120d1c6e50ada012c87780cd8006033c025801d139a17ec54a8af9044626ec35d80cc8333057c08e800300fa20841c8872905fa038425e41718dfa0ba417e80e12721057e08e807d11ca210c410804b04aa057c5458a1d06a204740a7825504060c0417d80e105d2493491094c506ba0e5c0d6927f0791057e08e800300fa2394421882102be080c51183d10dfa0ba46c682fc82bf208403e814f112e0bec373815d131e000c0678b5882bb013c029898b02d226820a7c2bd04060c0417d80e105d20b5c866407d905a012c0a7817100fa261c0ae895d02be0a0c4ca415f800601f4067817111ca210c4c98949112e2084001804f00a6066410182fb26ea1b9c07ec74f0a9901f60a7817111ca210c44b88210fc6013c029804d00a248440cc8203034601f407e815f060209541a8891301c254bc03b933d24fe40a46b541a380a6013c44b92111311066608e86d701f905c60cc82bd0406068c0b88203101a04740018729009a014413882cf02c1068e406811d009a014449b8271059e24a20ccc80d023a01344da8199126e4cec4944199936a203408e804d00a205c4a02933b124505c6029804f112e484449c414f829e05c40cc81a3057a26d20d1c053009e225c908880d040605ac49c41998332225c03e419982e2014c027889724221114416940d1342232c4b24171888a20b44068995057a080c0b5893712925034465895c82d7013402897f4829f21ac0a780030d4e237438088e9132505a62ab854c823b04740b2c00302c71c540c1411d823a25d20aed40d1291053e029804d0d4e495a07ec897105a013c029807d029e503407e414f912e20b44ae940d00f904761b7811c827f08240b0411d92ca236c416940d00d2000a07ed21112bd01f6027805300f9037612a8283095501f64a492111295000e08e897500fa000c49f407d80fa2544041c20902cd01f64a8807d059e059a03ec0fd137a013c026805104e220443f3921b02be020c1548996800726f4001805300fa1e240a780dd1226245c4858bc1113a20cca06852b1219037603e89bd029e1e2408e80dd027e267c4b6921b0fc243fca06852b12bd04fe08e897500fa053c4de89b10ab2013c029921b036a1f843f390871082574c2a540dd809e014c026894b128604fc5ae407d80fa03720a7d3cf137901f607e811d009e014c026807d135225dc09fc1b509b6057203ec04f00a601f490d87e1210e49044d240fd8006247206ec9bd279e26c2041c78f136101f608e8974800726f408e93cf0005001606f84e280070014384872105e201f4aa980dd00064d6c07e400380a6013400183271b11000e03e8005027e) (ReplayFast.packedGroup 6 0x51941ad94d50aea04fc0b188d91112087461f8c5302e6136c0758fad215108763c581df067a01340c2946506b653542ba97d5027e058c46c88890ad2087452185a1075603aa10ecdc300d1063e57a8dc313c906160b188db067a06143a5874f00d2274c8bd86a9238a2bd20c2c33d02c6236c3808af111821d1c0b4417383be0cf43c5804d28ca0d6c39282bd225e565c871404d80d20f4419e878b0e4a013470b83850f06063c17887251a6e08740b9814909c61a540c29574831f0cf41e88725009a0bc438585ed031d0136394874d00990dee20882fe809b0cf402683d104061c0441082fb08221b84460433d82c6236c5db837b0e5211941e8820306790df6095800686f71acc98e866f098a4cfa1bac56b07d10c56616844f1781084e99b863d27f5076610981d90e461e34362878307460e7c1ba93651a2217cc1be83150a650b4612b8d7a820b1d1caed40179e52005c0828d78842750941c7832307a629a41bd84b503be1e341da8cf504261c94168861d074912d60ef83550427086c10943d3871e5094340438fa84a066499b41df83be5ef41c7941b07a50e3e1e981df2ef217b415e86b70f1a4454101816311b62084394838f1db50f4e0ef87290016058c9fd88db0d9a0af44108203218a0f4c52b449da41a31740818c4685171e14250878283bf31dc14581df1d9a1ac41bd8edb0646052c29c41df82c64fec36688db0c8a0dbc3b4828b081600bc3a383d1093a077c10d449d87a2080c4108701277e120c460849795de444495a448387a2080c410870111822bbc22fd111173510e604584b2871f0f4c1c74421947e01a40dc8c4c85175d040678323000d077e1aa837b1c2e077c0518019001e17bc986828b25dd104eb6182db0b1e5d72208d3dd22224b6a1f3c72316f10f5e09f868687a70ba42fa43cd8e362c821afc35f035d0f2611e980c878704ac571438f8e4a0e348ab8784866f3f342a042a5a2222c620c4c353143505c6108817081af062415280d70fe202320c7cbef0dfd04fe09f870b0bd61c9c17886ff066e063cbee838f25c50eee070969a831f063c393813f0bd60cdc15e870b05e21bfc26f86af033617520c7c18f066e15b415e86b51a910ec61988794866f0cdc393813f0e1617ac17886ff07332fbc15e438f842a4c8a19bc7270bd604fc17897dd0e1660f43e08283288504fe1cc86b50bd601a40b188db104204fca3c9110827f0e641c780c1159a0cdc0348729027d0cde0b188db104201a40c78337071e0e6406082fb05d21c9c3948f6d218238f42f5870b27750e66034816311b620841cc82bd04060e9e8888b88873301a40b188db10420af41019111066e063c43f8b912b8203aa1c7c33700d2058c46d882106db0af4101833a834f15a40d3436b82c60d3646d833d90420cee8888e6a866f0cdc034816311b620842f582bd04065ef43858727042a4b8cac386fe866f063c034816311b6208415e820322221c9c357918b209a3f3c3bb86bb172e058c46d882104064444067964e8613058c46d80cf0e022304a1c874718dd0c0e1438c3682cb148c0b286e285ff0f9c36a86e121f90b8e53f84e285af14a4623400380065ffa08bc003022d0afe00183d68577000c86a42a98006399a14bc003082109d60018f0a84e3000c1e6426580063caa131c0032ec50906001879a845b000c3cf400d800600320ffc0030f2d07f600187c2811b000c04641eb80061e820d7c003219d06ae25a8b988347156487f908702662b0c90f41a1a5c613d20cfc0e925ea0bfa0ccc68104d61a0a0c1c43508d505e621f93b4825b04b48d341718d524a92030c76900c102d605a806118ca269c6378b530f1200bc20582a9279e0c9c9fc8c3f18c22b6432f8c691fca0fc40b88179176e2e5cb7a80e91466030460e8eef10b905e65dd82df050a3cf20b8d3cf106e1bbc76d40b598de1e2405a84e502d74f3c906406198de1e2438e8709005e01845a98c3f07be05ac3a78e3915e2483495192c715fa2e5c10891b50cbe3cda0b5c16b279e31820b5c02f02d619c40b3416b98de2d4c0308c3f005e148c1ef85fd02ca35843718afd11ae4a8c519836102cd05961ef86dd0e96181a0aec285177501865f88c6e805f31bc0308c6d005e03aa05ac2a9187d018603080eb134e0472030c16500c22d4c5cb80eb02d61c543c5815d02e2319405a8b5282e30af41019111105223940c1415d8e2a269c60e88d70d560af457e820326be06bc067815c82d72e5c5a98c6102d6235c15e8203222220a44728ea082d73074630855d1dce080c15e8c65016b5dec06a406182ca05ac0308b53172e2eec0b482eb019e02d461f81711466146c5bf417181d25ed205acb53172e269c05a8c610a3e3b2cb78416b82ca2d4c5cb80eb2afe31a4067871302fa1cb20b2cbb702ca05a6067815e82cb059435a8b5301d6269cabf8c69019e1c4c39688db104205a45ba85ed057a4454042918d040605e417d80a305d2588a0b4cb53146655fc6348713019e1cb446d8821057a080c18080fd01c260b461f4165976e19d415e8203070a0bc457e8c1d17761aac0b287151c2e060c46d880d1c7a0a14139834c82cb2d4c630855d0a3e48720afcb5315fa50bc632415d8e5a236c410911113ee03f45c64135812602548f840ef81de20ac437411d8c8a4bcc191852f1f6e))) (q (ReplayFast.packedGroup 6 0x8f43288cca8757339c2188cef085233a42178ced0eba1d7c3a9870d0eb60ddc65f85ad188e13ac2dd81090a0e32ba11dc0bb047633d41c383ab283a33a21d5cced01d610346734387817e4e9211dc0bb0e1203ac3868ce70836150467740bb847633b405d80eb070e1064673438781761c2c3848818817708ec3ae8753017633d421883770bb902ee0078cdf047633b42ce870b0e1202ec2138ce919ce1efc00080871996180c0678c888177003c66f823b260a1d743a987090bba174c05d85b7058a000411e816084771c2c37686eb0e120eac217842319ea08ec1d5842f19ea339c2168cef001e337c0438ccb047e0e1a1d5c70b0e122852150c7090e160a821d3c41701d50e963ae875322f10e8e23285ab02cd0e1e301870b0e121c3468142b789d613a4a434079892601e453784ce855f0dbc018405980b2016c35041c78c4a323209ed1c30641043e54c83e1151d00962289062801f0abc087870b0e121a240878025027a2fec0078d05070e13740e3413d821e1bb4375813d056e560400a902c827b0094007810f0e161bac38492b10d0a34140e3813d092a5214895915b0826408a012c10f01d61c2c38480250d0a0f2c05e804919fe00542028d05081e344c0958cf4804b0adc08786ed0dd61954a8180bd0092005401243138dda1a8215bc10f2f510abe087870b0e1209f20e3c0eb1a1a103467f410f821e003e00780590032015497692d8821f043c15b8323055e1d7c3a983b717aa0c4c65781c70e1606643218ce90a0e142c677918519e50abe15782b7038e1c2c0cc42af856e043c0e3875d0dda1bac3af8753055e0edc214842f08621974754900119de33a42808cf2855f0c8c15b4003996a33146848cdd19f2340465480af055e11f4001439f8e121c347fa439998864afa1c7ccf9060e33ba15bd3e50dda1d6cb40410f871e44a415c82b70dd61bc4087438f875a071c1bbc10d085210c46578ce90a0e33ba11dc65914d1071e376875b2d02071c895915d3055071e1c7875b0e161bac384838714d2352c3af8753064608ec16d96c306ee071c1db438f819e0e1e1918cf486f71c24522423b8e161c2410d823a86b74d5c23b410bae32042a19ec09f14dd0c56127968111ed0bfe090812726ae36e215fc53700f9013e2bd804e81df038407741a18ace068206ec63f06a20372028c2f100a101ae0358071116e0bc41c1924d307a050c1644265ac8e2d7207cc0f914c90846975870b00521c9415e813f042a1a1c7f896ab2cdd038e0da87070d520844a8f94df21324eac99a883d06ce0d9407380e30dca1b6c176839b175631f415f8264809b53541458592805300a4026429f96ba0f1451a422582c6236c41080692222484a014c02902c6236c41085ed0e161c9415e820300d2444418082fb05d21bfcba58bb717dd06de35785ed0e52063e3438614830b41dc80793b8809b058c46d8821009a077c0148d9b0a2201a40c780d5176e04e610793852e96196a098cc430841032e02c805b23a9023617b864880e701cc2b886b10282050c02b83531822396423a95b521ca2a7412c838715d21becc07402983be1ca40148bb7006251b412c8bb706a655d4392870b0bda0e641a1402b8d5e17b4385835305e2588cbea83850e4a15c404280a300da56d492f80f7031100a60158029018206140ef85ed0d6201340b188e51086238c45388e1100a236c44b8821019e0544906876900d2186c10192590966444417d8301086a14944b18b73159a1b9c17780e1172e06dc235854d0afa15e409c81310fa60b3cb3595b901960894046418582c6236c410806915ea05f45c840298056077c0148bb50206058c472884311b620840348b9122222ff484f410395ea144462640298e52119401586b102c6236c4168821009a48340ef802904060a7c08191951732014c27b410383be0134906802b0d6200a4101816311ca210c46d852529ba03840c2810310de2eea14fc6b10e52058c46d870115122e6446086df0062033c7b0402982c6236c41080cf09660bfc0b188db10424444067921305f60d6403b8028805700ac14f82030e5211940b188db10420e9a14fc33d02c6236c410804d0056080c259852510fe48343b4829f00d20bec37384ed08aa0f6c2279593005d0a7e101921d00d100ae19e804d241a0af41ad802b062a1d2414f431582c6236c44b887f240a1a9c2928c65062a4f2a015c35b0e920af40b188db10421c04460920515de444461682bd0e02230457794dd01c2083c015435b857a2e645c480cf0db22e6a19ec04d188e4d640b188db10421ca42328b912222080c15e8c131c1e313216bc52705ad0a7e0b188db241a56ba0bed66902cd0136026817d06b24b7c5db8e17026a19ba0bec04d0f16058c46d889702fa53541a995750aea04bc14f97e102fa01343c5816311b621fc0678769005e057c61f95c12afa307214fc069009a05f41a980cf0f1638e419e8beb02d250bc2aa8c4c82fb058c0ef817d00d20a7c222833d06f60d6c5dd437b82c615545da835b88e6059a19ecaf50aaa2bf214fce3902fb06140b188db009a1c040be8b1511824f7435a97bd053d05f60c2817d043b058c46d8821019e0af4101837a82fb061435a804d02fa259c14f417d830a05f40b1418583be19d20b9c9df13d650bc61e404d8f16077c19e804d030a) (q (ReplayFast.packedGroup 6 0x2a7416880a2808f236c472882110860c040a99132801f0e14178946d057a5b7c039914480070204092875d001e14543a980030bba0e7c00740038166011c00780030e161c2421784232a0629a468285071971020602380030e161c2405d842f0846540c04040bb8ea61d6c023800f0a2a1d74385875f0e121c341d68ce7074a30941bb811908ca33d42dd943d09d63b3a059c047001e14543ae8753016610bc089810d0bba0eaa059c003008e003c28a870b0dda1bac3848113021a33d41d68a6910360e92023c70b0e125ea413e80eb001e1d7438587090e1a1d6c67f840f0a42341460a93571a7d003e3858709001e1a2400780470862044c677400f808e003c08a8ce51a2602cc02381151a26000c38586ed0dd61c2404397ea808f1c2c38480470176035c13e8d1281af5ea405dc40b0006011c68a800f19ca0a9c65a870b0dda1bac38480bb085210bc6808cfd1a1202c4340861f0cba0aa40c9838e8177011c3848d130e1629a4001800f19ca344c37686eb0caa021c059cccf047e059a02cc87b03f9011e02c80470006540c3858709025602065348cf480f302fc2de91e080b310c4bd44047808e1bac3788427235e04ac09080590c8e0c7202cc04700061bac32b808726ae01e2023c0590ea6011c3ae812b024a32d468785d7203a142c659405980060164023870b0e12020421684230166344a040c2a100b3011c05f842f21d2003c3ae870b0ebe1d6c9ab8049053a00cc03c812b024a05446678c9d00b2331203cc75b001e1d7c14e875d0e161d4c6778ccb0b76326c0938cbf00b30604bd340478e161c2402c8079008e0204001870b0e12109c68280b3aa0629a203cc0030ea61bac3c0875d0ba621e4687405980b201e40958003001e33dc6578cf319da33d46738cdf054e0654058829681031d743a987090e1a150409385d880f31c2c3848059008f10c4344400381760204089812b0166000c2148cb3008e016665a850b1a1d011e05d812b022602cc0408003085232dc6594003800602cc05d812b0226344c65c85031a2d000e05d8003010202cc092812b0ea61d742eb808700b21c24386865f008e108c7fa8158808f197c05d80030e16086c08f800f024a021c04080590e121c341d28c5724f601e4023927f06f603a465081510792328a059c0bb0eb61d7c001870b043600d4904800f0c56044c05992e9010e1bac378813c80f3000c01a920903e21d6c18940478176000c385808102562b942194003817604ac06b808100b21c2c384870d034a000c023842919a233fc2758b011695011e06b800300b2248407080810176003c3ae870b0ebe1d4c384875b024a044c0238cad0c322d1414e82950bba13042eb82c100f247ea001c1a500b2035c49080e1010202ec007870b0ebe1c243ad8ccf1a2610bc2148d010c320a7414a80b3024a044c1608cc5196a061c2858d0f2386000c31e8e0c834b016405d800f0e12197c0d281bb19ca333c0ac823f060e0494191827514f106ee0d280d700b202ec0898cad037633ec2838cb0834b035c04080590846069411d95ef038d08ee384870d09d6315a0e3c00f0ea6020402c87090e1a336c671823d301a30940e941bb8e161c2438684eb0c06313a0d2c70b0e12069466740d78176035c0a841a599fa180c644415999ba344c37686eb0e12340432c81c682a304ac0a840d7810202ec06b842f024a047c1d28b45193d035e02c80bb001e1d74385875f0ea61c243ad811f193e328c5fc823f1556180c6534081801e1d7c3ad97a5095a4d5c05d811f0256035c07580590eba1d7c384870d0302069404081bb197a325c6678159236d06ee02c870b0e121862040c00f193e328c1348080834b03ac384870d15ee25fc28c8ca881af049405d405981760494376875b00b2035c0dd80e10476058c46d882101760c8c023811302561aec2ba80cf287e128438680290dd61bc43af875323860c8404382c501465a240d2976707a2282c33082750a362d145a64275801e33e46728393198908ee06b85750e1a00a435d870b01d6148411d93c70ce508ee07585210176003c385870902563394689868526ae5e9430f863d193a333c52f8cdc837702ec3ae870b0ebe1d4c384875b037603ac095811f1952149c11d868917f108ee385870d0cda31320ddc0cf037602ec08f8ca901ae15d438680290d761d743af87530eb62fe4a1f842f0bba312a0ddc12b0175035e05d823b01ae04ac38680290e161c2408f8ca91bd20e641da8eb882a3047c65440d781ae1d743af80e103024d5c05d812b0816035c0a8823b0e1a00a435d800f0e160a7c16b83d319ca33146878d090162062c23f8cc7188e06ec3f587f310f612c41f089ab18f209d43b7429f885e0f1206bc29f01ae10bc21683c58846033c68b8d130a02341206bc0bb025602ec11d870d00521aec00782d7078a0f4c6728cc51a1e3424058847f198e311c5ae80e9122a28ec06b876e87a71c342758cc3188d0f1608f870d00521c2c3848ca919862d746f48399076b5f2462542d799fa330c3868ff2853f08ec38680bb01d60b5c1c3812b19fa1c3416b870b1a12331c20c8c4707be0a7a11dc0bb0eba1d4c09585d6817702ec11d83ab075a109c67a800f19be1c2c37686eb0e1229a40b38659047e021c66543ad875633d40078cdf0e121c34677980d168a) (ReplayFast.packedGroup 6 0x42c426190e7058e37aa0aec09d020e1b4c9888320823b000c85884c3305a03cc2b6853509ea1be406580fb0dea1bf458986b12ad2047412b825303ee5254377810700620c9c9f8411d80062c4c6bd8201152a20741178c5f023a47747368293064e00c2010c6b32fba22dc12a83bf238643e200dc021003649e20a9c6792125042e0c582ba816b000c61040618e421cf200cc50b1efd003e007801900c257c400c800f00c20d5c3c8815d17d6219c1928dfd021602d460e410b86ae1e445f58aa317ae215c0a940b598c202d4075810b090e30fa0aec15d0c3e003c05a80610d064cda0aec019001e0184459800f00c24cdc0ae865f10ce02d40758c6516a62e5c0b38c1d11ae083c5c0415d801e19dc6344153816e2b22030c061177502d6030800f04d62eea030cb53001e0c9c9e78721016a01846378745003231840a985b90a7e197c0b3873f03c21d543ab8759183a5634906817115fa01dc5bd8b971a5622dc1c083fa82a7003c9e78327016a03ac0a98003001e01840ae8c6118de1d142fe80190b2221e428e8f9b0a6e1cd49068c3f02e2059457e901911ad05762c890d882a7003c9e78c6100c231bc32f82bf00fa483461f88790a2a0f7c9228719082904b60358d3482273d740b340b5801e4f3c632800f0032044c57e80b50ed231841c8845d2c8a09145cb83630259044e0898c6f04be0e44007801918ca057416f8167041220fc5cb83271de217b4a94955317dd044e3b4810b816a003a062c209059e1c1c598901a811b445c472884311b23fe446d882d2d2e420cc01938b226201940c882ad015a1234883400f818a319400c800f18da058c46d88212c8a0af41018b5322222e5a007cafd021600c42f686af02ba31b40b188db101a003c15e8203218217540468272801f31b40b1810b02c200c446d88210032044c637800f01aa054c5a9416182162eea089cc6d003215c4085803102ba058c472884322620e541ae839b035a2e5c1a982f1068a096c10c82bc818b031408580d5041e2d4a062cb53018a042c2fe803118da058c46d88210cb64444070810b00320d6498f86b30bfa31b406a8c69172e5dec2f9806b2b66235c18a91292799031600c810b0bfa00c41ac8c6d0e26443c06a8b5311ae34c403b938d172e0314ad9410b822631b40ef8c6f00322d4c1b7810b172d044e089836f172d044e0898b5282bf17b435785d525560e2c525411398da033c6328c6d03be31bc8cd863881fb17b435791ad0baa110400a82770579028e1a982f107060d14b6f82590282028a077c0030e4e303c8b780df02fd00be0778adc8033006463693cf005d02ce1ef80ea80332d4c0b18019005231bc51980fd11b61d140598c6481fb28cc00c8c3f019e2d4c8cd80fc803300bc089816311b600641e8820301c6370459b86a70c1d038e1dd865a803300bc00c8531134e375200cc15f02260bcc00c85fd005e14c4071816882bf2e5c089816311b62d4c410815984c244420a8c8e51086236c416967322623334b24411396a628cc0178c6502260544bf881bc82a3044c01783d1042e08544d39278827b14c40d0411382260f44101816311b6237441082fb0dc21c0457e82891839044e017872908ce3eac1eb40e39baa007400983110a12094417c8b1f08a5035e9eb835104aa34d4a9791928167471461f402f8166035c6308bbb16a6280451989a3172e06d40718c6d0226080c15e816918ca097c107816311c623944f488a7108600bc28e88c90b6a425c1cd85830afe12bc1af4113a22220a4472816281c72e5c0598bbb146606d46cc80b481af04f457e80b31776318451981b51402035c636811310f2038c075851d0b6222ac42182850735038e43c89a3146628045a98c6101662eec63787450816038cc218c64827b318406b8c6d0e42044c63782f1027a0d749b0947b064e0c6a09ec0b3177628cc0da883a8227035c3b480b518d9035e06b8bb701ae1da401787250052058c47188a70166033c5008bbb18c228cc0af8529036a38842d885b502ea30742ba84a50eb2522483a86972ae5035e63780b3146631840b188e3114e157c5dd81b524a502ce06b8c6116a6044c0598c6d03be31bc3a2816311ba033c5aa813d07a2080c31c836f170a27dc1448aca827b2d4c08980b318da058c46d882103be31bc0ac836f027a058c46d88211a4a05420acc0030ad21ad457e8161225a054eb348b9682a32a7c5ca412586de1c9c06786b1237e476435d86c9287e15d45f982e11abd044e06b80b318da058c46d882106de31845a98a33172e1eacb5d8c3e81af16740598c6d03be21e40598c6d019e077c637943f15260acc4c080d704be16740b188e3114e236c416871116a62e5c51989a314020bac856863906d2147ca9184d32e56054c05798270671035e2ce80b318da058c46d882103be0dbc08980d707a24efc10184110611044e0598c6d03be31bc0898125027b2bec565971914a504962ce80b318da058c47188a711b620b40ef8c6f019e34946d78b9514620c2417590ad0c72147ca24815304ce0ce2089cabd0a222d4206bc36f0bda02cc63681df18de2d4c4818b9681672d4c43393cf18c202cc5cb96f501d228ca05dc7250b1102ce6fc8c3e811b515c57e4081803a096c17b94c1011901ce2988dd50bf6007400985690d621e2c0e481db14c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2001c6b30be61c9c08384d502c6238c45388db112e00dc0148c43052a0d642b880770006003cc1b849d208a03ea14ac0371b35024e2f980cb012602741278d5a8523058c46d8821057a080c20880cf043a0b5a142d377145909864ff9351172508eeba294dd1731081e03483e313f906ce4f48b8e835f445c46d882d104218e40299172831700dc9ae416f806e2e6a0b2d52b0509056e2bb800e81af1a1c233406589be1be43598601090900de06b86a700ca01a4bbd803682a31acc14a8299053504e62fb819c826b059411f40d781ae04d409c836f176104e609c80d7171230dc034971902cd04e609a80d703be2ec209ac06505ee05440ad85670f1604d41a8823c826b04d409c415b826a035c5c4816311b6225c0a880d705ee4194097829f184d04d609a80d700d205bc0ad87151a622a420b7c0d707a23f440b1415b85ee1acc03480cf01ae0d6410c8c270e2a147c1308ee882a3035c61b8135819e04d403491172e320bac0a88638826b04d409cc0d7171104d606780d700ca0bdcbee88b706ba235435d966324521be42fc8e1d2956309a056c0e10475019606781350272019409a80d7015a2e2417b86b302c6236c44b82f1116e0954926835d025e50c435d818b0d3d02b601482f70d66056c032813502c6239442188db112e033c06b83af171602b4178924d025e05bcbab8a25014a062eaef800e82df0bdc50f8d2682b704d406b806506de033c0b188db17120dbc17b86b311621b641638b990406018c0ba406585ee1acc03281590656058c46d882101ae17f40ad9173092d056e0b188db0e024b9a0acc55102ea4832032c749026a058c46d88210052035c3808065075e23042b08b412222083c54840ad80522f32032c135019e04e409a82e10e92058c472884311b23fe446d882101ae0bdc12f85fd0e022ec49c5967322620194460848d015a062c153898d035e4e1457741398ac22ae209ac0d71826035c95d816311ba1c0414840e3812204d206bc06902c6236c2fe80d70406196c07093f701c60bdc1a882f104aa54bca628ab71471038e2fe82f700d2035c0b188db04064fdc32d80e114c6035c034816311b6080c410911105ee003c09c829701c504e600780cf02721ca42fe868902b2077c43c859106463e820acc16311b601a406b820310424444071c0e302dd035e17b831101ae01a4189820702c6236c410800f02b2038e184806905ee04e4075816311c6229c46d8897019e056c4fe97c70366083c290841f01c60afa103c31105ee2f4417b831101ae0c440b7c069005204e4075816311b621fc41080cf05ee097c10383df05a206ccbd689d91396241c0b789c8840f2ed45c8802900d2058c46d8821019e0bdc12f9111270a081c54d892701190c4e17b8bd1062304e439485fd0d1201a4067832304c23c0a09cc13904c201a209cc2f7027201d418886b90bfa0c4c1a8825506de020410f82a88627058c46d80690cb62084888831101e65d2a09cc2f7062217f409c835105e2095469a94c52a6d04e6079831100d2058c46d882105ee04e40ad431181e600a417b8729062249fc0e7857106b201dc35c823a862301a40b183d911b50c26034816311b6196c107815b05ed0c1e2608569087e11b217cd2e917d108be1ab8571045d0bde288868b02c6236c410820b06de2b34888806885c3155400742d78e022304a1c969282e7033c0b9830885a327442b18ada858f1a9c9ef42c18052003c0b188dd0e0223a41848da12a321554be38a84857f2d744108b9909661814544416f840e0232087c203033a3224bd7820f021d057628c816e805f3b9c101802e826f057410f40a58286095409b87c10d3e02942f9972e85771c1c47542ad89b2156c87842a986a254bc5ef42a1883e003a14fd139001d0a5e35c856902e90a46474800e851f18dc320810685132b040748af480a7444484f820300a5000e001925e850b000cabd427780060dd213ac003162509ce001863484d3000c1f4426780060a4212bc0031cb909460018afe847f000c607423d8006312211dc00326c508ce001935a845f000c7fe421980065fba10bc0031c99080600194ea83fb000c58241f9800612da0fbc003068507ce00192c683e3000c8a641c9800644b20e3c003234106ee0019780834b000cba741a1800640620cac0032ccd064e001959e8323000c80b41758006415a0b4c00303f10596001928e82c3000c82c415d800607ca08ec0030b85046e0018766820f000c37f40fb8aa6231cabb85b081e7000c2b685352b1a60b407984f501f61bd437c86fd0d62032c589811d2e36041c12990f2820f1ac408e971b2b1a43cc00186b1305a03cc07d856d023a11b421e971b0a6a13d437c80cb0dea1bf458983110a1201bc083811f02120c6c9f893111039041e001806f0df2032c35886fd0dea0cbcb668d5b152a08cc7118107051e4fc4190832702365a942ed8794823b000cc1680f30ada14d427a86f9019603ec37a86fd16261ac4ac684c3023a556c2318be0823b000c26084bb098660b4079856d0a6a13d437c80cb01f61bd437e8b130d621354070958d216210d408e820303e207bc6bd8161020e05749f8832f064e2804296800f103e20a484388e50a8e058c3334161800660b4079811d0a6a15b427a86f901961ac407d86f50dfa2c4c0f88d7b03de) (ReplayFast.packedGroup 6 0xacc131410182c600dc03480f713d22e6a07dc567008e1acc001872901e603ac34294730a42092a07bc16311b620840678069008e097c0b38037123227ec88882050119039e2728069000600dc3948c8714822e745e3909f2222038410183d101e63d5c0758685080a14841f88f851fb204a4aae81b51dad038e01b8c8b019b011c45b835d06a209540b188e5108600dc35994310d76598c50982cb072a2f12065d35723460332049c6b301b9011e034804700eb058c46d882102ce00dc3948031160e0dbcb348b9a808f000c0b387290bda01d41048047012601c40b188db104244445c489fd0aca0872049c04702ce01d4104836a808f01d40b3820902c6236c410830101c2238440280cf06de17b400187290126032c038800f15e2011c50382cf0485011e0b3820911b6208417d82ed05de1b9c18088e51086225c00180e901ce314c5da8c592b7244cc023836506ce06c42a6854f1e921712065c07502ce08240b188db10420c04070809305f61b8446e80cf0e02032c730830328720a1c96e80e91441032e001807502ce08240b188db10420c04070809305f61b9c37081b711ba17b435787012fda4efc0078303050e514461340938d5e17b400182bd222a0bc40148725070a0c84a3d81b72aea1d94ac54075800601d40ef809307a2080c71d8b110c720dbc56640938bda000c0b38729012501d62f6800302ce1ca403a8093857a2c344f280710406601c144946080eb01d456b89e5160606d41f5800e80eb0f4410185ed0d5e000c0b38729161a2794c0388db10420c0407082892fda063a038c0f30d0e573a031cb0d059e2f22006c5690391000e09f85f30e521c9c00186fd001a018c0ef82d30d8a1e2c0dd86f700621acc07b858c80c704fc0498075006e04fc006800305e25f94049881705ea0bcc17486fd02c6236c41688210be605bc0718aef05f60bf410180e1033a0f44031835902a2302c122824f00e20ce4b30812f067a032a071c00f02c623647fc88db11ba00dc38088c1058223a42a8813918622d3c5d740cbafca038c35985f323e2357c8064093800600342f980cb01f60404075829705e215a417a86fd0e4e04fc049807706b22f441288c0a82031ac463383072cc1024e09f816300060bc4049800d01f60a5c0808103806e31445da8b47036628aa080c0cf0a4e0b1a07dc13f006e000c178800d01261ac4174816311b620843948031042e05cc034822505fa2bcc07489c6812700342b480030dfa0402006c00305e20ba40b188d91ff2236c44b8821027e17cc0b38729001a1ac407d84390062077c00780931412031c03481030ada525a07dc00d045617cc00186fd0e4e033c09f80370e5203dc07d8689024a15b427a8591306e3e8418281231eae5602092c0cf006e1ca44cd84210e520bcc0d087951cae087c9c6954f10b503ee0b188db112e033c079800f241a00dcc1b954d086a2ccc09840f7827e1ca401480db81e60a62049c037161656145b3400d827e01d400182f102c6236c410813f006e00340ce820308be0632006c00305e204fc01b816311b60034049881709060d6435982e9105a20842f987290e022e6c3ca88c12f0a2bbc00791110406054412283331766136414a409380060bc4006816311b604fc01b97e505e61bf40148b9b0e92120c2b788210e021d244608aef1da6393c84f400d827e00dc7704003827e000c00680758e5229b4018400d801a03cc01486b1000617cc393810702c623647fc813f006e1ca4049830700ea1aec64580f7271d01d62f992952b92138c06d80df00ea061207bc00d027e03cc0148037191603be2c3800e81270034079920d0052000c2f98727020e13540b188db112e04fc01b8729001e5724c1b85470a9210d4097913b00eb53a4018400d8006033c09f8729001a143c15f80310d12077c2c88fed02563e82006c003027e00dc39480310d12077c0928c8a800717cc3938107027e1ca435997e500060034115829701261384079868903e211a4329827500ea5c6c84498170d2e03ec14940938316000c006809304565f9439380cf027e00dc39480ef0d1207c42348421052e0d645e881c501ee087a163c037084103be0148297006e15a435985f30e4e041c1838c67001e138c06f80ef249a322c51f8bc517722e6a077d7e50be60d6403b80ee831704fc01b8ebf0a2a003411597e50e4e04fc39480f30d1207c42348dd4801b062c006813f006e0b1c75f418b819e04fc01b874f058e00a40c58e40801b17cc39382d1058e0032168c107307a59ec3e042c780065f942f98727020e138426f80650c16008c1e880fb80765a6a006c13f0d6617cc393810709aa058c46d800d185e091406780370052205ca0f8aef173618e48418203033a2f12001c6b30be61c9c08384d502c604fc00180fb0052483414a400d805204fc01b881710fe208430f81670e0226e46288c31173a2d9c27784ed05d6083438a80e522220f5446982050bd2003214ac8d91ff2236c44b8037001e60dc2a38435240e1aec9c78c8a81f717cc393810702c6236c01b84df00ca003c2e68ee10e8e120a001d7e50be61c9c08384d502c6236c44b813f006e1ca4115809300061384079856d03e2003c07d8daf052a09d415f80752c0e47da15fc13f006e1ca4c1b82998d12129a14ac68908d103ee2b6835900ee)) (q (ReplayFast.packedGroup 6 0x77e1f880ea83b7147407540f98ade03e20e9c67b09cd0726bde8c2a838b1acc18a406b80aa01aa0ddc6b10cc506c628b81b0803710bc1c34015802a006a0dcc5f9091506de3a38ae0822f156c08b41b385ea095a0d8c55b1bd906be19190de83575ef414141a18bd61c9c014419d8e0e06120cbc00f0ab2037206bc0f301ad063e37c9446831b1ae4100418b904220b40294003800632220c4c0030b7d061600185c682f3000c16a41738006307a0b7c00303a5058e0018c8c82bf000cb154159800650f20a8c003247104fe0018df48273000c875413180063eba096c00320a504ae0018c62824b000c5d241238006449a087c003284d041e001982e8207000c8244101800626fa07ec003138503ee0018bca81ef000c59f40e7800630d2072c003185103760018a44819f000c63f40cd8006324a063c003187102b60018c828127000c62d408d80062e8203ac00316dd01a60018a488097000c62b404780062c3a01dc341294100de04383c280530bc4083400380d200dc01d8047057a085410186b300ea012c00183350c71000e01d8047009600dc15e821525d65ef4049800320c202341ee803b0d66011cbc280290e5200dc3ca80c10006024c264868703560c8c7cb408d807600dc15e821525d65ef493c404b80ea033c0258093006e0af41018639172101d601b82bd040600a40498ba3222220a4472804b006e00ec02382bd042a1acc014800302ce594cc03833518a9012e0b188db104200dc023803b057a080c1ac86b300521ca4025856b161201a422e8281015a0c02025c72908ca00dc0b188db1042024c15e8203005244445d1816311b600ec01b882101260af410184b30bda1acc063800e806f012c01d80290126011c00180370e5229a46458b9b035e1192025c00f00ea012c0468093000600dc3948a6917362f141b1945a8097011c2b5804a811b00ec12f80930006059c01b8c7313562e645de8b5d0cd2420c31c81e7011901d601b80291915012e01b8093008e00ec1ac802900061ca45348c8b173611945e2965306c6600c3ba88da807701d400182bd1c7a00a404980dd001e011c10185ed0d5e03340b188e3114e236c41087290096004c30a803b007256ec12e8687094a027426090bb096648340bb81ad0b6a40f4625404b8126000c15e802901ba003c525843d086a080c2f6816311b6225c41080470e52451486b809d0b36012c5e084b28097590402540dd812600a415e8203019a033c1488029012627840348639182d0336066807580ea01a2066c0290126000c39485ed057a01c4860815e805303340238adf0051033606680030e521a1c067837c819b00a4ac680468127033402380932b1a00a2066c09303be000c3948bb7036e00c2049c047019a0af4049964501ba17b435797bd010a42cc05140938126033439480472f7a17b435780e503e605e40428b750f2a0dc472b818881cb033415e80472c8a03760cd80fc819b011c1a9800306de0bc4bef80e501ba0332072c72906de199206ec25500d64934a9795b302860392049c04706a6000c049836f2fbe03743598255025a01aca9793f72b660396812972f22ba477413d8c11248d037604980cd86de19d2049c003036d012e35785ed031d011e0018047009603345db8092819b039402585ed2f7a011c3598729042201a406683d10406039406e816311b6208488888e3114e011c075804b042a4bacbde9279173227e429481ab2ad62e8a072c04700965ef407b935f01bb011c3598003009600a406e80cd07a2080c03480e71d8a0392073c0cd07a2080c03480e70a3652d207bc04b00d2011c07b816311b620840a78069019a0f44101816311b6208488888e3114e225c025800f0602081c5cc851f083d03de06683d10406012c03480470d66000c01480dd01ce03dcb2988db1042444411d40f7808e1acc001804b0052037406683d1040601a41739061188a4922073c0470d66000c025802901ba03341e8820300d23994b2988db25fe2e42066c04b0bda5ef403480470d66033415e95cf01e6080c32f82830052003c073965311b620848888b9904c2031c5c840e78096033415e80472f7a03cc01485ed0506573c32f820300d2614c14096532df6236c35d882122220a94180943f28a603a46df40cd80061ca434380cc81cb0d34b2940cd832e012e023804b02c6236c01b80cd176e2e6c44b8c75147e038eb6c800e819b011c02586b3005225e41a8878b03be01a40b188db05f2208433781db07a260c40b7404b8096011c359803702c60dbc46d8817019a11ec0718a030905038e02386b300061ca4079856d01d61a14a3980e3006e0fc464240e3819e0c8c7c240cd82c6236c410803700960dbc40b88d9019e000c38a8069008e1acc12f81670e52056488e80cd1482246451e8a2b13f60f34b659441222208342f285e7021e03940f584450f4903360b188db10fe20841b780cf006e3b245c7911104060f4414b8130809701a401b80cf0096038c0668a4118a23ed40dc40e382c6236c43f8069006e040c0718ec913f5038e0b1810311b620840348037213e5aec86e80f71409012e0b188e3114e236c41080cf006e000c38a8069008e097c39480e3102e039c0808bc3140a25c45b8911104060f4415580f301f603ac4668bbd2662012c2af85811b4652ac35692532a46) (q (ReplayFast.packedGroup 6 0xcc4025404d816e155c22280e103a215ac08e870509b205840c184350322064c06a87630eb2013409781770172017461285dd080654520a2c1630e36077c840405d888a0744070817700ba129413382bd14ba000a05cc1d10ad647249a38dfb0172125493e404d89b2155c2a485750bae145429d804c81ab011c00480e103a215ac0c0817b025e15242ba80d50eaa4d1c2eb92610a7600440a290ba81ab023407d811d04322304066883d264e03520c9c009016e023407d80e103a215ac08e83590d66348410c812f019a1d44419969708c9064607080b7001202340e8856b0d4a04c41ac8d21043204bc0bc826082c302dc046800901f603840e8856b113a058441986a5026204b41ac8d21043204bc066968708b9060e26c81d10ad611ac2a68575025e381c0bb817b0ec61d648e493470bae02e429d927d2e7e12546fd41618e0a0474809405f80be0b7c091818280ff04c40738707008e05cc0b0803102ce0b7c09186af04123b9c046802501ba01fc02f81839932203a0b0c1730262011c0b3820906de069a0a1c74f06b208640678143001e15bc2b8857700963fd40738f4b213a113cac941438202097c015808d08ca0d6410c80cf048a060c0b0814300963fd426b96f501c234840bf81ad038201dc54e812d249610d400785771e71060e097921f1062226c14f414386b20864042961700ca03cc31d40b7816e1abc01241418bda0b44a6d82bc82730374136804a814704c40518255011a09140968465001e0af40428203289a04cc06e40a3826204b404287652df61b349f291fb11ed02162a88761001e15c40128085018a1194096808d014646b421a82bd0406444426d8ba6814703142b880a30262093c1228761004a0234080812d08ca15bc3928085001e1d5c09c835d0516039c0258fc1057a080c1409111289a207c097908702ee11ac070844f1afd04e68d3882f20fa0f8a051c0c501461a9c00185ed010a1d84012856f0ae2003c2328131019a012c07d808d08ba0d8c1758245234e1dcc41886bb1136060c34d40c58ade012c2b5856f001e028c23280c50aa250ec0428761004a033c35f812f0e8e0ab484c81ad011a521c15b80e1065a1182062c56b001e1d1c2a8856f287623ac84380850146012c23584471fea542a051c57101cd02162b5800f0aee033a026c4032a1500961a9804d29d2009431f80b7005603140a885ed17d61e5483d808501450316062804b0e0a003c2aa874705e20d4c026834706ba01aca7480fb0246406a026c36f01f60094097800f018a012c2aa802b019a1194afe804c818b0dbc06240f98aae039a062c77b004a0ec205bc06b055d029622191c080db076c921404d85e20d4c1a3814302820d1400783910aaa1d1c0268067818a059a026c0250c7e1aac12c825b01ce06443ca961b0bc501160e18894805701ac023402580d60d4c10c946d04b25f7c1b7802504b655d40a1872505e209d4b11802b29122184022402b8d962a7403380f8804b01ac0159489004a0d4c392838505e2064caba814305c500961a98219241a55d4097800f0e4a01ac1c282f1005652240c984d50e8e50ec026806d0262234444d854d118622d43a888130f0e51b41228465008e000c0b18437280a0094247406d86a65f7c1789623153a51b434b806d08e900ae1a9806b2aea003ca368259025e15d4052802b025602da052c131016d01361789623070a1c943ab804c80d72edc1a981f3016a15ac8e781390286089c01d833f0d6602940e5838100d656cc89482e52402396416487fb204a476c393813527d208cc27984e284c30334b1a80e6844f0d4c12a928083971acc8e783791a6904e60f9822729da07cc0e581f303a207cc2b58d2101c25914001800f025a119409c80e70096155c23842278dfa49320f9c00f019a1d14b2280030e060d4c13081f304aa49341a486fb06ba48a4067812d0d7609ba0f9c26103e6089c3ca4261819e5914001826104f603343a285530e06556213dc12f019a490421a86b306de0292130c26101ce07ccbe1879484c30334073804b0aa6145c0274227839e35920eed2e326d9072e0e88d64838b1da4046817901f62a0c232414da10e3fe42f980cf048610d434d94550d7653f40664091829205340488b1f044e00c20d3cee7011904763a3800e81e3095c05a83550d6e069c0e581dd04c23aacbde85ed023a071407884be84c30af412b41dd84ae0af41308257034e1adc1aa80b503ba12ac9568d2c83bb07743c9963e84c3072c12b826127a1097604f8095013644fa0e5c68704b903c60e5809104ae02d41aa81a70d6e4bcc3c985ed0956205418680f084c71adc9a484aa84c3119400780b500120ecc2ba807484bb1ff412bc25d052e29a40b18003001204ac12b425d800604b40b381630012169c23242578bc2011c984846484a3068c40f41ff80121a94006807581ba2ddc046406980ea03a403441d783fe1eba08dd36f0e7500261dd8009077205ba004c0e12d4e2f941ab81d70ad61e4c00483a122d902de35f804a80130ef408d80b7051a0022125d08704872f04067423b8006083c232422583e2059a10ec5870aee02b2072c5530aae039210bc58103b64d0a108c40b07c9083620583f681d70fb4075420787de03aa102c4af01d5080625480ea83e319ac07541eb8ce203aa0f3c41b01d5) (ReplayFast.packedGroup 6 0xbc015804b00720234358800c807300e40cb800308ca135c004909f104e221476680b309e100e63c9822e805f059c017802b0096039c2b08705000a017c06687450ea220a401c80b5022e033a01cc465009600ac06e96bb06e60232017c4650096039c2b08705000a017c06687450ea220a401580472cd20dbc046402b88ca00bc12f802b01ba03ec0cb800502b2521caa8808d0206004402f818d019e41a4a16402f88ca00c401580dd009600148cd811d1a3100ae002804b01f600ac066805f05c21194012808d005e00e2012c6b1004900e6232804b05c2001477384650106011a015c46501f61da43a2804b0e0a0014015808d02f200e4073856111a2521c7738885040601340324039811a2a0c089804680571d14015802506a60bc435880e70ac2019a002c005007204c2036c0fb019e06d40364039801e1194002806f010a0234073812d0072033402581391612033c2bd809107c6012c41388851fea4f2a048c44f057a11ac101886c810b0014465812c80df001401c8011011a001401c80cd0096001403780cf08ca001401c8179025a04e422e82450322276a037c59d01f62944036c10700721e5406e8085047901a621a945f001d013e048808c800b0014352804f0256052c0278005025601a402780fb0d4a001400186a90e4a1194025812b00da033cb7a80e102de49fc0c581ad039a20f40a18a7d073501b60c6878b001e041c09d8102809f0014352812b019a0244046804f0ad205d400781c502f201ba027c0050256012c3a780cf1fea01b4027800e81230dcc008407b811a033c07d81c5021e3662037cdc501b901b6067804b00da1192002c74f0d4a17b4037804b09ae01ec2b4800f0c36024c0668587000a1aec9ff88fd112e151c21a847508da0244525400580de012c03d800f012603342c387190bda1d3c35289e30d3610d4aa6889911362234480909506ba028c3ac879302f2023401282f1068e00140d081631f56077c2a28f58814701bc025807b001e024c06685870e32226c48090951132220426b874f014613bc2a28e5b1f55028e352800902f20234012816e812717b4352861b00f615a4392878b038e024c94a827f0f05024e39285ed2b9e01ec2b497bd0d8a1b34728868680f701ec0074091804a1e8a03dcff5019e012c26b85ed0bfa11143a786a50aee01ecabf956902c61c6c04880ed0a1a0fcc0499377213a21f425290870a8e10d4350914708dd024e2bb84d70126228c43f889724ea151c016843b10ca0842049c5b10b5e02bc980887510e6212c43182112e1e00b491d40918aee135c445888d10fe225c45292751eaa107c06e407b819e15dc7fa804b0bda1d3c35285410122573c30d81530d0e053445085af0d9e01ec04383e68123033c2bb937710fa05340a2407b843a16447eb406f8182012c0d580dd011a1194136800e80db0564b7a406b82fa011a032c04b1fea1fe415e800280bf003c035859d08ca017c0b980390e920bac84780e10e0e23ac84396d901ba031403f8107036e14547fa80652c3101ae073800f0aae1194383805f0e9200e4827806b008e11940be805e80d7033c3c58277019e003c26d80e70aae017c2328707020200e406e8133290e03840b7853127d6159c37a8d2f0aea041202fc069011a039c21280b700d60b7c023846502ce03743838209101e017ca778cc880d710940914069976e023201cc00f02621a9401c804b00d2209c442807b06b2086403580e1012101ae03d813100d200e402584650d4a0d6410c806d03b204b4035808d05d641f40ea812f103e421c2f6806f02ee451c3508435048501b60348827110a00e402584650d4a01ec0988359043204b4035808d05d641f40ea812f0bda028c04980e100de05ec0bf81cd0382451c0364093809602467fa939a80f701a441388850fce207c01c804b09b2039c098812d02a211943a786a501ba05bc0d184f1011a040c22d83b30312028c0e340698072012c3928131025a1194034878b04ee03740a0826d011901a6034803900961c94098812d08ca03742b9831f021e050483f808c80d3119405b806880df04b4098806f18ee0212037c5ed0d4a09a40bd8b7d0382050c036d3190d3900e6073812d02621194352803900da0234175813301ba041c10c80cf00de466c17d406f8aee17b4080874f0d4a207c4139087114e090c21a844b0d4216bc129851503b901b62f687c106a2053c21a89790496207a01cc4db025a17b409884650e9e00e403687c10812053a01cc1310d4a15bc1ac81c72b1a00e2036c08d09b604b423280dd04a21194034c08d05d604b48cd85f48073033c09f806c803f284c0f78e4880230044ad982551a6a0bc492680b900d645749fb809080230bc4926825506a2531c035801f0022052200fc06b003e0bc4926825506a254bc359863f0072037c06c813507ea409201cc2f1249a09541a8952f298e1acc31f82c9204a3fdc09a401f84aa0d44a9786b30c7e01ac01c8011003e01a403d8095014901a6359863f0072007c178924d01be004411f800f116e04bc1ae825500d6065c0378383087a1a7c24a91530ada15a426d821d0a92226444d88811202324404980ad00d249d201cc25500d60d4401c8081151646f201cc2f104aa22dc18586b305a20b2401c82a8817306ac465405d8406067a026c00f009a)))) (q (q (ReplayFast.packedGroup 6 0x12402281811b5a0d0422c404780061e441ab83b7077a0ae485e4045a6ae5962018c00304d600c4023804508062cf2023c00306520ee401884c916ba591c7b94031800622cc018803984d6000a018c03100722d8c9e28002808b00bc5a44039805e2d24018803916c61ad402284a512a62f543b2835a808b0b8400193cf065241ac32f8b5d25e615d402286bb27f5011600190a30a2a2da40ef88388073000c01783b9241a2d745b48b6d0006077c38d84d7214614542c096d3111622344f9887f112e229415084ee8063000c1358003065200c41dc8b5d005e48348518515169227cc26b80b309da220c43e88b51ff200e40b3932515820dfc0078b6d27fe01a4114403980060ca41dc8b5d005e2d2405980390bfa066201cc003005e2d2485185150f2241ac99c873d16da2da4387858103be501a018c0030cbe150c99c8b68805f37e4001402581562c0a00acf7b1f321b3c7c3401180065c8c56c400b82ce083c5cd4005a79e000e0128005001600bc2f6800302021adc00a85ff0279000e00597bd0006002c0028fc3005d000e005802f000a00e42f892e3000600c43b4801108ca14d427c800f01c201aa01cc0310ed20114264813f0072003c2c385911fc6076c06740398072002c76a802e8073011409f84c9000600c43b48795005e11940058005040608549718039008e04a491382e9001e0bec2c3859110523b7447c8031005e119438380030e8a065c0368750808f00c43b48053001d0116001802f00621da4008807a806300c40238045019d011e00580052fe2017c07e40458016001401780cd037a017a018c005008a03cc01840458b3a002c0178005008a011cbf897b725c642d40e48336808f017c0634045888a00c602f80cc805f003c01786a50262002c00280f3057a15b46a4402f804a03e4232802500be00bc2c380cc805f136c3a3870705763fe402f8b61005e4ffc066402f886a4e540054025804a001400586b501e615b40224025800a035c005c031004a00140178003001615bc3ca826880630014198802f801600c4023802f01ba3714007404780620094001817880630094027402f819a0096002805f01e600bc0b181df004a00bc002805f01e619fc1e5800b0ada1ae4a398f85006201dc1ac8b83180900c602f800b005e0014079867f079615b435c94731f0a00c400180cf021e076c76b81291fb100c6080805f00e60012017c00501b6017a012c05f001600142b68351004a0e2412a80810bee1bf4a628ff70695002e0188003805e017c002856d03fa03cc00184a700161a22017c00f005e00240238465016a0194066806b8b0e01d2032c373008f011c03580650e8e00bc004819706de01bc098819d01ed01be017836f032e1d1c00484650e0e061401780cd0b0e07fa035c005066200ba032c5570d561d1c017836f00120674232404b80562d7a017c36f02ce00bc02586b50d6e05cc09286a508ca1c1c3a88829011a59a4023404b805e0014007821d0b22012c07986b90d1209f41d1821b1e21012e23286b300fd00be092802f00960192033c5351ba1019600780e5025a529c001814d11d5012e00189550096528a029c21d009b16447ca404b805e000c4aa813f099246041918df31f2a0874007402f800600142b680f3005e01166a494a8805f0014079827d0d120c8c007821d0b223e82001c003009a03c4022802f000a00e42f897bd0bda3794705402f800a000c026802f01e200e42f897bd25c603cc1aa856f04c606e472f4045800601340788039000a17c42f697bd1bca011429a9368808b013400182bd2df609e41aa80450eae046408f83bc808b01340788005000600bc23280390bda48a4007821d057a5bec8a3824504065ef49a0804b01ea28a40dc80452e9204bca26808c8097038403a40398d6e058c3438225204200e4025404d8006013435d82bd03365bea026c04d0006001402982bd21821abc0798065228a5efc0fa4065800600d415e40538006014c15e91472df5014e0328003057a013401780030c22184c860800501e65bec925914526a65fb4007821d0b2244147f58fc91b66115c02940658ffa000a029c00501e6039a026c0030d0e4fcc0b182250d0e000c8608405007201340ef80091be2047c7c2404d82c60894343804b899204fc0ef8fd28073119c002402f8006001402f878d0d6a01c42b680f304421be437981652945000e0028a69005e017c2b681fd074611940b180030bc2017c002856d03fa04ac30488b910524444212808c805f033401c81970e8a095c0b18a690d0200bc23283550006178400280cf02ce078411d911901ce1a942b680f328e6077c0658f0880731d1412b816314d21a04017846500060014067816703c25f0c073402f800617841d1821b025611946698609223222e40cb8829016e4444046402b813a4292006c3550d723eecb618d0a800b04040158039069e00145ea80cc800b00bc01c8025001a033c906804b0e0a00143a288d1110a05bc93a403988ca0234025803901ba1d2400292e4807302343a4800d241a00bc0258705000a1d4441488330072014c2324039801a00e4001808d241a0014232815f1dcd00e6002804b0e0a00bc046800d241a03043a484650ea220a4035400d805e00e4015846500961ad4006808d05c2002484f8827110a135c0ae84ee8073) (q (ReplayFast.packedGroup 6 0x24b3240a58c1a000a051d529000502668358002812f002481740938012429a048d08d0005023681f8002810b14fc00140838a7a000a040d037000501fe3c4800280f71e3c00140778e66000a03ac721000501ce38f800280e300245da406f80122eba036c009179101ae33d800280d3002416f40678cfa000a032c7410005017e39f800280bb0024569405380122b42028c009177d01361938002808f431c001402d801a28b200cc00300325bdc00193cf009a000c00c853f1f2600b47cb850108523dfa016c00309720062013c0091c5d006600c805d008e014c0168011080e3dfc000803f022a04849ab812700a238b46ef8d8b01523adc7a080c9004e061c151806501d6017a032c047022a38b40938eb70242377c9ab8d8b003200d40f187d480bf081c120402d80a6000401f8019008e2b9410d8f730802097c7bf83c1022a04849ab8127006a38b46ef8d8b1d6e087c064802d2416078c0eb4053810e0062028c00900a20b7a00cc2bd1dfa01440018009008e14f429b811502424d5c0938e2d1bbe3adc0648231008a06fc029805f10c2413400c8f9480bf3dcc6c58f89089a05542cf8b3a80a301449ab8d8a80a3097c02381150242049c7168ddf0f9e3ada023c0030012011c38f81110e7e1d543ac9357009e0ad4001804702221c7c39f87550eb2013c77e839d1f26076c045404f8196086a023c04700a2000402f804f1df9017e023840700bb02548c040518006191c03e404fa6ae362c02780bd03ca3d02027c047204e0122023cf7f1f26055c7b9403980061e2438f941d03a61e043c183ff21ed00c629b8002805f002410d824905ba0b7c779400f80ce38da006c167000600349e78c46801b00340018327005e003c62c906b02b60024001865f0f122d240ed8bb5036a1c849a188a3114a22ac410888d117a210c899839707362bd41ae8783116e1b1419d93a118a608e4319400f8012076c5da81b5042e366493988a111562e441ae8ff9108653f489986bb1a522bd2006c00900061c8400683270a7e4f645a491e511e21cfc6298c590eaa1c6c2c0800e801b00240018bb5036a0e6c41e88210b3a00bc3908327308614fc9ec8b49189a00c4478873f18a6083c0068c590eaa1c6c19d8af50b020142018c0091982233c670402f82d6000a007c009176a01445c8836316363c32006d51f2bc10026001832902ce000c007804f04d600c443393370cbe011c01c820504021074001826b001200348518515005e209440f882711763fe4444888524ea314c9d08c5917221c6c2c094fd0ee21434319851305620da4068822c8073000c1358039266e003c03640478006219c01783b9241a428c28a8c4700be13da007c009008e01ac521800300d6003c027826b00ca000c4338355005e0ee4135804700621c1c851851500ba28dc516974b0e32135c2c081df0e8a0bac034850d0676222c10197d311a501ae01880e900060ee40178c47009e003c1aa826b00ca0024023803100ba314c9d0886706da01a6001858121461454412881f11763fe444486330ee2088c1ae81ae801f01a4001826b005e0ee400480470062428c28a8867001e03a402e8a3714860cec38c84d703be1604bb2881e801f00bc0238a2d000600bc1dc8c47241a011c018974b1dce1a9402e80310e0e177c0074069806200bc1048289008e2792032c009008e00c401781f128de314a027c0090332013a004c003008e00c401795911fc24ce432f816700120ee49068c47146e31d4059836080171b3c6ee4009800600247f08065000600c4b7a80c310ce002a032c003005e1674906800902ce4ce432f8fe10c3e003401890a30a2a316462685810e8a083c0f083010cb6207c44588fd001e421c3b894fd2a9a3d6415988008013000c99c865f1fc256440178009241a0034023803102ce01743a2858100ca31341078171254a2bd435283550b22032c780406580061d1401781670012483401890a30a2a03a451f820f02e202cc4f281b1050a1aec44388292dda0cea02ec00d008e00c40178c5901d2291a01cc0032146049c00183b9000613240238791017e1344050805d077a00e499b405d86aa4cba01cc0bf09a2132402490cb25d608ac341400d801a01a4032802f017600c401c8af517220bac0b39585103e421c0714039800600c4034906b0cbe00bc9e7920d0176428c28a80e925ee00e437286e705d20bac27793fb02da220c35d8223042622ec3188b9e8073000c018806901d2428c28a82fd104e22149cd800e801b01940068039015601aa006c00300d200bc05d80312146145472980970132026c4cc899112ce003c00682eb00b901ae0358003005e00c403480e9133220da035c00300d641ac036d0a30a2a048416c406b800641ac9e790a30856479c76c883680d3000c032906b0cbe00bc05d80470062428c28a89fd145a0bac26b803900d228fc7f08a4302ce1c6c0ef806b13ca561440f888902b61432035c003008e247c41b4069800600bc516891f279e483401890a30a2a02cc9bb8883116a4e0c41b89e480cb000c0238065279e28da032c00300624f3c01780bb1732311c90690a30a2a03a4b5d805f904e221426b84ee808f073c023405394f63dca023c00300720d5c3c883bd2346011a027d3370005011e00183570f220ef402382db00720edc851812126ae) (ReplayFast.packedGroup 6 0x7c07b849b2cae19340fc401f807a1d1400f807501a2000402f8065004e013c0338719007e027c23c80db00421aec24f84a10066002402c83c70a021db46788f4511fe0a8c27f8041012e0c6417488c50c5207b4053820c808360f49eb85fb308900ce03a805f004200fc24d84950095008601f804f004215d402084bb006501060108575007e036c068802700e2002421a8041094501c601f804f07f201f403a805f0eaa007c05a92f904ba0954073864c804301d402780650852034405a80210b223e8a025c7572bfd00860278071016a00fc0738095009612ec01091d2809700fc06d80d1004e02d4020800900321644025407180ea017c01f80db0eaa034400f864d0d36018e21a843d001100fe01f8081009e01d4032842f006700cc00c403f809e01f405a80b900e100ce027807500ca10a403e805f0eae0344013801f007e0fd49f88195005250cc0198f830a0e38c2019c42900ce168c5ae8c471732018c27582b7013a481401995f301fd018e2808f6e807f013c03a80650852017c3ab801f000200fc0688027021a042427e806316ba311c04e84eb01d23dbc7bd8eb11eee122415880af021502766f085011bb90206068801f016a4a32038c07500ca013c033807d00be1d643aa801f016a453c9a4965704e5013e068804e80c716b42d18eba80a31ae423b401f80a2007c06c80db22c9007e031807500be1d643aa806501a2027400f406380ea0194068806280a301d4068805f00ca1d543ac805100c74b44035804e80a3021c14d402581560094075805102ce0b3c79d403d80c602c403e80b5191e02c405a80d100ce197c05e816716da322c640820f0a2e31640798081075e01c401e40b1816202f606880268163034405a81db190101ee03d804e813b019c02740818032132403bc42f00c501060658059001210d4280804080e316a4013404b8d7610d4027807d1e8a01c4025800080e31aec3118fa108524dcc7bb844718650106027807d016a4b0c7158f450da63e8c02580410001012e96880768083188c2178fa0801302d40408009258638ac87691891f19002605a8027009e01f402c8081017a0064058847d0012010402580ed1f2212642cc8507035238d2025cfa31f1a1a3434986970751010605a8027009e01f405e804b0002010404e802b1f4633c47c6868d0d261a5cbd98f331ed607a44048e89016a01d40ca94012cae0c6402f8065028e0bcc3ac8067175a284c635920d01c6141463e404b816a012c01582c51f45012e03e92d1046e004c00e807500be01943aa80f71af5002600c80b5004e013c03e8059010202f40b380c501a6033400080d700e20024283804a81af00ac1618f6a819b18b463d806d191e2da42d487450e0e23d406692d681a7013c03e8019018a034c0b38027016a0d74283804b001201b464780d706c62e7c03a94008097013c03e8019018a034c35d80b50c4218b400092d101ae037c6f9804b00ed037e7d080670436037c1058f0081af013c03e80b500e200ac0868e3081a702d475d8eb500561264017c7df005e1662062c1670d7601f405a80270b5a2d74640805118f61c1c38c84ff07261334313862d2cc63d3400082e905d659dc9108b98817b3cfc7a284990b3206a42838e1a81030164280802680e34b4486280751c92017a02cc04f00b2006471590ed00e246247be407180e201f6035808c80e310d471580b50da610bc04080650eaa1bcc34d4059804e02d402c85a30b223e0a02cc04f02ce3cf405880b51902309c02889af059a01c4759807d08fe162c02c917e80fb02d46758f831be6012c7be80cd018a01f42238449089631d43178c7a80e3013c0b38f3d00a20b3426689af016202d40d685cb00e23e0c6f98021012501c623f827110e245fa027c027009e132400c80d3074e4d5c7b7904d089a076c613404fa6ae009c05a80bd009e034c0388595003102f68268d3280e3055c2808f76809f3b640138f6f074e079c00c80072072004c6ea8070804f009c05e807300be1d643aa808d00d6035c7a19357009e3bfc14e820b01bd02f6013808d00d601cc02f80db017a468c9ab80e080ef1a7c35187550de6017a013c0b5004e16447cd402f83520222013c0b5113e03d47ce8027005e03ec03b8167016a18fc07b8bf5017260048c08035019a36dc10f813704360b2412991132cad00be05a86af0d6603bc01740f7816a4b4436382c500ea07ec1d4875500bd009e2ba80b501ee3e0455f80271ed259dc0fd807500be1d5440e402781ea3e7407c80270eaa03ea013c0b5004e03ee03a805e81f3019c0ef40278eb24b440178027259e007a07bc0f51f3a5cc403a805f0eaa1d5c07b8f751f1602d4248801908da111c6138581186d03de214840681eb197c03140f19ec63cec1c98eb081db00ac93340eb880602ac62340718a8a076c623406f946e02ac510406380ea0192030c0710166100c03740098012018a001c061000501f603e800281cf002485b403b801200ea072c009230d038e00482dc81c30024a3f40df80120f3a06ec00928f9036e004915c81b3002489540d78222000a06ad2fd0005034688d8002819f2b6400140898112000a066d8430005032e0049302818f3f9400140c5a7b2000a061c00927c90306beb80028177002489240b980125cba05bd777000502d64788002815b))) (q (ReplayFast.packedGroup 5 0xbcc008804300460af47f381a5087e1a5cbb890bb1d4a004a008d1810579003602382bc80170024000807500160454060884902d20352005c0010d8a0242003c00b1bb5000600f80008007007403a81952cee06ca000c00700ea00240008021002200c408a8121024e00ac9ab8017008a00640df83fd00ae000c007800d0c6e190c11a8025007600cc424806103ee097c00a402585260092006c0070002008400481150242049c9ab80751b6e0304a789832800300240428001000e02fc0728009024201e4008800d00620454016935702ce46040598015273a3be2006d83701ba3aea000c00700220024018802d0052000451f80e916c500060048031005a483400680b302ce00040f58b5d06c228da000c009024e0454003801702ce07ac1be863d00020304a788093015a519c8c084c68053001c0048031005a049c09080111b7603740598dda801b001c0088009024e0484006805700aa016c6dc844d08de2442006c009022a003c00680178176030c15c80c0801f01d40048ae5006d00369ab80a9000e059c00c8009024e048408a8031005e005c014800f0ec61d94149805100de00349038f7105fd00be7788dcf1d4e35e470d939d0f9d00a60b393570012049c0908115002e091c00740179b8e38547828e9d0192061c24082a704590036132802f00de00346dc80e90076376200ace291bb636143e78eb0802735740374007801200c403a811507ea001c17880a3063a0c6cae49676800f002408a83f5010a4d5c093802900ea001c060831b250e4b441798407011259749e997cb002e16cc00c8033252a01740558052800f00a40048085015a039c00384d1001202149ab82bd15aa1a0c0014007801200c40148085015a012400982bd142259dc00080e7080e0d7490684cb0d06453c0178007002a09343a2862300da4b5c80d40298012021403a8035022a012404383f5007a0c5c01480ac807b5e8c86293f08067172c36780f0803701e400d80a4805f3204264948f003100ae2d984c9024e4d5c0908835279900962648019004a005c57640278d060262010c0850011007e0418009809e01dc004400fa73a173a004c00900e60234035807b00bd0026027807500ca10a400f807500ca019c32f80d100d20064004800f0042037c7a2402181a202d4015802e801f007c10d80270b46022c2808efa8013026c00f807500ca019c10d805f0eae1d540688069007a1c6400482f1004200cc35d80f7063227341ae800f142248342368c6b1b5500ce06880b50b22128a010c0d100c50026050807500be1d54068801f00d200846fd81bb086a0022010c0b501ce01d402f875500ca) (q (ReplayFast.packedGroup 2 0x5c00180cf001e001c006981f0e761b0c123900e801b000400480310132001401286910e7602dc362830f031e0a3a003c11b0001000e004800100160e3404c8005004e000c05282bd20b647b2001c001001204541fa8003002e4d5c01380050132006c00c8121000e049c0058385071a01d400693f1063a) (ReplayFast.packedGroup 1 0x268009010a0014000805500b6023c04d8ed909a211344c840018002000c0638099000a00e2001c00100160e140048099000a01fc00d811526ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36927 : (runProg 6 (evenMask 217) (s36927,get4 s36927 0) p36927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h68 h76 h84 h90 h91 h98 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36927 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,Z4980,Z859,Z859⟩,⟨(R (R Z1813 u67 67) u107 107),Z5696,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2572,Z7179,Z2572,Z2572⟩⟩,⟨⟨(R u7 Z305 7),Z3710,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z5851 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7337,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z493,Z3885,Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),Z5292,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2194 43),Z6638,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7528 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z704,(R (R Z4503 u56 56) u120 120),Z704,Z704⟩,⟨(R u91 Z1590 91),Z5530,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u43 Z2407 43),Z6988,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨(R Z3258 u125 125),(R Z7750 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5009 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1849,(R Z5731 u109 109),Z1849,Z1849⟩,⟨Z2619,Z7241,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z332 71),Z3758,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6118,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7409,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4116,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u91 Z1393 91),(R Z5351 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2250 43),Z6888,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7593 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4627 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R (R Z5584 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2458,Z7017,Z2458,Z2458⟩,⟨Z3325,(R Z7766 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z992 u28 28),Z5046,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1909 117),(R Z5767 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2648,(R Z7265 u98 98),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z368 71),Z3795,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z6311 u28 28),Z2067,Z2067⟩,⟨(R Z2850 u56 56),Z7454,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z628,(R (R Z4244 u56 56) u120 120),Z628,Z628⟩,⟨Z1487,(R Z5372 u90 90),Z1487,Z1487⟩,⟨(R Z2289 u107 107),Z6908,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3121,(R Z7692 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4727 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z7077,Z2487,Z2487⟩,⟨Z3388,(R Z7808 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z268,Z3661,Z268,Z268⟩,⟨Z1077,(R (R Z5077 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1950,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1950,Z1950⟩,⟨Z2668,Z7286,Z2668,Z2668⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5255 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6495 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2944 57),Z7482,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4399,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1556,(R Z5402 u90 90),Z1556,Z1556⟩,⟨(R u62 Z2365 62),Z6945,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3207 126),Z7730,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z808,(R Z4929 u109 109),Z808,Z808⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7134 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7838,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z4989,Z875,Z875⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5706 u56 56) u120 120),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2582,Z7191,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z315 7),Z3716,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5141 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7359 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4055,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u91 Z1373 91),Z5301,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u43 Z2200 43),Z6674,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7550,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4523 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R (R Z5539 u56 56) u120 120),Z1595,Z1595⟩,⟨(R u43 Z2414 43),(R Z6995 u28 28),(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨(R u126 Z3291 126),(R Z7754 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5014,Z940,Z940⟩,⟨(R u68 Z1854 68),Z5736,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2629,(R (R Z7249 u28 28) u98 98),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3763,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z6154,Z2035,Z2035⟩,⟨(R u62 Z2790 62),Z7435,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4151 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1439 76),(R Z5356 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,Z6892,Z2259,Z2259⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z749 71),(R Z4647 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,(R (R Z5595 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2465,Z7026,Z2465,Z2465⟩,⟨Z3333,(R Z7774 u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3633,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1046 u53 53),Z5056,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1926,Z5772,Z1926,Z1926⟩,⟨Z2655,(R Z7269 u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨(R Z2077 u120 120),Z6359,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2864 117),(R Z7461 u98 98),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4275 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1497 u125 125),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2318,Z6912,Z2318,Z2318⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7696 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4907 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),(R (R Z5644 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z7093,Z2491,Z2491⟩,⟨Z3415,(R Z7816 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z286,Z3670,Z286,Z286⟩,⟨Z1088,(R (R Z5086 u84 84) u90 90),Z1088,Z1088⟩,⟨Z1965,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1965,Z1965⟩,⟨Z2675,(R Z7297 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨Z2147,(R Z6542 u28 28),Z2147,Z2147⟩,⟨(R u57 Z2948 57),Z7486,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z686,Z4419,Z686,Z686⟩,⟨Z1569,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1569,Z1569⟩,⟨(R u126 Z2388 126),Z6965,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3211,(R Z7737 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),(R Z4941 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,Z5671,Z1738,Z1738⟩,⟨(R Z2530 u53 53),(R Z7148 u98 98),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3458,Z7846,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z4994 u109 109),Z882,Z882⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨Z2590,Z7198,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z320 71),Z3726,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5147 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2010 71),Z5868,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2755 117),(R Z7375 u98 98),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u76 Z579 76),Z4080,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1381 91),(R (R Z5311 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u43 Z2213 43),Z6691,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u57 Z3019 57),Z7564,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4544 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5548 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6999 u28 28),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨(R u126 Z3303 126),(R Z7758 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z5030 u109 109),Z956,Z956⟩,⟨(R u68 Z1864 68),Z5742,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,(R Z7254 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z3776,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z6202 u98 98),Z2052,Z2052⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7445 u28 28) u98 98),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z603,(R (R (R Z4179 u56 56) u84 84) u120 120),Z603,Z603⟩,⟨Z1464,(R Z5361 u90 90),Z1464,Z1464⟩,⟨(R u76 Z2281 76),Z6896,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7647 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z772,(R (R Z4663 u56 56) u120 120),Z772,Z772⟩,⟨Z1652,(R (R Z5605 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2477 u64 64),Z7034,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3373,Z7788,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5063 u84 84),Z1054,Z1054⟩,⟨Z1931,Z5778,Z1931,Z1931⟩,⟨Z2659,Z7274,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z402 1),Z3833,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z5236,Z1196,Z1196⟩,⟨(R Z2081 u120 120),Z6394,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2869,Z7469,Z2869,Z2869⟩⟩,⟨⟨Z652,(R (R (R Z4303 u56 56) u90 90) u120 120),Z652,Z652⟩,⟨(R u126 Z1535 126),(R (R Z5391 u90 90) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2348,(R Z6922 u28 28),Z2348,Z2348⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7705 u98 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4913 u84 84) u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1704 65),(R Z5655 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z7119,Z2500,Z2500⟩,⟨Z3425,Z7824,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z290,Z3689,Z290,Z290⟩,⟨(R Z1097 u30 30),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1973 u98 98),(R Z5837 u109 109),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2682,Z7302,Z2682,Z2682⟩⟩,⟨⟨(R u76 Z467 76),Z3876,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5269 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2161,(R Z6557 u28 28),Z2161,Z2161⟩,⟨(R u121 Z2953 121),(R Z7512 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z692,Z4445,Z692,Z692⟩,⟨Z1581,Z5515,Z1581,Z1581⟩,⟨(R u126 Z2394 126),Z6976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3234 u64 64),(R (R Z7742 u28 28) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4946 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1773 43),(R Z5685 u109 109),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u121 Z2542 121),Z7156,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5002,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R Z5725 u109 109),Z1830,Z1830⟩,⟨(R Z2610 u98 98),(R Z7217 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨(R u71 Z325 71),Z3737,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,(R Z5155 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6059,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2764 117),Z7385,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4097,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u91 Z1389 91),(R Z5339 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2244 43),Z6884,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z7589 u28 28) u98 98),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4580 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5569 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z7009 u98 98),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3318,(R Z7762 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z5040,Z971,Z971⟩,⟨Z1893,Z5752,Z1893,Z1893⟩,⟨Z2644,Z7260,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z364 71),Z3783,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5197 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u56 56),Z6226,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z2818 126),(R Z7449 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z620,(R Z4223 u109 109),Z620,Z620⟩,⟨(R Z1472 u30 30),(R Z5366 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2285,Z6900,Z2285,Z2285⟩,⟨Z3117,Z7672,Z3117,Z3117⟩⟩,⟨⟨(R Z779 u12 12),Z4689,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1656,Z5616,Z1656,Z1656⟩,⟨Z2482,(R Z7058 u28 28),Z2482,Z2482⟩,⟨Z3382,Z7794,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1940,(R (R Z5787 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2663,Z7282,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5247,Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z6411 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7473,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z663,Z4375,Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5397 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2358 62),Z6931,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3203 126),Z7717,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z801 76),(R Z4920 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1720,(R (R Z5660 u56 56) u120 120),Z1720,Z1720⟩,⟨Z2504,(R Z7128 u28 28),Z2504,Z2504⟩,⟨Z3443,Z7828,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z294,Z3694,Z294,Z294⟩,⟨Z1103,(R Z5125 u84 84),Z1103,Z1103⟩,⟨Z1977,Z5842,Z1977,Z1977⟩,⟨Z2695,Z7326,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z479 76),Z3880,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),(R Z5285 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u98 98),Z6586,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2961 121),(R (R Z7523 u28 28) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z700,Z4469,Z700,Z700⟩,⟨(R u91 Z1585 91),Z5525,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2403,(R Z6982 u28 28),Z2403,Z2403⟩,⟨Z3246,(R (R Z7746 u28 28) u98 98),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z851 65),Z4972,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,Z5691,Z1792,Z1792⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7166,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3509,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z4984,Z864,Z864⟩,⟨(R Z1814 u67 67),(R (R Z5699 u56 56) u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2576,Z7183,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z308 7),Z3712,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,(R Z5136 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z5852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7338,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z3886,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1368 91),(R (R Z5295 u56 56) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u43 Z2196 43),Z6642,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z705,(R (R Z4504 u56 56) u120 120),Z705,Z705⟩,⟨(R u91 Z1591 91),Z5532,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u43 Z2408 43),Z6990,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨(R Z3259 u125 125),(R Z7751 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3566,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨(R u68 Z1851 68),Z5732,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2620,Z7243,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3759,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z6126,Z2024,Z2024⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7413 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4127 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5352 u90 90),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2253,Z6889,Z2253,Z2253⟩,⟨(R u121 Z3055 121),(R Z7594 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R (R Z5585 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2459,Z7018,Z2459,Z2459⟩,⟨Z3326,(R Z7767 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3619,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5048 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1919 u109 109),Z5768,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2649,(R Z7266 u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z369 71),Z3816,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5206 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z6330,Z2069,Z2069⟩,⟨(R Z2851 u53 53),Z7456,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z631,(R Z4263 u90 90),Z631,Z631⟩,⟨Z1490,(R (R Z5374 u90 90) u109 109),Z1490,Z1490⟩,⟨Z2308,(R Z6909 u98 98),Z2308,Z2308⟩,⟨Z3123,(R Z7693 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z787,Z4732,Z787,Z787⟩,⟨(R u1 Z1666 1),Z5638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z7078,Z2488,Z2488⟩,⟨Z3390,(R Z7812 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z269,Z3663,Z269,Z269⟩,⟨Z1079,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1079,Z1079⟩,⟨Z1954,(R Z5821 u109 109),Z1954,Z1954⟩,⟨Z2669,Z7288,Z2669,Z2669⟩⟩,⟨⟨Z446,Z3863,Z446,Z446⟩,⟨(R Z1232 u120 120),Z5256,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6502 u98 98),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z2945 57),Z7483,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,(R (R Z4409 u56 56) u120 120),Z680,Z680⟩,⟨Z1557,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1557,Z1557⟩,⟨(R u62 Z2367 62),(R Z6949 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3208 126),(R (R Z7733 u28 28) u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z811,Z4931,Z811,Z811⟩,⟨Z1734,Z5667,Z1734,Z1734⟩,⟨(R u57 Z2516 57),(R Z7135 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3452,Z7843,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3525,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z4990,Z877,Z877⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨Z2584,(R Z7194 u98 98),Z2584,Z2584⟩⟩,⟨⟨(R u7 Z316 7),Z3718,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R Z5142 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R (R Z5861 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2746 117),(R Z7360 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4059 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1374 91),Z5302,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u43 Z2207 43),Z6678,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7555,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4531,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1597 91),Z5541,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u43 Z2420 43),(R Z6996 u28 28),(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨(R u126 Z3293 126),(R Z7755 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u27 27),Z5015,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1861,Z5737,Z1861,Z1861⟩,⟨Z2630,(R Z7250 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z338 7),Z3764,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z6162,Z2041,Z2041⟩,⟨(R u62 Z2792 62),(R Z7436 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4159 u84 84) u109 109),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1447,(R Z5357 u90 90),Z1447,Z1447⟩,⟨(R Z2268 u12 12),(R Z6893 u98 98),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3092 u64 64),Z7636,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4649,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,Z5596,Z1646,Z1646⟩,⟨Z2469,Z7027,Z2469,Z2469⟩,⟨Z3337,Z7777,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z194,Z3635,Z194,Z194⟩,⟨(R Z1049 u53 53),(R (R Z5057 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1927,Z5773,Z1927,Z1927⟩,⟨Z2656,(R Z7270 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),Z3824,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5227 u109 109),Z1182,Z1182⟩,⟨Z2078,(R Z6362 u28 28),Z2078,Z2078⟩,⟨(R u117 Z2865 117),(R Z7464 u98 98),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4283 u90 90) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1498 u125 125),(R Z5380 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2319,Z6915,Z2319,Z2319⟩,⟨(R u62 Z3181 62),Z7698,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z794,(R Z4908 u84 84),Z794,Z794⟩,⟨(R u65 Z1700 65),(R (R Z5650 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,(R Z7097 u28 28),Z2495,Z2495⟩,⟨Z3417,(R Z7817 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z287,Z3672,Z287,Z287⟩,⟨Z1089,(R (R Z5087 u84 84) u90 90),Z1089,Z1089⟩,⟨Z1966,(R Z5831 u109 109),Z1966,Z1966⟩,⟨Z2676,(R Z7299 u98 98),Z2676,Z2676⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨(R u57 Z1242 57),Z5262,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z6543 u28 28),Z2151,Z2151⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z687,Z4427,Z687,Z687⟩,⟨(R Z1574 u27 27),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2390 126),(R Z6972 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3231,(R Z7738 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z825 1),(R Z4942 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5680 u109 109),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z7151 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,Z7847,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z4995,Z887,Z887⟩,⟨Z1823,(R (R Z5714 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2599,Z7199,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z321 71),Z3729,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z5150 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R (R Z5872 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2757 117),Z7377,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4091 u109 109),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u91 Z1384 91),(R Z5329 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u43 Z2214 43),Z6694,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u57 Z3020 57),(R Z7568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4559 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5550,Z1614,Z1614⟩,⟨(R (R Z2449 u107 107) u109 109),Z7002,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨(R u126 Z3306 126),(R Z7759 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1865 u98 98),(R (R Z5744 u56 56) u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2637,(R Z7255 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3778,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),Z6206,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7446 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z609,(R (R (R Z4180 u56 56) u84 84) u120 120),Z609,Z609⟩,⟨(R Z1469 u30 30),(R Z5362 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2282,Z6897,Z2282,Z2282⟩,⟨Z3102,(R Z7649 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z773,Z4671,Z773,Z773⟩,⟨Z1653,Z5611,Z1653,Z1653⟩,⟨(R Z2478 u64 64),Z7035,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3375,Z7791,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5065 u84 84) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,(R (R Z5780 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2660,Z7277,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),Z5240,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2082 u120 120),Z6395,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2876 u120 120),Z7470,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z653,(R (R (R Z4304 u56 56) u90 90) u120 120),Z653,Z653⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2351 62),Z6923,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3200 126),(R Z7708 u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z798,(R Z4914 u84 84),Z798,Z798⟩,⟨(R Z1706 u98 98),Z5656,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2501,(R Z7120 u98 98),Z2501,Z2501⟩,⟨Z3427,Z7825,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z291,Z3690,Z291,Z291⟩,⟨(R Z1098 u30 30),(R Z5113 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1974,Z5838,Z1974,Z1974⟩,⟨Z2686,Z7314,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z470 76),Z3877,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5271,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2166,(R Z6558 u28 28),Z2166,Z2166⟩,⟨(R u121 Z2955 121),Z7518,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z693,Z4447,Z693,Z693⟩,⟨Z1582,(R (R Z5518 u56 56) u120 120),Z1582,Z1582⟩,⟨(R Z2396 u109 109),Z6979,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R Z3235 u64 64),(R (R Z7743 u28 28) u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1779 43),(R Z5686 u109 109),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7157,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5004 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,(R Z5726 u109 109),Z1832,Z1832⟩,⟨(R Z2611 u98 98),(R Z7238 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R u71 Z326 71),Z3739,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,(R Z5156 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R Z6062 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7386,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z584 76),Z4099,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1390 91),(R Z5346 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2245 43),Z6885,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7590 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4584,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5574 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z7012 u98 98),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3319,(R Z7763 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,Z5041,Z974,Z974⟩,⟨(R Z1894 u53 53),(R Z5761 u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,Z7261,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3784,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1165 71),(R Z5198 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,Z6286,Z2057,Z2057⟩,⟨Z2825,(R Z7450 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z621,Z4227,Z621,Z621⟩,⟨Z1475,(R Z5367 u90 90),Z1475,Z1475⟩,⟨(R u76 Z2286 76),Z6902,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3118,(R (R Z7689 u28 28) u98 98),Z3118,Z3118⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4699 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1657,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1657,Z1657⟩,⟨Z2484,(R Z7072 u28 28),Z2484,Z2484⟩,⟨Z3384,(R Z7801 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5071 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨Z2664,Z7283,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5248,Z1222,Z1222⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6418 u98 98),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2941 57),Z7479,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4379,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1547 u90 90),(R Z5398 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2360 62),Z6935,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3204 126),Z7723,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z802 76),(R Z4921 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨Z2505,(R (R Z7129 u28 28) u98 98),Z2505,Z2505⟩,⟨Z3445,Z7829,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z295,Z3696,Z295,Z295⟩,⟨Z1105,(R Z5127 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2700,(R Z7333 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u76 Z481 76),Z3881,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5286 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2187 u98 98),(R Z6602 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u121 Z2962 121),(R Z7524 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z701,Z4473,Z701,Z701⟩,⟨(R u91 Z1586 91),Z5526,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2404,Z6983,Z2404,Z2404⟩,⟨Z3254,(R (R Z7747 u28 28) u98 98),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z853 65),Z4973,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,Z5692,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7167,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3512,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z866,Z4985,Z866,Z866⟩,⟨(R (R Z1815 u67 67) u107 107),Z5700,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2579,Z7185,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z309 7),Z3713,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1110,(R Z5138 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1992 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2716 u84 84),Z7347,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z3898,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1369 91),Z5297,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u43 Z2197 43),Z6646,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4511,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1592 91),(R Z5534 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,(R (R Z6993 u28 28) u98 98),Z2409,Z2409⟩,⟨(R Z3260 u125 125),(R Z7752 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨Z924,Z5011,Z924,Z924⟩,⟨Z1852,Z5733,Z1852,Z1852⟩,⟨Z2623,Z7244,Z2623,Z2623⟩⟩,⟨⟨Z334,Z3760,Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z6130 u28 28),Z2030,Z2030⟩,⟨Z2772,(R Z7424 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4139 u84 84),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u91 Z1427 91),(R Z5353 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7595 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5586,Z1640,Z1640⟩,⟨Z2461,Z7021,Z2461,Z2461⟩,⟨Z3327,(R Z7768 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3620,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1023,(R (R Z5054 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨Z2651,(R Z7267 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),Z3817,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5207 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6334,Z2071,Z2071⟩,⟨(R u117 Z2862 117),Z7457,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z637,(R Z4267 u90 90),Z637,Z637⟩,⟨(R Z1495 u125 125),(R Z5375 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,Z6910,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z788,(R Z4904 u84 84),Z788,Z788⟩,⟨(R u1 Z1668 1),(R (R Z5640 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,Z7081,Z2489,Z2489⟩,⟨Z3412,(R Z7813 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z270,Z3665,Z270,Z270⟩,⟨Z1082,(R (R Z5081 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1959,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1959,Z1959⟩,⟨Z2670,Z7289,Z2670,Z2670⟩⟩,⟨⟨Z450,Z3864,Z450,Z450⟩,⟨(R (R Z1233 u84 84) u120 120),Z5258,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2136,Z6518,Z2136,Z2136⟩,⟨(R u57 Z2946 57),Z7484,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,(R (R Z4411 u56 56) u120 120),Z683,Z683⟩,⟨Z1562,(R Z5406 u90 90),Z1562,Z1562⟩,⟨(R u62 Z2368 62),Z6957,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3209 126),(R Z7734 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4934 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5669 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u57 Z2521 57),(R Z7136 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3454,Z7844,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z878,Z4991,Z878,Z878⟩,⟨Z1819,(R Z5709 u109 109),Z1819,Z1819⟩,⟨Z2585,Z7195,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z317 7),Z3719,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2748 117),Z7364,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4067,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u91 Z1375 91),(R (R Z5304 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u43 Z2210 43),Z6682,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7559,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4541 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1598 91),(R Z5543 u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R Z6997 u28 28),Z2435,Z2435⟩,⟨(R u126 Z3294 126),(R Z7756 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z943 u27 27),(R (R Z5018 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1862 68),(R (R Z5740 u56 56) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2632,(R Z7252 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z3774,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5182 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2045,Z6178,Z2045,Z2045⟩,⟨(R (R Z2795 u53 53) u56 56),Z7437,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4163 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1459,(R Z5358 u90 90),Z1459,Z1459⟩,⟨Z2279,Z6894,Z2279,Z2279⟩,⟨(R (R Z3093 u28 28) u64 64),Z7641,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨Z1649,Z5601,Z1649,Z1649⟩,⟨Z2472,Z7030,Z2472,Z2472⟩,⟨Z3341,Z7778,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3637,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5060 u84 84),Z1051,Z1051⟩,⟨Z1928,(R (R Z5776 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2657,(R Z7271 u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z395 1),Z3825,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1187,(R (R Z5232 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2079 u120 120),Z6374,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2866 117),(R Z7465 u98 98),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4291 u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1499 u125 125),(R Z5381 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2320,Z6916,Z2320,Z2320⟩,⟨(R u62 Z3182 62),Z7700,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4910 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1701 65),(R (R Z5651 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2497,Z7115,Z2497,Z2497⟩,⟨Z3420,Z7818,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z288,Z3675,Z288,Z288⟩,⟨Z1092,(R (R Z5107 u84 84) u109 109),Z1092,Z1092⟩,⟨(R Z1971 u98 98),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2680,Z7300,Z2680,Z2680⟩⟩,⟨⟨(R Z461 u12 12),Z3874,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5265 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2157,(R Z6550 u28 28),Z2157,Z2157⟩,⟨(R u121 Z2951 121),(R Z7502 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z689,(R Z4439 u109 109),Z689,Z689⟩,⟨(R Z1579 u27 27),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2391 126),Z6973,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3232 u64 64),(R Z7740 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4944 u90 90) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u43 Z1767 43),(R Z5681 u109 109),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7153,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,Z7849,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4999 u56 56) u120 120),Z897,Z897⟩,⟨Z1824,Z5715,Z1824,Z1824⟩,⟨(R Z2607 u98 98),(R Z7205 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨(R u71 Z322 71),Z3733,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z5151 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2013 71),Z6030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2758 117),Z7378,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z4093,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u91 Z1386 91),(R (R Z5332 u90 90) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2242,Z6698,Z2242,Z2242⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7578 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5560 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u109 109),Z7003,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨(R Z3315 u120 120),(R Z7760 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3609,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),Z5036,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R (R Z5750 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2642,(R Z7256 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z362 71),Z3780,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5195 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),Z6218,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z2815 126),(R Z7447 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z615,Z4211,Z615,Z615⟩,⟨(R Z1470 u30 30),(R Z5363 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2283 76),Z6898,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3114,(R Z7650 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z774,(R (R Z4683 u56 56) u120 120),Z774,Z774⟩,⟨Z1654,(R (R Z5614 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2480 u64 64),Z7042,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3376,Z7792,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5066 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,Z5782,Z1936,Z1936⟩,⟨Z2661,Z7278,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),Z5241,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,(R Z6409 u28 28),Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z7471,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z654,(R Z4308 u90 90),Z654,Z654⟩,⟨(R u126 Z1541 126),(R (R Z5395 u90 90) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z6926,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3201 126),Z7713,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z799,(R Z4915 u84 84),Z799,Z799⟩,⟨Z1717,Z5657,Z1717,Z1717⟩,⟨Z2502,Z7121,Z2502,Z2502⟩,⟨Z3430,Z7826,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z292,Z3691,Z292,Z292⟩,⟨(R Z1101 u30 30),(R Z5121 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1975 u98 98),(R (R Z5840 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2687 u56 56),Z7318,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5274 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2183 u98 98),(R Z6562 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2956 121),Z7519,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z695,(R (R Z4459 u56 56) u120 120),Z695,Z695⟩,⟨Z1583,Z5522,Z1583,Z1583⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,⟨Z3242,(R (R Z7744 u28 28) u98 98),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z847 65),Z4968,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1782 43),Z5687,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5005,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1839,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1839,Z1839⟩,⟨(R Z2612 u98 98),Z7239,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R u71 Z330 71),Z3741,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R (R Z5165 u84 84) u109 109),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z6086,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7401 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4111 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1391 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2247 43),Z6886,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u121 Z3045 121),(R Z7591 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4587,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,Z5576,Z1634,Z1634⟩,⟨Z2454,(R Z7015 u98 98),Z2454,Z2454⟩,⟨Z3321,(R Z7764 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z5042,Z977,Z977⟩,⟨(R u117 Z1900 117),(R Z5762 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2646,Z7262,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3787,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5200 u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z6294,Z2058,Z2058⟩,⟨Z2842,(R Z7451 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z625,(R (R Z4241 u56 56) u120 120),Z625,Z625⟩,⟨Z1476,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1476,Z1476⟩,⟨(R u76 Z2287 76),Z6905,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3119,(R Z7690 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4723 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1658,Z5632,Z1658,Z1658⟩,⟨Z2485,(R Z7074 u98 98),Z2485,Z2485⟩,⟨Z3385,(R Z7802 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3653,Z247,Z247⟩,⟨Z1070,(R Z5072 u84 84),Z1070,Z1070⟩,⟨Z1946,(R Z5817 u109 109),Z1946,Z1946⟩,⟨Z2665,Z7284,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),(R Z5250 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6434,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z2942 57),Z7480,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4383,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R Z6936 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3205 126),Z7727,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z803 76),Z4926,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1724,(R Z5664 u109 109),Z1724,Z1724⟩,⟨Z2506,(R Z7130 u28 28),Z2506,Z2506⟩,⟨Z3446,Z7831,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z296,Z3707,Z296,Z296⟩,⟨Z1106,(R Z5128 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z5846,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2706,(R Z7335 u98 98),Z2706,Z2706⟩⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5289 u56 56) u109 109) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2188 u98 98),(R Z6614 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u121 Z2963 121),(R Z7526 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z702,(R Z4483 u109 109),Z702,Z702⟩,⟨Z1588,Z5527,Z1588,Z1588⟩,⟨Z2405,(R Z6984 u98 98),Z2405,Z2405⟩,⟨Z3255,(R Z7748 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4976 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z5693,Z1797,Z1797⟩,⟨Z2560,Z7168,Z2560,Z2560⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R (R Z4988 u56 56) u120 120),Z873,Z873⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5705 u56 56) u120 120),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2581,Z7186,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z314 7),Z3715,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R Z5140 u84 84) u109 109),Z1112,Z1112⟩,⟨(R u7 Z1993 7),Z5856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7356 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4049 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1372 91),(R (R Z5300 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u43 Z2198 43),Z6666,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7535,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4515,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z5535,Z1594,Z1594⟩,⟨(R u43 Z2413 43),(R Z6994 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨(R Z3263 u125 125),(R Z7753 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u27 27),(R Z5013 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R (R Z5735 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2625,Z7247,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z336 7),Z3762,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,(R Z6138 u98 98),Z2032,Z2032⟩,⟨(R u62 Z2789 62),(R Z7434 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4149 u84 84),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5355 u90 90) u109 109),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2256,(R Z6891 u28 28),Z2256,Z2256⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7596 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,Z5591,Z1641,Z1641⟩,⟨Z2463,Z7024,Z2463,Z2463⟩,⟨Z3328,(R Z7769 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3632,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1044,(R (R Z5055 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1925,(R (R Z5771 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2652,(R Z7268 u98 98),Z2652,Z2652⟩⟩,⟨⟨Z387,Z3818,Z387,Z387⟩,⟨(R u71 Z1175 71),Z5223,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,Z6338,Z2074,Z2074⟩,⟨(R u117 Z2863 117),Z7458,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z646,(R Z4271 u90 90),Z646,Z646⟩,⟨(R Z1496 u125 125),(R Z5376 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2316,Z6911,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7695 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4905 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1672 1),Z5642,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,(R Z7085 u28 28),Z2490,Z2490⟩,⟨Z3413,(R Z7815 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z284,Z3668,Z284,Z284⟩,⟨Z1083,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1083,Z1083⟩,⟨Z1960,(R Z5827 u109 109),Z1960,Z1960⟩,⟨Z2674,Z7290,Z2674,Z2674⟩⟩,⟨⟨Z457,Z3866,Z457,Z457⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5260 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2140,(R (R Z6538 u28 28) u98 98),Z2140,Z2140⟩,⟨(R u57 Z2947 57),Z7485,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,(R (R Z4412 u56 56) u120 120),Z685,Z685⟩,⟨Z1563,(R Z5407 u90 90),Z1563,Z1563⟩,⟨(R u126 Z2386 126),(R Z6961 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7735 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z5670,Z1736,Z1736⟩,⟨(R u57 Z2522 57),(R Z7145 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3456,Z7845,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,Z4992,Z879,Z879⟩,⟨Z1820,Z5710,Z1820,Z1820⟩,⟨Z2586,Z7197,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z318 71),Z3722,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,(R Z5146 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R (R Z5867 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2749 117),Z7367,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u76 Z578 76),Z4075,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1378 91),(R (R Z5310 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u43 Z2212 43),Z6690,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3018,Z7562,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4543 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,Z5545,Z1603,Z1603⟩,⟨Z2437,(R Z6998 u28 28),Z2437,Z2437⟩,⟨(R u126 Z3302 126),(R Z7757 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z954 91),Z5019,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),Z5741,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,(R Z7253 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z3775,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R Z6194 u28 28),Z2048,Z2048⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7440,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4177 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨Z1461,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1461,Z1461⟩,⟨Z2280,Z6895,Z2280,Z2280⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7646 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z762,(R (R Z4661 u56 56) u120 120),Z762,Z762⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R Z2475 u64 64),Z7032,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3372,Z7787,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3641,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5062 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1930,Z5777,Z1930,Z1930⟩,⟨Z2658,Z7273,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨(R Z2080 u120 120),Z6386,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2868,(R Z7467 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u126 Z1530 126),(R (R Z5390 u90 90) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2321,Z6920,Z2321,Z2321⟩,⟨(R u62 Z3191 62),Z7701,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4911 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1703 65),Z5653,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,(R Z7118 u28 28),Z2499,Z2499⟩,⟨Z3422,Z7823,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z289,Z3677,Z289,Z289⟩,⟨Z1095,(R Z5109 u84 84),Z1095,Z1095⟩,⟨(R Z1972 u98 98),(R (R (R Z5836 u56 56) u109 109) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2681,Z7301,Z2681,Z2681⟩⟩,⟨⟨(R Z462 u12 12),Z3875,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),Z5267,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2159,(R Z6554 u28 28),Z2159,Z2159⟩,⟨(R u121 Z2952 121),Z7510,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z690,Z4443,Z690,Z690⟩,⟨(R u91 Z1580 91),(R Z5417 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2393 126),Z6975,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3233 u64 64),(R (R Z7741 u28 28) u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4945 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1770 43),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u121 Z2541 121),Z7154,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,Z7851,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z5000,Z909,Z909⟩,⟨Z1829,Z5716,Z1829,Z1829⟩,⟨Z2608,Z7213,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z324 71),Z3735,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2761 117),Z7384,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u76 Z582 76),Z4095,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1388 91),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2243 43),Z6702,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u57 Z3029 57),(R Z7588 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4579 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u109 109),Z7006,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3317,(R Z7761 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5039 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1873,(R (R Z5751 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2643,Z7258,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z363 71),Z3782,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5196 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z6222,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z2816 126),(R Z7448 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z618,Z4215,Z618,Z618⟩,⟨(R Z1471 u30 30),(R (R Z5365 u90 90) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u76 Z2284 76),Z6899,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3115,(R Z7665 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z778,(R (R Z4684 u56 56) u120 120),Z778,Z778⟩,⟨Z1655,Z5615,Z1655,Z1655⟩,⟨Z2481,Z7051,Z2481,Z2481⟩,⟨Z3380,Z7793,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5067 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R (R Z5786 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2662,Z7281,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),(R (R Z5244 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6410 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2939 57),Z7472,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z657,(R Z4311 u90 90),Z657,Z657⟩,⟨(R u126 Z1542 126),(R (R Z5396 u90 90) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2356 62),Z6929,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3202 126),Z7714,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z800,(R (R (R Z4918 u56 56) u84 84) u120 120),Z800,Z800⟩,⟨Z1718,Z5658,Z1718,Z1718⟩,⟨Z2503,Z7124,Z2503,Z2503⟩,⟨Z3441,Z7827,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z293,Z3692,Z293,Z293⟩,⟨(R Z1102 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u98 98),Z5841,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2694,(R Z7322 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u76 Z477 76),Z3879,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),Z5275,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R Z6566 u28 28),Z2185,Z2185⟩,⟨(R u121 Z2957 121),Z7520,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z699,Z4467,Z699,Z699⟩,⟨(R u91 Z1584 91),(R Z5524 u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u43 Z2402 43),Z6981,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3245,(R (R Z7745 u28 28) u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z849 65),(R Z4971 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5690 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z7163,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5006,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u4 4),(R Z5730 u109 109),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2613,(R Z7240 u98 98),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z3756,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5166 u84 84) u109 109),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6114,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7407,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z4112 u56 56) u120 120),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u91 Z1392 91),(R Z5350 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2248 43),Z6887,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u121 Z3046 121),(R Z7592 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4623 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,(R (R Z5578 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2455,Z7016,Z2455,Z2455⟩,⟨Z3324,(R Z7765 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5044 u56 56) u120 120),Z983,Z983⟩,⟨(R u117 Z1903 117),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z7264,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3789,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1169 71),(R Z5201 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z6310 u28 28),Z2061,Z2061⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7453 u98 98),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z626,(R (R Z4243 u56 56) u120 120),Z626,Z626⟩,⟨Z1485,(R Z5371 u90 90),Z1485,Z1485⟩,⟨(R u76 Z2288 76),Z6906,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3120,(R Z7691 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4724 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1659,(R (R Z5635 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2486,Z7075,Z2486,Z2486⟩,⟨Z3386,(R Z7806 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z267,Z3656,Z267,Z267⟩,⟨Z1076,(R (R Z5075 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1949,(R Z5818 u109 109),Z1949,Z1949⟩,⟨Z2666,Z7285,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5251,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R Z6494 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z7481,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4391 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1555,(R Z5401 u90 90),Z1555,Z1555⟩,⟨(R u62 Z2364 62),Z6939,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3206 126),Z7729,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z804,Z4927,Z804,Z804⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨Z2507,(R Z7132 u28 28),Z2507,Z2507⟩,⟨Z3449,Z7836,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z298,Z3708,Z298,Z298⟩,⟨Z1107,(R Z5132 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2713 u120 120),Z7336,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),Z3883,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5291 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2191 43),(R Z6622 u98 98),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7527 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z703,(R (R Z4501 u56 56) u120 120),Z703,Z703⟩,⟨Z1589,(R (R Z5529 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u43 Z2406 43),Z6985,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3257,(R Z7749 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z856 65),Z4978,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,(R (R Z5695 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2567,Z7170,Z2567,Z2567⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36927 ok36927)
