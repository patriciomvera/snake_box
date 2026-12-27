import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s31529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 126454307012636) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630345) (lf 9372063008604333998182) (lf 1630345) (lf 1630345)) (node (lf 109412288167125515646877738) (lf 972878686393663536) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 352267) (lf 837755296490422283) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 7527136367765052981292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 1103490772168654896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023603)) (node (node (lf 1543675923) (lf 1117004867103031372) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 9150593969139103825978) (lf 12819308723) (lf 12819308723)) (node (lf 122060556288154) (lf 8781316788803793485836) (lf 122060556288154) (lf 122060556288154)) (lf 1153061708849987774)) (node (node (lf 1279072873654419468) (lf 1053928081825529884) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819325087) (lf 1026937269984608340) (lf 12819325087) (lf 12819325087)) (node (lf 15772442819) (lf 8560226081394077073430) (lf 15772442819) (lf 15772442819)) (lf 3326247))) (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 954865381221548072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 1103509461182251016) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315742821) (lf 999907981276201030) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 5771689995) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 1008900880974135340) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 1103500669249847366) (lf 1745107) (lf 1745107)) (lf 16712130791)) (node (node (lf 10182981046450943836164) (lf 123154362794070) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287171734) (lf 954868679890862144) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101304989) (lf 7453250294686092181516) (lf 15101304989) (lf 15101304989)) (lf 3326211)) (node (node (lf 4228112407) (lf 837755298369716252) (lf 4228112407) (lf 4228112407)) (node (lf 17248559295) (lf 8634112170965712289876) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 116554004594728) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132727140365) (lf 134702523645972) (lf 51132727140365) (lf 51132727140365)) (node (lf 13503516619794991923246) (lf 1071978769453793374) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 11543863340) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 6493992579054663139336) (lf 48934106488855) (lf 48934106488855)) (lf 1007723)) (node (node (lf 1237141) (lf 15033524320) (lf 1237141) (lf 1237141)) (node (lf 105015911276715) (lf 9150639008433912496192) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587343) (lf 8191264172823892541452) (lf 17114587343) (lf 17114587343)) (lf 3211535)) (node (node (lf 1843359) (lf 8412634117704157593628) (lf 1843359) (lf 1843359)) (node (lf 15235342531) (lf 1117018059967332438) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 999900283352629284) (lf 128108608413863) (lf 128108608413863)) (lf 3440961))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1144037459110920232) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 1103496268921569316) (lf 5302214727) (lf 5302214727)) (lf 974947)) (node (node (lf 3288473613) (lf 12483387450) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 9371864826031473524794) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 1071957875511640072) (lf 16711885013) (lf 16711885013)) (lf 1153055660864929980)) (node (node (lf 10404098780955983101962) (lf 1117021359777448042) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 8559982887014198624278) (lf 17248821471) (lf 17248821471)) (lf 3195163)) (node (node (lf 2886000675) (lf 1035913683047989276) (lf 2886000675) (lf 2886000675)) (node (lf 14295867525) (lf 126458870415456) (lf 14295867525) (lf 14295867525)) (node (lf 66527500738601) (lf 8191327237512327004198) (lf 66527500738601) (lf 66527500738601)) (lf 3490125)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 136349911810076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15637995657) (lf 139654620758136) (lf 15637995657) (lf 15637995657)) (node (lf 131407546245291) (lf 7969849220534656024624) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1400971) (lf 1008892084880637963) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252525584) (lf 1103503966308384816) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1108019663920054450)) (node (node (lf 10403094675) (lf 116557561380948) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 9371972912422530613306) (lf 16577454265) (lf 16577454265)) (node (lf 6510321749) (lf 8781325796003048243212) (lf 6510321749) (lf 6510321749)) (lf 17249067201)) (node (node (lf 103914386186381) (lf 6862963500321660567580) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 1144030862041071700) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 8781695096670051434518) (lf 59930162520101) (lf 59930162520101)) (lf 3244331))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1144016568389681192) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 1103472078054785036) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 972888582535184458) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980775231620) (lf 1105960) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1116987273641639980) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 1103496271471706186) (lf 1728659) (lf 1728659)) (lf 2023655)) (node (node (lf 10537312389) (lf 125353654517846) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 116561118134336) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 1302679) (lf 102265050841116) (lf 1302679) (lf 1302679)) (node (lf 141300197695665) (lf 9150639019429028773972) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 7010528450110397169700) (lf 57731273252903) (lf 57731273252903)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 134702523662358) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 8560262132181328658494) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 918836583665713163) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 6494001586253917896712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 893021)) (node (node (lf 12416376969) (lf 15301640203) (lf 12416376969) (lf 12416376969)) (node (lf 855787295844221098) (lf 954875276960628812) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690051161) (lf 8559964871516177481748) (lf 53332690051161) (lf 53332690051161)) (lf 3326223)) (node (node (lf 1843357) (lf 9150503880653881835548) (lf 1843357) (lf 1843357)) (node (lf 1745091) (lf 1117019159478976598) (lf 1745091) (lf 1745091)) (node (lf 135805726941383) (lf 828755801064947750) (lf 135805726941383) (lf 135805726941383)) (lf 3162439))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 1144039658134208552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (lf 1007699)) (node (node (lf 5436219409) (lf 12886007872) (lf 5436219409) (lf 5436219409)) (node (lf 483379) (lf 8486457139288823463994) (lf 483379) (lf 483379)) (node (lf 2040025) (lf 6051198665889813790732) (lf 2040025) (lf 2040025)) (lf 14093884496544902529086)) (node (node (lf 10671595675) (lf 17046757502) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956063) (lf 9150593979034708475980) (lf 69823350956063) (lf 69823350956063)) (node (lf 9445746397716005191888) (lf 8560054944608236683286) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375389)) (node (node (lf 11476967587) (lf 1144000075715493916) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 8560081977201117233194) (lf 15638257893) (lf 15638257893)) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 918828887084204072) (lf 125355869642914) (lf 125355869642914)) (node (lf 1908953) (lf 1103466580228128776) (lf 1908953) (lf 1908953)) (node (lf 131407411765419) (lf 891817192172601406) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 10470088732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 108864000188486) (lf 15101206735) (lf 15101206735)) (lf 2023543)) (node (node (lf 14161207443) (lf 14227767303) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 9371999934020294885434) (lf 12819259543) (lf 12819259543)) (node (lf 6241820701) (lf 7453178237092054122508) (lf 6241820701) (lf 6241820701)) (lf 1157564758855778496)) (node (node (lf 14832345237) (lf 8264916049926136627228) (lf 14832345237) (lf 14832345237)) (node (lf 175926223028272) (lf 123159530176596) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727339044) (lf 909828290133966874) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506477))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 12885426216) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198019) (lf 134702523580428) (lf 13893198019) (lf 13893198019)) (node (lf 15906726061) (lf 972891881070067792) (lf 15906726061) (lf 15906726061))) (node (node (lf 253963) (lf 139647037456424) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 123156845821996) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429731860) (lf 1103509466014089296) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 206716307161176)) (node (node (lf 1237015) (lf 1138774) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1144019866924793920) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 8781442889593360089100) (lf 69825498701855) (lf 69825498701855)) (lf 3293449)) (node (node (lf 14966579355) (lf 864776896133988380) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9372062998708729348180) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 7010555471708161441828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 126450683002920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432077) (lf 1103473179177041956) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452495) (lf 8191327255104513048646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 102263641784378) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 8265006138411358617658) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 828759097586614280) (lf 66526963769431) (lf 66526963769431)) (lf 2105565)) (node (node (lf 1777813) (lf 1144039658134208523) (lf 1777813) (lf 1777813)) (node (lf 855786745484361882) (lf 8634031101774372962380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348696) (lf 7674701299961603538964) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326229)) (node (node (lf 1581201) (lf 8412670146501176623132) (lf 1581201) (lf 1581201)) (node (lf 15369674947) (lf 16643981398) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266394310) (lf 855785095410728998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 1144042956669141032) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103496269055787046) (lf 14966989007) (lf 14966989007)) (lf 679987)) (node (node (lf 14026940557) (lf 954875276826345483) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9371900854828492554298) (lf 1466531) (lf 1466531)) (node (lf 14832787611) (lf 828743704692031500) (lf 14832787611) (lf 14832787611)) (lf 141304358887647)) (node (node (lf 12550660251) (lf 774704900767809564) (lf 12550660251) (lf 12550660251)) (node (lf 12953575611) (lf 9371972922318135263308) (lf 12953575611) (lf 12953575611)) (node (lf 7181492323) (lf 891813891356016662) (lf 7181492323) (lf 7181492323)) (lf 3490077)) (node (node (lf 12013854883) (lf 123155772080156) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854511622) (lf 9150639028225121796196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925227) (lf 1044936280029069354) (lf 1925227) (lf 1925227)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 11543085096) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077577) (lf 134702523547656) (lf 15638077577) (lf 15638077577)) (node (lf 1071986469458493610) (lf 1044939579503476798) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112710479126669) (lf 1144000075715018763) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 8412670155297269645356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 134705745166440) (lf 15101206673) (lf 15101206673)) (lf 8523800679)) (node (node (lf 1220629) (lf 1117009264881107028) (lf 1220629) (lf 1220629)) (node (lf 855785096216887446) (lf 7822338327135587500096) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810637) (lf 828753600296828940) (lf 1810637) (lf 1810637)) (lf 3252619)) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 8634103163766457532500) (lf 12953575613) (lf 12953575613)) (node (lf 15369789605) (lf 1044936278955327514) (lf 15369789605) (lf 15369789605)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1026932871938015272) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1103509461450686476) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 999917876880851032) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 647199) (lf 954857684640038923) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 9371972904725949218860) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587207) (lf 1103512766159634536) (lf 48934106587207) (lf 48934106587207)) (lf 9445854497302812229816)) (node (node (lf 1252047977422446598) (lf 139646433148939) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 11585104749883086422042) (lf 9371954901322555981888) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 972878683977744396) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 1302685) (lf 9371810766343270563868) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 1144037459110920278) (lf 1728707) (lf 1728707)) (node (lf 128108608643239) (lf 891813892295540772) (lf 128108608643239) (lf 128108608643239)) (lf 3309887))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 1026943867054456872) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 134702523777060) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 8560226109981379395658) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 7822338323837052616762) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 936849886690279432) (lf 15101272277) (lf 15101272277)) (lf 2007229)) (node (node (lf 14564139145) (lf 15704342535) (lf 14564139145) (lf 14564139145)) (node (lf 12953559213) (lf 1026932871938097228) (lf 12953559213) (lf 12953559213)) (node (lf 15101321437) (lf 7969930269934786052116) (lf 15101321437) (lf 15101321437)) (lf 3277079)) (node (node (lf 1008911880251736208) (lf 9150539909450900865052) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1876181) (lf 125359358771296) (lf 1876181) (lf 1876181)) (node (lf 1908841) (lf 972878685722574886) (lf 1908841) (lf 1908841)) (lf 3244363))) (node (node (node (lf 1122437) (lf 85770966990876) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 7084387488397454164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1103490771766001706) (lf 16040714443) (lf 16040714443)) (lf 2007251)) (node (node (lf 1450129) (lf 13691314252) (lf 1450129) (lf 1450129)) (node (lf 20669939748) (lf 12482953274) (lf 20669939748) (lf 20669939748)) (node (lf 14966939803) (lf 7674512144379207122956) (lf 14966939803) (lf 14966939803)) (lf 140204310257855)) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341567) (lf 9150639015030982262860) (lf 17114341567) (lf 17114341567)) (node (lf 15369789603) (lf 999900282413105174) (lf 15369789603) (lf 15369789603)) (lf 3211559)) (node (node (lf 8338730055520019054755) (lf 125354795368476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 128658296356966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 8560262121186212380714) (lf 61030076604459) (lf 61030076604459)) (lf 3408215))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 90117) (lf 90117)) (node (lf 2751766533) (lf 9371981903129110954012) (lf 2751766533) (lf 2751766533)) (node (lf 15638077639) (lf 136355146301546) (lf 15638077639) (lf 15638077639)) (node (lf 109412288176132714901618730) (lf 999900284157935664) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 614411) (lf 918820090991050763) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 7822284272944942678060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 1103492971191943216) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 1812111379) (lf 1144026463994478603) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 9371954898024021098554) (lf 12416606375) (lf 12416606375)) (node (lf 120960373571738) (lf 6493929530858903093260) (lf 120960373571738) (lf 120960373571738)) (lf 1148553160883421374)) (node (node (lf 10537361557) (lf 10469310492) (lf 10537361557) (lf 10537361557)) (node (lf 17114325179) (lf 1035944469373567060) (lf 17114325179) (lf 17114325179)) (node (lf 15772442787) (lf 8191327228716233981974) (lf 15772442787) (lf 15772442787)) (lf 3457321))) (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 1008908577555300392) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 1103512759717183496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 1044943977549987910) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1026915279752052780) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1103503967784779846) (lf 14295916739) (lf 14295916739)) (lf 2040055)) (node (node (lf 10537312403) (lf 123154631229526) (lf 10537312403) (lf 10537312403)) (node (lf 1107989973884518550) (lf 8265096213702441074752) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832804045) (lf 7969759128750899150860) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 6375596055) (lf 8264979100320919928860) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 126458065109076) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273482311) (lf 7969741127546529169444) (lf 57731273482311) (lf 57731273482311)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3506547) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331929636) (lf 1008922871206674472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162573) (lf 1103490770289606676) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584176538449985582) (lf 1071984267011932264) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 9371999926323713490988) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 828752500516749320) (lf 47834326425623) (lf 47834326425623)) (lf 1007675)) (node (node (lf 1237129) (lf 1117015861950873696) (lf 1237129) (lf 1237129)) (node (lf 105015911276699) (lf 9371999937318829768768) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 8560262104693537964044) (lf 17114587295) (lf 17114587295)) (lf 3244303)) (node (node (lf 15101075615) (lf 8486421093999130017820) (lf 15101075615) (lf 15101075615)) (node (lf 14161633475) (lf 1144039658134208598) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 1044936279626416164) (lf 131407143526599) (lf 131407143526599)) (lf 3506497))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 1035953265466703912) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 1103500666968145956) (lf 6375989323) (lf 6375989323)) (lf 974931)) (node (node (lf 5435957261) (lf 1144016568994218042) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 954865381355978810) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 8560262102494514708488) (lf 16711950553) (lf 16711950553)) (lf 2089087)) (node (node (lf 10404224882845061103626) (lf 16644104312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 8486511192379956658252) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305041) (lf 828752501456273430) (lf 15101305041) (lf 15101305041)) (lf 3244315)) (node (node (lf 3422871587) (lf 1053928081825906716) (lf 3422871587) (lf 3422871587)) (node (lf 15369609349) (lf 9371981940512506298464) (lf 15369609349) (lf 15369609349)) (node (lf 1621353597059760168) (lf 8560262118987189125158) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3178833)))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 139648446742556) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777873) (lf 1103458883646619656) (lf 1777873) (lf 1777873)) (node (lf 130307900334283) (lf 8560181059691454447664) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1663115) (lf 1026906483658555403) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 9150449846254446313516) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513262256791076880) (lf 1103509463866605616) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2040053)) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 126456320278586) (lf 12416508055) (lf 12416508055)) (node (lf 6510321741) (lf 6272586616372495335436) (lf 6510321741) (lf 6510321741)) (lf 17249018081)) (node (node (lf 121506572230797) (lf 7527046286976412385308) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 8412724220483030745172) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971941) (lf 828753601236353050) (lf 59930430971941) (lf 59930430971941)) (lf 3309867))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 918839882200645672) (lf 15503581351) (lf 15503581351)) (node (lf 129206509478091) (lf 738667312957390860) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 999910180299456586) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 327691) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1144008871808516140) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1103500669518282826) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 14295474325) (lf 126452897726550) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 9371900858127027437632) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 7453277316283856453644) (lf 53332690001999) (lf 53332690001999)) (lf 3211529)) (node (node (lf 1564831) (lf 9371783744745506291740) (lf 1564831) (lf 1564831)) (node (lf 17248559281) (lf 9371999948313946046548) (lf 17248559281) (lf 17248559281)) (node (lf 61029808365639) (lf 7969759141945038684196) (lf 61029808365639) (lf 61029808365639)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1117009263874179112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480331) (lf 1103509462121775126) (lf 15906480331) (lf 15906480331)) (node (lf 131407411994799) (lf 8560199086184591867974) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 918836587893719098) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 7527136375461634375738) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (lf 208915397443676)) (node (node (lf 14564139159) (lf 15301959780) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221082) (lf 8265096220299510841420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690018385) (lf 8559982885914686996500) (lf 53332690018385) (lf 53332690018385)) (lf 3178773)) (node (node (lf 12953297041) (lf 9371864809538799108124) (lf 12953297041) (lf 12953297041)) (node (lf 1876163) (lf 1144040757645852758) (lf 1876163) (lf 1876163)) (node (lf 135805726941351) (lf 828759099599880230) (lf 135805726941351) (lf 135805726941351)) (lf 3211591))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 15435874344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (lf 1007667)) (node (node (lf 9731940489) (lf 12885426187) (lf 9731940489) (lf 9731940489)) (node (lf 417827) (lf 8634031091878768312378) (lf 417827) (lf 417827)) (node (lf 14967087307) (lf 6124985642184786214924) (lf 14967087307) (lf 14967087307)) (lf 14093884496544902398014)) (node (node (lf 102814874558611) (lf 17046683659) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 9371954907919625748556) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 828759098526138390) (lf 1859683) (lf 1859683)) (lf 3391773)) (node (node (lf 12013838499) (lf 8412724189696705167388) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512300269574) (lf 139653010145376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 936849888971980842) (lf 16712016103) (lf 16712016103)) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777801) (lf 1103472077786349576) (lf 1777801) (lf 1777801)) (node (lf 129207851638955) (lf 936853188446388286) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 9371864818334892130348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206733) (lf 114361558327376) (lf 15101206733) (lf 15101206733)) (lf 8523817079)) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 136351925076026) (lf 12013854871) (lf 12013854871)) (node (lf 6241755165) (lf 7010501415318493364236) (lf 6241755165) (lf 6241755165)) (lf 3187075)) (node (node (lf 12684861581) (lf 8412490002516081475612) (lf 12684861581) (lf 12684861581)) (node (lf 21475369022) (lf 9150593983432754987092) (lf 21475369022) (lf 21475369022)) (node (lf 1603340847750594596) (lf 936849887898239002) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3522861))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 1116998268757737512) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 1103490769752735756) (lf 15772278987) (lf 15772278987)) (node (lf 15906676941) (lf 999913478834339920) (lf 15906676941) (lf 15906676941))) (node (node (lf 385035) (lf 139646432772107) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 9371954890327439704108) (lf 7449600047) (lf 7449600047)) (node (lf 1531274456545771540) (lf 1103509466550960216) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 206716307046488)) (node (node (lf 1252017190627065862) (lf 136348502523990) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11585104751532957909034) (lf 8412724209487914467392) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418591) (lf 891813890684928012) (lf 69825364418591) (lf 69825364418591)) (lf 3326217)) (node (node (lf 12819095703) (lf 8412580074508629049372) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 1026943867054456918) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 7969786163542802956324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 102816082665643) (lf 128649974693928) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1103475378200330276) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 8560262136579375169606) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 102260353220619) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 8412580091001303466042) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 7969786148149640167432) (lf 66526963769429) (lf 66526963769429)) (lf 2105533)) (node (node (lf 1515657) (lf 15436144742) (lf 1515657) (lf 1515657)) (node (lf 12953559227) (lf 116561923440716) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457348688) (lf 7674737328758622568468) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162391)) (node (node (lf 1843345) (lf 8486457122796149047324) (lf 1843345) (lf 1843345)) (node (lf 1745101) (lf 17046683734) (lf 1745101) (lf 1745101)) (node (lf 9076870068535266394278) (lf 891813892429758502) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663))) (node (node (node (lf 9740061023700435124228) (lf 85770966892555) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1103509463195516966) (lf 16040730831) (lf 16040730831)) (lf 13651140118577370775602)) (node (node (lf 1187977) (lf 112159246434380) (lf 1187977) (lf 1187977)) (node (lf 1466515) (lf 1008908577555529786) (lf 1466515) (lf 1466515)) (node (lf 14832722075) (lf 7010429357724455305228) (lf 14832722075) (lf 14832722075)) (lf 141304358887615)) (node (node (lf 12550627475) (lf 837755296490520604) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 8634112166567665778764) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 909828289865531414) (lf 15504023779) (lf 15504023779)) (lf 3522845)) (node (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 9371999957110039068772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084331) (lf 8560181056392919564330) (lf 61030211084331) (lf 61030211084331)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1116987273641295912) (lf 1368103) (lf 1368103)) (node (lf 15638143113) (lf 1103490769484300296) (lf 15638143113) (lf 15638143113)) (node (lf 1062978719843958954) (lf 909835988728627270) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552868493) (lf 94567328481320) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 8634031084182186917932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 1103490773108179006) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800663)) (node (node (lf 1946329107) (lf 1117009265149542484) (lf 1946329107) (lf 1946329107)) (node (lf 1107989974287270054) (lf 8633995066380284166208) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810589) (lf 6494019602851450667020) (lf 1810589) (lf 1810589)) (lf 3260675)) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 125358553464916) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 8560181047596826542106) (lf 15638241445) (lf 15638241445)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 13690830888) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 1103472078591655956) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 1044953873154637912) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 94563771711499) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 8634112148975479734316) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 5460866824533992112136) (lf 52232775721031) (lf 52232775721031)) (lf 9187586568371679461560)) (node (node (lf 10256777031044682629126) (lf 15033171975) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 125357211287616) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321375) (lf 1044936278015803404) (lf 15101321375) (lf 15101321375)) (lf 3260685)) (node (node (lf 12953313437) (lf 7822338307344378200092) (lf 12953313437) (lf 12953313437)) (node (lf 1859779) (lf 1035953265466703958) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 909828290805055524) (lf 131407277777095) (lf 131407277777095)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 1053965465221333032) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 1103486373316771876) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696787118) (lf 8560262138778398425162) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600842271574581133446) (lf 1053944576715079738) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 8265060181606887161914) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 972878683709308936) (lf 15101272277) (lf 15101272277)) (lf 1941725)) (node (node (lf 972878684649324680) (lf 15704580202) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559197) (lf 1053954470104973388) (lf 12953559197) (lf 12953559197)) (node (lf 15101321433) (lf 8560226080294565445652) (lf 15101321433) (lf 15101321433)) (lf 3293463)) (node (node (lf 1335331) (lf 9371900838335818137628) (lf 1335331) (lf 1335331)) (node (lf 1745029) (lf 9150612004428334268512) (lf 1745029) (lf 1745029)) (node (lf 66527500755045) (lf 999900283486847014) (lf 66527500755045) (lf 66527500755045)) (lf 3342667))) (node (node (node (lf 1138699) (lf 774704906874748956) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 8633913990591875072044) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 1103509463463952426) (lf 14966972615) (lf 14966972615)) (lf 2007219)) (node (node (lf 1712273) (lf 13690830859) (lf 1712273) (lf 1712273)) (node (lf 20669939732) (lf 8412724206189379584058) (lf 20669939732) (lf 20669939732)) (node (lf 14161633435) (lf 7969660049559096819724) (lf 14161633435) (lf 14161633435)) (lf 140203773386943)) (node (node (lf 1279072873654468628) (lf 85767678656540) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117039) (lf 9371999943915899535436) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772475619) (lf 1044936278686892054) (lf 15772475619) (lf 15772475619)) (lf 3227943)) (node (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 9371999958209550696550) (lf 1712327) (lf 1712327)) (node (lf 109412288176133265261609034) (lf 891813893100847152) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 6778331173) (lf 128653330300956) (lf 6778331173) (lf 6778331173)) (node (lf 14027382921) (lf 139653681234026) (lf 14027382921) (lf 14027382921)) (node (lf 131407546245347) (lf 1044936280431722544) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1155211) (lf 954848888546885643) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 8412580083304722071596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395921) (lf 1103496269726875696) (lf 53331750395921) (lf 53331750395921)) (lf 1859763)) (node (node (lf 1812127763) (lf 1144026464867303500) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 8634103149472806371386) (lf 12819308711) (lf 12819308711)) (node (lf 122059885199514) (lf 7453160222693544607756) (lf 122059885199514) (lf 122059885199514)) (lf 17249067257)) (node (node (lf 10537361549) (lf 1116978477548240924) (lf 10537361549) (lf 10537361549)) (node (lf 140200551866543) (lf 1053958868151484500) (lf 140200551866543) (lf 140200551866543)) (node (lf 8634112179769926238370) (lf 8560262110191096102934) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162411))) (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1053944574500093992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328513094859710474) (lf 1103463281961631756) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7315742765) (lf 1071965575314260038) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 126453166161960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1053936877918928940) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1103509465343000646) (lf 14295916691) (lf 14295916691)) (lf 17114783975)) (node (node (lf 14295408787) (lf 125353386082390) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 8412670166292385923136) (lf 1581241) (lf 1581241)) (node (lf 14832803997) (lf 8560054939110678544396) (lf 14832803997) (lf 14832803997)) (lf 3449251)) (node (node (lf 6375858207) (lf 8412553052910864777244) (lf 6375858207) (lf 6375858207)) (node (lf 12953559217) (lf 9371981933915436531796) (lf 12953559217) (lf 12953559217)) (node (lf 61029942616135) (lf 8560036937906308562980) (lf 61029942616135) (lf 61029942616135)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 1026937269984591912) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12249124504285601153036) (lf 1103472078725873686) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503584176538181550126) (lf 8560181067388035842110) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 1144008872412823596) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 7969732104954111623176) (lf 52232641372183) (lf 52232641372183)) (lf 1007725)) (node (node (lf 1515671) (lf 1117015862219309152) (lf 1515671) (lf 1515671)) (node (lf 105015911211163) (lf 136352327729216) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621381278) (lf 7674521155976508391444) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3260687)) (node (node (lf 1286289) (lf 8633995046589074866204) (lf 1286289) (lf 1286289)) (node (lf 15235375299) (lf 1053968763756265558) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1071957877390688292) (lf 131407143526567) (lf 131407143526567)) (lf 3522881))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 15301640232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1103509463061299236) (lf 7449731147) (lf 7449731147)) (lf 974899)) (node (node (lf 3288473609) (lf 1144016568389681163) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 8265096210403906191418) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843417) (lf 5534689831825006821388) (lf 1843417) (lf 1843417)) (lf 69826438225983)) (node (node (lf 87421711769747) (lf 16643981323) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244511) (lf 8634085144969901506636) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272273) (lf 8191093041535610290198) (lf 15101272273) (lf 15101272273)) (lf 3277083)) (node (node (lf 6644097059) (lf 10469687324) (lf 6644097059) (lf 6644097059)) (node (lf 15369674885) (lf 128657893703776) (lf 15369674885) (lf 15369674885)) (node (lf 1621361843598311464) (lf 7010555475006696325162) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 837764092583575592) (lf 125905692565637) (lf 125905692565637)) (node (lf 1908945) (lf 1103463281693196296) (lf 1908945) (lf 1908945)) (node (lf 131407411962059) (lf 8560199074089963962416) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 1035913685262712860) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 7822338316140471222316) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 1103512762401538096) (lf 14027448525) (lf 14027448525)) (lf 2007269)) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 128655343566906) (lf 16577405095) (lf 16577405095)) (node (lf 6510321693) (lf 828747003226963980) (lf 6510321693) (lf 6510321693)) (lf 17249018049)) (node (node (lf 10537312397) (lf 7822194192156302082076) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588751483038) (lf 8486511196778003169364) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1603340847951945826) (lf 828755800259641370) (lf 1603340847951945826) (lf 1603340847951945826)) (lf 3391789))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 954868679756480552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 1103478675124649996) (lf 13758980291) (lf 13758980291)) (node (lf 15906726117) (lf 1044946176573243466) (lf 15906726117) (lf 15906726117))) (node (node (lf 385041) (lf 1138728) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 8412724198492798189612) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 1103509465611436106) (lf 51132995624981) (lf 51132995624981)) (lf 1693419988264484952)) (node (node (lf 14295408773) (lf 1106006) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1008911876090413120) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 7969786150348663422988) (lf 69825498701911) (lf 69825498701911)) (lf 3227913)) (node (node (lf 1826975) (lf 7527136358968959959068) (lf 1826975) (lf 1826975)) (node (lf 9445602264933595545776) (lf 136353669906516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 56631493189671) (lf 8560054952304818077732) (lf 56631493189671) (lf 56631493189671)) (lf 3391803))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1144030862041055272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980237) (lf 134702523695130) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485263) (lf 8781560015069509140550) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 954865381221548043) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 7822284280641524072506) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 7969741112153366380552) (lf 53332287348821) (lf 53332287348821)) (lf 2105589)) (node (node (lf 1220745) (lf 1117018060974129252) (lf 1220745) (lf 1220745)) (node (lf 855787295844155546) (lf 8412670172889455689804) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555800657) (lf 828753600833699860) (lf 53332555800657) (lf 53332555800657)) (lf 3195157)) (node (node (lf 15100780689) (lf 954848888681562140) (lf 15100780689) (lf 15100780689)) (node (lf 14295867587) (lf 15704342614) (lf 14295867587) (lf 14295867587)) (node (lf 131407143297191) (lf 7969786164642314584102) (lf 131407143297191) (lf 131407143297191)) (lf 3227975))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 15704342568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 1103490771497566246) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 1187981) (lf 12886040640) (lf 1187981) (lf 1187981)) (node (lf 417811) (lf 116560715481146) (lf 417811) (lf 417811)) (node (lf 14967087259) (lf 6272559594774731063308) (lf 14967087259) (lf 14967087259)) (lf 14093884496544365527102)) (node (node (lf 10537361555) (lf 17046790270) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719620923834398) (lf 125358016593996) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6913040483) (lf 8560081966206000955414) (lf 6913040483) (lf 6913040483)) (lf 3440925)) (node (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 126459138850916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 972878685991010346) (lf 16712016101) (lf 16712016101)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 1008900880973791272) (lf 125355399856260) (lf 125355399856260)) (node (lf 1908873) (lf 1103473177297993736) (lf 1908873) (lf 1908873)) (node (lf 1071986469458690250) (lf 972881985465417790) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 954857684774584364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432081) (lf 134704671424600) (lf 14027432081) (lf 14027432081)) (lf 8121147495)) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 139650460008506) (lf 12819161239) (lf 12819161239)) (node (lf 1843421) (lf 7969732107153134878732) (lf 1843421) (lf 1843421)) (lf 3195139)) (node (node (lf 14832345229) (lf 8486276978811053899804) (lf 14832345229) (lf 14832345229)) (node (lf 21475369008) (lf 9371954912317672259668) (lf 21475369008) (lf 21475369008)) (node (lf 1603340847951945764) (lf 972878684917268506) (lf 1603340847951945764) (lf 1603340847951945764)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 954875276826345512) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772246211) (lf 1103492968776024076) (lf 15772246211) (lf 15772246211)) (node (lf 15906676909) (lf 1044949475108126800) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 837764092583575563) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 125355869110316) (lf 11879702699) (lf 11879702699)) (node (lf 1531274456747122708) (lf 1044953869060997208) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 9445854497302812360920)) (node (node (lf 10256777031044682629126) (lf 136348770959446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909018) (lf 8634085138372831739968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393488019486) (lf 909828289194442764) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178765)) (node (node (lf 14966579351) (lf 8633941003393546321948) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 1035951066443415638) (lf 1630403) (lf 1630403)) (node (lf 108203214755541699262988326) (lf 8191147092427720228900) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244351))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 704552) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132620) (lf 1103478676735262756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983758) (lf 8560289158177139441734) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1433759) (lf 102263910219834) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 9150449853951027707962) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1549291054346977364) (lf 8560081958509419560968) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2007277)) (node (node (lf 1777801) (lf 15435874315) (lf 1777801) (lf 1777801)) (node (lf 12685107373) (lf 9150539935839179931724) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401323098192) (lf 8191246162823429537812) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211543)) (node (node (lf 1843393) (lf 8634031075386093895708) (lf 1843393) (lf 1843393)) (node (lf 1876173) (lf 8486529217773582450784) (lf 1876173) (lf 1876173)) (node (lf 9076843046387410583718) (lf 909828290939273254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162443))) (node (node (node (lf 1188972292462395396) (lf 9060024331) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 24741897609229) (lf 17046683688) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1103512761730449446) (lf 13893198023) (lf 13893198023)) (lf 2023669)) (node (node (lf 11879456905) (lf 1026932871938015243) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1026922976333447226) (lf 12550824099) (lf 12550824099)) (node (lf 14967005387) (lf 7305577262904345001996) (lf 14967005387) (lf 14967005387)) (lf 141304358756543)) (node (node (lf 6862900449933387776138) (lf 864776894657396764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 126457528238156) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772459235) (lf 936849887629803542) (lf 15772459235) (lf 15772459235)) (lf 3309861)) (node (node (lf 12013887651) (lf 9371954881531346681884) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 136354743648356) (lf 15503777987) (lf 15503777987)) (node (lf 61030076801099) (lf 7969903260431649685546) (lf 61030076801099) (lf 61030076801099)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 56627600613411) (lf 1144008871808172072) (lf 56627600613411) (lf 56627600613411)) (node (lf 1044953874766020744) (lf 1103492968507588616) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1071985919098699946) (lf 936857586492899398) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293049477) (lf 116553870016523) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 116559775957036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1103509464806129726) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 1946329093) (lf 1144030862645379156) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974287270038) (lf 112163071557696) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101305045) (lf 828755799320117260) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 4228112411) (lf 7527109337371195686940) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 9150611997831264501844) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 8560262112390119358490) (lf 15906676901) (lf 15906676901)) (lf 3326257))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 1117004865827602472) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 1103473178103300116) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324327) (lf 1071975470918910040) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 828744803935240200) (lf 52232775720983) (lf 52232775720983)) (lf 9445854496202495295672)) (node (node (lf 1237139) (lf 15033491552) (lf 1237139) (lf 1237139)) (node (lf 105016045559963) (lf 126456722931776) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862863) (lf 7453376395475658784780) (lf 140202833862863) (lf 140202833862863)) (lf 3326221)) (node (node (lf 15100797085) (lf 918820091662532636) (lf 15100797085) (lf 15100797085)) (node (lf 13624729795) (lf 1053967664244621398) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 936849888569327652) (lf 131407277777063) (lf 131407277777063)) (lf 3375425))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 15033172008) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 1103490771363348516) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 8560262142076933308496) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 8412634134196832010298) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711885013) (lf 999900281473581064) (lf 16711885013) (lf 16711885013)) (lf 1941693)) (node (node (lf 1269787) (lf 15704342539) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 13690912844) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 8781587009179482718228) (lf 141302345490641) (lf 141302345490641)) (lf 3326231)) (node (node (lf 2617548835) (lf 1008892084881113116) (lf 2617548835) (lf 2617548835)) (node (lf 1876101) (lf 9371972933313251541088) (lf 1876101) (lf 1876101)) (node (lf 57731273498665) (lf 1044936279760633894) (lf 57731273498665) (lf 57731273498665)) (lf 3391821))) (node (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 102266124582956) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 134702523875376) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 14027202705) (lf 13691347020) (lf 14027202705) (lf 14027202705)) (node (lf 169328146415636) (lf 8486511182484352008250) (lf 169328146415636) (lf 169328146415636)) (node (lf 122060556353738) (lf 8191020978444014092300) (lf 122060556353738) (lf 122060556353738)) (lf 1153061708850118878)) (node (node (lf 1279072873654468620) (lf 1008892084880736284) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200686117023) (lf 136353133035596) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 8560181045397803286550) (lf 15504007363) (lf 15504007363)) (lf 3260711)) (node (node (lf 2751766563) (lf 9371972895929856196636) (lf 2751766563) (lf 2751766563)) (node (lf 1777863) (lf 136354877866086) (lf 1777863) (lf 1777863)) (node (lf 109412288176133265261609002) (lf 909828291610361904) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 6778363941) (lf 9371999917527620468764) (lf 6778363941) (lf 6778363941)) (node (lf 14564253833) (lf 9372063010803357253738) (lf 14564253833) (lf 14564253833)) (node (lf 131407546245323) (lf 1071957878195994672) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1269899) (lf 85770967367708) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8633941012189639344172) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 1103500667773452336) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1728691)) (node (node (lf 10134659219) (lf 116557292945492) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 125356808634426) (lf 12819308695) (lf 12819308695)) (node (lf 1810525) (lf 8559964867118130970636) (lf 1810525) (lf 1810525)) (lf 17249067233)) (node (node (lf 86322065875085) (lf 1144000075715117084) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 14227783764) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 8560289131788860375062) (lf 1876069) (lf 1876069)) (lf 3195179))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 12482723880) (lf 11745419427) (lf 11745419427)) (node (lf 12175328513094792527882) (lf 666609718919331852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315693645) (lf 936859785516154954) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 128652189450280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 11543429164) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 1103512763877933126) (lf 1728707) (lf 1728707)) (lf 2089207)) (node (node (lf 117108525670547) (lf 125351037157387) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 8634031095177303195712) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 7010555458514021908492) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 1302683) (lf 8633913981795782049820) (lf 1302683) (lf 1302683)) (node (lf 12953526449) (lf 128657088397396) (lf 12953526449) (lf 12953526449)) (node (lf 61029942616103) (lf 828755800930730020) (lf 61029942616103) (lf 61029942616103)) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1053958868151468072) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 1103478675795738646) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485287) (lf 8560199081786545356862) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695889) (lf 1144008871808172043) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 139649520484396) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 8560027915313891016712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007709)) (node (node (lf 1777815) (lf 15301927012) (lf 1777815) (lf 1777815)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 8191029990041315360788) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 1581213) (lf 112160655638556) (lf 1581213) (lf 1581213)) (node (lf 1679555) (lf 15435874390) (lf 1679555) (lf 1679555)) (node (lf 127008828350631) (lf 8191246171619522560036) (lf 127008828350631) (lf 127008828350631)) (lf 3547567))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 1117018059967332392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 1103512761596231716) (lf 6375989319) (lf 6375989319)) (lf 1007715)) (node (node (lf 5435957257) (lf 105562176667712) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8412670162993851039802) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 5682263784414951669772) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529118)) (node (node (lf 102815008792731) (lf 16644137080) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 123158993305676) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821457) (lf 828753600967917590) (lf 17248821457) (lf 17248821457)) (lf 3326235)) (node (node (lf 11208532131) (lf 1116978477548617756) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964814980) (lf 9371999954911015813216) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 136904835916005) (lf 7969786166841337839658) (lf 136904835916005) (lf 136904835916005)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 864785690750451752) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712265) (lf 1103464381204840456) (lf 1712265) (lf 1712265)) (node (lf 131407411962027) (lf 8560262124484747264048) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 1053928083772227612) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 134703463465030) (lf 123709085573325) (lf 123709085573325)) (lf 2007253)) (node (node (lf 10403111059) (lf 1026937269984591883) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 9150639005135377612858) (lf 12819259559) (lf 12819259559)) (node (lf 6241820749) (lf 7010456379322219577356) (lf 6241820749) (lf 6241820749)) (lf 17248821441)) (node (node (lf 12684861589) (lf 774704903586414620) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 8634085149367948017748) (lf 1581121) (lf 1581121)) (node (lf 13134568226422340206628) (lf 7453250302382673575962) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457325))) (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1026926274868150312) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772262603) (lf 792710508485935116) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 1071967774337515594) (lf 15906726093) (lf 15906726093))) (node (node (lf 647185) (lf 136348502523944) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 8634085127377715462188) (lf 4228243495) (lf 4228243495)) (node (lf 1531274456747122770) (lf 1103512764146368586) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 206716307161192)) (node (node (lf 954848892909928580) (lf 704523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 12885606464) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 8560081960708442816524) (lf 53332690001951) (lf 53332690001951)) (lf 3260681)) (node (node (lf 12819095707) (lf 7822284264148849655836) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 139652204838996) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 828759099465662500) (lf 61029808136231) (lf 61029808136231)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 123151745466408) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 1103509462390210586) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 8560226107782356140102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 954865384912748602) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 864793388808405050) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 8560036922513145774088) (lf 66526426882133) (lf 66526426882133)) (lf 2105581)) (node (node (lf 1515669) (lf 1144039658738401380) (lf 1515669) (lf 1515669)) (node (lf 846779546229620890) (lf 8486457149184428113996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517712) (lf 1071957876316946452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227925)) (node (node (lf 15101075613) (lf 8265096193911231774748) (lf 15101075613) (lf 15101075613)) (node (lf 15369609411) (lf 1144042956669141078) (lf 15369609411) (lf 15369609411)) (node (lf 135805189808295) (lf 8560081975002093977638) (lf 135805189808295) (lf 135805189808295)) (lf 3260743))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 1117021358502264872) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103492970520854566) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 11879456909) (lf 1144019867529101376) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 9150539925943575281722) (lf 1532083) (lf 1532083)) (node (lf 14832787659) (lf 6493920523659648335884) (lf 14832787659) (lf 14832787659)) (lf 141304358953199)) (node (node (lf 12550643867) (lf 1144050653854679160) (lf 12550643867) (lf 12550643867)) (node (lf 11732696719070832476190) (lf 9150611993433217990732) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181475939) (lf 8781442895090918227990) (lf 7181475939) (lf 7181475939)) (lf 3473693)) (node (node (lf 11476983971) (lf 8634085118581622439964) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504384708614) (lf 128658162139236) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355080093924) (lf 999900283755282474) (lf 136355080093924) (lf 136355080093924)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1026915279751708712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143185) (lf 1103478674856214536) (lf 15638143185) (lf 15638143185)) (node (lf 1071986469458690218) (lf 999903583229689918) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 95118293082253) (lf 1144000076319801372) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 8265096202707324796972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 118759604838488) (lf 123709085556881) (lf 123709085556881)) (lf 8121147479)) (node (node (lf 7748434236364146507923) (lf 14228217940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 9372062984415078187066) (lf 16577454247) (lf 16577454247)) (node (lf 1810645) (lf 8560027917512914272268) (lf 1810645) (lf 1810645)) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 8633850931400998748188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 8486529211176512684116) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676963) (lf 999900282681540634) (lf 15906676963) (lf 15906676963)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 1008918473160097832) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 1103500665357533196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 1071971072872398928) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 918828887084204043) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 1103509466953613406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445854497302812360888)) (node (node (lf 1252047976952643590) (lf 139647037456470) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11585104751532957843482) (lf 123158187999296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 936849886958714892) (lf 15101321423) (lf 15101321423)) (lf 3195149)) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 15033172054) (lf 1663171) (lf 1663171)) (node (lf 128108608643271) (lf 8560081973902582349860) (lf 128108608643271) (lf 128108608643271)) (lf 3277119))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 136347495612456) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 792723702625468452) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983726) (lf 8781695123058330501190) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1695903) (lf 1008908580172857402) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 9371810782835944980538) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248956297302) (lf 891813890416492552) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2007261)) (node (node (lf 1777849) (lf 1117019160485757030) (lf 1777849) (lf 1777849)) (node (lf 12685107357) (lf 9371900864724097204300) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212113) (lf 8560181044298291658772) (lf 123710025212113) (lf 123710025212113)) (lf 3227927)) (node (node (lf 15101075601) (lf 116558702215196) (lf 15101075601) (lf 15101075601)) (node (lf 1679493) (lf 8634103170363527299168) (lf 1679493) (lf 1679493)) (node (lf 9076870067985174806694) (lf 936849888703545382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211))) (node (node (node (lf 1188972292932182022) (lf 102263641554955) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 59926403964965) (lf 1144050653250650152) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 1103478677137915946) (lf 14966972619) (lf 14966972619)) (lf 2007267)) (node (node (lf 14026940553) (lf 13690830855) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 1053944574500323386) (lf 12550824083) (lf 12550824083)) (node (lf 14967005339) (lf 7453151215494289850380) (lf 14967005339) (lf 14967005339)) (lf 140204310388959)) (node (node (lf 1286173) (lf 918820090991149084) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 128656551526476) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789635) (lf 972878684648833046) (lf 15369789635) (lf 15369789635)) (lf 3162407)) (node (node (lf 15235113123) (lf 8486529180390187106332) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 139653278580836) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801067) (lf 8560199070791429079082) (lf 61030076801067) (lf 61030076801067)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 864793387331960872) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 1103500665089097736) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 972886383511928902) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 9060401192) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1103492972668338246) (lf 5839167571) (lf 5839167571)) (lf 17114800375)) (node (node (lf 5704491029) (lf 1144030862041055243) (lf 5704491029) (lf 5704491029)) (node (lf 1107986675349635222) (lf 9371864829330008408128) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101305037) (lf 7010528436916257636364) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 6375596059) (lf 7822257242551085383708) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 9371972926716181774420) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229092) (lf 6494001601647080685604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 1144026463994478632) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 1103478675661520916) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1044957171689521246) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 11543085067) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 128654404042796) (lf 12819226795) (lf 12819226795)) (node (lf 65426915254343) (lf 6125057697579801018376) (lf 65426915254343) (lf 65426915254343)) (lf 1040507)) (node (node (lf 1302679) (lf 15033171979) (lf 1302679) (lf 1302679)) (node (lf 103916399648939) (lf 128655746220096) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862815) (lf 8560181039900245147660) (lf 140202833862815) (lf 140202833862815)) (lf 3162383)) (node (node (lf 1581215) (lf 8265060165114212745244) (lf 1581215) (lf 1581215)) (node (lf 14161600707) (lf 15301640278) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 972878685588357156) (lf 135805324288167) (lf 135805324288167)) (lf 3408193))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 1117015860944044072) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 1103492970386636836) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 8560289168072744091736) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 12482723851) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 112162668904506) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777877) (lf 1044936277747367944) (lf 1777877) (lf 1777877)) (lf 1810621)) (node (node (lf 85231410240267290920763402) (lf 15704612970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787617948) (lf 1144026463994560588) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101321425) (lf 8191327227616722354196) (lf 15101321425) (lf 15101321425)) (lf 3162395)) (node (node (lf 2885984291) (lf 1026906483659030556) (lf 2885984291) (lf 2885984291)) (node (lf 15369674957) (lf 8634112177562782056544) (lf 15369674957) (lf 15369674957)) (node (lf 66527500754985) (lf 1071957877524906022) (lf 66527500754985) (lf 66527500754985)) (lf 3457357))) (node (node (node (lf 221195) (lf 837755301658050588) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 9371783753541599313964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1103486374122078256) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 1204243) (lf 1117004866834595916) (lf 1204243) (lf 1204243)) (node (lf 20669825044) (lf 123157785346106) (lf 20669825044) (lf 20669825044)) (node (lf 122060556353690) (lf 8559955859918876213260) (lf 122060556353690) (lf 122060556353690)) (lf 1153061708850118846)) (node (node (lf 10478164980977407000588) (lf 1026906483658653724) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325103) (lf 139651667968076) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 8560199059796312801302) (lf 15504007331) (lf 15504007331)) (lf 3309863)) (node (node (lf 3020234789) (lf 8634112140179386712092) (lf 3020234789) (lf 3020234789)) (node (lf 1908935) (lf 139653412798566) (lf 1908935) (lf 1908935)) (node (lf 109412288176133265261412394) (lf 936849889374634032) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p31529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c25b460981121822052c0850149028e04280a28d6f1a2c35b46bb8d161aea35cc68b0d7105d604381749f671c1c3704fb1858e3c7a7d7c6330dc13eb62c080389f571e943c7c83b0f1d3ea631b829482670674030813287f301ac1fc4fa7835a15123dcc8070f713e9636886df07591f6e3dd87da8ebf21543af4fa380fa038413c804501213e8614d80ef05c53e7e01a83e69f3b021c0d88f889f37042401c4f99840a39d27cbc2b705bd3e560d480da9f2700dc1f34f9183ce08527c7c13d022d39e60f382128f0f1e1c1284745811239e205ec74501793e360a483229f1703f423780da9f1303f47c3c47101b51dde3bb80949f0b0aec171471d80ba02f402e871c9d9b09bc169473f817a3b3439f4f5381fe3d4a7c1c7c90e511c7e02e80830e3e3d927c0c3b11eb13b8e1548ee29eff10e424d4f7d8f961f5e42b87d69ef7022415a80da9ef30174039c0bd0e7e21543948073000e3d3a7aec05d1eb93dde02e807100120faa7bac0ef1ee13dce5358a6d0c7a29d27b8c069056e036a7b7c0c701b20b7a7b6c03d01293dae191814506353da606382e29ecf1cb43c44f5581ca11847aa4f6588b201741d883ec9ec701741f64f61858e196a7afc2c10cb53d7600480708e931d2405e4f5b8186035416f4f598bf2109a7abc72d0fcd3d5612087cd80ba1f327a9c4c502753d4639f80bc9e9f3b94110483f90ba20fc3394f4d80ba08c4020806e9e0f1cb43cc47658eca01da777c19901860354372836d071e0b8a3bfc05d1e0e201c3bf821f0026001c7774f0780ba1cc43ad8f069e971b941b647b7906a1eda77ac019017a3bd438a478b900e1e2a7a4c7e309153d1e0f482988fa71eec3e94f4587360b8a3bbc77701793d0e0f4820e8e831d0405e4567817a122c2b3873e9e833cac1ca4f3f80ba037c04880711e7b1cb439c4133820a04ca125c32f04953cee15c838c9e6303547984f398102092a79bc2cf07293cd61b383909e6721ac3d6c85d0f593cc606182e29e5f03e41714f2d8fda1eec39e4743810a03bc14787429e57212c3e04f298d5e3c9e365884910ba216a3c1c83b0f05203e40785509e4b1a4c357484b909a212a3a3c74701791fbe42e87ee9d870ba417d47ab9d861eaa375c69b0a5a1baa791c2e905f1219e43488671da53c86082813a9e3f11cc06d4f1b85d23c6a3c3c0bd1dea1e1a3c2c8550f093c760f085af04491dee422877a8e5b21143964eff80be04ca09dc05f017a3bfc09d4f1b85f23afc19a4f1990d21eaa78bc2f91e2b3b4435747978f0e1e5c169473790ae1cda770cee105a53c4e39386ea9e171c9c769474380a2028a38cc0bd0e861c643bd82229dfb215c3c349f780c23c2a3bbc73f10aa1cd2391c995040e27da024c0470092065a38fc7d3017a1c8c3a447138eee1dfc389871f0e521f4477e4f118e8602f23e6c0bd0e7e1d0c38987190e521f3477ecefd00e53c3e05e83ed0e863c3642287cc9e1707841104f09876213141f94f0780de0014099479790ae1e5a782c08b1e0711b406d4f018e3a02f23abc8450ead3bfe3ab88450e851c7638e87448f371c7c3cd4efd80120fb23a9c8550ea53b7e0378765817a3b7c3944759906a1d9238ec71d0eb204ca77dc061017a1d0c38c877b043d3bae77587769df3066c0994ef790aa1dda3b0c8570ec11f2642a87c89deb215c3a04ef3873a0e32778c759106a1df2777c13300de3bb63a98eeb90aa1ca23a6c8570e99086604482189dd31c7c3bf4ee790d620a642e88289dcb1dfc05e871f0e8d086615f82688423084401082189dc7078410f4ee1817a1e5476fc8550e7d2aae34b8aaa9dbb1a4c3748edb9cd21ab276cc023006e083a393c8670e4e216642c86ca9cd71a4c7354ed781ae0e3275fcebf0f553b560f881f30d113b4e3498ec09d733ae43d54ed190921e8642e87a08e4b212c39287c107213b3e16483909d9b1c4c765c7e309113b2606c85449d8f1a8c345870d064e1ae2762ce9100713b0e39387bc8a9f153c3f7885d10193b0635f86ea8f471e8c1c987250f813afe434879e9d7b0bec749c6cb1d261e8a420c8410ce51fc642687f09d771a7c37f4eb990d2211a3fbc8690fed3ade1a5834d05ea099a758ceb10d113ad63b68eb3909a1e8a758c033006a1612757c1f70582099a756c35b0dc13aae15f82649d530af4133480f909621344074ea78e0a1ada752c1eb03d20d3a751c34b069e02240f482bf04cd3a861aa834e9d3f1c2474ec3590dc1000600480050002116c26083eb026a3a6e3e78e99906a1d6274bc0cd01a600e274ac6cb10323a4e426885e9d2307ac0f686889abf11fc06d4d558a3e11526a3cd5f1a8e13046aa4e8f8d421aea746c035025d200642a88009d17030406781d88d7b1a2c35e4e898d161a7c35c4e8785c63a1606a81d89d070e9c171456790aa1f8a2b1c2bb0cb915762b385630dc1155e2ae85570dc13a06365839110b621743df4e7f8c6e19e473ec52706ba1b8273dc5270dc118263048e79858209a273bc1ef04c939d6357858f1ce7212440bc85d102d39c61408e6f8d961e3c41d8860893319e431b851f0dc11246248849901b539b634986bf0baa175c2ec863b1cd71abc3748e69908e399e4348866894b12945c884cf176d129626884d3170d128e25184a5007139963588e638cca0be2730c62514d9) (ReplayFast.packedGroup 6 0x428e02c8038a1431c1c37e509f8afa42763548688a1370a840ef82710499426623485a507d9425e2fe909586c2091c1a442e581de029a16ec2e5018a0b72849ceb30f8142461b882ef0691423e2b6858ea11b127c26684b0a113127c844508b902221ba844c4cd0dd612c43f8886ca10f1c343705085821205d2841c47f0cb942063f9885ea0ff145c25084b6a0fb1884819507b8cde1632336c7ef102e163433684aea0f3143c222507786ce0cda83ac519014241ce0b78196a0e31c3c2b4506f908620b430047af8f5e3acc761506d84b63a82835c52909fd417e267905f096141a62ba8614a0cf146421784fca0cb146c83050638ee2217a830c16f09fd417e3f988510d6141763f884b0a0b71a4c3585059857e0e327d7c5190d1a3eba2bbc5790aee00e2817c50d205d415e26984aea0ab128427e505386aa1b82828cf2b072506f60e681bd01b5413e09584b682ff047c0bf504d8f260a0a825c4cf206141264168842a08f0d841c950459e321da2821c25b0c2d41063b68773109640fe365865f0d6140f642c82e91e320ce281dcf270d5940e612d8348a06f0ba419c503583d2099a819c083010240aa818cf270d6140be03f807d02f940b642586b0a05715bc300502980c21f447868ee91e22003c1105027810a03b406d5025803e083a811c5190a05408602980a4a03f015410a501d8e6e1f2a80dc24120330ec480bc3ed202b3e0c0375013835a03ec7c3485d80be131442e8e9b026940463468214a01f15ec30a500d808e0292805c5a50c8140260d08efea00f166c1f384110a2e12da7edc62d1fb540160ba811509f9400e020806e9f5b160c7d645c988e215122e1c5c30b921a223c3c5250dc10f061e083bf0d11157604082ab065e1e1a229ceeb044104ce0998ef1043d0e960ca845307560e9437044538326157417182e501b2028424d42918522114a800c2b901f20e7416d4f4d83ba3eec7a64fff81fa0b8a7fec0670366036a1d1c3a30dc13fee79e80929ff31fb42454ff78c5e186a7fac38d1fd70d5c7f54efb855207840408efa9fe70aec16f4f9580ce3e527f8c2b91e5d3fbe1568f109fdb148c370415f865e0aac3af878502be004c128415f865e06740af4feb85de0d3a7f4c39b05720b8a1bac37501b5357e0db8d5e9fcf197432d8fe58af6186a7f1c63105353ec60d980671f613f6623f8fd89fc3005c1f54fdf88f60fe27eec2a30b4e19026afc2c71abd3f6e2ba861a9fb31bec7e54fd785d20cca7eac5bb07f13f4e09a8fd19de2089238dc1351d321c6a7e7c8130e921ca43e9806f00120faa7e6c4c502693f2e163865c9f933a941074fc782ee04ba7e2c8070c853f0e1da83f89e271dec7894fc18f360b527dfc5a107f13ef674882169d1303947444fbb8e523bdc10f445388a6029a7dcc63105293ede163829788fa036a149c2970dba0a4a379c2c70de60e327c5c6fb0a893e0631786e09edb3a542c94f099e1201c27b1c7531f693d6604887391eab1cb40374f518f1609327a7c63105313cfe7b3806e9e3b1b2c78dc7c507250eee1dd83b90d113c4e0cf845d1e213c2e0cf88129e133bb47da4e8988be12223cbc7051d110c86150827103be1e5c126431986321a04190477780fa1dda76ec0611e9d1c6603087189d1b1afc7894e8780ae3a32735c0e9091121a60418f548e3f118438f471380c61c4a125c081049521960418f5890c7020c7c0486180c63c7242ec4631e11216e35f8f0a90af01f479f48558d7e39aa426c0f91d0d21160358f8a9083116c7b1483b80fa3db241cc6c31e3520de35f8edc80df0174037407580ba01d2038c05d00e101de02e80768c071b0430145ff8d8217fa300c6c10c0117f636085fc8bf71b042fd415f80fe057a10fc061043d025603e8094849b0204126416180fe05820b1c07f02c50fbe03183ee87db018c1f6409180fa0242211c08308450fae03183ea87e7018c1f943f180c60fc2112c06104490886030822084470184111413580be04d209bc05f026d04e602f81388843020c210442581061092049c07d012509460408250884f020c21346e78d7e1b9a199c6c306650ce63618338866f1b0c19b43358d860cd2374c6bf0dd11bb635f86ec849f02041274835909a210240cc84d103120c642e885a8fbb21743ee478d90ba1e323b5c85d0ed51c5e42287169047211441147fb908a1fea3a7c8450e9d204e42a8f508fab215441847c790aa1f523e2c7c70f891ece3e387b28f531f1c3d447938f8e1e4a3b9c7c70ee5204640988108fe7204c3f947e190261f823b8c8130ee120b641d882c904320ec41047df90761f7a40dc83b10351c864348720904f21a441347bb8f7620e2404c7bb10111ffe3dd87fe8fdb1eec3f64807900e20da412c80710491dd64038774900b20d440247fd906a1ff238ac8570e291b2e43286ca90bf218c365485b90b61b2a421c8610d9520f642f86ca8ce7210c3394721907a19ca00cc72100311c6e38d80188e2f1c5c00c47158e2a0062771c0611dc53ed60828ef980be3be2375c6bf0dd53abe0448eae9d5302247544eab81123aaa753c68b1d4d3a3e3458e8e8153021405440a7810a029a2cfc68d0b3d10de0458436845b01a4116426d811209b2132c08904c9099e044826684d302241344e77811239da135c08904d51ad634586b4896f)) (q (ReplayFast.packedGroup 6 0x448e1959122a11b1424846429181e20a4241dc0df107547f638491fca0d318b483451d98b724762757c60f1d5d3aee3828eba9cef0af473b5033a40e485c053482fa06618b44a4882f00fa020c30f80810c6222fc10382830f2248663f08444a0c30edc21b426b886e00dc1e1906104d5485e0108023242b099c909c0d9086d48462d78712a41f05bc280520d82de482e27f8687069d482603f8081206d481e06280c704ce00dc21b5033a0662572824c47f0582036a819d0330d82187c45f884300fa02043c7828303fe22aa819c6c10c3e18d44a49049206548163408348a407081c141520182320bfa826c16f23bd20be417863311f520be4a4861f00fa020490088fb0c5e257445f9033040e413441752018c6e23ea8ffc2ef063547f61bc9154a3f700cc00f8214a3f315d4316859ea3ef039438951f58d0e0c7a80bc4790582184432c4713a02e1c4a8a6c1e1229947ce3838700a3e3015409751ef9c5a390c2fc8df0a3db47b45f7862716ed47b6311862116d947ae28e84b698031a7434b869b180147a635485730ba1479e07a82e2a3cb0d3c1438ea2932700f44c9500d81d640328f1c2870b3647860f48212a3bf128427f51dd8d120eec7acc57f00713b6e3498edb0dcd3aa60f78ea89327037c7ac46578cae07fc10289928caf25c4103897e8cab195406c8656a3b7096c14a51d98cfa19dc3418ed523af0adc116456781d2159a051c05301454506313858c92431a542b691410d5d242e490890b09a2241a490c4d3099e24828eac6271ce9474e0c280a4a3a31b9c8e7ce690d61473639286b2a3971cd43e38420a3931fbc25751c7865224ca8e2ce411c5617e46f751c380ce056a7e6c1a31f9947061b083188327064c37051bf8a3211528dec44d014946ee39b8090a3733a6409c51b784f202528dac53510121d721d4d17507470ea41d151b383ba087a8d8c7a905fd46be34b86b0a35b1abc76882faa357444c2ca49f7855227da7a6c2311e9946a64338f24a34f09e477051a582de0bbc1a551a3846236f28d0c66505f5078e0f281e30e41467e371854499ab15cc2cf4ccf99aa333a8cec2af0efd466e3d082fea3331acc2b786212281465e34986e6a32b10bc30a519387621082790c19b1e414646424918f8f420be28c6c2051e45462e40b9189840e18a42ca51878fde20348c2c5090aa1405e00b8007202d3a9e34f8ea6a03b407404951838c6a3a7a893c6a3064e449a8c0c6350dc145fe24f84ae99a708bc1188cd2a2fb444c17c4f079e0e0b4a8bdc32909d245ec71c806b1c42019c6bc84c1125945ee06980cf22f61c142a2517b81a6033c35c869f0a8945e671085af1c8145de1c887c510e133561178cd4a2eb034406082e2a2e7146c3705171893e153e2a784aea2df08d41188daea2db01ac034916b8ae617528b4c2351bf5459e034806706f20c6287ec6d921f93dde39787cf1eed459630886130ba1458e1518edc8e271c4c11051618d061a1c0fc515f85de45761aa834aa2b7077415882209eab121c7aa87e6a2b319242bd85d0a2af040c0bc8160a2ab1a9c37f4e7b86ae39ea8a9c19b020a04d28a8c05f03461d1a8a7c0ed030a028a1e2c3c50d1145361548224a297068409a5149a0a21aca8a3c6890c1b11e430683c5086d451638386950d2e1a444968931178e14e438086fd07120e2c32881d301b542461a99090a28701a4116802f01b5450642488170b193a763878e9ca27f19bc17e513d8ade1632884c6630cca442287fc6a706f243fa89dc1ab215d44e634986aca113142484451378fc2207289ac57504aa185a899c35d0c6e028414c513187960f7401c4f9f803e3e7a897c62904020b3c142512d89b641fa895c05301513f9604580891fc944a66e48dd50bf2377a893c70d0d6d449641e8eb305f1448e38684e10d71114e229806e89cf139c35c512185be0eb2858d0b10aa119ce339911f8fe612ba88ec50f2061446e2938454a23318ec374510b8a2a442a88bc085003a0224017821505354456042808905320a4c31a90f6a227206c3d251118232065a693c27504e2349a749ce931e45443e4248db18f423c8a689cd1304e636c2886c56f0b1d442e04580870a721402881c08b010e145c88151098962441e17d91058f521fd2881c4a10a05440600e802f041d43fe3848700a1fb404414d50fb9086206c2c650f98532032c05f82e2a033118480c50f7803a00bc10a50f5a09217f2879c6c3106143c62f088aca1df0ba475e50ed807a01c479e883aa1d7032c05f82dea0bb417441e50e9a10212ba873c2bd03de08b2872c2b721b1438e02980a6a1c31e84418827d05fd437e0fa81f70d11437634481f7069d436e04082a10e8d43660f3822ca1af151486ac0c30935434e23083b107e643467be8426a19f09046ee50cd835e0d140ba50cb8d321ba2864c0f9218f06ac06d444b88961b82862c0f9218706b406d50c1856a0b7a85fc2b5050e42f60f4826486631b0c198883e9ccb0e4c3df87c10f42212c732486790ce211a739ce730d5d42ee85780db010e0d3a85cc03d04e6215a00cc7db003142de07d80ed19f1405622d901507e142d62fc8320a16700f421f80929eaf3d5c24450b19022217a857c089057e036a856c62f0c2d42ae080810519cd15662ac819503b142a638a872aa14f0164852c59b0429) (ReplayFast.packedGroup 6 0x4c063128ab0a5d703540db8eb69db714b42688edaa58f3a4410744458d460bbc1ab8444a4bb05bc8c350338a36065c8198429204d477604584752223071406d42fd907a210c759878f05fa0a0c0469110a30f0bbc1c1834a96ef0bbc1c1834892b713a4747433d867a112c4ad8be5174e2ddc382929c92b7112c19e8be5174e301492e895aa28f20c4615c7bf07292dde2848a052572300a4adcbcd0fc313348c3444b8a364834963826a888b0d247549300867b1a3c250851709fe11145f283d90fc2300c382922b228e0cf422547e1a5d6145c82692a9076e4c44250868f0116107c5f78abf12b6081c4908bf90d4a47741f0805900a61f845bb808f1855477601c82f523b9451e382869f24564a941a19146a57f42441b892bea5d741345024b7b84f20bfa222d04d083e0f649888be507a64c4c3f086bf16f6111450347e1a6264c4442f87e116ee2afc9758a04a62b2ddc3158abea627143428589c4a54b1c14952531197de18a455f530f9e4a4c3673a88490cde463a985c66522f94c26561862917e5164e3378592a4030464270907ea26f480483f47df90be1dc40bd444595862fcc0478207088a44dc3ef866710854c1e3b687731d664c16365866b05f54c0e286817aa6030ca48ff52ff840e081450a513f9d6644fa97ec6a90afe1a2297dc207040a286a97ccea906914bc6341867f25e14bde1a7834b057e099a97acdd7046a3362979c6950d2e2f2a978c2290bad4bbe342834893db142c4f652ed83fe2962975c08f08894ba6177837f06914b9e26f84b696c32d84285850d13814b9608c907ea5c7144c4be4b6196c2144c4f549f5a5c62dac28989f4a5c7142c28689caa5c318f42fd8ee721954b7e34582ef0d461a22392c7250d5d44f617783509ce71884739913ca23f18a4418481da23e2072507c207040a283a96ece952279398e3d48e62a5b7189c87452d98d2a40c296bc63d0d321b9a96ac4cf17714b4e33a86770ba14b460ff8a44a20f441c25a52cf840a2872966c52d0dcd49561a586b106c249544234ecf86c23b3a965d27317154b262968e8ca58f0d5c28c842902de483427f868706960afc13381c5005244ea962c2ef25871aa418f508b8a5a422a960c4fb0d114afe75491fea54b1a7c37e5137888a44dc2c952158d2a4a92054c0510151483628d835724190f161e183c4a36346c43654bb3899e134c5d945fb8ae218f42fd426ba42a485c8198ea904d60d5c0b784311d2e13fc0cb81f50cfe05040a7831ea57b19e437052bb86a60bbc1b8834aa42b00cc01a9214a433486442f52b989a64ade08f9266969726fc5a589bb0a16273a5a5c50d0a262d2a4dfc50f0a1214444df52b580a20292959c9d90a262d524d7cb190a2626ba958c4d113994abe2699267a212499a956c6930d2e27a25b7c6230c422dba598c69716614aae08f9109250d4aa6254817309fd4a9e046829ca54b176c35752a3840a291a950c7a70f521fcc365866909654a7e3138920a53b0e0c3538700a537047c910d22109654a665ea84cd1775461e296918721194a5e177909ea52b14b48585293877a11d421b52919da63c6e78d8870a40b481438049dd899e2772947c69b1d194a36360856f0c424a2e74a858ea513487c4a45287a4ae1ac27c7c1251f1d3e6e04584b7076e3e6a816c69320594a16382922aa50725a4940c93d0a5a24b287ec69721f949fe15a826ca4fb0afc93dc1af071949e60ae9036a0af134c82b86b2892b125406d52778d161c2c370527585920e527a0cf410d6149ce2688b80a057188481552718372036a937c11902ba065a82bc8490fde415a931c7090df920fe36085710d2a20fc931526d823e3b4275fcebf1fad49ae36190ee9d730d9c7928eb91fad3b467618ed11e4949a635285d6a47f48fc43652678d62488e42487a10fde488a8c8d1910d65499635f9238a4c7212435751a1906220f44248eb323421aba930c11f05fd420684084b2a4bf012c14e525d940a047c5d3525b8c7a2f8292cc63d1745495e8cd8848a4ab399c375525380b20852928d0930729493e074873e9f3317847cc524d872a3cac3575243893e490a925c0230429417e24f905ea10f1a2c8435249a06e3afc791486790ce1ac2923c5710c7a180a8c2c36715f1422e375908b230949162f585d2a487047c82fc69720bd49063d482faa39f473c375523f90963c9291eca09023e2eb291dc1a701b548e641888491e4948de2d48edaa0df1b048375235864a0c6241cc367107144e635f8831109244e2919c2b505c548c642486aca45f047c25a910505fd48b60f782bd04d948ae34f8700a44f489c502522983d20852913c62113f148963108bd8a43f1b04310921ea44712c4910c67105f540f6361903ca43f15bc837521d8d7e1a4c8184f279e4e1aca90dc95b0c42251a87ec4d120613d560738f54a037118480d500780b2401a2aec19d0ab924862ed89209eef1b5487e4d2781ce3dda689cd271a250b5607482d4a1af11c486b501581ce405242ec1a310b9402e234900a82670abc09951db88be39aa38fc0e70e3d46de31891da808b01148db4163833e058a907c621227915660d68558a1930ae4864507586ae41d2125c2ab04952196232886490c711844314861855a218242bc03d10ad481e28d920ea09b145c82651e380b2478a89ac6312269))) (q (q (ReplayFast.packedGroup 6 0x12c408c90330bf915f65d992728adf112c92d825d85de0972222d30b0b1d097637c825c85fb15f47ac425d85fa111455782070c52097419e8be70d264c3c2f08a5a888b09ac19e856f0c42097417e835702de0d2c1a78361048e111440c86931f32290c2678a4e90334b545ca44458a362064349844490332acc59c82071cc91e4e349886685fb09ac17e458b8dd640b443644458d62212442388291cce40ac769841f0a52140217ec6f90f261114371835702de0e1c1a592f7069e19fc341836106fe0e0401482471d520bf42eb88190a1248743108aa5150e14b4732858b235120662eb8693239e2a522ebc4d109a62a5217ec6930c52081c17e85090bae13442a492911641175e7328b270ade3e6451642fd840e18a428d816f0d261afc1ab82fd107a20c4746866f103221ac294852d0b1e1ba428085db0c7647742eb8bc68f271be43c9459390323acc2c982f8888b05bc222825c94df0e0c3538a628df305bc222c35706961a3c250904d070e1be4222479384ba0cf42258baf0a12134c3c98ac3261249123c9c25d067a2ebc269850906ae05bc1a782470d82188490f841f0bfb481c29490b084bb0bd42258bf505ea2fa412e826b82de4aea12ec2f5067a4b3c2848ac1180e0d5c0b7826b069609741b08ac9106221ac3758aa884d70cf4343838684bb0bd419e8c0715824b3c28486cb0f2605bc1ab834f048e09745a090dd14dd09760b78357069e4bdc010834b06c20bd4560833d180e4b3c284883d0fe2146c604825d04d6029c29481191d1a198c259425d85ea0cf45608357265e05bc1a5834f048e4bdc0148c0903ee3aa41b08ea3038a0e0412e84292046481c2948d5f08f617f4978863d251e2f22975c78d0f7d2b06314862115814b3e17a8baca533112c5ec525b85ea2fd2922c20726790cf61ab925c85eb0cf42258bd9067a0bd45f25111817a201429a4a6385de4be48ff42f582de188419e835705ea0e1c53186830d0e4cbc1a5834f25ee3a8c1b082471d5207140dc825d0852481c294847f08f64bc477385fd17d53b9e92d8bea85eb146c345844b06ae1c1437082f50c711bb610392ce8bfb17f477386eca1bb081c1678280a0df4c44312862115690bf610382fc957704ac27084b68bfb15bc2fe4a638a3605bc1ab83870cfe1a1c97b834f00423aa4053832902820c7a222d0dd25ed0cf6222833d02de112c1ab83870d0e128425392f700420f9a135c51b02de09ac28043878a3605bc1ab90650a064ccc995433d88962aec19e93110c4a2ad219ecabb06ae05bc22283870d0e0d2c1b083d308960cf455c8a9915461424888433d95760f4c225833d0a122e6a19ec44509d20e1c55d835702de1a1c1a58361069e4bdc01483d3038a19fc24e844b25920cf4857832908521aec90385eb0a522fbc360883121d221ac266929925ae2f0a19ec16f06ae0e1c343834f1d52091c997867f0d06146c22580d725d63d7c2809245083e0cf483786c10cde15c417e81ff14c54d4e19486b8a5932e7c5c091118d364b2255dc44b157618849884abb86ae05bc22283870d0e0d2c1a782bf09d219fc28d83d3038a0d8412392f700524cbc0dc90af092a0ca421486bb0d72481c2ec85eb0d9e14a422a808d22222aec96ec50915392aee8be8ac31576462634c8e8ca2fb1b0496e5111840e46241418793103d0e1e0b783572046419421493330a890bd6293835702de4d541c3868705ea408c832834d011614a42a1838522f64442886c20722fa443217ac2f506824d4a9abd09305f50e1e293935506ae4cbc97b834f069600a415f838722214d562a084290a0112562468494852f01ac14b53539d760b041334e698d6239a437453438d4a1bfa99bce672231112e9a1816f06ae112c28d83d505de1a8c97b933700421b3c053814f0d6d4d461828348a69f0ca435d534da656140a9a5d28322f54d0e2f6844a888b0e0c2225089818e151235ec83110d61b9a225c35702de112c9a1918707aa1af2603c6bf0d82301a35ec6bd175a0d5c0b7851b05de0d2c97b83610042029c08c8c0921122f429a1c44b17d1485e23b8436889705bc1ab918708953ade2878b6688970d5c0b7851b07aa1af42258529242e3adc1b0934b262a4d1c42d8bae9d6f0d5c0b79333069a02247648eb6a42f4d0c5b3850f17d62a3c0b7851b06ae1afc42d8361069a0d2c34382e70a06485c75e8119014d4d2e269850924ce0464053934980a6065a225c16f0a36112c28053478a162d4a98fc1e9263d412e34b904aa68b14a438053438d7a2e429a0d3410c56188c54d534196a2189454640a7832e03b4053533f8cc643a299bd3371d46167a84ec68d0ae6427299ed03f0f520be4335866520612a3e99e86230c4a2a3a99ecb650c562aba99dc66b05f14ce65d3862515394cde342857925ed4cd61678390a667032497551c380ca470a012c087004a4ca2998d3250691097601481f904ba036a997c087005e4bda35ec525094241340b7850308ee1af2996c47708f24a92995c4770a894ca61a5834d01124c92993c08701120d32992c2f505ee00e2991c087010a065a990c57903f140fe429903ea63f0ad4133531d85821bfa35ec3df20c10cae270832b0d794c6e6028625158d4c5698a86230c4a2a4284bc5710c7a425c8655319980618945625177a2ee1ba298bc1ff05f1) (ReplayFast.packedGroup 6 0x5740fd8205118a40dc4a7835d0c6a091c1d4829485b71a44358885110224dec35488471cce19f406880c1003600a43c991d106ce18ec6da888d10fe21e496b888f20860b6c43d4db58cfe419446e42db859e07fc16d820f1b6924de3538936a74705bc9cec357069524ae354892aa09f149482753978c2210da941c3610f2548d63d683349017202c0678027246a0dc40e3817490174e5c94180d3019e1a9c2a2867f09fe145c4858507127a48d41b08551101a202c3f78e671da64e7449b523580d2019c91a52838d4e4a0a43bc52502564b9a439c8732412419443b53a192160f4c47983d9253e249219ac2e906694e7e26f939d927a2474846811f038e225a9cdc11f0232241c9ccc4df20fd48de2d79236a393127c284806b00d237847288957239221aa4abc6910dce16bc3548956a72f1a8c4b1539592de14b44994e959d2a45029c9c51109694e4603480670d0a19f418f538f8d860ba43904cd7999616bc66b538d8a1e45fa9c5c84927131fbc8bf538780d601a403386a926d61a14191503986aa40e29b1d04304b64bba821c6312085250e4858919099a250a928c5cd24e1349e22d8d2685ab0a9c16a48198a36206255dc52515750cae386832aa36f0d548db404581c201122acc0ed0ab148ae382922aa057146c8154f218c6a4d8a588c6bf1621139e351870b0652139a777c2b31ddd3c0602f8f00874b03c41d24b7b80fe3c8213dc27b16f543869288ec284f71b1413d90e118552dee418883d0f7e3acc5bd839485b30b6416b80daa4571a7c37e82c724554e1635286530dfd4e0e08f8ec29d6b3ad476151eb89b647aa828d0510d5d4e0621484fca6ff0aec862437d86fa0dec06d537da6ae4cba9bdc50d0aa14de6601862316f94dde9b282dea6eb021c0458502a6e704f418f53718cfe1a0408b402586ae021c04480c901963fd4012536f8b961a229b6c1b707194dae35485d4a0b306ac82c53638af2082c2cf531d821a065a600c03902d64ca25e5cc01179509261248280a4ab0ba49b4420384063c8a6f2c1ff26392c4636186c116212c6e3158625163536a60438089069d347e1b0933497270d9c99a4b6996d22e4c2858b5496d314242878b689a27344c6f28d1f04f236a25b5d255172a143c5b54de781164d8a6d5c1b70695348e2848a4c9a2b34546f38d2d04ea36ca68acd1504e209e46914d159a2a09cc6d5536986ce0cd2815c16d20554d9e2a28500a6cb0ad415d8616a51f15d42cf8059251d40960199024a6c70edc01c5361820204d29afc2bf04d94d762fc824c97e715d45f9535b86c21e8e3d182f8a6b3336c70082351bb14d5651981ff1515052e18d814b06454cce161822c82cb05940d48116a65f0d9c1c9531da66a424c791504d8a364132988ce151c721b9471e504d895205b4826930fa42e140a826c51b209a13fc21b816d1d2d4c2e0b484fea6131aa49398688a5f300fc03852f38c560a128b7c1ff249133466688cc322de3682967c2cf04fd4b260ff8242a53307fc7915291863e0444344528f8aea186c7a1859ea4e70bc4939524580d203448164cd1a48a33425f9cbf30c2d49ce1798038a4e30b141164e698d2639a28e8c69323a1496e6ec8dbf0462336a799c16d0a050cde1b38ec11e660cda92ac5090a162d5a922c23b045e332a91fccdf1c0a08d46ee41278a4a128c01c8127096d2ce62948b38a237028488d520b8d0e0c6a199c367066533466e5916f19a147762909276a39f042c0868688a357071493851a983560e325f8cbf11b9608e4668511d82a2065a86ecce310ae350a826c51b09f940ce194831a91af0d9c46b852d11a1369e8878f2497e718c42ba90330b3e082c02c861b076e369c23c808b06ba1a3428d8bf30dc21c44826851b0aea1a34350864b22da1a2401c810b0226065c27f81ad204d41366d386310aea186c819859f00b2082c28d83b717e611e4045865d01a2035401c816d0a8a13fa6d3c5750c62186c23c808b06ba1a3429086e11b4e082c1069033209a1aa4325916d037941361db847917e61484045865d01a200e40b68f58a06718c42cd8da6a05b019c067838d06312d7e34b8b5ea05712a427f4f998d5e3c949794bcb8d2a2f2a7acc56109fd369e1ae829b052a025c7c24bf388f2022c33f84a9007203448b6865c97e308dc1208cca9793133c88e4bbd86ba15d4318825b0c2e2b240b7851b24160d3416386fb036e3fd259cd23f232d2b2612d909086eb0dcc1ba4ac186ba025c16c8298955f129c21b4aa98d2639ca552cba7099e2f3254ad1ab05f1296e3498a2d8d2e2f4a433c207261d20660b78502889709e44c941cd85de09741ab816f209a0d2c97b834f039a112c29b8029215d1be62b4853d037917f66d38dc50bf236ea2bec6a90ba515be35f86c11755125e2f08a30891f072412e444b86ae059c9994387840229221c2c385263a0d2217ac497091e036a12ec25d2532097417a844b070e2fc42b784d1177915be2b782ef0df115be177838704ba112c5cc8bbd067a2fcc1ab816f06960d84845438785de0cf42b783870df2142412e844b06ae15f45cf8b8102de1a4c92a43878df2112c12e856f0afa0cf41ab816f06960d841c3862515322ae48458aa2870f0d5c0b792f700520d2c1c0837f06c20cf41c3849d069e112c12e856f0afa1b0442f92c90fe6)) (q (ReplayFast.packedGroup 6 0x1a349e153d387fe32029e8c6c9095d4f3e1638616a79b11e47e553cb828e0c729dfc817231f463c3378590a7574efc9d5868b17a14eae26993aaa793039c0728c84a78f3dc42e953c5820204da97fcb9d040a292a976c0711ff33fe43994aada5fe4bb455653c3851e08429e0c66f05f14efe3478b8697171a343478b8b040a290a9decf8304d148c63149230a77707741518220a7733e0c03a53b78a8e126a9dac44d07cd4ea620e93a927671144810501d81c609a421f901ca7631cdc04949fb8d1a1a2c08f89faa75f0ffc61053ad8ada43ea8bec62122f94eae5db81c9023e27929d4c0f101d610729d3c6a906454e96318857b0c2d4e861028da6920f148c483539f8af6191c30b539b8a223af23c3c68f06ba1e1a918c207088919b63369230a72b095c750538b840a11129bfc64723f94d2e31a859ea68b11fc9bf530d8c8e4a926e7c42f240d36ae23f8477201d36960d88daa999f1a9432385d2998f36946678cc69b4b369411a82311b6d36966d2823b1b9d361e0cd819f1b0d4b0601b802f005200841ab93309f1f128417781731f1d219e349862910cd4abe34785170dc14a0e960834ea50318c412d834d06921a1427c861aa4cf11fc7b05237855e088a905c67f241548462349210a46b037c03751f78caa196423f8700a3bf0b0413651c98a2220c28c2cb2f230a2f4a8e3c11f119d45ee8e0917b14e547068e08a650bb629aa8e0c5df0bc22fb28bdcbf50bba2ff2781c0411e05459e1208076a20b0104038508b845a0c3476a5087807a024281bc10502c140b6325825f0c2d3f4686f82649f0f06bc1a290049e0f437c7554f03847601ba779c4c109a93b7e1d8846107d93a2e01e80709ca311b48304de1883e13f26e3c1b102e936d6040807f1a15360e2b985e70b3d359623a83bd07f1351e81483ed17bb004400b8edc96f30aec7b4856292df18943204957876e485a406c62d1019253e2179022929b145429c84fe92872e7c26d8bdc888b250c330844492874c343574937823e1444933493381ca3c1c037492b80b23e4c10b491d88b212222c5c4d10b15246634a863d0dcd200e29a81610ec2200a483c62f210d20de31d883691ff10d427e48ef8f523c8a473c51324c91ad602c8de689c71c2c27186b491c7133c9c5905a91af019c994810f007123462d785a71c45231615191f6916329b4457c6231475226e3138b78912f0984129825c912b069c04380fb1e05223e0d38174832706540c9488d83563bca43fc05d1dbd21e604480850526226a439c1a3097a4d8207bc0f700ca06dc7c3426988c20ec41f541f784d209940fb861487430e841cc86e090df18447af480d8aea185a405c32522cd1fe691a87be8aa3145c8ef44c789d21e5a261cec307534414846432186c24d12069c0e500dd016e015805b064224b40ab80d283c714248bf40d38996078c49e91af10921fbc9cf91af108e399c034806701a5078e068806900ce078c816432186424d2c499432180b624f427484cb12de137c1d4891883c70bbc18f40d3a3821baa02dc06700ca0c840ad832101a6033c2a2893d00d601a403389690d7e131c349855120b6211c733805b0a5a1bac7288de11b06351c15784c3246e04040d08eff03c63f423efcee90449016e26389690aa224f419080d3019e151483f89070a12416c42987c510921fbc933939b110e071c25788e7093a4cbc02d4551898e0c8483f890a898f24f44b480d3019e1514263892d0a5a45ec266891900d6019c00d802907b225344578215040a371c2608d64898f25a419091c7127a14b48bd83a920fe24621d4c52d0a1215449c4880c864325a406980cf0a8a24f4190892d0a5a45ec4a183a886df1424957432181a6033c2a29281125a45ec250851709fe00ac49e832106de45ec0ae893d0d7e046428683d307b223fc4a686270fbd0ea60a78e388643134403484a10a2e13fc0678067004e413c0ba82ef25060c8a015c6a3127a00ac19084d1274224aa190c80b1d1600ac33f89330996413c4a1402b8d4e00aa16dc49f098e4e243fc402b80560b6c19083a909be0c8416d917b005601a403383a912de24f448c908b06c2055c18c43a981a6033c2a2917b12de24f433f806b00d247247288de11232255c437881126f60dbe8278894864300ac16d917b12650b6e351802b127a1a9c9ca402b901600ac16d893d11ce14b435388ee80570b6c405893d0056141c28b851b0d221ac442487ad0f420c8495c89070a5a1a9c48e43218a52221c296867f0d4e225c8328879248900ae16d8529127a1a4435888530f8a202c1c9836100561434190867f126e0d9c02d4321927a0b6c29686910d6221243d687a10a5201a403386a7063221e444b405b910e4194468402b8d2224f435888530f8a0e5442888110aaa03a402d8393054a069422e867f0a5221243b587ad10e613fc0ae84fd01a600ac39f8439086e3a2c2f886a70cfe14a4348893d0d62214c3e28393072a0a940d2845d01d2016c424876b0f5a21cc05e87b70f4219fc2949065054a06941b0806900ce0c6446b836f07523c8c190903690e740bc439487b8a1620c216dc93d1016034c06786a70a8a23a434886b110a61f1416d83930d4e1a44358885110224dec44b88490f5a1e84034806706c20c6443cc8b1075319d433f90650a36238c27f8f232532) (q (ReplayFast.packedGroup 6 0xc2c67250fd87da16a467f50db99de03a411d804100de1ca477b90db19d60a8c8d950db99de03a411d804100de1ccc3f687310f361ca43e490db0b4243b4680847f08f233f467b8269098a12ec67290f1828e33ea876ccef047603a415390e705a609c467650db88ae03a47b28cf708f2340416ac2d5091543361cd8cf0a163039c037483381d2122a403ce5119d603a43ea87e310663c34403846900c6122c16a85a121ce436467682c321b633cc805c1a11fbb33943cec30b19e10b5623488411eca0fc416a8cf70a5e1e7467e4f79860a33c273ccfb519cd39ae4118cf69ca3216c2f2415982b233c242dc0e9056208d49084823888e3942202c4f919ed03de05585a7046e27dc3c087bb01ee17e44118cf681ef169c11b819105463f74234845f08d633d467c8cfd080a078467682bf01ee32ec42d8222880b169c11b82a30442216c2028cba904708dc0cc80b91046120c85b847500d6169c11b82a3215e33b44fb87810f7619042f884472525208e2d380b903320a8c67c804d19ea01ac23a83bd104633cc73c90af19da27dc3c087ed0f7639ac32084390be210da411c1a5033a208c67e4e7999f2013467a847500d617641518e7919ce066c6728d65028a051c0e98e8f19f641fc769c4a514e539e62d380b909f233f40d18ce5021e39e48668ced13ee1e043f687bb091614c43224e79818a06448d544538006003c229496f810611647bc485b9dee1ca48b3482780ee32ea412c77f19c9208e27c8ce68f3b13e4673819d03361e56679831519c90b561d88cf7001200441d7804d19fe0a9c074845b00c61d243a3873f0fda1eec3c5843909160b5432086430b4216bc675879519fa13d48038ce921361e668738cec8f2b03a424582a70a961b9467d8cf302aa0b0c65d90d910fe08ec67442d58a160ec46138623243101363ca804d0f320b52026c04d0f3309042f2ccbb0bc7054c678404d8f2a169415380e908b6018c61382d3009a0fb43e88f0d104a201c3f385e30bca402c322896f1cd6122c285911f10b221ac413907d1e220da42988ed2809b0a9c074879505a6169422d8063002201341f887d11e1a209440387e71e221794322896f1cd6122c1b485310a16216a026c011054e03a43ca82d30b4a116c031804d0fce20cc7888e6b091619144b7850b0a5e1a6c1b48e8c809b005c0048011054e03a43ca82d304de169422d8063184e1cb43bd882300de08842f185e5197633ac2c38629009a39e4674827119da3aa42f8900b0f761f543a487e31cd6122c285852f09a242c23cac5a5054e03a422d87990f2a1e7478687d50fda42641f8900b0c8a39ac24583af076214b42f8843919ee485c67e504f896e413c84250b98c52189c54950238a364c2a7aec47d1eb93e4e3468f909ebb49442e6803707f1370e04094029b3f32e465285af18e5344e7ae8840999301641f34cc781be43b2661c04f025d32fe029868d0d1e32fa660c057025d32fe1db93b498eb1a3434780211f252fc607392ec97171a343458bf11716133c5ed820514bd2fc6346868b0d1e133426892fe979311f41fc4a2f945e169c2d48ca6945f31d42d28c6c92db3cb4244495fa1ce439414d4941802a0faa491c2331b8637741188cde8467248c11c82331985248e6d0823f199524365f8923e92134d9c06d48ed822605d2470ccc711da367c4708cc711da367c66048fd941e28ba476ccc7047a08fc1198cc891c308dc65f48db8c560a0a170c5110a262d3a10bc6971791064610b802d003a0644881812e8323085c0a6814f02a204649fa808b0112021c0bb81c90322071c095818f0a06153c343834f010a022447688e121c234e466d90b91bd9085e10b910327ea43c49ed891711fa257c287862311b6442c4b682e11261236e47e895f0c461b0488189170a1e250487e893091831b0c36088da8a9f153c26784d31245153e48484d112190b86267921c842f440c9fa808b010a021c8118519093a14042948217237e124c48b84a50a9e250210bc0870116408c34385190196032405f801d011200bc36786dd0c6618dc991834f1182085c470912103aa442c47682e112da0e341b38d12a243032c06480bf26ce076419283792241502e047811f030112c624f84cf096150260458089010e0d341a886df0d0e140a9cdc11f2735501e2908fb2a1e3252c87893f4a80b022c044808726ce141436d86830c354d9e06680c90116021c9b3454f8a12022c04284550906153aa01c2ab1e0136a61a98da89fcb18c47f24e7d8c6e39f2a00c6810d0a17429ffc50d1e393f9e7f38618a6fb0ba49be471985521c626cfc239048208fc6cf53fd8bb24fca9fdc2ef1b514fe6044808705de3a829fbc36122793a9e2ec83291d4d344e04280891a254fd62ec896727e71a8c274934ea7e30224043838322793c3e03180e31e1d4fbe06680c90a894fb6044808706aa0d329f5c2e305254fa62f0820524ae3c929f3c6c10c46144c4185241a41e39cc40f866524814f9601a84a72046371e6e384fca7c70d5414482b9069e06bc06d53e18d924e2e2f0938aa7bf143428489d0a6630d54994825726614ca601c81732651268e285851313454f7612d82f702e63a829edc08901163f6a9ecc25b06aa46dc9ebc29b01de0292176c3470d11046e176811b05f5476687391d90c2d4f562868830a787) (ReplayFast.packedGroup 6 0x41438b82b70ecd087e2008cbb01ee3a64397875b1dd202cc10f833b19de02bc38b433b81662834003c00700dd087e11a8eef000f001c10f40f7a47e339401a8105184a22ac6798ef1015602e40d1819b0e2e33f46738cef0bc6044c08a8cbb067633ac11a83f90f02170c67c90b71a02100c07b8cfe8f0302cc01a8105184a0fe42d085c3044634043c087ed0f76122c3228547233d0cee161833a9de348fc67280ff1dfd22ae91f8ce501fe4022446c8ab10fd1c5e91f8ce500be02cc07f8035111a0aec15b82b9056a34046758cf319da068404087171e22287c67c840319fe169c8a68ee90eb6402274dcef122992236013802d020a03e406d433ba47e33940198c250346066c67e8ce709ee044c19d822c8ecf3d7468085cd04591c5e3bd8fbf2299173e11c80768b8f041411b823919de4bfc65d4351804e00b408280dd143e036c2398cf88677171c2e7868881670cec68080b3184a0bcc1a880bb895202ea1a8c0b3053e00cc116433b856633cc7bc80b284cf04d474d8268816b0bcc08783150169058e42e8ce4817717149b740b5a2ba3aa41a840b3804e00b467582af054633cc67790c919d60a8c67782af19e60a7c133888d0562340423c8cf708fa33d41d8847f19fa009c1548ced054633bc1578cf3017602d405980ff006a007c016832d264a0d1419d8ce702c61d8c3b38f0d0fb6109c2f891e519d2077438b80411976105487e42678562340423c8cf708fa33d41d8847f19fa0aa467682a319de0abc67980b501660a7c07f80330c9a099c1368287065a0d146748ce703ba058c3b1871700821792855c1a5060e33ca156c1a3247e339209fc03707f235945e4847b19ee340404190ab19d60ffc0f78ced055a079c6748cfd143e33fc2008cbb047e010409f8795834606943ca50ab83b60ffc67f85e52147169c158823904421e043f687bb28393fc62f7917b19fd3f8e17892f125f93d7622f846908ca33e467a8cf7011621123ccc2bb01b60b8c23f90fe8007068402f8a1f00063f8c394872d0f921d4c77f800d002a3edc6808f5d19ea116c42092ed0b421e627f1ca1f00e1000e0d0805f143e000c004800500823bfc674875d0eae43943e985a1108233d42e68d011f6f117c1598f109e3f33cc0d0814519c93bbe11a80d29cf30aec78f4e6b8bf239aa689cd13034a33cc8668ff09a27287c2348063055a020405e88130e923a6439487d31cf2344c2d78ceb21ca33a4020806f281e3394262894192823f32689c081055a11a40318a1f0e921f4c40987291a2539e60318a1f0e921f4c40987290b42344a3dac2ad26b90db62d0836d19d60adc17182df06b2257c31a85ef064e33c21b6c5a108b6287c03181050b5e340423f82bb0cb2158c7ec85f10dc633cc1b68f7b01b633b404381e10aba339a1b6c2af00ce33940d09175071e0db43da87b70eae3edc05e4c27810209c47704a0d847204ce1ff8cfe820b04cc67c810508ba509a0ccc3ff19e904160998cf9143e041467581990352069c0d58a0d19c9287e07385e4941b33cc67390ab055e507a099d423026607c62068cfe8267041467582390352069c0d58ce519ce33cc0f881331d32001c39780748f73437c136479d8e5201da13bc0e50bc907c60d481a71cf23392082c79d0bc604120acc5c1045904166728105197504fe22e887e820b06ac67981ad19fa069c673815903e204fc6808fb508d60acc3ad81050f72039477741f1835633cc0d38ce702b2035c06a80cf0192309c0f881e703de33a46768351065e07048d581bf144625cc50f850d03021dcc3b886cb0f8609dc5069275052505662f181589d071d743e983f082b3066406a8cbb02b243648738ce91fc633b411d90a31a0202041568cef19ca49447ff8cf927ea039c0d390ab1e0105660ac81a919c905660ac8cff0b7a34042e08cf508d23a0ca135251997633c411d83a719dd3a0e67a84c50b42066409c875d0fa650820acccbb018603541208cf11d0633ba09fd25119ea509409f8ce502b21314a13c1ad19f9056606a813f19ca08b42d0819902721d7474c87d30e5e056465d807500120fbaa12c0d5045a494467a85a1033233ec09f8ce5098204e43ae8e990fa61cbc1f783f10012116c03a8cf92847103c65d4fe399d208fc11d8cff1fc633ba777ceef19dd508626283f09fc7035c06180d50b7a3fcc171865921ce0d647f1541f80fe3c02008c01119da0fcc2d090e6a2c7079c8534225850e0b7a082c10500fe066438e40f780d6064406d90af05860ae46768ceb19de02040f0822501ca03dc8b1541d856208e422b847b08de11d43228cfd19f233dc073896f0a62122a9dcc5a527720fc2a0dc0e710fd505e0c8941728333de46795417854a0acc6778d0101fa11cc7b854158982055c67d541383424bb2a08ce8319e1503e87290a319d1503607c8f949fa70ec41f64fb7801a3bfa112c1910b52169c67a8fb71a01004e0d0805f001e3c4409d877b00260892007c00d001e3f4a169c2a104e20b4aa01c3fd19f54fd622c845b19ee359467a50db834633940a190db19754ed600a8017026a3bc4110530b8f9e1f4474c8ee9026a004c11051b9a3721f3a97fc06501ea036a878c4bb21e14bb604082ab1e2148fe0a28cf0a4330fec67a51b3843e3bae7758076a14708c4678830b19d50eee1dd90a2a243))))) (q (q (q (ReplayFast.packedGroup 6 0x3340348ff30f320b8c1ac895f0c621952016c5e31976064401685a1062602b4675835121ca172c6748041016633d42d28d0100de11e423f872919ee33f43e4826919e2131489040b3856e178c65d8159067502b60168191020a169c2d48d0119ea0aec14b402d99e202b401680d11e8900b62f18cbb00d233ac11c8067005a33cc157813a815b06442f18cbb001e30940568239047e33ac6748cf103ce0c343da40ad82c634040c885e3197604140568ceb0b9e3dec06d8ced01661ede77589f6815b1f6c0b18d01032217640828f7108ae0fdc67a9401104a33e42368471282e33dc67e85e319760ec484c87cf0f6e020c15b87950f9a00b418a80ad1e5d20960c8800f184a287c4128ce903ce1aa41dd47db8322178c65d81050fb633ac1a882b721ca33a42e5882519ea21140ac8cf8904f3b5411648258bc632ec0208457203201bc67b872908ee1f2467e94211fb91f6e0b18d010322178c08285cf1ef6036c67680b313ee3bdc39487bb8bc6209a2e7c2b10322178c65d810501b2115c2e5871319ea211423d847519f233f467b896f2146067c0d281e119ce33cc6768345217e077467445cb8bc632ec91f802c82c706442f18cbb020a004415d8cf901b6287c23e847919ea33dc7b287d30e66058c1899019008233a487285cf19d50c4e2f18cbb047208fc67590e519d1058e0828191002233e42f18cbb08f233dc23e8cf51eca1f4c399847f19fa287c2e78ceb0b9601c42f18cbb001e3094002804119d2079c1dd831302c5173e2f185cf19751ed618183ba8ecf3e2c679475b99de33a4112c2b504491c7616f826f0f69001e67a8ceb0546018c50f84571ca2340423c847f19ee33f404183b10e3a351c3a388131e2216a477487291e1a33fc1f584bb19f6001c20d8cba8e3b068c67285e321e232ec13487d30e6601da2f2c2c91a0211fc67e8063143e115c0f381ef19d233b415090db184d1016677827708fa11d46808cf7045a079c0f78ce919da08f485a4159873633f422e8a1f21ca33a4020813f19fe08fc03787330fda122c2a59402827f04fc0ac439b88f63f0a1a8c1051ee203f467c800399e20c2c1828ce5000633ca18bc23504ee1cb403b413b99ca068441240f7858a16f48a140ad99e60e3c7a5402d832209dc6778a1f19f2041403680b3108a33d467285e519ca064413b8cef143e33e4082806d0166211467a80af015602b40168cfd1f1211c40348ceb0b8e16a49da930b07d900b6672819104ee33bc50f8cf9020a01b4059884519ea02bc05591b9005a508403485a919d502ce65d923f19ca09dc67782b719d608e415d8d010b4e0ad467689f71dee1ca43be8e9901563bfc0028074805b041406e8a1f19f2064413b8cef1cf2340442280db19ea11b484c83b119ed004e318829c802303f473c400f81ee33d43ad8ce7001e119c230840519f9003e07b8cf5062e33ac0168027027634040078cfd268a33bc1a885e3197623142d0923f19ca02cc02f871d002600443dd8fcf03423f6467943518276340418b8ceb001e33f4013802d0bc64d1465d823519dd04ee009800f19fa04ec677871d247e339418b8ceb002202cc07b8cf50b5e0e6a09dc0f719ea0c5c675800f19fa004c013802d0bc6404c65d885b19f1004e38e800f19fa1d6c673923f19ca02cc07f84f919ee020c1a880131a020b1c67981a10275004e1a8875b19ce003c67e84f919ee1c7418b8ceb01ee33d491f8ce5016616bc00990d319e617e415f8cec86a31c740078cfd247e339407f80ab04ee33bc15d82b5026a340467687550fae0d4238ec0f719ea48fc67285e5a82a33c21f9cee522990c5e0078cfd062e0af467682c51a02020405982b719de09dc91f8ce500be0b0c67981a10e921f6c1a8c75b19ce03dc67a84f910c633da18bc5e5247e33940078cfd002202cc07f83170e3a0684a0c4317801e33f43ad8ce701061012008c027005a041406e8a1f01b611c467c400f801e33ac00882c3247e33940d180f719ea13143ad8ce7022a044c05980ff184a0d4409d8081010633b467b8345245a184c18b868886a300cc1a84011801e33ac019801104ee33bc15b83518ece1684116401199e6004407b8cf501fe48fc6728fcd0eae003c67581a3098a1d6c673811300be02cc09d92ed19da0af43dd8d01063a1a9c3728938802303dc67a80ff247e33947e6875d0fa61d5c0078ceb0346131402f80b306a204ec976801086a31d6c6738115184a09dc67782b7211616843b3400f87e633bc07b8cf506a234042d7885d247e33940d184c5016603fc3b3800f0275217607b8cf5247e339407f82b519da3a6c7e6439b802633cc678839b1e5d0d461f98cef247e33940d180f719ea131405980ff05760d4409d87bb8eb6339c0198081010633b442e8cf687e7179413b923f19ca068c07b8cf5098a1d6c67380b3006608d41f985af1a021eec040808319da33dc160885d8c2205cc13647bba47e339405981a301ee3d4c67a43f3a0522f741f947819fb233f23b3c0f719ea48fc67280ff004e00b408280dd143e036c67c847108da33f442e8cf68eb7057491f82f30e2f12a408b433b88de33e210fc34519d903de07b847b19fa48fc6728457034611bc67c8a1f01fe02cc23a8cf701063c0207bc0f71d321cbc2008cbb043e33ac19d8cef04ee459c099433b8066) (ReplayFast.packedGroup 6 0x3742f18cbb00ba46747a68239046a33a467f8cef00e6204c7808729000a01c2039c08123c633b201dc0f919dd00b626884d31641002607c8007800e33d401d800908f60ab467e4009800e33d4016800919d60a8c2f18cbb046a01cc3948ef7044602b62d08fc280e7178c65d802d001233ac11a827700ed00ee0568ced011200ec0038cf500d600b40048ceb0546178c65d823504ee017408280731e22020c67b847501b60b0468080b30b42114a059c00719ea002467583ff12aa169c67f40ad807600b40048ceb0bc632ec11a82771df501ce2f18cbb005a002418b8cea807700ec0398cf8807700ec67e802d001233ac15182770bc632ec11a923f027633cc0038cf500d6117c22c8d0119ee022c6af4073800e486201dc02d001233ac15182770bc632ec11a923f027633cc0038cf500d6041422e846b08c633e46808cf7058e3c12003c007017248fc01d4007801233ac0038cf900e6178c65d802d046a0a8c13b871280e716a40f8403b800e33e4016800919d60a8c2f18cbb046a09dc0828ce519e200ec2d080731a0211cc389846719fa157ca0a8767046a48dc3be8ef71d321ca48a580051ddd01ce2f18cbb005a002467582a3046a09dc908403b805a002467582a30bc632ec11a827700ba00ec68085af08d22554039403b800e33e4016800919d60a8c2f18cbb046a09dc0f885a910d233dc80b87b719d9001e1f4802d001233ac15185e3197608d413b810510b6001c22d8d010e26168401d8ced01120b0406d806719ca02b443a804c815b068467981a30f01013602e87648077002467581e10bc632ec016800919d60a8c11a82772365002600482c51a0200b40598cf9057a33b404082c319e60a7c06582770bc632ec0998ce9015a117c13b85e3197601340f38069001e00ec07bc03907960852056c5e3197600b412080ad19fd02ce004802d0bc632ec059829f058a340415e8ced058633cc07b82770bc632ec09f879d010209dc2f18cbb00ba1e143e387d51026190c0d2819d06d633f4673825109f2005c4328cf6827f0b146808469243104ce020823b00de1cc43cd82d281ef17c473540ad8bc632ec11d916319d10136805887e801301a4082800919f23c1467b80ad009a33d2059c24103e102b60048cf900d2041423780db0322100c67f404d801233e40348105009a33f423880db032207c2026c00919f201a40f8802d0bc632ec082819101b611cc68085a5054e0ab4434400980d200b416485e3197604140048cff0322090406d80ad080a33d40268d0108fe11e467e8cf70f2a3f74262826704d200143e98733216102b667f80ad07ee33d2056c5a10bc632ec0168277009a340423c8cf71eca1f4c3999166801300b42f18cbb184a02b467a845b016616842de85bf0b72340415380f7001208ec6748cf1100e0c14185864519e60c0c67286e50d12068467e871f09ea33da004c2770bc632ec858803b001201044208ce90fa2166c0f3879b1d9a084a07bc45b0bc632ec13b87290e661f243f682d4816702b467a802d0592178c65d810521b233a4020823b21621cc43cd90ed045a17948a140ad8b8204fa016c5e3197633bc0168cff016603dc67c80ad19d60adc2e08158815b03dc67c8cef016601ac0828163015a117c22c8d0119ee0aec04580da815b06640998ced055202042f18cbb01ee33e450f8cef015a01741f9419999e233bc7f48f1e82c704cc67681e10552178c65d8cf101ee33e450f8cef0166017406c845708f611d423e8cfd19ee34040b190ab034633920b1c0810e8e1e2c38e41338bc632ec09982310eb504ce07b8cf9143e33bc059806b015a041467881631ef604cc22b847b08ea11f46748cfd19ee34040ee808322b60ac477482091db9058e67880f719f2287c67780b300d602b40168cff0bc632ec02e810519da020415489f70ef63ba40cc816301b6115c23d874719fa0826855915119c9058e676808b114a058c67b419999da020450f85e31976017415d82b91a0233cc78f8fb682c716dc2dd861d1a0217e44534133844a33ba07bccef005a33fc20180b3805a07c40998cf5015a041467c816319ee03dc67680891ef63dc4675819900ce33942f18cbb04121c7c15780b28413068405940f799ea02b42f18cbb19f2058c67b8f650fa23ba407b914d19d503de67a80ad0bc632ec67c816319ee3d943e587d7026600b467f810501ee218c680416399ea33e422d85e31976287c099805d020a022c7b88ceb02c6066467682e31f0a33c415c8d0119e63c7c976877b10c1066608291751ef5058e1d38cf082670364a0840038bc6000c65d40b3873a33ca056c0b31f0a34040568ceb0b5e04cc67a40b3815a33ac0168cff01663fcc68085af033102ce0168cff01660662099c02d026502ce01680ad19d607c467c8a1f04de168467f85e3197616bc22d836d1a0233f40598ff102c633b480b828719ee33a4118804100de1ca43e48269097613a467d416399fa287c2f18cbb00ba020415481e1219a33cc94281a50caa1d1c2f88f50816733e4137802d19fe178c65d85870166166c67440b38462077402090b104121dd439840ad8b4200b467f82b721ca439c0568cf91ffe0b7c1ac829b0c6a3fc420b8ec6815b16840168cff21ce33b408280ad1a020adc8a180b319ea178c65d8d1306da33f2056c2b72286)) (q (ReplayFast.packedGroup 6 0x7641ce8399257607bc06d83790a8a50120f7c4330c16140c28286db08fe186430a86850cfa160408b81ef063d182e21980650d0612a4253877b03de371c36d861a83df07bc73b8e970c62011c92f42d381e606ac032851503aa063c16980db01164dd488586830d0e0e3430d86dd2175063e2198db4809303cc032815d0a3636fc1b68dc71bd2022c01d818f09fe1a0c024418f82ba36fc03280f30a36371c6f4808b086a13d472886850cee182c2c1851b00ca057473586f50dc2050c0c7811700f200e2737c45f249d39ae0e481049ca3057403280f31b7e37a428d8dc7011600ec1b680498092185a6f4c51b1b8e06ac28085030d061874163803b0df64d9c0e78ff49b8f033421985010a06357c341861c9b7f146c079806501120b4c21985010a06357c34182510c2a012636e8631009205340534db58a2a14dc2804dad81020a8478845cf8b9e30226a3c8a51efa09a2697d3030a1a418a051c0a308a92a463148627152134960fd8f229a2f0d745044d138d4e340629c91f299ff09640fc4005885e00123fcc15d0ff133f6323900e99f71a542ef86ae99f317a466a4cf386ce33ca67bcba70c462d4a67acdbf1c0208bc6ec477781c61dda3fcc7f9072533ce1c98f2b1e4933c6586862315bd33a656f8627160d009e00d802700ca33a22edc11f0bb533be325900e99db3c848984ceb83ba0b0c3bd49ab9356047c5784ce9825e056a3bbc43f08b21dda56dcadb0a1a2672673ce67219514f6342853c99cb144408f90ee999f2ebc2848bea99770bcc8984c278cce416a2edceb50bb530965768c01823e26a25eec11f26f92f2e4d3811f15d50abe3108b3e85570abc1558dc89643183427e479386ce1e4a54ac9f917364adc5fa4a1f8d0a1a0434390df245a477c2e94a0d9b8e140a3b3c125025a00e2372c0fb0dc9172e34c85ca882f105c3b349f788ce50824b7c69b2599257e21693e492b70d5494042498c4a0922462c5e1274122ae0729166803f00cc00f417f8a2205fa0bec50d02f9229e11a90ce914b11848c942d380ca0b4a43ac6fb24cd21be0428f7490d315ec66748658afe40b2430c0df1d15217601e9234806311e44374025806200923dbc6ab0f6d0c5e383831690b7145c82a4277831a09da422c07d1b69210607893b2904b0d5c600481b85e64a42403c5112555007e00f904c8fb7189488647cd8c52480a3ddc0e52035009600e80248f6f1a4c5e547b585e24bf23cec51125711e6e8da93608f3303b4810479581da474a3c5c0551d891e0613990868eff03848d3439f835e42ba1cbc397073e1b823bec2c10c2240d23bdc67f23e919b628584d30cd91d9e3b3825c8eeb13849a947678c6e39ea186c70906191d9640791ae8eb70ca43224747894221da398c22903f1163640b856b0b191c7631b90528e271a348c046e588e600ea333cf2b265d19162f5895a8bcb179c89345e3823e4e4a2edc11f0a2205ea2e7cbfd0c7a300a2e5c5710c7a16ca2e3cb2b023e26e22dfc08f0a2639bc14245bb8c3618542dcc2c10cb916de13181f88a7b0c7418f82c3104d118e294855088a71a7c891430d861a1c0220bc62f1cf5101610283f390861b2c40d87a92782163a1cdc56b0cc2446430b436d81661a0c4a7436b815a174a1a8c4d1235d0cee1748a94862f1a9429e86510df90c4e2ed86951e2d0c3638483ad268a1bfa16ac511245d0b4e079913a815f1f2c39583eb015e01c2158c0d721a90ab602a8051032d0a5e41e86670b1909de076804f809e0292133c53b204509463179194844b160c05942238c62096c1aa829a844314547d9421f8cce39d2109c65f1e4d082604584772185003e0078d2f1a2e09c469241f18d9e1b741d641dd8cfe1a1c18e4199a4e2185a039c06900e5058e13f8fab05f10566177813b86ae04ea09fc263226104ee83288191b4a4caa082c1b70a8903f6318825b0c3502e61e680390b06098c059c42f1fed02c631b911a815b1a1433e831a809b11740d2881280770b1c863400f801e37a413a8db6801f09e41398dac801b014c6f340098caa197423c861a800f10ac002c62f201d000e00380f919de000c1528cf305460022001c003000a33d405c923f19ca001c06e80c7018a02fc2f18cbb001a33ac09d845f08b2340467b83bd0efe171c7ea8cfe801b001c85b800519ea117422f8cfd1a0217341cd4005800e116c85b400380060014004cf7919d50016002800919d207747dd800e8013001400380dd001233bc006838f001e3f04398400f800a0132006c00919de0014001923f19ca001c06285e319760414006803b0336068c6738cfd216e01343948ef7001e33d442d8d010df60e34771821e801f001c00280c7018202fc0078059076a00e40ed80ad0441013600380dd0f7500ee002800701ba178c0268cba801b48fc672800701ba178c65d80b10efd001600385e3197608d401d4003a47e339467981a1000e037406085e31976003c0028ceb01660204041800d19da33dc0f786b519d2000c67c80fd027d000e007808119da07bc0418cf7000e030435a8ce9001a48fc67281a101ba178c65d8003027f33bc77f8eed1e0502ce059813ba16e001a059d23f19ca06842f18cbb000e037406080bf001e30940018cef19e20c0c186807319d2010411d887e80e7079c1dd4005a47e339467981a1000e) (ReplayFast.packedGroup 6 0x4e9c17780270652251c4b188dd110e231490d8d2d12d1221e4a3938b12c51f0626887648f470d74050863705391dee1ae863523b919b6055807084671c1c9a140cf8c4e19b2015c6270ada3a52013c8e91a7e009c067890b005608ca067c0cf0182137c8e1812b03b1009e474806900ce13948e181190392009c3d1831906c20f4c443839307b223cc3df87c5124a144c3d086272609009e69f869700ce13940e491c3023201a4013889f063223a43bd80d1019e01a40338361071a0e4c96287c110960f648bd86ae913f23a4034806706321a9c1b0831f07260b9c9ab47a389ca34e2119c06900ce019418c831f06c20b9c1c987a322921f040fd8233109646bc44f4d3f8ef6258a69cc0670392009a3bdc06900ce1dec9c892df098e4912698cdb90b5e3712696c06b00d215ec3239268999b08ec6664d2980ae4d2268dc2ef20d9344634483471fa1186e30a861b05823f42684d0e723fd341e95082fb0cd619c484040a7822a029a3bac6a30ee92a862bc81e70b3d2a5e2eb8aa1099e2a5a681c43f1075218e043923a8ebb4014280475780fa020c688473f899e2eba2b3cac7059e2d1a24bc355069108ae1678ac4812b116421f84871e5a02520a4c08100fa020c69041398e0e4e1209bc689017712a42538038816b105405a81910826100402581e700ca04e411591d721ce08b4999927127e6036414f917b10ea0f2c1ea83d9226249cc0a9814d063a02ec9b88795029203fc09b873f1aee159c0d084971e02038c696456782921d5c7044137829203fc73c85470eba159c055848b0fce1f9478687d7026e35cc6b883b1114a426421f8d08826f04dc0d084c11c21159e77f81491ae635c403180830ace0ec40418d6f1a061694787475d82921d543ae87d70fda20cc24580e31a56346c69888631a5108ae20a8ecd00ca079c05a819100960f2c939822b1b7d2a9626784d3149d27de5028623138d1e6e0d581d88eaf35dc24b8e148e7f02040418df4892f068402f80e90e7e34e421f8e288293116c22f84591c9902ee20a80bb26e104e620a80b50322079c0258065042a04f489840bb881e02d40a480bb1a8a10046a984131ab2130409c804b1f26079c03282150b323b9209cc1e7266649c46a88d5d034216942348e83027105260f38065009608542cc80bb082610042078f9302a63b94873822d24e2036443a8d751c62387426093c50eba1f4c1348e2681ef2cec24b8b44817702d40c881e70096019407b40b5881e02d405d81491b0103de08780f68293103c0a48e348177012c0f3821513ee0b140f3804b00ca0f2c05d80891a7d02ee0f389f724e216843cd80bb0802053405a875708b62a940438085028635246bf8d6d1ad235846838fd301d2010c139817923761f2a552c9f703ce012c0328cbb07960b146df49f7817602d4209804b03ce019476290e7045a032c10a93f307b22034898813d1b0a35fc6c48d690bf22a9460140bb817627da43ac3b710e927de1db81e700963b14873822d01b2085443ac3d5101a10da05dc3b7009601940f38de701163e4c93980ba8f37079c0258065056e08541e58e550096104c05a879b03ce08541ec83d5079603d47cb90e51d8a17149f9828f056e3e4c03291e7074e07541ce814303ba341c6bf9309087e153c480479b828636123abcd7d0292388a1f8c45f091502d60a684130802103c0258f9303ce01941f88d5b1cba393c26093c5042a1d741e583d50fa609a472c808b1bce32ec05a80bb23d22034909822c87e3104c20081e7009601941f891d721ce08b499992710196036410a83cb07aa2034898843701fe1d5c72b8e0b1be6391422f80e90342370a3abc757026e3bfc26081a11c911d5e22d805f0eba1d5c3e98875098209a46fb8e0d0f36391a43ac05f1c1e37e4724879b81d2504a1f8c41300ca1684115879b08b621d43ae87d31dba27dc1f884c11cbe03cc10448759d8a17140a6841300963e4c0f380651f6a085443a93c509823b946ce48759dca352a3cdcec50b8a08ac2d0814d082610040258f9303ce01947298d5701e6054c10a83cb0b3a361c7728d9b1caa066c7da875d0fa6392c22c861b0202394c032879b097a21d272ac08b1a7f32ec6df479b8202394c032861b0f3621d672a847f10ea06b48138ee301c634fa772c3cb010e44c408a93089b0f0f541e586a90262022438b8cbb22624c24725831d022a11646af8d9b1b0e395425e879b8a961e6a771cedd1be6391472584591b853b7622d83f11fa6130472d410d821a427410a4ec59d8a3b360258f909d8b10048f44cef8aea33bc2dd46e58e0e47cc37285689d6b03f423c90429d37014410a4e8b8a164b8a73dd38317352c5e35f86c3162d39e62528be917a213345d64e7597b22efc2968bf69cd7189c81e4e518c62160c12c86169c870d5412d8f4e9bd3144408f91b09b8f3b9c5f24dbf80d200e411684a9213902ee05d9270939317a48f4471788f24e5a05ac08b21ce1aa49399165245a02d40b9871691db022482448d180fe3c2a1a1c4bd22a506be0d7834311d9182e88786ac87331a3c7f642d386a60d220f7ce4311a23772024c15d009207bc15f82c707320b4a282d2b30a22143c4e443998b0210d430e42d382ba01240f782bf06da0b1c406814d02aa41fc03cc07907cd07be0a1814d02a603cc0d5806505a6))) (q (q (ReplayFast.packedGroup 6 0x1764354916b0ae6174c1fb8f6106363bb60a293a69dbb1a342ec86a922d615cc2e985c307ee06448fc8f5f22c204da734c19103c60f741e58d590ae61aa43468e57845204da5dace5714912e562b986a9154201a423e916a971b39a47328eec88df078c2ec846f07aa2d8e07d849a88df11bc23991e88cc740c4331869521d22e920ccd0e70331293e0c88d509487290c76e85090a16177c51a4a439486395c28785df16c529065278a4109a2290a527c4d3099e2ed42ef8a4e971315e411680ac965b08b4938913494872e342ef8a4294832e0c2ef8a4095cb1b0c5784ae395c613445724b23880202d48b5415b972a13445c4402d805a2cb42678b22821b04f4354831f016a04340ad4a8fa39e056a4eeca8f09a64d024e7c9dd139d3bb6595880713713bae95a82989dcb1a147724ee987ca15da772c67d063e0c7455093329dc7031c06b81d88a7f1a9c1c5853f0e01270e28789c29dbb14242858b4e86434dec19083929d9b137c264907e9d8b411c01441278792049a43dc62710f53a6e28a86e09d2b144c5a64b058d862c12742c1dd104d3a0e2a884771cd907de0fb86189cdb128428b8a0d0212140a72fc68309f9396636f8a0c9caf14242878a369cab030c8444e538afe393e11480690e8a07e2726c68f09421a22725d38910d526ae36189aa9c9313f436b86889c8f3e3418d4e45948213445214e0b86fe0e0406d47678a46382c25b83cd0ecd382e1f084a28bc30c1418a815a836315140d885028b170a5474d8298862f015c25b41b7836e036a0f1c6ab22f6162c0f185e114aa06440e4898307d2382c5244139862e04e46c04e279e361ba23b2d14514b5078e355917b03c6162c2f08a550b16178452e879d1492137c34784d10a1a1d920f1c58b0bc229744c181e314a93856361911e83c7162c26886970d6221243f785e103c61d1c52441e389a2078a708c1d30075162e355858b22f5383631585be8df31394405458b8df206442c58bbf1c1627e43558b9b099e144454a4d8183823602405c5151015382e34784a1225a1ed4264c3c90ecd0fa6288924282631aa424e86830d0e4dac19183e9026213221b5c6a905720aec1b54df385e64dca6a9cf2321263cd2372c7070dc91be60e4858a8923139437c81c10921162e2c58bd88ca708a49b5458b94ca354c5df858b06a22c1c42482e90f420be411e8653038e2cea329c4d10d2e3d022c5c2ef06ae05bc8c3939d17ee0d842c546518ca6194406d4d8786f2361a6a9cbd9238227e46f9868f0a1a137c5df84d10ecb1d94294885b0a2e12842a887b507b6354a704c3d323d92c163608b049bf31aa42e9936b07ee196a6fbc13d007137d629684d123a137ce9ef89f925722e6a4f5cb9b13d637cc5ec49eba7be14444f54df38d56134c54a424386aa4d8a10dc21b0485379e21a86149b87091c1cd4dbf8c92192c06d4d9d8c92456423a900e9b370a647488e9a9b1314e487f4d878d4e0c941864d85a3ee1bfa6c0c1d301b535ae17491ac8dcb1b9437e4d63818a3a1265ecd6b1ac608ec65e4d7f83f635d209cc3890271242e217890a9afb04ac83f4d75a4ea1e8a47fc35d11fd35ce7d082948df3148437c48ed8d2e3ca200dc01b11d9218e00d8862826f006c09b40bb803602ea372c01b0dc91e2e00d878a8ecf006c3b34ced803633b265dc01b19750e7e00d839e861b006c186413f803604fa104c01b04110bf600d82fc9ae3006c782400d803600321ddc01b07751ad600d86b48023006c008403b803600ea6b7c01b27c535b600d93309ad3006c9844d6180364ca22bbc01b0aed242600d890885b3006c16c437d80360df244ac01b1129357e00d9344904b006c4124d5d803646aa6adc01b1bcd0dd600d8374824f006c09342f580360bd26acc01b24e5125600d84949aaf006c9924d5380363e6a6a8c01b2261352e00d913a9a93006c7bd4d458036431269fc01b219134e600d9026837b006c0de4d2d8036404a557c01b1abd25a600d8f9c81b7006c06d44918036124201cc01b0071128e00d84a292a70d544a94963910e410a4a9c25b16ed251e383853925391be600d87070df123be477881e927b14e44a68aaf0a0124b631b8e9e924b0e441238913859244ca40ed0e90cc640c2067c50f019e1984331881d228109b613691df057e1bfa485c62f19f923fe31b80a1053523e612d92ef01f9184e309834e8173006c1f080b891e723cc1a2894e91e718bc21780b30c3215ec7ec48dda0ce373c34188dc8afb11fc2a2433f80364f6c2ba833f0af923a61ab917291bb146421780b31f0e140219fc0b307c6098c19f81369153006c05d88ff0071227e1ab90729123076c854488780363eb2405c01b0a72442c37287878a7242822bec5191f01034631886e08183095c29380a10772006c1ab882500720d1498e406b81f248ca034c2290af9019e70f8dd90b5e38f2032c22f1829016e31886168037019400d880b00b501960ea801a80530d5c8d240278c6a1e1a00dc8a90052006c013806b042a019c19480d1018201a403282e30bde2382035c0270652258c0338953115233ec42487ef0f420f641ea891311f2143c910811f1122072449e84d322fe24b2033c6a900ce17a48b64067804e019c354832900d601a44548963110e486c696857b1cda25a2033c8a906c24e1c2f4806900ce) (ReplayFast.packedGroup 6 0x2b76573850f15b92c965998509164927be4f78d0097672ecc9654d019d2a27425f1c2e113a52e96360856f09a62f9a559cba509a62f8a4bbc9770c462602549ca930a162aca66acb710a1e2e7a65dccbb13b6143c4e54cbb8a22144c5ab49af935e144428789ac946f3a2c51b850d12ed27be288850f1381261e98989ee92f325e4288898693db144c4f646fd8a2a1bf25fcceeb05291bf633e86fc979339b483f43998c6e0e625cac539035e47ca596cafb0a162b72590c6930dd12a9636186c116192076458881c94f7144428789c6916319a425747f785fa174a0f1c10d07b2078a393c6c30d8229ea37ec6830a722c843c3459797923f7c37e446fa1ce3982086c10d0b2e07ec393836106f211bc45887f70d4e202c2658e6494b7309417f446f821a1c9c1bc83610b2e07ec252846f1cca1fda527ccbb026d290652485df17451c9e08686a71a02165c45881fb021a1a9c0f181910bb229047228a5b1e4232ec527933d027a0c8c59683d50e4d296e2cb8059021a1a9c0c88ed9041e35640f38f6a94a305141914a438d4e0c9418d48b1821a064409c846f832204342cb805903c61a342b983cb1ab21a9c2ec846f032204342cb805903c61a341e584a51ab2176435383d503f640940398869262a168c99e4597821a078c2ec91f914b60f542cb836106f21fdc45886f98d4e1be2458c7271482290c99e903f0f8a0e4411e8a4914da1b0496c904b14a1165e52d85d903c647e408686a70d1a06441ee83cb1ab22a9436785971b0a1bfc458868905820b1408891611aa12a960c881e314b604341ee83cb1ab217648fc83d50e4e1a9c2cf85790aee04f445883230da61c1c873822d1482290c15b933d052a007c55285df03fe2af252dc5d903c647e4086868d032215cc9a583dd079635a46ac8a5b0706393c05d4a5b83c61a342b9819107ba04342ec83cb1ad2356466a86dd0d9e4d2c8fc86a70e021a9c0c885d9026e13dc8c38e5291631a9c6c286ff058a0c8a3fbca310bbe2cf2393c7270bbe22c2393cbf90c462dd2358c50b0e4e25ba331c5210e1e3ab22dfc2ef212d168e2d193471721168e2848eb6863f1afc3608c04821b078c1ec810c83bb002440641318bf614a46f0410d863e168c2ef810d1746177c5e384cf126e0724500410d83c6043431a85a30b3a078c2b986a9063e1a340c885d907960f740ee81d502a6356416e8e5711c104360f185d90ae6335402c85a314b61aa418f868d03220f5408683cb064a356409886630b7e11bc34681910bb2335402c83cb0d5236746ac928f204a3d0c43a80731bf116fe1928b29175e2d4c2ec857319aa0164354868d032233dc23786bf03f62a7416785bf0392275a331c19103c617642b98cd500b20f2c6ac86a9063e0f540fd868d099e2d745e986bf0cc618ac2378aa68cc737a40e489e4826306440f185d90ae6335402c83cb1ab21aa41ea81fb0d1a1ac4424884710a635a43d087f70f8a1274791866316522bb45c38b951dba33b40398a9d1a3e04c25cacb53174e4f9c76289d68cc71ac442987c510921fbc49b84af0a1e2c7456f8ec5138d168e3318ceb0f6e2e540fd8a4903c60f5435888490f421fbc17c867127a2168a5cac1e30bb247e41ea8a6d115e168e67585a295430bc465d46638cc6078c2ce819103c60f2c33180591ab2176435485730d1a11bc331810d063e06440f183cb00b235642b986a90bb2083c5508069172a37e60e9814500760c8a086c31f09ca06440f183cb00b235642ec8df91e4204346764df983220f2c02c8d590ae61aa42ec820f154201a45ca8e110635198e0f185d919aa18cc30f857326960c7c0e4866319d729242678a548cc7198c6758979946a144c4bc4ceb926e261e28789768cc748748208a3f149a2874a05898683bb176466a86dd0ae64d2c8fc86a90d1a06441ee83cb1ad235643318d51027a37cc08a8ceb03ba3aa41a781d52351198e354822900d237e4163831a8b4728ec53a8a490a1e487218fc1e307b20c7c5208e450b46177c5ff8ba30d261ac442487ef22fe2f1a2d1ceed063e078c0c885d90b3216743318e690f6e29047228a2714ba29d45248a6b14aa1b0c174849f0a5a19cc2d182da8cc70c7c0f183d50cc53bb618f8e451dda078c2ec831f07aa47e4331ca411c8a29b436088af0cc52a967228aa49ddb177c5ff8ba311c62f1a734cedd19da04fc734928f279a185a76ed3dd204939a618f819103c639146a8813f25822a92538c6c114e1398611682b70529198e90e8662954b2a945244e459b2a177c5d1850917c1365652e85091491336e7308a18971b2fe43128abc954b297495c89828e33031406c849a863f078c1ec81e3094a06441ee83cb1ab215cc354868d0bb20c7c2008e5722d5170e5528e44863f06440f183dd079635642b986a90d1a176418f846f9e4204da18fc1e30ae617643548e690ba63bbc32583dd03220f2c6ac8edd0b3a07ec346916b0b8618ec1fb928f1e8613d427d831f064a11bc1b08d5d171911be0f183dd03220f2c6ac8e691dba3d0c2ec86a922d61674777928f0d1a15cc2e985c309ea13ec776831f83c615cc2ec86a91cd2174c777864b08de0f740c883cb1ab21a348b585c307fa0fdc2d0831f24163ff406e8cdb1c62365471c8dd91bda01fc0cf845d04721c62777c1e307ba06441e58d591cd2)) (q (ReplayFast.packedGroup 6 0xf2c6b093db23f210543168cf9082235446c38a129ac30dc484882631ac1284e2ba862d03c6284c73bccc51cee421e1138da2958f18ac563430d86f21a9c1864fa599a63e92509c9790d6628a442487ef142520961ee83cb1049421652e850b147542065768fb322fe2be283dc40d082215a2839c6231809419608f905ba212488c3565057823e46824d5d265135528a69328f270d8628a27a9d17f1ea51d760df81d1204516ee21782510a3203f42dd847f01ae1d72745ce8b00a6088a526c6b310921fbc5108979103a2932509c6c9142625ee8bf85e312f5284e509862b14693d4e7a98b5ca0ab10bc12885bb0c0a11cc05148b1916220c27a9d0170c563d4a827d0e7044e35ca6f3c097013a36fc6f3504d8dc2072438850499e6e2a72823d0e726a1410e2ba91f90c5a104420a82dd198a439c0cc81dd844e077241bc837101925d6289897495231c3c74d4a179522285a56dc6930d7e3c947948849142e447c3138a10942f285c3158a389347268c56d5013a02629f26e6c2391b99410696e8ab0942b28542848a12845708ac539503f8d862bb20fcc57703f204da81ecf7514d9175e7be8f970bae134c5cd50319da6345450c4879811221e2816c577026d21e60c8808510f140a60a6841c91c3022404280bf01964faa43cc00f11c221e2813c6471019408e9ed864c947b1c647ff4a1b930a28f40478a1a845708ac5a2501b85024bac99a401987620064452464d8c9e193406d42e580a20b9280bcb530c562a72809c62b15bd3fce7f98a6484db437c136437b8e120dec9c2500b96ea189c5f64f0189421bf47805009885e14644a785010d061bc412850058d0618527fac62715bd3fce3138a3a944328643158a3a93e71ab481d88490d8619a43f784af1441279e4f989d9099a279a7e9cfd315893fc688581389f2f3e5c5ec4fed85ea35527f4cc030c422fd27efca090a1a2fa27eec2c9254d3f061638fc09f7f19f433f8fbf1f813f5654f8b55011e2762587c6c30d822c3a3a2c74504321bfa7e9c62b16f93f4632686149f9f2f643138b6696e342e45b84fc1a4f64db427f4de7999a02244438de700711cfe39f8bd29f7f0b1c15f861697771a5c34a8bba9f43440c7d04fb78cc24a2a7dac47f0b75175e7cb86290bad2bce583862914f92b8e57184cf09a62bca7d9cadf0a1e2bb257dc50915f53eb657f850915d92b46568850915992dbe31386ca91372dbc44d4b7196e218ac55c4fa1910e39327cec50f25b53e6e21584809efb3df45624f978c522ac22c0c583110e16040448ccc9f2305bc28d84a7086a140a6e3cf8d0a12371a7c6cbaf24b22e9a307cf8b17e9181606280c70cb9160632a88870c1e181406585808d7b1afc35e4b4d969a189c3148a8c9f17189c5be4f89a7ae0a525a6ca990c562d325d2c70b0d7100d601a8517086a28324a2c6bf174924d65b384d316a5246e2a7891b128a133449a45818b02333474b865c9f0f11dc30c4f85a69a13fa7c0ca91156a18ac5b64f7d8c522fd27bdc293053a18c43dc4f79811e4bca7bac62114c93dc623e92628b533dc42d385a91c493dc66e985a51bbd368e004861699a703e49bb4ccd8c2e18640458886998b33346698cc5046a36ca666cdcd199a368a7aecda11a3209d46e44f53a2fe2a9a526d13914993d46143931e800700fc01e80029e9f146c389480b8d4e202a7a6c98d0a262a326dac5710c7a4b5c25d85b0927b05bc6da81bc8f0f14fc3538515128e14e43c3875d08f210dc49e803502e93d2e2508eff9dfe3d161db85029e83427c17e8d6895671a543498ab29e5b1a5c268903a9e57046483d91ac9e3f265c08f8a9a9e371abc14bc8491096205c14b4f118112021487c4f0f8112021414d4f0ba62a3ca2782cb9f099e2f0a729c5731ca53c0e2878b7e9e031a944a686889dff128498785509df724fc81788929de30b3c5534eef8f4601ac47f4eed853649fc14e4eeb9ab602c276ec6c11e4d2a263128a889503188c540483f893e20fa1b5c2b706d5033e26980ce87e303a41f84a1f8cf6287a3c0c0df0f01087e32f821e929b1a044a64eb7a2063b32034c57f00d1227e28d889e91f30d5447c495f8a32257a00fc035003d14fe383853e8eaf01fc3ab4ead8a12415a74ac6c121e911a623493b89cdf0a9c7374d6f810a35ba401c19f100504fe044813e843f1b1410f40b9a20602e2749c4a1209d3586a048d609d1718c49ec48d7a64e235a741c6c31d2539b6316928e97e718c45f94d6da7da35b24e7c9cf09a64ac2734c6330b3d2e56736843701ae4214741494d8d0e2e544a64b1f9372144c58f477f80fa1dfa5f3cbe70a122eaa732c6c10ade133c5e74b6583c63c9a4c3d313130e144c5b240a78db61a248e780a696b3277c2898b589cc32dc428989fc9caf142452c4e538d4a04da727c6cf0da60a52722c95d20fa2522172c28f05c9177e5e385df14a92f8e352880a9387134c5f2862316cd0b865f182e11385384670889d50a1e2712708c5110a262d42258c11f096125fe4bf8513147129c635f8a709bf3260c2ef8a009bd3144c4fc49f193e2275c2868b9093e3142428889f09bc32e6c2678bbe9a3f2d743118bcc9a033e0c76f4a7b94f62d4c28989d68993137c26484b682b7056c26992d4966705c459985010d0e3692599c1710a05289636186c11449) (q (ReplayFast.packedGroup 6 0x1554369848507960f7420a8ee11ab204dc8278cc48443063c08b81e30442176c2f085390bb60e8c79390650d861b044d345e18d4e0d541c18b7704a6361438384a50bb60e8c2f087030d82412a381d0651409178676e89768bb71e1c4df4539899e14e42db86c30d822bda29cc787138508860c7811703c647e474582210a0e26fc170c7070a7241ea110c221099e176c42486af0d2a2f1a110c6b310921e843f7917f0441063e0f187b70d5e212442788471042399c0c785e10e0633dc4bd853f1c220b846da8cba8e0717843db81e302ca1abc42987c5022e3a2c5d78b29265e2bb22f0c18f0f6e078c3578849022e133c2f08e8b1cee14fc2878511137917863db86af1092176e3d0822195f24e0c4f2418f8f6e078c35788490fde1eb408b870304422d2c2ed83a3031d176e5a5816503c63a2c257917f0ce2176c2f0883717721e744f4470383c61c0c2b783a314f616da381c1650f6e078c35788490fde045c7458baf1652309c840422183c61c0c1d182208e071edc0f181650d5e21243f781171d161c0c53d917e8e071edc35788490bb62f4c53d87ef0f5a1c0c25785e10a2a057424e906b0f25176e4d785da92f727345a493e7170925de83289e2906f0ccc1b38247106d251624f938e8e0712bc8bf867126d2178683289a08bb741944d843a38d9228a208bc11703c60e8c5a593150b6e197c33586c10d5e21248d687a11e3e4c5c529898307d2291a1d1c3a3022e1e1a2dbcf290d2e1a544f0905717050e8e08b81e3262a0e8c3db86af109229ec29fc83124ca39921d1c117262a0d7e0f1822194f6063a109cab313ba2514794418f842640ec89c86c10ade41945034117822e15d49ed91f90c5a08840c786a70ac60f741e584111ab20d7c0198cc1094a17840b282dd1696078c6628a2104260e8a1afc57527b6097e34681368443045c895857527b647e4346818f0d4e0f741e58d590d12127411090e7094a10445a5816505ba345435581e30d66212442987ef0f8a40c42579049150508863538a512415077630a84f50e05063e08b84a512ed045e0b2862d0d1a07741af81170442063a0e0c0d91dad063e9ed83dd079635642ba862d0d1a14547df813723520b0c15f9320822f074c9ed853f0d1a18b49ed83dd079635644bb816503ba0d7c0e981e30a2a3a6c08b80330382223c2b0818f09fe036c33f825f044e07e208bc7b727b60f741e58d591aa202ec09e86af10921e8453d85b70232045c0ae85db135620c22edd0172026288426785db2532263a2dbc7ef0f4216dc41892650d8619a42598af08b6f488480b41dd8c5a15d40e993db03ba0e0c1bf8e0b1b460d140c741dd83a64f6c0ee853f8a7e1c1c326915483bb0f749ed83cb1ab218b42ba897b0b6e098c0ee497ba7b635440b9818f227a09846c0497782ca078c8218a4c814f0f2c3468d59014e3542412c70912f51cfe67b917f1a3d12d612b882482cb071c0b2435b82b62b8c54b835b0b8505960b281d50e7e0f645a58cf90c3e12d41bc8371162215cc2f4934b16ca078c4bb473f87b212d41bc87b703aa2d2c0b2837103c61cfc5a58cd28a7b1a0c29e44b587b2075425284b492ef2d2c0ad89dd24c9158e20a859e896b059419284b50ac615cc2f48cf926961b740f890eb1b0d158e8fe86a70e120c948fb80cb058a0c6c6f982f11aa112d6192816512ee12d42b985e919f235841fe81f113920dac7b7865a896b25dc0ea8b4b064a05940f184b514e2158c16b8b891ac129c6192909121ce051c18c44b5864a07c40a38411096925de0ea8b4b03c625dc2f48cf9196a187c793497783aa2d2c0b281e312ee29c458887b7179129c6192835327f642448738319027a29c412b8d5094e30ad47b7940c92ef07541928b4b02ca078c0f881d112ee2c443db86ad109229c41ac9021053929c698a883092ef0c940ea8b4b02ca078c84890e70f6e0c640a18cc514e225dc81d473f9cee499439f4e7799ee133c68f4d6188224d2a669cb11179340ec514ccf71452047c4fb497799ee25dc08f8a28972b2f2483f83b7172928a682d8cf694273c0c5d749f38b463c9a2b1cb11262a158a4bdc6a71b091d765da8a288e630bc439845638f6e40ea25acee50b3d05961ec816486b707fc6d3416583aa12941ad856302ca0d641d58f4e82cb0d6c2b1835907ba4f6c1e58d5923f210543168cf9082207540f1829504b2439c6a88cc5176a15d49ed862d0d1a146c05d813702da3a7c3488f850d5a059442481190fde12d4524456387ba4f6c1e58d590d1a15d41ad862d06b23e2412c8cf921ce07548fc84150822078c09b869107460c9492d43a38d5a21243f78b4b12f629221adca1323f218b47b7875d19a60d6c20a8cf9082207540f1868d0a3645cc1d187090f6e158c4f991d924b5334e9ed83712122098c4124a138eba0d6c1e583dd23f210543168cf9082207542ba93db03c61a348b981bb14261c243db8cd31cee27ce5da89f299a7146c1ee8d51017605b47c2475d8c5a15d4669875c94270d4c6b0475da1120d4c8fc84150c5a33e4208908b14261d748fe508ba1120d4c0ea8b4b07ba4f6c1e58d5923f210543168cf9082215d40f1868d211542260ea8b4b07ba4f6c1e58d5923f210543168cf9082215d40f1868d1ac24224019908b833204dc662869113e728844f9508987ba) (ReplayFast.packedGroup 6 0x256c49081e312ea078c50389ff1e4a1aa4424858d1c99256e1778e8b132a1c8e354857b1c9912169f08978888b078c2228723090a23cc3c38987172a132c8cc44858e46111424288f28e4711140f181650e46256c479851312e225cc4bad2ad1ce525ce0f18cf3140d25c649a89a292b7059422281e312b6144c58f8aa91369256e588862703c649945988f288e47078c4ad88f30a26143c391495b8c4e26bc9328ad713722cac5a1920f22264e0a49ac4db17291116313938b088a23cc4bc8a3711cf1a9c37e444583c6189c49a938b088a23cc289850f0e46239c490895b13ea27b475c8367048e215431d93a492b7189c9c588e712421a3c289850703c6440c250803509b247ac18b81191da2280c4a6c57b1ad123a675c83671b85239e28989728e4732ec679899e888b189c9c584448dfb1bf44a68e4c888b189c0f180a724621114473895b0d1e2484474850b0a262644780872292b7078c918862711362372473c1e30c4e48c447386c312b6144c4b8495ba46249945558f2891cf26244738a7e926b24d4313938a926b05940f1897511d123ce31381e311b923a631388dc91c3091c19948dd9e36198432f90fa918b48c44c548b19e4a212440b8f2b20fd22a608f886691373d3428785111315219e8d0865f0cd646b2428c587113500d62508034906f145c7a545638c5a158a398c57f0e610cfe346833e903b1054591475d86f2290a060c0890181045e08b88a88b2b23cc46e456381b233ba0acc33d02b104ce0728132862703bc6b7416583c6071c0b280a70b2a0c4c7f98563146e1d943ae8f290d2e2952189c16523fa1654053881d0eca4e2c8f68ce90c8e08141748313201520760b2859506b2029c4a58d868ecb0d649fc8d868ebb1b0c513473f84b6256c9024595814e16547c0938b246228622cac165014e158c2bc8a65014e3e045b08b071d0607fc55a457986a64fec6c345639b120592119c647046512464d28ae715ea133c832416583c612440b284b5271629d229fd38b147d12d63138b7e892305940538bf686bf12445834165838e0592110cb6d24ca143c5cd4165814e07540b282210a7e12d4313835f1fe514fe79288490f422d849328ce909233b0c170c119273105960ea8165014e0b8424884b5a4ca4e2c51b4491959247b21adcb4b0c4e24d44e3906516a50b8634986bf014e2d8479480a71d1647b2110c35b04420b841afc8c515bd0d6e79288490f4227bc9328ce91cf627e2170cff303f1088631381f9a71625e49324165814e05940fc8b7103c648c49c58a1c843f087c7db8f2883f305940538f8103c6219c50c8f251092205c1028594831f189c5a693e9023e262a0b2c0a717ee078c79288490f421a4c35f80a7156a05947c081cf031e4a64794826b165905960538ab503f2078c79288490f421a4c35f8f8102ca3ca426c897f03fe44da0fcc1e31e4a21243d080a703f208847c0926504d64a6456e42219e4a21243d086930d7e27bc7948b4d0c5627040ff926083f328e4522850f15b5063e52c8a390a162b6a0b2cb611061045e043808b0a01029e08b80a70c6a33e2053c1170ae6029c34683e507a2053e88184a11ad1029e0b281170d5215cc0c7814f07ba33e436786dd03f208843a28731014e07242a741f9829e063c0b281e3039209741ad414f831e045c0b286a90ae6078c2f483dd19f21b3c36d86dd03f208843a28731014e021c0429323223a053c71d422185de09749fd8385092107e60c7931502ca078c3598849039209742d1822082cb063c98a8165099607e42528be3022d07e60c7931503c629ec932815b0a7e21243b286ae82cb045c67c86cf0d5205940f1835f090a1acc424885110a63fc43f788110f8a207479386c105c22c9a0c7c1170c5a33e208bc3d911d20f741e58165096a063c31a811706ba1d7441b88e11ab21a9c23781f90af215dc09e832307124d7c14d8295012e0b8a0fcc75d0d4e1a341ee83cb02ca12d40c78635022e0d740f188b1106e23846ac85631ac211bc00f81f90e7e01ac662473f976a289439f483787ba0f2c35386350d1a4f6c2ba8d590d1211bc67f80ba84270d743558212896b045c0c7835d27f21d741c184b516ed1d7608b8165031e0d7435588b104271c447a7418f87b222c4252821303c61acc42487ef1162045c19e88370b463c9c0c7903e842722c408b816503c61d7412e897b0426371c5b58855005a0d9c571497b96224c544f9475d8eba23a645884a48ebb18b40b286ab11621c4408b81e30d1a410c51088e90eb925de353910307ca0f446ac801f0aee3932460c35d1e9d11be827846e8e7f1acc42487ef0e7e3c9a04ac0e3012922c60e481168443088489c8ae5106120de3648f53202d1e4e4608f268e07145c356c1731e95178658d8a81150d045e1ec81168bb74cbc56f45b7823244b22aac6a706aa0e0c6848b768a731afc3608bce8443063c42486ad0cbe4cfa0c7c7ef1161045e0f1818f0442045c2428cf70b6e1b045d344858f0e2d2a190c6c30d822baa170cb8f0642275208bc18f23f2045c28382e11695045e110818f170e045c26884cb10162e4208bc22116a608840b281170c6a063c7458b870d2e2ca40f186b310a61f1442888110aea4f6c8fc86a704de1a3448a89d712222bb437c8b9108220e4c926937b0a5614bc19083630592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36a495d8171201e07446df44f1a5760bbc27684f109e62874354857b1c912876564835306e21b6c848826305de0d2419280ad1f49285e53381ff156d2856822817e8c07091c30148f38d96398c79446b79d7e3b0a193c6a3064e23cc76346a18d421ada508c575177a096c0598e8a804f1c140134a0f8fde1e84506c51125350d4631e862106a1281e0fd816484930b3c1244a03a12a39c24ffce69014d09260ff82491f564a624fac9bd167517ee31185fa93cf083410580388007000c03849cf939e279a4f9c6891d22044c35a45a78b4e08dc53548fd941e23f40ff8a84856b0ad48f349ef8bce4d2a4f6d2d1153127a602c80531dd91dfe9fd877e88ab02140458454843f078c10f45bb83c648e22c4c5190c5e16ec82a4557a0da1a1407e439b8cde23841cd401b86ae146c317842f0b12373c59986790d06155c00d45639fb6158c85e49e381c236b20ccd0e7210e06624a0c7530f92131423389408b2f2a741678b2887830f042cb49e184aa0a6a4eeca5513ab3bc459749cd859e406a4e5c0d91ed127263518ba48ef3037c9d887788cbb11cc32e49c585e63ac24e1cf1505fd27066e984671bb526fe0f1885492c302248f789608d6f179c35b49bd94ca0b3c55a49b984ae1cc2035c29b00d60a721a4d0e726660d224dac3e50945231674888c48247048c0ec49b18d161c1473e44b18a2212c24d6c42f1cd90efe1df84fc935718b433149a18aea368a4cfc519085e28324cec3df014d266e250868f00b24b1a4c8c57504a1262e2f693f292ff2a2459f497d93fa047c5cf497b95aa09245a04979a2f617bc6db497586aa461a438c8710dd525ce5f489718a122eb24b7c11f149518a654f811f133516de31485b6861b0d64186495b966e142459443878b0e2ab42848387040a28524a1c207040a286249ac62914312416351868b1d0a0c6247cc5251a5123de5f4850b16f900ae287802a91e70bbc1b893ca91d3392c4b7467385de40e21c2c2ef12a60d541c283831b09127e24f869d0ce50266353809891cf28242898b7c9163145c45844e189c23b1a462d0df1f1122c62508f849153150406d489b8c5e419c21786c68b6f1afc10385b6902b0bc43538ed50eb9202e21581f68f83348c5304787964e142459a477f85de3d0239fcdbf21591c9612c85da8e43022404282988dfb1aa46ac814b063a08a46fb4099870647fa00dc62f1aaa18547fb809900351b1e7da86148c173cf442e457d8c160d5c2c486830af9182e317852706ae182c95e85888c1705bc80445db8a3640ac08b45b7907a44fc94545958a824e022c6cc1f10ae30da2c4c42f103115f6293842f04a2373c599857c8a7f00dc925452f95820dd2295c21102c912469138be50f3a2e9a1bbc3770e7d12161028980888b10bc07e88f90d0616521afc25120ce18ec59c4351a11e339c40a41f981ca01dc1518fba82fb029c0be8b6d06a2029c0be81f916c2078c433811927320d6a0fcc0a702fa37a4053817d03c6151c1a8835f088a1a5c79486c310ce0fa408c81f90d4e078c0be80a7128e1bf424841f9a4ca07e44a1907e888b078c4338119023e44b45c0435f83c649944ef89fd0d2e3ca4361894713490d46053835f06a247b21afc0a702fa1b240f184450d2e1abc42487a106be0d6a222c17d014e2efa1b1c7c5265d0d6e3558de1152907e693288a9173d063e34784a10f6a3ada0bec1f9031e029c8f6817d06a3029c242417d83f205f40c7c1e3271628dc46e417d888a07e44e3844502ca2c743648445031e078c0538ce91f9e23dc5ae869706a213443e0924d1092182c8a485290a5e14ac3b5820506c615443bf815d02f907e60c78445014e0d6c0fc853f23da239c482858c8a7f0d6c0c7844511ce078c57082e916be16220fcc18f11ce11140c7835b03f214fa2c4c5b7235907e60538485014e078c2c486af1092211c3d08ce903f23b0a2c4d14516fd0d6e0c7844503c6029c1ad91ed126a48c42c493f90b1b136c177851d0d1e078c250912d1f1e0c5c08c8f41124249045b9458983c649949f08a1086b7078c349818f06b6136c458435b814e0d6c242ce8b1f010d6e222818f03c63c9442987c502ca176c79288490f42211c3498acb1da207e679181190b124e3c24e91ea831f063c5a581e311ba063c0f1835a831f063c0fc84850f0e32ea242c1f9031e11140f184850f0e272a242c4852716219c08f8a34890b18845a883e916b507e60c7844503c6121436481f8890b3c9442487ef0f4249943108b51253627120c7c44503c605940c789af2462226c318858d090a32ec689880b06c2132c8a4458d85de1632242cf2510a61f142428511265e2b62242cf25108e399c34986c7133a26ec1748ed111d212b4390418f888a078c053818f090a0bbc2c68f81118a48c4433811f151916361119039236e0c4c28a8eb50a6e10cc72f448583c6271c5a98adf16fe451408f8d6a831f11140f18165014e1a4c9328f250c52214c3e2848505de163439288f3031e285a479d0391d9e46da392cb19023e4fa4515458d82ca26b44c59039236e0d841648724890b078c79288530f8a11140b284850bb62c649368aca890b3c9442987c5135a4cbc4ce4445888a121431388f30a16144c473938b12f91116222848511e6251c5a54485888a0bbc31381e311e6144c24292311242) (ReplayFast.packedGroup 6 0x9bc13c8273011e36846e4805903d247842ed859b121a260a100c0eb1baa030c06280c701f6375c69c8d1900fa03cc665805d01f2372c22e820104de09e41398da11b921df481a8ddf0be20a9c73791db0a623f143f542018186031406380fb1bae34e468c80f31996117406e896d107503ae07d8dd701f2372c06180c5018e34e468c80f3199611741d8843f01d6472c68140eb81f6375c21f80dd018a09bc13c82731b42372481a85f108461f1c765409581f6375c6ed845d01d6374c0768d1901e603e46658dcb007a03046ea843f009a02541658f54818303cc665803d01f2372c06080fb1bae117406e8017090e3d543f28cd10e6e20ec13782730401005e07c8dcb01e6332c07d8dd708ba031c21c83871b920edc21b85f1002e093619d8788802f09cc15083b700c6093484d81db002e368435a84a907e2278c0cf81a31b16043c6b343f19e1a1cb41f5839b098a401c1dec1411acd0e1e21c83b70e2d03066ef80c101f2372a19dc72d10c1030607d8dd707e21f9c39680f3018103ae6ed833b01d637541de83871a3203bc6e582a70542377c6e4844d0e2d0e1e6ed83870ef303cc665438781f6375c22e80dd1ff22182075c0fb1bae11741c387e70e5a03ac6e580ef01ea030468c40eb81d634641ff839b0b471004665439b914e2172075c0eb19960ffc4558ddc870f03ec6eb80dd090e10fc68c80ef1066372a19dc05f050303b468c405f81f6375c6ed845d01ba01f41408d6700be068c3a488090a6a12f4142c3fd1bb10a0607d8dd71bb6117406e80c7018a02fc079940d1996372c01e828100de1ccc3f688328503332c6e583ff114d0136665803d00ba372c03e80fb1bae117406e80c5087e02542438f5504de09cc3f18cd11b92234402690bd1b160d146e84249a3c23722122ccc7008a09bc1398da104031df46e440c190c2332a059c68b0e0a105a016c02d0b46030413789f1147e080412287c117ce0924059424593e2168c060826f147e3eb46ca8201048a092414042459b2a0a1406042019b2a333c19d82450bb20e1c2d1862f150e0304364895b12322e4c1b382010f7e1ef440b87ad1cce0e6c2c743878b4610bc54380c113223f6c31d824712b60b3c5c983670f7e45dc3d6866506650cee2d189f1018209bc3ed424593e2168c060826f147e3eb46ca824504920cec06082cf0b4609bc4d683871aa6333a19dc0c117ce0a161b38de485032a1c3c340b396061424578402d805a078c7538972805b00b4142868d0b4627c44b98705082e3eb419d8d950aea168c54380c10d9207fc94c87a50f1e02cc1238281059e256a19dcd9512d2092654380c10492256a142c0c10d920a1419d8a7114b2081c477908e8677246434589f10b461c1420b8a4d01810a1606086c9050a081c3bc833b13e2168c060826f147e2a023bcc0c10b4609bc4f887790fb728fc7d6477981820ba43ed85a3121625a2142c5a3150e030413789f1164a2a1451f890b14ce2a0c1248a44805b00b46ca4245950e256a016c5a308722a1c060826f13e205dc0ff8245147e2b4479187a910a600b4359424583fe1b2416789ed0d5e33ec33293170f4a1e0c3c792c9048a0a04142914d007a1de24f6ca3910a527361ab82ef02de00a41a78361048e27321c3c0c104de0e1c556850913d9158e2178562950f071c4f84a8597aa14245cb4a59818209bc4f88b69147e2962522ce5714892a0e5eb850917312a06574850915f9293610386c9211e207c3d48f231f5925a65d3850917c903064f881c70181253e0508a4d085e18dc1288e510c321a0c34286770cfa09544a7896907763dea53fc2091a5a02c2533cafb15cd030606085a29447065c123927892e305bc68d40c18182299c4b88a2294cf29fc364938b1b29288e0608be9018241045338a2312b5299e4f882ef14ce1c4473f813a94cf0cf44f84a2394fe1b24533938b1445299e060904114fe27c453386c927163b4c492c2e90d664644492885294ff0f5448c4a71973a14245ed4a6783c625ca530c7a30592438252ccaef0a122c02529c0bb1e6600e2060c0c1208129360b684a9129d28fe2be825c81831a2c4f8850706ba168c1ea89b126ce28fc0b790750d460bbc777834f0a7e47ec15680c10f1528fe4f885a3136228fa525c6a32065291e105820d2059174e2e985d508fa3d7a392c63106ba0a747dc809d0e49290e0da85c8947f27c41ae850712b63eb451f8509066a2faa51fc35d066a2eba48ccb9b0a122f6208bd2a90aea02cc13183e3022d04c628386c90262246251cc7c51e6d00660318083003125a629380b112d213f251bc7c50ee60e547ee818094574d945fc489b910e226a514c25704c6123a492c1fb0f8a35d23fcc7f902323b0c3cf87a11e321efc4928fd68ff3149c050835d0ff2065a4cfc4a1133d0cd61b380a1265e1efc3d087ad1d8649bc19a4495892a0f5c77549ab8d1a26aa512c3d520c106de23881b6943b02047f746c783a20972279c43f1a7513c65638b7e84c3072c06d41f18422285c63241d1a12209841778da9159206fc0f881d109e107c6192837103e113c61b883532122098c17784f306920c94056920b1b52361c27886c709f9285e97d8a1689e7424413082ef1b524aec0b884f303a310cc0e880da89e742441308ac906e20c9427981f183e2074416f44f385de)) (q (ReplayFast.packedGroup 6 0x134071808d0006022c03c40e18116218403cc4f900f2362a055c4f91bb502466658da11b9633442254079809a35340bc81030e521cac3af873702c201346a68179002e067c0ce8ddb1ba211dc6a58d3f028100ee4208d188023119c2368547011601346a68017011a010c2b281a710c6376414f84bb002202ac0d281a31ba2359c15f803b1a7e043c6e48dcb04e601e4048817702ea0cb40a18ccb00061ca43c287c91fc23ce203ccdc9009a1cd43c283b71046111c83f85f1101a426c6648da08023376403e846d0116013400b811301be03846658dcb002235241db8823088e41fc4068078822712ec23380632221041e0268d4d0a8e05e403b85651bb103063b0816080ef01346a6810308ce12ec401404f80a63462026c265009e375c2078ccb0246210468c804d1ba6015c6ec88610e521cbc3a987fd00ee12ac09781070212359c6c584c122a501de1328dd90182151c77983bc809f01346e98123002e01dc3f3872d022637540278d1910c20802027c44d009d01de0268dd300ee04d41328dd908b6120c02b81230182151c0a68ccb01ce060c2438d19087221841f3872f083a1ff42cd817d035e135a09ac45b076e375408987e7040203042a380e7030604d4243411384ca376478681af04d101de2558dd30246005c0a68ccb00ee1f9c39688611a320f4c027407784ca37640c181131a3101362d1804d07f6375a026c0771a3200f41da80c10a8e013421c843f1baa022c23a929317e2005c22e845f1bb6377c29d8dbf07f1013643087330fda1cac39b80df0182151c243845f08b2377c6ea808b048a01346e54077824621046eb84011996039c0c187e70e5a441403b8da10e8607aa0c1c1231082375c00b804f0182151c073818284cb139406041238246063468c424d881e332a0f5c3ff1219060e21c844d049a121a0a8c40b1bb105066e487811b95048e0a681831b160ef47b18ccb0e522182076c86101be3fea061c90d1da50306061840b081e0fec6ec8ccb1ba605046b384c101da375405b82691a321f3c4208e99030e0302076cccb1ba637646b384c103d603b2061c14102a237646b380c3010a022c0c88d191baa377420a83ff199602f46e940c39ace375c0a88dd904ca376c0918dd309820a1420a8ccb1a4e3a648a98d8b09f237546a380b70872030a142c151024640a2140c47f01b5048e1328ddb035a015c00b83ff08f6036c7d38fc30d4a19441bd81230fed04d621f8d18802b1f243a983eb002a04d2132cdd708ba05446ec854b0282359c140826504010a0625e81a3100214d2132c0e708ba152c7a44201829a332a0f5c451088e346405b8dd48227044c0d7c4c10779044e430872f0ffa1ca43a980b709aa37542a58ddb028213e40608d66821711742a58bf081db005c236849a81bb11c424d40c384ee3462060d1531b1502f626080b7a77a218204acb7b1acd01b615d84791f29017e071896d012501760a38d66809b117c22e8ddf1abe376a00bc04d00ba362c0768d1902f2353402b8017009a01746c580ed1a3205e46a6810b03d615447e3405d8502005c0268177035e374408980c302ea0d1c6e481eb1bb6069407d8dd708ba037402f8dcb01ea332c02e833b25d9017e00b804d02ee044c0618175068e372404081af1ba20aac0f58ddb034a0b24139877901f6375c0f58ddb08ba005c34286810d0e31ac036805d007a506c3bb8cd113e63752026c0fb1bae07ac6ed845d01ba03b468c80f301f2332c6e5804d0a96376402f81471ace02dc81b80951b1502de01e805d00fa1d8c3ac872d0e7602f442e82cb0121025607c8dcb01e6332c100885680bf07ac6ed801703460694132404d81f203cc0768d1903d6376c04a80b700be01346e980c11ba9025606e80fb1bae07ac6ed845d01da346407980f91b960cbc00b8535050a359c1888dd1054a0252197c8050fd2122a142c1eb1bb6131425e82851ba50a862098dd884cb37441888d6683d702fc06380c51a8a372c0618d391a3203cc66580170d021a1c07d8dd718d621843948785054210e421f8dd5076e13e490b8d8b0be207ac42b81791a9a042c02b80390f1607d46d0909b1b9107ae00b80c5017e09bc13c82731b4237240f580591aae0992150c8610e561cdc01e80170d021a1c06e80c5017e31ac6638045012609bc13982011b4205dc6e48d8b03d601647de826502f2355c1e88e871a99080600b86850d021a1c0628c6b04de09cc6888dc8812b332c01e8dcb00fa005c06e887f114e33440f590a6802f0a0410080bf018e005c0628d451b9603cc66580fb1bae2184663873304de09e413987ed1b423724744805923c240d46ef859b0c220254126c4591ba9080605f80c7002e03146a28dcb01e6332c03e805d0a5203ec6eb80dd087210fc22084431baa255c27c85f11b1608046ef845f054e218439487d51026190c320819d2311080621c801701f6375c21f8dd509f2362c4ab85f109ea13ac05f80c7018a35146e580f3199631ac1c3860d0c0e372434482a104e61bdc100824d049d0806635832d065e37441d08fc081d710046e9409581f6375c06e8f570735005e04a80171ba603ec6eb8ddb0a960a1200bc0c3018a031c07d8dd71bb634e468c80f3199600f407c8dcb0a9637640758dd5040210e400b8ddf076e0a9c21b83f11266104445343f19b96) (ReplayFast.packedGroup 6 0x40a18ccb009a353401f80150022002c0018dd51ba60ec4031808318d602dc13480af1a321f4c0c287331b1601d497c810301ca1c546e581fd074a36840288290802b375c000801501ce017a00ac0031baa002c6e982690fa61ccc000804d1a9a4be402f4011801600046e980031baa01346a680111bae050c665803f01ce010a008c00b0002000c6ea8dd30286332c05b803a801700040d48dd30006013400b800b0022376425d8ddb002a07640238dd708e2172483f879712360df409e80991b0e482c72c40479ba6000400581431996000c6ea804d1a9a00fc07380710e521f1c0238d190f3210e445240479ba6000c6ea843f114900566e980111bb212ec6ed800b0002000c6ea84610a8e157c6eb805f000637540268d4d007e039c03887330fda121c21c843f0f323462008c1470001002e00081470022332c0bb8dd31bb212ec6ed80470392071c005920b0029002e005804e808f071c00081a90022374c6ec84bb1bb60724665804d1a9a00fc0bb80031baa0ec40318083027a0054905800b1a3202140c28d8b0206011c6eb80e7077201c44488038808f17241c48d2c801700040d480031baa374c1d88461002e002c43084710b921ca46a586fb0f8e44a421340159ba6376425d8ddb0022332c0268d4d007e05dc00b80151a32002c07684711efd00566e98dd90976376c00181850ab2140a008c1430003374c6b380110002130415040018002000c6ea8dd3002a1d543eb88a4802b359c02693c51a9900466b38dd3000637540268d4d199600fc00a801104d1005666580011ace374c26284c11bb637640268d4d007e000c6ea8dd308c200546eb80e71eae01c200acdd30006375400a8451114a346419d87d8802b156c00b80dc80231f3c3e98e990e6619b49b040019ace00046eb8dd30022346412680031baa102c05e8dd88023359c0008dd7000637546e98461009a35346358841030a362c0cd80111b96103c665803f01ca05442608071002a1ca2008c84100a60a441d24001887201346a68101000637546e983b100c6020c00b843f1a32014c3cc90e30f2a05dc6c5819b0022039c0748ccb1b960554144828f1bb237246d084c10002077c38d4011833601346a68101002203043aa4011833601346a68dd326c213046ec8155199600fc7844003802201346a680471a320ff46e980491bae002c07181791b16055466580030e52051c6b38941015501262058010808f0edc008844d00a6011c26f83e6808f00442088053002e113405290e31e420034024851b008d01260298017089a029423b902a808f00442088017089a438c790800d009a35340238ccb007e102c6eb80e700e21ca402980a5076e10dc815816d00f1011e2098011802210040248d190022011c00b91bd00da376c6ec8dd309762704008804d1a9a01746c5810302ee103c6eb854b100500460368ddb00ba362c0248d191bb2107c00b80111bae11b422483fb1ba621040bb93b700ed01b60248d19089a01b203cc5f106ba05dc27a8d8b002e31ac0688209035a158412a8dc902be374437a8f8480db13d423b80491a32022c026801718d6438c02983b709d6255c810835d096e03441f38209035a158489a864d0a89017e0a18cca80bb02ac0248d19030a012468c841f00ba375c008844d2019004666580e7002101760248d19108201240c28d188093107c02e80491bb60384665405d8802103c6e98dd9009a35346eb800b01c605e46c581431ace13e46ed854b08b625047a440499996037c008cdd91baa01346a68ccb007e00440858dd68023005c2368011088e126a008c4471bb201346a68ccb007e004403787290ea620044398d670a8e37646658529011601346a6803f002e10346ee83fb1ba6270425d84690a6a377c0d28fb11ba10046206890d12460fec1728dd31a3200440838d8a80874ef4038400b80be016403c8ccb0016372c021890d132609bc04940438016372c03c8ccb00be01642cd885704de09cc124400b80f201741378ccb00be01640268d4d0092040c6c580870202359c00580ff1bae038c021801701da218421f872d1baa356c27c81e91bb6372422e806d2002377c6e881a5143901e6024804d00f2353202fc04d1a9a017c02480798202025202fc05f00bb215c6654049809a3534021805d0092332c076886110ae10e4395826f0e9a0484255807900be24ac2cd841c80f301346a6804300f2012466588610e561d3409084ab10ae09bc07684392526017c02c892b0b3202446e5809384e63d0c6e440918c5a005c9bb405f84de023400b809121823d72024c4011bae01746ec8079009a35340218dd300be10e404981210e961d443af87ff0092376c25d854b09a901261db804d1a9a13e490b8d8b22ae06740248dd08127374c02e8dd90126130404ac1431acd024e6eb80e300ba01e46e9845b082a024c6ee8dd71ba6116c02e8dd901c6122c3f387fb03c6135a049cdd9002e152c2668ddb041213e414f8d8b0286025202fcdd71ba6116c0268d4d0086017a03cc05d1bae038c0268d4d0086375421f80930e721d3c090804d1a9a010c6eb8dd91baa10fc0768ccb01c6024c39e87ed08b2121c266901d01d501766eb804d1a9a010c2098ccb00ba375421f80ec80bb104c6658dd701c6013404683fd1ba6000c394875300f2376c7e6805c80f3))) (q (q (ReplayFast.packedGroup 6 0x1b040ef4055802201540fd81eb14ba009c4c1850d1fe608547418ea5144d00d6347802906b2009c4c181eb14ba143400881190a4624b453a86bf03520f7c81e8907033e29ca014c027130607ac52e8011023228c4014803500ba336c059930302ba02e43d087bf01260e4a05cc027005201744c18011023207ac52e850d01660604046803519b60d5430f82ff03f6213414e40b3806a00a402e8cdb06aa29b4457903d0c3e009c518801102321db43b88eb30f860bfc1ca839303f60b241b083df053a457c0848cc280bb00a4059805d034e288202ec03500ba00a2059c1eb14ba004408c802714920dbc539868b006a00a430f805d144224d428c842f14ca39b42ba85e71982415434f91ce80bb11140c18ff2806b009c51881eb14ba004408c88ad144e4df453a86a700ba0bb40968125006a35647d0405d83d629740088119005229b481e88af14aa130c0d7402983d6297401389830a1a004408c802924d6289a014ca3103d629740138983002204642869307260605740c0802914da1b049ff827b06c2457c50c4029804e260c008811903d62974518850d260e0604046930302ba00a402e8a1906aa096c8368223069a0b9c0fd935a80bb004401381251306023c05c8a3a8053009c4c18011023207ac52e850d1a0e2922013c029004e0cf45134029805229d402e8ff30d7e07ac8428a3b0022046475e885f0ce21fcc14f830280bb29d435f81eb004e289c01490850022046402e8a2104ba20c441e88491d66067c17f8a7303f617b48fc405d8052009c5138bbd14da22bc31a8a750d7e07ac1ab90850022046475e85bb1086216441e82e714e620b47338eb3212e0bfc02e8a6a804f07ac01490850022046436182e9038e28c47618ebd0f3e3fcc51088af1e3229b40138a7511c22fca013c31114e600a40f590850022046417486c314ba3af45108ff3004e0bb2014c1eb14ba004408c8029025629240598a2685db2924059c4c314a900a6008811903d60bb40168a49062229cc0598a75065a442452e8a550a5a00a2196c1eb14ba133452a4311802204640f58a5d06de0c0e0958a4885db04ac008406b8d9e01aa0d3c93502cf0f7c5324011a7320042070c3df007500460f5802d002229cc52480e1146229743ce89830b86078c35988530f8a3b1453981e30d6621243d08a2721e63c8c0fd8167014e3fca0b3ca7303c61acc42487a1144e3c8c0fd8a31124a02f401d40e1802229cc0f58a5d14921e740e3898280230044015c4e91d8d00460f5801114ea292452e802b1306047c0d3402b80561d6c535402b8056262c532402b802229d435f81eb005a292401580e1126a250c9fe83f2805728ec9fe802a81c30d742c38a31115a149c0508eef066a065c8fd8a2702ce038489982e5a5d23cba165d08d14a9060e9ed818280ef08ec03b40ed9b5203b2155c81d19f1038e07190b2854318c44f0429f8a1e12ca10dc67d04350a460e892be851315fc32942858ae627ba00dc01b0af909a628c8594800f192400342658c62379a0eec67f03b90936346902c84931a3472942458d7e1ac210dc6770a79053e347814e84030c0c82341ef8af616020f5c1c9130622b437c851514ea139c5398a550d26078c0cf88490f4207ac17783e914921a3c7c784a1225a136c18b81191e820bfc0fd817d07be226c5328e7314d907ae37c8a7509ce29cc0cf885303aa28c41b18a2683bf289c05b8a6c835f0f7c52441a990623af442482e9033e289c1938a72834f1f8452a4159946e1fd2014c159005215f4250836107aa40f40168e8c83473c8c0fd899c833f078c792419d9c1619ca0cdc7050d3e0e120cac68d2305063e27b82ec830702dc50841619fbe05848a38b4482c31afc36186c118122c4c4a98c0282bf159c53a415598120d9c5a2415188f63dc20a0c51f0e3904d61aa85be824700bc00e9115041d048608f8d06822701642cf410b8c5620f2083c5a903dd040e1188d3082031bb453481ff157103de50b8c5881db0dd416940eb8a22419204fc355053a393c04f82570071038651482530929037626686bf252903060f186ae817b0f5405340b78aea03f4105820d27ba10d401c40af86a6094c1b9834c81570dc41f183cf1ad902560f18e7281270d848af409186b2445c6c340798a4e0d740508a2311fd01de072909b00823cfa03ac7df0fa101b667082351c0d017e66b8ce080bb07ec6c1404f8c623f42026c5f300930d9c4df404783c623b2021d08f103e1ea417c866b07e500ee01d801704220b7402189f5156a2cec53281ff12f21aa402386b3232247346d9884f05ce0d840a587830435011e0c78de0808700ec00b89430086011c9df8848808f1abc34b8aa68087005c918803b83c6005e56282dd0456084450b89790076064462b8f7d01ee29cc0218017027230246a98b13139a2824473851107a62eb2021ca7314721b2a01dcbf5158a2d14539918b0f7e3cda00bc18f005900569808be480230ca4263400f833a4bb2005c191010a0224875800f1185000e06282bb278d000600b804d1a9a000c6ea80010016332c01f83fb076a0ffc6eb8ddd01ce0644038872b0e9a004421c843f1a32438c3cc8177032a014c3ca8d8b0206048425583e71e42294a008c00b199601346a6803f00020fec6eb80e700e21ccc3f68003123a3752005c4010003) (ReplayFast.packedGroup 6 0xf340a44189810602044ae8149243e0f3c4a4416d92ca14641aa863724ee4aa427e842d0293259400f807b01060204449893f12ba3bec286876f243e20b44a4924713ce0a1200fc965070e139c0a4801f04ba0ca4177807f010601f49d1816f07020dfc6c88d0d086634e20b3c07f0102231c8b788b28293052403f808102ce25ac47588df066e1a6c4974167829224fc4b5852d125d052600f869f0e0a059c996814902da4a14952922b03160e2c0c4418b8c221d120c4cd39108905b60a48167003e01fc040816d065236320b6c7050d3e1a2c3a286111d7613d4783414982ce1c1434f801f0d1605243a28611254a3aec27b8f068293059c0a4932d0e0a1a2c0c4818b0dc2113c830860709f24a920b3c705003e1a2c0b681930312062c370882f02ce00b20c9c1ad003e1c1434f868b00fe020c0408d8f0e8a3c1c15f819303ee20bc250802c8327020c03f80811b1e007c382816d0d16064a0d6c01f02da1c14345807f0106020475d81ad1b1e064e3048192835b4a1400f816d0e0a1a2c0c4818b09ee1b844178abb005905b6382869f0d16020c03e80811a421d5c3a2816d250a3aec27b86091d5e186a0b6c7050d3e01f404180811a421d143ab868b1d563c1c0fa84f71a824c3469a83c1060e34f416e8d05098a34ac4ea88a0829301f404083291a39007e1d6807b00fe01f4040814902de227c4b887571a16095c129816d003e357409484311d2d05b62148d5c829305240b3c4a115750526016814913620eb40b3816902da06b41ae807b010601f4040842f129e34841608259092906b60a4895d07aa020c040928882cf01fc03e80811a164164687816711d505261ae868b029200b40d68705105e45ca0d6c3ad00fe01f404088eb077a342c82c8d0f02cf25ac1b388de8293146c1d6835d02920ef42a881ad11610526250868b00fa020434f870501a209b4422814909f2059c38083c5060234721d6c35d0d1602841d683b50e0a146c8b980d1105e20dc01643f180fe02044788e6b11990a161428954876b24fc4b588eb00fe02041da83ad0142146c04e807b12e2007c18f84a71e890eb61d68705077b0ef449f43c983de03f21dec07f010205bc475896b076b237c83b8367125e1ecc43843ad830e062c1ae868b0dc20eb426e802d105d0eb6417907f00590e960ff889c874318c412d852e87371ebc90443898a1a142c4414387805625921c2c5bd24e10df6355803a86f71c9412a80970a8622a21bbc63100750dd606c880a86e7078c9184347816a000219dc0890116032c0668fe68607007418143359b360a52197c5d927590cb67a3829c8657396c6a1843f1cb90c0e01793db06050c7e01c8d5727290c4613683830dfd0c0e36d82151e1d0bb64a18ab4859728cc4c28a7714be1afc9ff4287a6763c9a140cb0f263208ac1408e8126a90a0611588431d021e3c4bd8a8a84f73fa41ea937883db31043704139835a0a02095c1ff040a2ad204ac205012904961ac83ad050e0b4a02bc0b916b9011e092805703c6011c0958539027226740fd83df1a3e23ca09cc139179a18845df413980ae078c9328bcf22fa2f0a023c12500ae132c09c869703c6011c33592e5235904e609283d307b247b2092c139099e2e9c0f681250272133c13d80570c42011a0f6c1250272133c13d81ed00ae2e64181804682730b2c0f6812500ae078c1768bcd060645f44948f2902722eea176c1ed00ae078c5e682ed24ca0c0e3108de085db45f478242cb824a1be429c427b8df215ba0f6c3d502560c7c0f6805703c605f473b81fb11e507b60e4812482571be4092c4a503c6049408c812b04f62f340f6829f83f60f4c0be427b80ae078c8be83d9024a046402b81e310ce2efc268922483db1a5c4e14125899641fa04ac1ff1545015e13d81c904f61be428384cb03da1a5c14f868f220641fc25083d3024a046402b83c907b205f4356878b0cfa02540be81fb24ae067a04ac6c91cc202540a7892117f50a7e14f8a7b07aa378214fc6c9271633aa0f6c4cb03da27942888b8683db1a3c881907f09420f4c092805707920f640be870300721e2c0f6869116b21b2404a814f12422f1213dc27b099600b4250907f22061a3c1e983c907b204944c3817d0e062d843c58691012909ee01684cb1af907ae7618afe83bf468c66c41af9e462bfa0d4c57500b626843028a2a834f3b9c5ef418186ba0342093c4df024d059e9968436825b1994060412587a62e52084c20500b902e6313850b080902ce40b8205231d024e668805c804f015401480351432009c4c181eb14ba1434008811908a60cac53a85d90b6e0f64532405d805201541938a27002204640f58a5d09c20bb202ac0351432009c4c181eb14ba1434008811914e60dbc52481e310ce48c40b38a20806b00a4013898303d629742868011023200d476182ff05f6289c0fd866b064e07443b28a7314da29d42dd836f1eea26745244035802204640f58a5d0f4e1fcc01a82cb149100d63d4885300aa00d43d4802906b2009c4c181eb14ba14340be8a730e1a01747f986cb0d7e1b0c3608a75144e0ddc536405d80521c341ac8635255d01560088119004e260c0f58a5d0a1a1e9c3b8817b02ba06043d48853102200a41ac80351476015402e844308c6154a02ec1fb0f52009c4c181eb14ba143445686cb1d06)) (q (ReplayFast.packedGroup 6 0x58e346814f808e4f6c1ee8a4e829311fc7d3412d8d421b3c6c1407980f21eac6ba412386ae4772070c6711d5902de9d58c42815702ac13a827918ed02ae629827318a9020e9d58c408103020411a82411bc502066e68e0e80ff048c43c407d87aa17ba03dc3a905fd009e351934e803f046403c401b80f6007c00d88490156030434a89550106009c3df80b707220d84119807f03c61acc332807d0102058c0fd81ff133a228c269889c816f02ac0c4802680ff009c00f801b1092030434b81e32462249a013c01f003621240608697004e22ec00f801b1092030434b808300fe020403d895311a62284160892680f7007c00d8849016d009e00f801b1092030434b819f004e24e4041862d003e006c42480c10d2a25542bd807b204e09642f48aa102260922013c01f003621240a480c08037009c00d8083003e03844a980b7833e02dc06040e180361eb400f80c10d2e4824469402781c2009c09683a5117104b600f81fb017a009c3ee82f7050a04b445e4027804e038409688be82931a5c45d412d840e2522013c78d003e26740fd802681c3006c3d0801f025a0be205bc6971271009e055807d010222fc967802680371eb490488df01c202dc00f801b0f1a020c03e80810292029c0be852506ae25243e688b7253e25542bd816f1f2234a40a741498f1a07ec0bf83d9029105fe00f87a105f219bc40b827e829322f40fa88f481c302dc055801f00360e3c35580e0816f02dc2228082816f020c3d0801b003e060c1aa8631108e399c03d8971255e05f40fd805905f219bc173866520da40e40b983611f42258c377863b1642078c4a891d51205006e3d68083016e006c0a488f1241211144664149816e006c0a4826d02fe07ec04184450f5a1e8440b801f05f2064c337827f83c616420bfc07f0f5a1dac041807d241205fc4648971110509b63d68083003e09b40be897124122322136c08301560e3c2178445050602843d1835d01620a847ff414980361eb41ea858701064824136401b85ee05240fd8301003607ec3c680ab003e1aac03e808104fe0b3c02a43018f1a02ac03e8081117209fc167889c85ef1e34055807d12920bdc45c912f11390bde4a4878d00fa02043e6801b916e01fc3d6876b010601f4904817f116a006c43e4149817a007a05bc8530f8a007c21c814905ee02dc18080a712910c0603f87ad0f1a1dac055807d03f607d4904817f116a3b1443e40b788721eb405b8083003e029c0be8971032502de17b807f0f5a1dac041807d241205fc05b819312e2222a05bc08300f602dc46f42f788721eb43c68083003e01ec48780a703f607d445c9209016e23320fac07d0102236a0a4c7dd050a10e4041801f03c607d448f8149246200b41f88953117107d600f81e30fba0a1431388530f8a1eb4055807f010241dc46692650a263b1444241498df2247a041c083003e078c4ae814920f9020e4ae801f03c6020c0a4c82b10960522041c1f5003e078c0418081129223ec053862303f618043378047232107d61ea894882db095c4da4167840a0152055c01f0156078c0b686b311d6059c0e8804682db007c0f180ab11d607d49bf86af0d2a25520b3c2f702da007c055819f00fe020445988e52492059c67d81fb0c6a33e44aa42f7803e02ac0cf88eb0602074417b80ab11d6007c9bf921512a90bde03f808105ee22ca180c01f015607d217bc8e505830814924416d803e02ac0f1816d0d2e249a0b6c6af003d02ae47588490f5a20a4055816c850b020c03e862720f10a0e3d6876b00fe01f490482848327482446c416d9c8a07440c940ab8582212441487a10f1a1dac0e892bb12ba0a0c45f80ab03f605b40b7889282db01fc041807d010205fc17c89150cde18041ef816c8157007c05580a68507007c355807d0102189414181ff00a90b0646f88490f5a48220d4c25b088a06a2142c17f110107d60f18149808e1aca00fc38711d6052400f88be829305240c7c1ff00b9062e3d58f34829305240c4c2cf00b905260fa896500fe01f4040827f0f221dc4817817f03161dd448a401f829225ac0c489650d161be434f8705003e2bfc1aa918716ee0e0c1778953253a13dc0c782530622292c2e28d84803f25943828775003e062414288cd205e047c3b687f1211a234a142c01f0a1a20bc4b287050d160d54160401f831205244b2868b003e226444086f90e0a0d544448285005a20bc160d053230e13b494e4285a55e0e641c4882e831307d44b2818924020e6a0c4c28500fe01f416086f903122e42160c14900fe01f40c4891e850b40bc3b48f19241105261c3814911d5062650a9208829306240a486bf00fe02040fa850d205e1da43b98f1920ee0a1447d8b6f11be060c4a4428580fe02040c481f5205e1da478c90770292111446f426d9192060c47a41f5803e224a0d6c51524ed06264b284e7127d05264ae81890292064e90488de8313052404180810f6220b483e924712aa237c4a4896500fe020431a8d8303f649220a4c14912ba0d540c488fb12ca062c00f80830102224c49f85130a2a487c389894883171c2c49f4189803e0e2435f816d1126418c817416d8c4623ea0a4c9650a320d5431b927702da12a4253814882db1b8c0b6818912ca14641aa863724ee0bdc0b98da51f0906264b2851906aa18dc93b8189005a) (q (ReplayFast.packedGroup 6 0x15bc708819e80330064053816f03660d1412b817f0306064c1aa82ef0d460ca41a491fe803305bc0b981b304ae091c0bf82ef03064fe434681fb041a291c2bb80bb0d221a9c0c4856f00ae078c023884f108e208473380191756384467b921c803320a43d08131146a2d3c5ab89bb250e15c42e5821d0c7a491c08d811d003216c2098c8290c464f9c79389db0262274a0d9c2ef03064fe43468b29092e3a841b081730366083452385770d2206240f190508367125c1aa8635052a0a6c4e58312833f33dc418419396aa2ea49f389d8831305fc41481890cfe1a8c3538b5517522ff45d8856f0c4617ec418841f103214120c4c35505de4fe431a868d0d1212a405d84a7148e095c18f816f1f1105fe31a817f041a33e20bfc2ef022215cc35493f904bd002e00583050ba5058e75e867120b9056e3648e15029f2e6c07589f8827f265c0758a9a825b04444da4113864a0a42088c20b137103fe17c8671095d030653e86251619020642487a100e73c8c52d400f87b202040398573017a07ec00585e907aa1aa402b88490f4204441778325204a003c07f8ea302de0be433580c081ff1a34736813f250503064d7805710921784418400f810202f4005902522020f542f4807302220c94177909d093a015c42487ef03c60d5c4d780a91aa20a241fd83fd0182011c00784af06562c62060c00b01020f5405e807302220c941ab89af00ae21243d081fb05fe0bbc84e81e301fe030493285c68223015c42487a103f60c947918a79159a2b2c56782f90c5619ac10b408180ae21243d080bd03f63c8c1ea87ef07b20204023811127f22354467938d119504462b983cb017a082c071868d02b502061e580bd0416038c34693db01762532039c05710921e842b980bd03f61a3435482f905ce01cc071820b010201cc1ec8111005a13943548635055609bc02b88490f4202f40fd82ff05f20b9c79185e903c6011c089808527f2471c86e41138d5215cc05e820b01c6097a088c0bd07b2015c42487a103f60be4338866b07aa1fbc4188111008e12bc67b411180ae21243d08573017a07ec17c80730416038c173868d0d5202069ed813680e7015c42487a1017a07ec17c82e70cd601cc84e8081106203fe2f485730c5a044c3548d9d00ae21243d080bd03f63c8c1ea81e31cda3d0c27d902710ea13c4809863b27ee2152040c0730bd20f6401685730c5a044c05e86a91b3a4f6c10788651b0101ce1ec8047071e02f481291010bd20f5402b88490f4207ec17c82eb05ce1a3435481e3262a0b7404c802d09ca383c40e807319c6378c04081f88183191c316857305de0e0c0ee909c80af03040f186b301fe015c34b86ab228a2efc1ec8e7880af03fc0f186b3008e132c06086950d2e197c3559145178e39e44988bb706e6191c5538e510ece015c52a40ff83c63c9451680c081cf042c5bf40e3841a0f8c05340c3842205f204cc8f30cbe19ac78b401b80363bd2041c01b0e9101a600d874080c3020c64a400fa52647a423c8ed9086d002e354800b032217a4007857307960f746ac828904bd003e354800f103a0f2c005819107ba356484e849d0b3a0f640f185e907aa15cc34683f707fa3a3c0888d5113ce01cc0f4806925860c6c0d98361058e036c03088691cda3f4c27a84ef03a600b404c8b17071a2eb41cb80c321d10266148920d05ba2434165406187ee002c0c885e90d521a342b981e307fa3a3c007881d07960f746ac909d02223544034807306360b1c96181b301b60f644f383611ec2074c04c875d005a0a02007c00b032217a42b9868d0d5233e41ee934b23f20f2c36e8d591ad2003c1fe84010222354411487310636086453785d2801f002c0c883cb0d1a15cc1ee8d590bd21aa41448136801717a42b9868d01c60184144800f025a0f749a583cb001635442548d68801f039c2f4857300c24dac711814f07aa168405a8cdf001e11cc8308e2d1dbe1f4c39980ff010a218469d40ff8bd2018471185a1029e003c23980e707aa41847168edf0f9e3a641ee83cb0ae60a243468d5101fe35a2007c5730bd201849b580b501ce388c144814f001e1072073c17f00c3006c0a785e90ae61a3435485a107ea1734000881b00c2058c31693db23f20fec08982ab13ce35a47a18e3519be39b46f880e709ea13ec154914d1c7e3c4c6cc416387fa17a4071814f07aa4a4c71683fb1c6a1aa42b9868d0b9a206c747816319da0214279890082c717a4200814f0b9a038c1ec83f71c763a3c0b18e05121a08ac0ea8ed282c70b74875836b15421d7432d414f81c617a435491e900d2053c1fa85730bd21a3431693db0226056e05d8d68829f0fd41ea929307fa10042b985e90d1a3a3c1ee89611ad23544088c111151d038e0b1815b0ae602f42f4828926d6388c0a78e3b02fe003e2f480b519be102c71a800f1c5a11e4512400f81ce116c2f480630b423b7c1d887cb0f9e3c343eb87371d32038c1778aa1143e0c3c0438df11c32003c6cc40e38bd2427407f8d51010a34ec2108d03011e038a07fc0ff022204546bd8ef91b3105fe2f4857305121a34354862d27b6044c527414f8bd215cc144868d0d52053a0adc5e902c618ec35483f70b9a05fc02393db10d2192c1ec8aa125860c6c7fe836103a626fc0ad41638ae617a435491e900d2058c0bfc3fd1c75) (ReplayFast.packedGroup 6 0x19d4366868b01b60ae415d80030dfe053e8bd814e8353011c0f18cb2833f081c4fd40f78d1a1a2c10880f6832b1a3434581f0829f1a2c32a85cf1971052e345917a806b081401a413f97de18f45fb412386ce3c7203cc11900f104761aa81a88237048c12e4097812e027433982ef1c1641b475a816b110d045e2888120817744943378f6c805311dc7d3401b85ba36ba009c20526761012008c05710921e843f7801b141a1be40088013017600b401486c1090a07d2014c6f90022004c2c380bb00ae07ac424401b8df2004400985870176015c424802d03d61b0495181f4802702ec0f181d7023a045c05d805710a61f1409886a7165204741c98395054a0d84427882110921e8442381e30026046c5d38029174624442b882d10b2e1a5409f8aed1e46080c1b2938f03fa08bc2d985b50c7e0ecc00d413f85de0d542aa820114a1047600889d70df2004405d805710921e840f18013005a04740a581dd027e20c20a5c1310d4e1be400880bb00260e0c0a58d631b09052e05d93f105de0e0c353868d0da6461c5bb8ea91c8e052c191810f029e07a41dd414f826202ec16e8047198a017208ec0110d4e1a3402b88471092004c08e838305de4fc44ba849704ae05cc523824d07c605f208ec7a1029e07ec0d9856b1352280408e89e4829f3c8c4d44117808e03aa05dc14f0022015c42487a10df200b435380bd03f63c8c05d82ff032a30944a990170a32264419f86f1022d065602b88490f4202f40fd801105fe047c17c86710df200b435587ef139e12ba009c00f0022067c0be821100ae21243d086f90022067c0be81fb042e254c00981950325004e016821f0025085e008819f02fa07ec37c91ed00ae2124016820f906207d636280ba833f0044098814f00ae21243d081f503ba067c1be41f58df200440a780571092075c0f5c02d1062188424841dd8d8619ac3608bcb05f5075e37c81e3002203fa0cfc38305de125c12b897527e20f1c0b983d7007106260238936829f015c42487a10df204c400889eb06e6075c0148953040a4634612919a81ff2ecc0a740e18112022c7fb401995fe3f3c8794011867a00441ea80110262006459480e100ae214c3e288490f422bb46bf8f2281c32a741b98b9a8033004402b88490f5a1e8437c802d01c207ec0c480191f2e2bfc00f81ea80331be400c80110c5e03840fd81dd06ba028407f8f0f0542357424e82688313015c42490f315fe20c433480ff83c63ab2070c05710921e84067c1af00ae21243d081e301c20be2008c19f00ae21243d086f9002207ec0d784d30fde00b407f401380ae06244244011833e1be4098801900ae214c3e2802d014e033c00881f51f02189c59d894b24ea004a0fac6c3042d004606786c3014e015c42487a110623f3c7918b6d06de04641028010819f029c57f8adf03c6033c583419f8df22e4481f819e80270d747dc837b0025067e02b88490f422bb479181fb014e2d4c43d8b9a8033015c42486f9005a04c40fa820f07aa086400c8321033d086610783d5014e07ec02b88490f42078c37c802d067a06bc0e184d3050d083e0fa86f902620cf4107821d03c62e6c59d8b0704322f6210ec20f03c62a9410b82af0c422e9c5f28b0d0433134c492421780ae21240168830841f015c42481e3005a47b446e81f9960a20c20fac6f9005a015c424825d03ea07e4837883083f31c9c1b98b0483eb1be412e8aa50df209740168057109220c499c80c103ea003c55f8057108e2e342b8811d154d07d602b88490f421be412e80c12532017204cc05710921e840f180a703f602620eec13106f9075e54e8aa707d226620e1cf2319e1024e108809283671aac053807d2695005600a84d3267106b60eb81c30a3e0bd47f6820920e106567918ff4832705f40fd81898f4205fe7918b0682b7078c0a741318262056c0bf8637012105fe0ad8359038e04c40be90f71b0d056e0e38579026214ac4af86f903c61a9c1bc91fd02fe056c34784a1102a062434783250ece0f8401c86fd13890626250868f0d4e242c327899f104e04f4179832282b71be40f1805710921e84355818915e6175c0ad82ed1e450626016805710921fbc0f18831052e1b0c3348bb3095e2b9a0bfc0870112440c2a7836d005a41bc3c941318af20f5409886f9064a0de4007818906b20654186830302fd062602b88490f42078c05381fb005a026604c8f23202505fe36f87090d4e36140658d86827f04fc4d38625131104fe174813f262e18944c0413f808e04fc4c7898d107e265209dc625140904c64ce8517032a0164250868d0d4e4b1a08ec69d128902ee0f1809880170064424805710d60bbc0c183550c6a25d48af8ea106c2091c05d800b023a141c01692770a09002e8af82ef030625d475080191092015c00540bb803202ec1778ea122be25d442480570306002e00585e71759002e2b986a9001502ee1778ea1048e457c1b089750032212402b886b030602ec016811d99ee3e345d786e92196198474a8ba081771dec7c68bfd21962ec200cc2ef03060d549fc8635105205fc0d9824704ae094c00c897522be0d8408e80bb027604c45d340bb8a3634a405d4131927a33dc7c6841f0bfd04762b7811d026206b467b8f8d032620c44df8cba82632ca401681310c4620c2098cb4f16ae1a6431e8e26823b))))) (q (q (q (ReplayFast.packedGroup 6 0x84433b86750ba2104402e823b18c61a2c34781d51cf1011601f801d0b82308402e823b01ee319201ac01d00061a3433b86d90d161b540228c210b7a03dc2088c13053a307c01a8cbf17ea18540234045807e011402e823b01ee3172022c03f003a168400b80030db21b5402285bd196203dc14e8c65197e010403b806f1959011601f85a1002e000c36c86d501ee0a7465f804518c232a40208d0100ed01160228c67195e010403b806f9f063d92022c2a700ba08ec62f8c590e3e0c141858c5b0342311201fc01d0b42005c0018c8b190a305c2e085bd190232340228c2d18fa0c141858c7f188e0acc0d0871f007d01160018c8b01ee315436b868d0db21a2c34786d5011a0a7401d8a1700220594080843908aa1044663827d0156499415e81ad0059007607b8003003a305c3458c55047e015201fccbf1905007600e805d047a03dc609401d848203d200bc40b00de00741fd801701a600fc03f8045195501fe0018c8718c61b6436a8cbf088e021414e8c3702fa04ca022c40b007e307c0018c87003a318c02083fb194201bc3dd85a100fd00fe03783fb002e034c0c88003008a0224072803f01e234b40df8c88807f00740a5806f0bb20fec20593a90112011401f8041024a063405b81c9171500fe1fd8c5d024a00fc0c68c3a829703940448045003a01bc1fd817901e2052c62e8c29007a04920a5c6d500061b6414e868d0d1e3e7c345804100ee1cac39b8125186609e47d18177198205f43148c42824b1a3434581250f7503c600e806f00061a343458c8118aa08fc020812520310396345868f092639e2044c045003a000c0448439088e114462f8c83030e30d2044c045003a01bc1fd801701a6102c0c885d900061a34347808901e24ea465f8053193e317c64183e7008201dc1d787290f924264657847301c90226346868f1f3e011400e806f07f6005c06980030db21a2c36a829d011233040be814b18aa30b461f8fd5033e18a20a5c01d02fa1b5400186d9053a1a34345814b142e30a20a5c06f048200740be868b143504ce3458279158902260bc800302ee021462f8c83186a08f48018f3d1f45021636b86d902660212022c01d00de0fec00b80d30dae1b640228c1d197e111c04280890267225469440d38bb219dc33a82c50ba2052a022c04500de102c1fd81a90322176406980f1275203960de849a81a701141fd8c1b003a304c0018c1700de1a343458c0b011205dc7d187391e1a049476f40899826000c60b8c0b04f21b5436c829d0d1a1a3c7cf868b198205f43148c0c808b0fec60d83b108c206a400e8c130006305c00b806f0872114460580450e721cd478687c721323b7c2118c230b4217c4162865880ff052c037401780de176434686770cea1a2c00b406f881619dc33a867b0cf206940eb81510266007403f83fb081a01ba03bc23b01a501be0018c8b18ca329411d80e5008201bc39487c90ea63bdc76f93bb195a31cc4118077058603ec04481b71ffa0e7c65b8c4b0686313a03fc3fb02ae007463285a10266000c36b86750db203bc2498c75266601fc0a78fcb1fb21b920abc5a102ad06a633b86750cf619e40d2c46d08e23922099c01d026610346324133826605462068c2082670fec0a885a1000601040d28c81194a326c11d80e5054a01bc3948ef7277631b42de8ca7026606a463c8ca301120af469641a5808205441fd85a1000619dc33a840d191632742ea92d30476039415282c500de069407d8729196e1f241048edf195906960d281d283af1034659415182a200740ab8cb7193a06946108c650082000c645823b054a03940e983fb194901de03b8c7a83a7119c44640778be201da0dfc00301ca05e4640827709764eac61f41a9834a11ac44641878476182c02241798006039406f8c2c82a31b5c33c937502a1055e346868b0bdd0546206801d000630846458c6501ca08ec0208d2d0abe1c64037843908a21cac61c87370089053e5178d9e829b000c11c8237182d052e346814a824b16848bd41218b16084207cc68d23f6084400186d90d1e1b5426093ab07de30343e7901f23e23a641969153030e3042042c68d0d1e0edc22383e6803b0164001868d0db21a3c36a82110a7e40441f384510659000e001801d011200bc0428f7721d503d634580548007000c79782b9056e19d433d8f6a80070e9c001806101ea3062030c1430812106c0a68c49191e3254260806081eb071c1ce83a70dae1a3433d86d90d9a1a3c36a80f518b24f0c10891fb024a47c4618826f111e07b442b8179189903d60ea839d074e19d433d80ef27963252077c68d0d161a3c7698b8b040a2ecc5e0400381f2000a00bc5d522f5000e077801700061b5c346868b0cf245ec96980f508f211fc27e40f780b23e4a07ac0ef01ee03d2077c0f701de075a07bc0f903c6005c64c80ef02ae06a2077c6770daa4d9417140038cee1b54001936501de3cc44e580f901b503be07786d500061a3433a868b002e45ec6ce80f5864a03dc0df82d881df078c00bc3251931000e001804703c632640ab8cb28007005c001868d0cea1a2c1fb8151029d000e00b80f900060b5c0df80da80071a3433b86750d163d6c7b782df032a000c8bd401783ae03d407781d307fa1a3c016868b0d1a005c7f48bad04de048473c858c83af272c798868d0cee) (ReplayFast.packedGroup 6 0xd40e4800b03c63c9442987c510921e8434986bf1e52030c09a851302b62b7c0c4c3df15d9056e0d1932f165104d64d481a313ad030e34986bf03c63ca479288490f5a472450289b713523b4492a80491d7212b42fb8330801700d40e481e31e4a211c733884910521afc0c6800f0016030c8e48a05026a2802061c035031a002c0e486c90312238c4f2405587be00d2020c3d9006b010401a81af018501060d78047031a056a01ac1cd031a2fbc0d78035031a0154088818d13f214441ad4035831a2c1c0d7804103da06340f18f2510921e844fc81eb27ce4e0c761870f16da2e6c08c803483db078c7928359026207ae0c686671675074e3338ae6808306bc020818d13f21e7402081af031a27e428681e31e4a21240888b9b160e382487941af835e09ac0e981af039a078c0c681dd960e3c9442487ad0f42369c00f8a0683a701740d781cd039e078c79288490f42063412e813125322ad20e6c017031a2fda0d7c6ab007606bc02b88530f8a21243d687a1031a2cec00f8ec5026106be00b818d17ee074c8f681e3031a2db467992650262143c088419f831a0882098c18d160d01360268332808306345ec4017802e04c40c686f917b1005e37c8011039a005c02081fb0262015c42487a1033e06ba0e6c011002e0104353899a802f04c4008801703ba267200bc2ef07064fc49ce816b1dd2005c0e641dd83f6015c42487a1039206ba098c011037e011c09883df014e07ec0cf81dd12ee00420eec05710921e840e1854703c636c44d18286833f4fc40cf4131837e04c40c68b3b03ba07ac008804700ae212425581e3031a044458381f9124a47b20f5c05710921eb43d0818d0a160cf45b6801f160d07760c6801100ae2124255811103af0f4c0c941d3831a2cea0dfc1310d5600ec0dbc6a7002206dc4cd80a6836f0f7c00841ad8a3605bc0d6407d80fa27fa0d6c357055a3f220d4c433009d025e04b8150834b141c05a802c825f0f5c09741a184b20892078c71101e1030e1e980c283373a0c0cac1fb00c1022604482148317062c92a4111832a002c5cd8055a7f20bbc1e991ed16da0444354875b17ea078c02a851d09b2128472683170d5a0bf202ac055177d04461e98b6d23da2efc5f6811103362fdc09f824509ce2f62088cbed16da47b45df8bf503c6015c42488471052399c02a8947026a2fda02ac6c117b2142c796400b832a0d5417783d900aa2e440058ba30ae2262c5d681e300ae004434a8849109e211c5d78f8d1052208473388551db6425c2d883610c46351c301849680174fe4177909d0222003c1ea8bad1aa2179408a800a80ab0f6402a8bad001e0f645d1835505de2eb402b80111092211c5d788291cce425c1ea8cf6833f166400b419d86aa4ba46b9419597de0f645d3412da7f20bbc096909c800f1d6c00341598d92187c16a811f0bc607ec0ac40078b0e4fe40038fe9031b015c42481e301660172003c0070ce6390c04d8e0a830f18dc28f80b48303047c54e401f9e463b0c0fd801e8007000c19a4179800623120bbc003030105b6001877e82af000c4e241538006209a0a8c0031299034600180d0829f000c548414d800641320a5c0030789051600191728283000ca0341398006198a09bc003125904ce001861a825f000c09b412580061ee2090c003082d03e6001839681ef000c7f140f5800635a2079c003250503c60018e7c81df000c40d40e580064a5a069c0030f6902de0019052816b000c74e40ab8006437a04bc003213d02360018e9e8113000c748408580061b82041c0030d1101fe31893f90ce6096c0ce8aaf1f0d01e699c883080ef025c111406f9bca0172032c1ff059e280c740406180f2298202ac5ed0d46138a022c003028101061ef817c806b12648f5401780060d5417786a716ee05b434440038006005c346868b082a1004969917b02a6326200ec7ed0105000e0018153002d000e00b801d006a01042038c99000631f400b868d0cee19d4345917b00ba175411e80b518b1010601a8c99000631f400b868b0d1e325476980ef046e0d1c62c4035882a005a00ec017003a018464c401d802e104c0018c7d003a064400b86d70d9a1a2c2b480f302720b14000823700a9007620780178d16015402280350b42007400b80030d1a1b6436a804104220a640378065182a30640a68c21275e104465f8c1b183e30741d880f9028a303a032c6d500061b6434682110b16008414c853f23f64f24120823518e231cc2d0868d0d1e0ffc65f8cc918da31bc0508f65025e1f4c0328c3c80df011436a80030db21a3400e80410422162c01082990a7e47ec01a85a1002e1a3c6428c1718d24f240a68c8b27a632fc6648c8301423d9409787d3187e019639992f8808b01140f480592021011600e868b00aa01060208045182608d4628404584760192020c003182e31541188c68806b0074001868d0d1617bc8bd8c21191631cc11a8054803b000c34686d90d161b5400e85ef22f6439c6108c8b006a0104632829504762862020c0030d1a1b6436a81e7024100d6346826f0422000c6458c6504e231ea00ec68d008a00d4108801d182600fe095805c803b00740228035007e005c345868d007608442d0868f00de18ec2de8cb1194a0654632845b0022059411d8041020210e480a8df51ea901be345868d0076)) (q (ReplayFast.packedGroup 6 0x141ea80a703f6369c5764011800a0f5405381fb002200d458a8f230f52214c02b4041800a005c00c835d001618c400886ab008214844d5814c8083001402b88490f4200d41ea80a703f6033a002c0410032004401a8017000a0634355917b03ba2fda020c18d006a004400286ab22f62fdc5838cf31675006600c8011006a002c05e8563006a02f40fd804103c6026400880351f66369c509404187b20062008c0110e8e005a01ac00b006a254c0df8035801600d405e8017177a06b201ac01706ae001400582ef27f6011c0208034808f1aac00581d106ed010612d807720da4ba40b58da300b207ba01ac00b03a20df200bc03507b2002c00b8631000a00d4008811d008e05f40fd80491bf20102024c011000a1edc00580170c6200d408e804702fa07ec03980490f52201c42984cf0bbe1aba024c00b002e18c4002803500220474023817d03f629040088f99109236c4576404787aa00d2020c0811f3100d601a801107a6015c42487a1001600d400b895302fa34940984035806a002c0c6805703a221240eb818d006a002c00b8631034a01044fe89d111c6277a020c05710921fbc3d081d103c606340208ae71e4607ec0be818701fd01060c684b127062bd201ac18d03c6011c01a804113fa2e7c78280ea806b015c42487ef031a00d402489a509622bd2024c057006a21243d0818d1d864e0c4be806b1365011e02b88490f420634023805500fa0124569407d80ae06343338b0680d7078c0c68cf3134901560c68b0900930a7c7914047831a2fdc020c00b002e19cc1b0835504b6015c42987c5031a18c44df863b1ca2162c16483911675005e00b801980ae21243d0800b00ba0634355803b156a074494c8b06802f002c2ba8005036e162400b805d03fe015c42487a105fe06dc17c866b1096078c1ec8a7b01ce49940859017023e271a00bc00500ba005c05e8abd13320f7c0fd8cfb0302495a00bc01713322ac43ce83d91539005e0be81fb000a017455e899919f621243d082ff023244b40c0400f957a0b3c59e4005802e1be400780410032005c002800b1fca18c402082f305e20b9c343805710921e8428a80b505f207ec0be817704ce09941ae82f903f601aa020c0050d0e078c007800b0af606341af8bf6806b06345cf81d31651005e0058017000a15ec0708687078e0f5c0a84017801e006400282ef00ae21243d0800f031a005c0b281fb02fd005e00282ef001e063402b8849002e064c1ae800b0c621aac3888144802f001417780571092003c0c6800b0c620bcc17882e700224e7c67e8247006a2c1c0c987ad0672057447c8d5a800b003c00b800500331aac295803a800b0f4c008800b00ae211c733800f031a001431d8bf7232e14a400c84930a3e002c3178017085e46fc28083d7229d006600783d30022063402b88471cce002c2bd82510c762fdc73a9196802f002c00b80470032003c0c680411bc1011e0f1800f031a1b240208011033e335200cc00b0af61aa403c801900831c8c0054019801e0064005857b0d52020c24e80571092011c318805710921eb42bd818d0a2a02d4020805b0c762c1c0248b3a8083145405a818d048e2c1c1748333167500d6145835d02f90066005857b0d52015c424800f031a00d4391802d1766010403c8055003101e61aa80fd04b603ca02ac00b0af61aa4041849d00ae21243f7800f031a011c29684af1701011e008800f031a1fbc2578b9e8083002c01a800f00ae15ec35480830c621c8c008802d031a2ecc02084fb20da212440780188083211c733818d201e18ec8cb8bf6806b002c00bc6a91fca15ec0d0812e802b15ec07080c501aa095439f400b808200d4007800b00aa005484890e706e200d402e8325015a0c6402380171ea2051c0a19358802f1aac03e817c8017002c02380c08017015c424800b005a005c5888079006a20c467b83e30f422bb448b8f2303f6003c00a80c30069030602e8017006a002c00a8057109201540f180eb16221e8401680c10c6626a4791929903f626641ac83e31e1e003c061c1b30aee0c9409e821a818327dc4184055802a005c0058035005a09ac588805710921e841ea80a703f6070c41840158d56005c00580350e22005431a8055042603040a78057109220c428c80b71621030631a80a703f6015c4248db1041e141c05b89a280ab005402b88490f42002c01a801700aa0f5405381fb038501563558711031a0d5408880551182188c355871101823ebc5b340c18956078c2698faf074501565f2879d1182281200ac00b00ba030c09a897f00aa005499c893702b6030412e813b1331056e02b88530f8a078c5c980491d7217cc55f4055826a015498a4135806a078c061800b24ca0f6401640c38016015c42487a1002e00d402e931b02be030c09a8831029f0f7c01640c3a636015c42480a703f6083c05381fb1526030c5bf400b806a0f5400541358cd61b0498b8ac2801700d400b800b16fe41cc05381fb008e4cf41ec8a128187015c424878d1ef2214c3e287a11e462d1c5058ec51629002e00581c9006a0f6434986bf03c60f5453d8f0a801700d40058635009b0d640a7400b8392002c06186c9026a0134600905f15f101360f18f2510921eb43d0938305d2281402689b6826b00d40f18f2510a61f1442487a102b600d40c48cf08187) (q (ReplayFast.packedGroup 6 0x13c37c8054809f015c16e803500ba02640ff8e0d009e02a462b40578af203ca029c07900d6015c0aa806100a625d40ae930702f60262029c2e100ae0204097897502ba015c03081550d821be436587a910be1fcc910805280f3254c0354061821a011c08e8061030601aa030c0790df201f4030807a80f3011c08e810d0aea06a40678079010604ba03cc0790219020e0e281b91aba408c89a407b821a012403cc4a107ca011c0868575019e020a030c4c30185015603d805704b9008e2c581e71c9d001e1aa93fb064e074402a80610046361c0034023864e0d549fd802280c30c9c1aa93fb00c2008e3b2802280c30154096909104ae494a02ac32703a24244129825706e20d549fd8825064a439c02a83190046016492983d111ad0156192832706e2424412981d1104a039c32a826f00ee0d549fd90e70632000409e80231ea247c46a7814300da029a003c0510d5242440fd805704ae0dc417780e302aa0d540ea8325063a04f402a820d000a038400383f280ab235c253816c8047014401181712575008e028805706aa015406280d905ae094c07691b7052a3ea414986870db60294011843709fa07542a2405580a20754177805100ae05541aa80730d7e0744040809900fa0154002863500c2011c42193d5105a21ac84b8cf90269018631a83550a320f3c389806101f20b4c8ae8257011d018628c8355053a027c04d81730952036c214850280ab030c02b81550d7e014404c80810c424f5443586cb0f521bac1b082d304ae017410282ff1d9a04ba029c0551a5e2e42028c06100a2390c12d835505c90146029806100a20bbc836825b06aa4ba4318833b00f2045408780970436368a03cc2ef20da096c1aa92e90c620cec44383c91b4613ec04b405180c20bbc8368631067605cc177825b0ce60c243188079110e01440ce406180c20384071800500ae055441e81090b2501860308049011a015c08b8098811f0f8c0b98038811b060c1ea804680c3015c0c180b6809f023c16e80f3185e3832020c51b019e09bc03b806b06ba050403e804104aa030c027808d00c201242618119032e06e46ae80a10c9a04342199068809f146c0b480db0a8210cc72f804e80c30d740a080bf008209642508061021a15d406783e501070f440414061818209bc03b806b00c20f541f08214817f128403e851b04de01dc03582e90d8602fc064c3d3017902fe2858ebd02324b9a05bc0810b0e17c4255811102aa030403986c10be201ac1b183df008e1b2a03dc07b0c5a0092057c12f0d6d020e3538d59010501ee03d80af00ae1b1a057c057007602dc04281d1015d02de09c807a815f015c31c8024810b015c317848e80cb019402e402582de0cf428d8085017e032406580cd004a04e4484408586ae146c04280af016e0394343834b069e0afc0de40e58a363d6205dc6830d0a184c28140b786ae146c19e80570a6e13fc9038687083e10cc23a84790696020402092f706c203dc09a92e100e502be1ab851b010a0cf402b825d016e02bc21992070a0611fc80240b786ae225c1a7834d0d0a4f3a057c7110376098203dc057007501de01a805786ae49740e4835700ae18dc090871107561c8403b405782de4aec28d816f06ae1c4405b805706961a1c281802909fd015e02b800500f6049c28d816f00e60d5c1b080af04ae0a341a081970356039490385030a8a129c25480ba81cb020420f92e1026a1aa40a59217086e40ac05dc1291d2d02be0b78fea80f7146c0b7835704b6155c0bb834d011610cc1d0871080ef06ec0b780af039629fc06d8429240d015e0a3826b06ae146c02b87130ac21c4202bc51b02de0d5c903902b09fe022c1e18d29063d0066371806b028a1fe406040078092001403e81670186001c097807a802b3a0c0354007838e39e4002803b22f60054035835500ee03fc00380570592006203bd17b0d5200ec00a806b05de03c40168049000a058c08f809900ae02f47ce80bb093a07ec0b7851b01ca13fc2818077242d03c636080810af601e202bc03b02fa03c200ac03b005a01248bd86a90d860ba40608057002a4e6c74181950131005631b81910bb2038400a8d9d220e3574097417d807600b4024917b028e01ac06080570c6e01840fd8e8301c210bc67e40578d8600140868e83107a08143f8917f00ad051e1ae925c814f051c053416b840a00120b2c02113d101de9fc807682c318bc1ba4159899a05620a9c0f502a5037628480dc82b71b8c7b941598a1223a20aac15907a605520acc0bd0a2602620aac0490a2202620a8caad11fa4ffc32b414f8bba0d420a6c7a10f5a007a002c00517e9051e002896e828b00140aa413b800a23da09ac00517f904c600292fa825f001491e4127800a214208ec0051fa50436002860e821700147be40ff800a3e2a07ec005162d03ce002822a81d7001468b40e7800a173a071c005180d03860028fe8819f00144b340c3800a2f42060c005168902f60028b7c814f00144c24099800a2822040c005180501f60028be880e70014604406b800a2c4a02bc00514ad015600289d8809300145d64047800a4de2020c00504f500d60028ac4803300145d68b4502c205645044017868a49f2008c13f17d9002e1778082800b002c00c8017002200141ea80a70416038c9ed8126802300440868041006a) (ReplayFast.packedGroup 6 0x1ac6bb8047098a1b3c0cc8bcc807f02a471d804d007e1b3c020403f80ee00fc020c06b008d00fe36990e7007e01048728022815f02a41ff8e3a8153176405240a7803e420a052c06b009100be019802f0042221c1318616804b00943cd40a1804a0542007c025001d001608d8004804f009c002409f804a070204dc02513b9005e0128016813300940af4097804a27d2048c0251395023e0128f30811b2724002408b920a0012044c98b0009021e0128f10810b009451e4083804a3b8a040c645000901f69f9800480f700945bc4079804a461203bc797000901ce01286f280e33a3c002406f89d20012035c6a3000901960128b1c80c300940ec405b804a2cea02bc02505c501560128b3e80a7009459e40518bd60012027c02505b901362f6800480931aec00240478d720012022c025166d00f61948004802b001402285ed009236f4274879700ba00541028bf6802b01740248dbd040a0014012805d09d21e5c02285ed0bd601246de804d1c6e00440ff8b3b156a394401e8dff236e08bc00a800106ce4ccc709403d800a009402285ed009236f40ff8ab50c622cec2f5803d02ba0b248ec818b00020054023819c809b0014012805d09d21e5c02285ed0bd601246de865516f237fc11789f5000218c41c281f3033101160228e34809300143228005098e00140228e350bda00f435180491c66016427b80888093001401284e91c62011471a85ed0a7e012425d8e1d08120fe406c89cb21b237fc97a805c80930014012803d09d21a8c35c86cf1c62011471a85ed23f6139c10881fb02ba324c597805d1cea2f4c5db88390a9202e49468af916ba2f3421783d7079101169fe8004807b00142748027000a00942f6803d1b7a011416e88fd1bfe250c4de4047804a36f411781df056a37fa022c03d00ba0114000841503bd0116002803d09d2191402280410da61a8c35c4045800a00f46de85ed09d21e5c32286310caa38dc102801080830094237403d800a17b487b853f23f6084402c831f0072076c0f481e71bd6105402e8005004a09bc27487971b26336497a8dff1e620a3c79d8d371c26037c01e824b1ece01c200dc02502be006a01fc025042204040af82dd1b6500ee02284c8806b1a6434d8bc6805714b45f040258056001200ccbe517d6053c5ec401580ba0814583400580320f64012810d006a0014020803b008e00fa002c02502760054002804d0392005407e8025021a055436587c500e600ec997806a80830054020403f802a01ca01dc005018100d601d8005800a0056012804e800b07540024007803e0822002c0050d5200540038112802b017401f80150c6618d409d80fd0c3e1b2c3d4806b253200d200ac03f0c3e009409d8014807f006401f84a1009101161ed84a2807f009401f8507021a005602280148093001406980190092022c2644049800a034c192803f0d52006442d801f036236ac23f8081024a494c2fe804582d6017201fc005003215cc1e883e5094203d404393ef0aa100961e98018800b00141ec8018800b00648bd8025009e148c09b803f026a00142b6804f0032148c09b810b0b1e207c3d48f230af201aa012c0730d7e07548bd8005003201f402e80b90191007e06a8ec88033033c022801f06a600646c380728033014400f802500a601f4016804900321afc42f87f3018604bc846401f80d6012400f80990d860064672401f80d61b0c029802d00a2006436587a90f66007c0298055000a01ac016801902623a0a02ac3d500a1014e0ea804480a301740288045009202f42878019009e01cc35f86cb0f52014c0e7807d01ba030a029c049008a02649c1800700d5014602480bd0a1e006402780730d7e1b2c3d48045006a07fc94c82ff00d604bc0ea86c6808b0114097804902aa0064683404d80a200ea023c6bf0245011600c80c1008e01cc0278045004a01ac0cd804c804b0214012404d808e01cc02280191d06063c01a404781821b8c35f80490032011c0358145009a02f4287885f0fe6072403d404d80d61fe40378034808f1afc03b802506ae0bbc04280bd0a1e0192022c6f90059006600c811d009a012400c80c3008a006403080730d360134028806b01820d9c023810d0aea014c35b8ec3048e1e7c99b805a80a70724097404580c2014403580c100e62f74022404d8032011c086861f009a060c035805303f60ba417c87a70fe60124364805680a70064023810d030601ac30f804d00fa018403980490d921b14174805319f204d434c80c31cf2056416d85ab093d014e00c861f009a01f403080730a5a030a022c0eb00c2011c38880990a360342020c05500d500661ea861f0032042c048801907aa00143108081021601e400c80c10c3e0f54024810b0df201f406184c3025e05340e287bf0082244c1ca401987aa042c039805500d600641ea810b018601240028621010201f473c80530a5a10bc0224055800e0142022c6c90162120c8b8401987aa00143108081085e1464061869b0216012430f80b5008a030400c806b06ce026402a863b0dd2283c43540558c3e186412380ae80a701f40298048808b0144383804480a704bc261404f80a6151c02786c300c204ec41e87f100aa01ee0248057818639e48bf405580a6151c027813b00c21b0c17482e11d79014e37c807c809f014c03580bd0af2)))) (q (q (ReplayFast.packedGroup 6 0x542f8800d000e00741d8800f0dce380c43682a3004212e4012807306360b9c41a85ad03ca01d41f640259d6a46dc2c1925280430ec486883ea801f12ec033400d8006002c23c847301ae031c04680b100c1000e035800b0092000c294800d091a0ffc2148480801b000c294800b0122023401580230002003c003805b083e381c0068480801f01ac1ff8048800701ac02483ff001601ac02386cf0da6021c3688003001e39042388477004a00a401d8747094200840bc402980d60124026800b018e01dc001809f001e390403f847108ee012c01291ed011a006c01a802d0d79009600580c7011a02c4012400f80d6006c025803500060d84760886b00ee002c04f80c7009201342ec800f091a00a403f8f9a801f01ac0058091018e0124026804b0bb2023401580230002006c03b800d000e0054007807f0053056c0598010800701ac023800b01220364024804d0da61b3c046802323fe482c0568003024a185400cc41f0856001a005c06b00920064206800a803301ac20a804880170064005806b0092013402580470da61b3c01180771f9616e49058002801700640358049009a008c0058e5100ba494c668400b803200cc0358049009a012c02386cf0da6021c021800b09420174025808d0056008c000807700da00dc014400b80d6055c00180ab0b0a00e400581648067012c011803307f10066035804b008e1b440468077011e151400c8d65077e0fe200cc08d00ee01ac023808f0a8a012c03d80150092013436786d3010e00ac011800100ba01148bc805f0a96040c118853f23f601648f18d59199a0c6c1b08018808b01ac024804d00962fb4164804b00d601242ec8053016630aa021c023006701744868cd1009a14fa011c0330046023c048886e8047010c03580470da61b3c024804d0045010e0358043009100ce035804700921b3c369803300870144873403385360a6402890e480370294025807717fe01dc046804d0bb2011402e8bf717d62f4c10284cd175e0f4c00d84b50066010a022c08d005500de000805500d9006e03b805d002a021438c804b0cba00dc00d804500020294201841900da2ffc02ac05f0b5e45a2006c04b010a007400385af083e003425d8bc6806f0134052401b80ee0844080801a806715340154031809a3e042ec80770002012c2328031003a0ec42d783ed0f961f5c21384210be21b042fa843b21f60042018c04d0812024a014cbc7034e13347c64027809608b4010803703e601ac0a980490942009a007c63b08b2107c02580771c0603a4153805d00520004873800f238a37bc0328083180a256402a836906ce0b3c0348efd049d00a602e85a7046a38fc20a8cdc801b012c03b90d70e32380c32e8e41001e0034000400f9c82380c03b90e7008a43648e28065013237040ad81ff157d00362d3840d1c7d001e03b8071000e435c38c82b11c5603ec6b8400780ee012c00e807100520054074845b001a003c0188e55014e001c71740319c8238ac32a86070c1a00c4004400f80ee00ac0258029001e000403180d5003e390471586550c0e183401893cd0be237bc70b81e10aba365c03b806b01de47fc905831b008e01240ba82f10da6013443b858b1f0200b404d8099097e1af2007c077001e007c1628e40801f012c873822d004200cc01b806b008e01243678041199a38bc90b8e40801b005403b802b00960074038802900ba003403c800101060114007809b09820202041c01f0586385a03cc5af17c2014c5ff854d0d7e3c74044900a801b012c02e802b00ee0d8403c84c10102003c0298bff001a0d9c585806b23fd0206025863b00ee16942d7800121ce003403e8e55003e001c86c8dbb00ca02244a1813e80fb38fc0268211012e250c6e0400d8096439c03b8045003e38ac6bc813d044e1ad4006829280f30d8431d8bc701362f4c03c863d04862f3201fc105007e1512014cdfd0052380a038c01d005612ec02d8dfd00ce00542368b6280b7012c00e802b09762f1c04d805b002a019e2a58bb680b7012c03b87190cba011400081070b5e1064036805c808b439c86c806b1c9e011a00ec01d002a103403e401d9bf603a40158077003a152c7108e551f4e052400384570106389470d8081008a12245ba87e50fae109431e8b7e808b146c70d843f1a66438c04e8277030a41fc281867f07720124013c04d07cd007602e8dfb01d201dc5f58b67176e011449d82cd004e1174299801d0915009e03b8c911c4239540038e1b01120204013843b087a2f641978be080af12ec04d402b8056012e0288070805701dc0158e391caa007c05380571c7a01740258ded00b6022c71480650bf2301202dc077005638e472a801f00ae029c71e805d009637b4700805b059e022c71480af0bf22afc054806b1c76011c72790d900cd012e70090e700024d6467a85a7009607a48528e3a815f41a403290e726b233d40259228811701dc01440658c321874367867d008d016e03b802b1c72395400f8057014e38f402e8c9700a60114054863d1c7601540458065009a02e402d408b885e18bc20a861921ce4d6201fc1b5011500ae03b803f178e00ac5ff403f815238ec01f805d00ee010403d8067882a4d62020c07721ce0e14162806b03e600243678046807f14a403b8e3d015e387c033803f262218f4999831503e6) (ReplayFast.packedGroup 3 0x56c0088eb300250016046800100d60124026906f008e1b4c36886cf009e0054531800506c2028c0038009004e00c2004c0010422006c35f80a11b89000e06c800100d6012402386d10d9e01dc027800305de002c006804108fe0c6c0078009002e1402007c06b08fe011c3688e5e801b0bbc06c806b008e1b4c36886cf00ee00bc116831b0c2a019400b80ba8017023400c400381b201ac02386cf011a0004027800303ee058420f8006800701dc04f806b008e1b3c0248001008211e490580ad0265000600d86bf00ee008c035808d0002011c024802b0096013401a800b01ae115c04880030c7611cc23e847f0caa)) (q (ReplayFast.packedGroup 2 0x1764046804f002a000c002800700fa380a003c08d00ee007c01f400580020844015804f0a962ab46dc80571b5d000e0468001009e000c20f8429000d000e000806b00920134001906f011a01dc32a80d7018e036406685d9008e1b4400d8035090214a4002800907a612847498efe80131afc01686bd107a) (q (ReplayFast.packedGroup 1 0x1064108805d000a04ac6dc84c1097632f45218dc0800f000402740038096000a002c0010422013c04a809b1b5d000e035804907fe00040358049009a) (ReplayFast.packedGroup 0 0x1e806f011a01dc0038003000200ac052804d0806)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31529 : (runProg 6 (evenMask 217) (s31529,get4 s31529 0) p31529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h100 h107 h109 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z877,(R (R Z5048 u56 56) u120 120),Z877,Z877⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5868,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2744,(R Z7693 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4067,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),Z5236,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,Z6506,Z2024,Z2024⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),Z4548,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),Z5570,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6900,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4917 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u91 Z1591 91),(R Z5755 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2550 121),Z7285,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5105 u84 84),Z940,Z940⟩,⟨(R Z1893 u45 45),Z6022,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2777 62),(R Z7751 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R (R Z4155 u84 84) u107 107),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5278 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6638,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z462 u12 12),(R Z4594 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1392 91),(R Z5608 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2390 126),Z6976,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3327⟩,⟨⟨(R u7 Z722 7),(R Z4970 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1642 80),Z5779,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R (R Z5148 u84 84) u107 107),Z989,Z989⟩,⟨Z1939,(R Z6130 u28 28),Z1939,Z1939⟩,⟨(R Z2848 u56 56),(R Z7767 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4244 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z6795,Z2198,Z2198⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4664 u56 56) u120 120),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1484,Z5648,Z1484,Z1484⟩,⟨(R u109 Z2441 109),Z7024,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3384⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5006,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1701 65),(R Z5805 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z7528 u28 28),Z2649,Z2649⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5177 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z6382,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4412 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),Z5541,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2284 76),(R Z6847 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R Z621 u45 45),Z4716,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u80 Z2490 80),Z7186,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3443⟩,⟨⟨(R u1 Z823 1),(R Z5024 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1756 98),(R (R Z5844 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2681,Z7627,Z2681,Z2681⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R (R Z5054 u56 56) u120 120),Z887,Z887⟩,⟨(R u100 Z1854 100),(R (R Z5872 u56 56) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2749,Z7701,Z2749,Z2749⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5244 u56 56) u120 120),Z1105,Z1105⟩,⟨(R (R Z2053 u36 36) u56 56),Z6522,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z4556 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),Z5576,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2360 62),Z6916,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3294 126)⟩,⟨⟨Z686,Z4923,Z686,Z686⟩,⟨(R u91 Z1597 91),(R Z5760 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2567,Z7292,Z2567,Z2567⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R Z5114 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u109 Z1899 109),Z6046,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2790 62),(R Z7755 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z298,(R (R (R Z4178 u56 56) u84 84) u120 120),Z298,Z298⟩,⟨(R u7 Z1141 7),(R Z5283 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6654,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u76 Z477 76),(R Z4600 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5614 u56 56) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2401,Z6985,Z2401,Z2401⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4976 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1650,Z5784,Z1650,Z1650⟩,⟨Z2623,Z7503,Z2623,Z2623⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨Z1954,(R Z6194 u28 28),Z1954,Z1954⟩,⟨Z2863,Z7792,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),Z4379,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨Z2213,Z6807,Z2213,Z2213⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z580 76),(R (R Z4683 u56 56) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1495 u125 125),(R Z5708 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2455,Z7051,Z2455,Z2455⟩,Z3390⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5010,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z5809 u107 107),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2656,(R Z7568 u28 28),Z2656,Z2656⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5182 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4458 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5546,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6887,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u109 Z629 109),(R (R Z4726 u56 56) u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1563,Z5736,Z1563,Z1563⟩,⟨Z2501,Z7236,Z2501,Z2501⟩,Z3451⟩,⟨⟨(R u65 Z843 65),(R Z5028 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z5850 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u100 Z2695 100),Z7641,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5062 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5966,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2761,(R Z7734 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z268,(R (R Z4110 u56 56) u120 120),Z268,Z268⟩,⟨Z1118,(R (R Z5265 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u100 Z2061 100),(R Z6543 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3018⟩,⟨⟨(R u65 Z428 65),(R (R Z4577 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),Z5583,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2367 62),Z6926,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z691 80),Z4930,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5771 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7356 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R (R Z5124 u56 56) u84 84) u120 120),Z973,Z973⟩,⟨(R u109 Z1908 109),(R Z6062 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2807 126),(R Z7759 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4186 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u58 58),Z6682,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z493,(R (R (R Z4612 u56 56) u107 107) u120 120),Z493,Z493⟩,⟨Z1464,(R Z5624 u107 107),Z1464,Z1464⟩,⟨Z2411,Z6991,Z2411,Z2411⟩,Z3357⟩,⟨⟨(R u71 Z746 71),(R Z4982 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5788,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z7513,Z2634,Z2634⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5160 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u98 Z1963 98),Z6350,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2868,Z7827,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),(R Z4386 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5514,Z1199,Z1199⟩,⟨Z2248,(R Z6829 u28 28),Z2248,Z2248⟩,(R u126 Z3202 126)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4691,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1499 u125 125),Z5713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7140,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3420⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5015,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u98 Z1746 98),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2660,(R Z7588 u28 28),Z2660,Z2660⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3886,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1077,(R Z5189 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6430,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),Z4515,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5550,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u109 Z2328 109),(R Z6891 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3245⟩,⟨⟨(R u109 Z641 109),(R Z4904 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1580 91),Z5742,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2518 57),(R Z7250 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3456⟩,⟨⟨(R u65 Z851 65),(R (R Z5039 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u36 36),Z5858,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2719,(R Z7650 u28 28),Z2719,Z2719⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1863 100),(R Z5990 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2769 u125 125),(R Z7739 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z288,Z4119,Z288,Z288⟩,⟨Z1126,Z5271,Z1126,Z1126⟩,⟨(R u100 Z2074 100),(R Z6562 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3029 57)⟩,⟨⟨Z440,Z4582,Z440,Z440⟩,⟨(R u91 Z1388 91),Z5598,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6961 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3322⟩,⟨⟨Z705,(R (R Z4934 u56 56) u120 120),Z705,Z705⟩,⟨(R u80 Z1635 80),Z5775,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u98 Z2596 98),(R Z7360 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z5142 u84 84),Z980,Z980⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R Z2821 u120 120),(R Z7763 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4215,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z5302,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2191,Z6710,Z2191,Z2191⟩,Z3120⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4619 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1472 u30 30),Z5637,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2430 109),(R Z6997 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3375⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4990,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5801 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2643,(R Z7524 u28 28),Z2643,Z2643⟩,Z3611⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3873,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1056,(R Z5172 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R Z6362 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u120 120),Z7835,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z5532,Z1222,Z1222⟩,⟨(R u100 Z2279 100),(R Z6843 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z592 76),(R (R Z4709 u56 56) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1541 126),(R Z5719 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2484 80),Z7163,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3427⟩,⟨⟨(R u80 Z808 80),Z5019,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 (R u98 Z1752 98) 100),(R (R Z5840 u56 56) u120 120),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2666,(R Z7593 u28 28),Z2666,Z2666⟩,Z3665⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4050 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1088,Z5222,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6466,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4542 u56 56) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2336 109),Z6896,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3256⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨(R u91 Z1586 91),Z5748,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2542 121),(R Z7254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3500⟩,⟨⟨Z859,(R (R Z5044 u56 56) u120 120),Z859,Z859⟩,⟨(R Z1817 u107 107),(R (R Z5863 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z7683,Z2735,Z2735⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z878 26),Z5050,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u100 Z1850 100),(R (R Z5869 u56 56) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2745,(R Z7694 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),Z5237,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,Z6510,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),Z4551,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),Z5571,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6906,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u91 Z1592 91),(R Z5756 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2551 121),Z7287,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R Z5108 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1894,Z6026,Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z7752 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R Z4163 u84 84),Z294,Z294⟩,⟨(R u7 Z1135 7),(R Z5279 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6642,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u76 Z467 76),(R Z4596 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1393 91),Z5610,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2391 126),Z6978,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3328⟩,⟨⟨(R u7 Z723 7),Z4972,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R (R Z5780 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2616,Z7497,Z2616,Z2616⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z992 u28 28),(R Z5150 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1940,Z6142,Z1940,Z1940⟩,⟨(R Z2849 u56 56),(R Z7768 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5309,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R Z6796 u28 28),Z2204,Z2204⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4666,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1485,Z5649,Z1485,Z1485⟩,⟨(R u109 Z2443 109),Z7032,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3385⟩,⟨⟨(R u80 Z794 80),Z5007,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1703 65),(R Z5806 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7529 u28 28),Z2651,Z2651⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5178 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z6386,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z338 7),Z4418,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5542 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),Z6879,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3211⟩,⟨⟨(R Z625 u45 45),(R (R Z4722 u56 56) u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1555,Z5733,Z1555,Z1555⟩,⟨(R u80 Z2495 80),(R Z7205 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3445⟩,⟨⟨(R u1 Z825 1),(R Z5025 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1757 98),Z5846,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2689 u36 36) u56 56),Z7628,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,(R (R Z5055 u56 56) u120 120),Z897,Z897⟩,⟨(R u100 (R u98 Z1855 98) 100),Z5954,(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨Z2751,Z7716,Z2751,Z2751⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4099,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5245,Z1107,Z1107⟩,⟨(R (R Z2055 u36 36) u56 56),Z6526,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2362 62),Z6920,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3302 126)⟩,⟨⟨Z687,Z4926,Z687,Z687⟩,⟨(R u91 Z1598 91),Z5768,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,(R Z7322 u28 28),Z2573,Z2573⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z5116 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1900,Z6047,Z1900,Z1900⟩,⟨(R u62 Z2792 62),(R Z7756 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5284 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6658,Z2136,Z2136⟩,Z3071⟩,⟨⟨(R u76 Z479 76),(R Z4602 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),Z5616,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2406,Z6986,Z2406,Z2406⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4978,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1652 80),Z5785,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2625,Z7508,Z2625,Z2625⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R Z5155 u84 84),Z1044,Z1044⟩,⟨(R u98 Z1956 98),Z6226,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2864,Z7821,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),Z4380,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,Z5510,Z1183,Z1183⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u76 Z582 76),(R (R Z4684 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1496 u125 125),Z5710,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2459,Z7066,Z2459,Z2459⟩,Z3412⟩,⟨⟨(R u80 Z798 80),Z5011,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z5810 u107 107),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2657,(R Z7578 u28 28),Z2657,Z2657⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1074,Z1074⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z4459 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5547,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u109 Z2323 109),Z6888,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z631,(R (R Z4727 u56 56) u120 120),Z631,Z631⟩,⟨Z1569,Z5737,Z1569,Z1569⟩,⟨Z2507,(R Z7238 u28 28),Z2507,Z2507⟩,Z3452⟩,⟨⟨(R u65 Z845 65),Z5036,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u36 36),(R (R Z5851 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2700 100),(R Z7647 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z5063 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5974,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2764,(R Z7736 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z269,(R (R Z4111 u56 56) u120 120),Z269,Z269⟩,⟨Z1123,Z5267,Z1123,Z1123⟩,⟨(R u100 Z2067 100),(R Z6551 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4578 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2368 62),Z6950,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3318⟩,⟨⟨(R u80 Z692 80),Z4931,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5772,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z7357 u28 28),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R Z5125 u84 84),Z974,Z974⟩,⟨(R u109 Z1911 109),Z6074,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2815 126),(R Z7760 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4187 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5297,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u34 34) u58 58),Z6694,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4614 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1469 u30 30),Z5632,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2420,(R Z6994 u28 28),Z2420,Z2420⟩,Z3359⟩,⟨⟨(R u71 Z748 71),Z4985,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R Z5796 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,Z7518,Z2635,Z2635⟩,Z3596⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3864,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1051,(R (R Z5161 u84 84) u107 107),Z1051,Z1051⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨Z2869,Z7828,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),(R Z4387 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),Z5515,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2254,Z6835,Z2254,Z2254⟩,(R u126 Z3203 126)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4698 u56 56) u120 120),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u126 Z1530 126),(R (R Z5714 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7153,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5016,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2661,(R Z7590 u28 28),Z2661,Z2661⟩,Z3651⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3899,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1079,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6442,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4518 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5552 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u109 Z2330 109),Z6892,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3246⟩,⟨⟨(R u109 Z644 109),(R Z4907 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1581,Z5743,Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R Z7251 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3458⟩,⟨⟨(R u65 Z853 65),Z5040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5859,Z1791,Z1791⟩,⟨Z2723,Z7671,Z2723,Z2723⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5071 u84 84),Z917,Z917⟩,⟨(R u100 Z1864 100),Z6002,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2770 u125 125),(R Z7748 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z289,(R Z4124 u84 84),Z289,Z289⟩,⟨Z1127,Z5273,Z1127,Z1127⟩,⟨(R Z2080 u120 120),Z6574,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u26 Z446 26),Z4584,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1389 91),Z5604,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6971,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3323⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R (R Z5776 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u98 Z2602 98),Z7381,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z982,(R (R (R Z5145 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨Z1926,Z6114,Z1926,Z1926⟩,⟨Z2825,(R Z7764 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4219 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5303,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6713,Z2194,Z2194⟩,Z3121⟩,⟨⟨(R Z519 u27 27),(R (R Z4661 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1475,(R (R Z5640 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u109 Z2431 109),(R Z6999 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3376⟩,⟨⟨(R u80 Z787 80),Z5002,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5802 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2645,(R Z7525 u28 28),Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1058,(R Z5174 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z6366,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2875 u120 120),Z7838,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4408,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),Z5535,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2281 76),(R Z6844 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z596 76),(R (R Z4710 u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1542 126),(R Z5721 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2487 80),Z7165,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3428⟩,⟨⟨Z811,Z5020,Z811,Z811⟩,⟨(R u100 (R u98 Z1753 98) 100),Z5841,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2668,(R Z7594 u28 28),Z2668,Z2668⟩,Z3670⟩⟩,⟨⟨⟨Z194,Z4054,Z194,Z194⟩,⟨Z1092,Z5231,Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z6486,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4543 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5566,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2339 109),Z6897,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3257⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4912 u84 84) u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1588,Z5749,Z1588,Z1588⟩,⟨(R u121 Z2544 121),(R Z7255 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3501⟩,⟨⟨Z864,Z5045,Z864,Z864⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5865,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2740,(R Z7690 u28 28),Z2740,Z2740⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z879 26),(R (R Z5051 u56 56) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z1851 100),(R (R Z5870 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2746,(R Z7695 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),Z5241,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2045,Z6514,Z2045,Z2045⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),Z4552,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),Z5573,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6911,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u80 Z680 80),(R Z4919 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1594,(R Z5757 u107 107),Z1594,Z1594⟩,⟨Z2556,Z7288,Z2556,Z2556⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),(R Z5111 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1895 u45 45),Z6030,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u62 Z2781 62),(R Z7753 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,(R Z4172 u84 84),Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5281 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6646,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u76 Z470 76),(R Z4598 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5611,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u126 Z2393 126),Z6980,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3333⟩,⟨⟨(R u7 Z725 7),Z4973,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1646 80),Z5782,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2619,Z7499,Z2619,Z2619⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z996 u28 28),(R Z5151 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1949 u34 34),Z6178,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2850 u56 56),Z7780,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4250,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6802,Z2207,Z2207⟩,(R u62 Z3181 62)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4668,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1487,(R (R Z5650 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2452 u107 107),Z7048,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3386⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5008,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5807 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7530 u28 28),Z2652,Z2652⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6394,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),Z4419,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5544,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6884,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3231⟩,⟨⟨Z626,(R (R Z4723 u56 56) u120 120),Z626,Z626⟩,⟨Z1556,Z5734,Z1556,Z1556⟩,⟨(R u80 Z2498 80),Z7212,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3446⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1758 98),(R (R Z5847 u56 56) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2691 u36 36) u56 56),Z7634,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5059 u84 84),Z909,Z909⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5958,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2757,Z7721,Z2757,Z2757⟩⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,⟨Z1112,Z5258,Z1112,Z1112⟩,⟨(R u100 Z2057 100),Z6530,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R Z5581 u56 56) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2364 62),(R Z6922 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u80 Z689 80),Z4927,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1603,Z5769,Z1603,Z1603⟩,⟨(R (R Z2581 u34 34) u58 58),(R Z7333 u28 28),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5117 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1902 109),Z6058,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2803 126),(R Z7757 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2143,Z6666,Z2143,Z2143⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,(R Z5618 u107 107),Z1447,Z1447⟩,⟨Z2407,Z6988,Z2407,Z2407⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4980,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1654,(R (R Z5786 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2629,Z7510,Z2629,Z2629⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3861,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1046,(R Z5156 u84 84),Z1046,Z1046⟩,⟨(R u98 Z1957 98),(R Z6254 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2865,Z7822,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),Z4383,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,Z5511,Z1187,Z1187⟩,⟨Z2243,Z6814,Z2243,Z2243⟩,(R u126 Z3200 126)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4686,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1497 u125 125),Z5711,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2465,(R Z7097 u28 28),Z2465,Z2465⟩,Z3413⟩,⟨⟨(R u80 Z799 80),(R Z5012 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u98 Z1743 98),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2658,Z7584,Z2658,Z2658⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1075,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z6422,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4460 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5548 u56 56) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u109 Z2325 109),Z6889,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z632 109),(R (R Z4728 u56 56) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1578 u27 27),(R (R Z5740 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2509 57),Z7246,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3454⟩,⟨⟨(R u65 Z847 65),Z5037,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u36 36),(R (R Z5854 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2706 100),(R Z7648 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5066 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5978,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R Z2766 u125 125),(R Z7737 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z270,Z4114,Z270,Z270⟩,⟨Z1124,(R Z5268 u107 107),Z1124,Z1124⟩,⟨(R u100 Z2069 100),(R Z6554 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4579 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R (R Z5585 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6955,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3319⟩,⟨⟨(R u80 Z693 80),Z4932,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5773,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u34 34) u58 58),(R Z7358 u28 28),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z5138 u84 84),Z976,Z976⟩,⟨(R u109 Z1914 109),Z6078,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2816 126),(R Z7761 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4199,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6695,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3118⟩,⟨⟨(R Z515 u12 12),(R Z4616 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1470 u30 30),Z5634,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u45 45),(R Z6995 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3372⟩,⟨⟨(R u71 Z749 71),Z4987,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5797 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2637,Z7519,Z2637,Z2637⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1053,Z1053⟩,⟨Z1974,Z6358,Z1974,Z1974⟩,⟨(R Z2872 u120 120),Z7830,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4388 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),Z5519,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6837,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4699 u56 56) u120 120),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u126 Z1535 126),Z5715,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7155,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5017,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u100 (R u98 Z1750 98) 100),Z5838,(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2663,(R Z7591 u28 28),Z2663,Z2663⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z3903 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1082,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6446,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z366 71),Z4531,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5553 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2332 109),Z6894,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3247⟩,⟨⟨Z646,(R Z4908 u84 84),Z646,Z646⟩,⟨Z1582,(R (R Z5744 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u121 Z2538 121),(R Z7252 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3495⟩,⟨⟨(R u65 Z854 65),Z5041,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1794 100),(R (R Z5860 u56 56) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2731,Z7674,Z2731,Z2731⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R Z5072 u84 84),Z921,Z921⟩,⟨(R u100 Z1869 100),Z6006,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2771 u125 125),(R Z7749 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z290,(R Z4151 u84 84),Z290,Z290⟩,⟨Z1128,(R (R Z5274 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,(R u57 Z3032 57)⟩,⟨⟨(R u26 Z457 26),Z4586,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u91 Z1390 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 Z2386 126),(R Z6972 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3324⟩,⟨⟨(R u7 Z719 7),Z4968,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1640 80),Z5777,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u98 Z2605 98),Z7393,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R Z5146 u84 84),Z983,Z983⟩,⟨Z1927,Z6118,Z1927,Z1927⟩,⟨Z2836,(R Z7765 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),Z4231,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z6754 u28 28),Z2196,Z2196⟩,Z3123⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4662 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1476,(R (R Z5644 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2435,Z7016,Z2435,Z2435⟩,Z3380⟩,⟨⟨(R u80 Z788 80),(R Z5003 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1698 65),(R Z5803 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z7526 u28 28),Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z6374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u120 120),Z7844,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z334,(R (R Z4410 u56 56) u120 120),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),Z5536,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u100 Z2282 100),(R Z6845 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3208 126)⟩,⟨⟨Z599,(R (R Z4711 u56 56) u120 120),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,Z7166,Z2488,Z2488⟩,Z3430⟩,⟨⟨(R u1 Z814 1),(R Z5022 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R u98 Z1754 98) 100),Z5842,(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2670,(R Z7595 u28 28),Z2670,Z2670⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R Z5232 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z6494 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4544 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5567,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6898,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4914 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1589,(R (R Z5750 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u121 Z2547 121),Z7276,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3503⟩,⟨⟨(R u26 Z866 26),Z5046,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R (R Z5866 u56 56) u120 120),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2741,(R Z7691 u28 28),Z2741,Z2741⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z882 26),Z5053,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 Z1853 100),Z5871,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2748,(R Z7696 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5243,Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z6518,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z415 65),(R Z4554 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R (R Z5574 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2348,Z6915,Z2348,Z2348⟩,(R u126 Z3293 126)⟩,⟨⟨Z683,(R Z4920 u84 84),Z683,Z683⟩,⟨Z1595,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1595,Z1595⟩,⟨Z2560,Z7290,Z2560,Z2560⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1897 u45 45),Z6031,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z2789 62),(R Z7754 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,(R Z4176 u84 84),Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6650,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z473,(R Z4599 u107 107),Z473,Z473⟩,⟨(R u91 Z1427 91),Z5613,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2394 126),Z6983,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3341⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4975,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5783 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2620,(R Z7502 u28 28),Z2620,Z2620⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5153 u84 84),Z1023,Z1023⟩,⟨(R u98 Z1951 98),Z6190,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2862,Z7785,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z322 71),Z4251,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5311 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z6804,Z2210,Z2210⟩,(R u62 Z3182 62)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4682 u56 56) u120 120),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1490,(R (R Z5651 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2454,Z7050,Z2454,Z2454⟩,Z3388⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5009 u56 56) u120 120),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u100 (R u98 Z1739 98) 100),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨Z2655,Z7549,Z2655,Z2655⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5181 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z6398,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z341 7),(R Z4434 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5545,Z1235,Z1235⟩,⟨(R u76 Z2287 76),Z6885,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3232 u64 64)⟩,⟨⟨Z628,(R (R Z4724 u56 56) u120 120),Z628,Z628⟩,⟨Z1557,(R (R Z5735 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u80 Z2500 80),(R Z7217 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3449⟩,⟨⟨(R u65 Z840 65),(R Z5027 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1763 98),Z5849,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2694,Z7639,Z2694,Z2694⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5060 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5962,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2758,Z7728,Z2758,Z2758⟩⟩,⟨⟨Z267,Z4106,Z267,Z267⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨Z2058,(R Z6542 u28 28),Z2058,Z2058⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z424 65),Z4567,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),Z5582,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2365 62),Z6923,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 Z690 80),(R Z4928 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨(R Z2582 u58 58),Z7337,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z5121 u84 84),Z971,Z971⟩,⟨(R u109 Z1905 109),Z6059,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2806 126),(R Z7758 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4182 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u34 34) u58 58),Z6670,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1461,Z1461⟩,⟨Z2408,Z6990,Z2408,Z2408⟩,Z3355⟩,⟨⟨(R u71 Z745 71),Z4981,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R Z5787 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2632,(R Z7512 u28 28),Z2632,Z2632⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5158 u84 84) u107 107),Z1047,Z1047⟩,⟨Z1960,Z6286,Z1960,Z1960⟩,⟨Z2866,Z7825,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),Z4384,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5512 u107 107),Z1193,Z1193⟩,⟨Z2245,Z6816,Z2245,Z2245⟩,(R u126 Z3201 126)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4690,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1498 u125 125),Z5712,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2475 u64 64),(R Z7136 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3415⟩,⟨⟨(R u80 Z800 80),Z5014,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u98 Z1744 98),(R Z5813 u107 107),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2659,Z7586,Z2659,Z2659⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R Z5188 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6426,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),Z4466,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5549,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u109 Z2326 109),Z6890,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3242⟩,⟨⟨(R u109 Z635 109),Z4730,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1579 u27 27),Z5741,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 Z2512 57),Z7247,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3455⟩,⟨⟨(R u65 Z849 65),Z5038,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u36 36),(R (R Z5857 u56 56) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7649 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5067 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1861 100),Z5986,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2767 u125 125),(R Z7738 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z287,Z4118,Z287,Z287⟩,⟨Z1125,Z5270,Z1125,Z1125⟩,⟨Z2071,(R Z6555 u28 28),Z2071,Z2071⟩,(R u57 Z3021 57)⟩,⟨⟨Z436,(R (R Z4580 u56 56) u120 120),Z436,Z436⟩,⟨(R u91 Z1385 91),Z5586,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6957,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3321⟩,⟨⟨Z703,Z4933,Z703,Z703⟩,⟨Z1634,Z5774,Z1634,Z1634⟩,⟨(R u98 Z2592 98),(R Z7359 u28 28),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R Z5141 u84 84),Z977,Z977⟩,⟨Z1920,Z6086,Z1920,Z1920⟩,⟨(R u126 Z2818 126),(R Z7762 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4211,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6702,Z2185,Z2185⟩,Z3119⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4618 u107 107),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1471 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2429 109),(R Z6996 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3373⟩,⟨⟨(R u71 Z751 71),(R (R Z4988 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2642,Z7520,Z2642,Z2642⟩,Z3610⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3868,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1054,(R (R Z5163 u84 84) u107 107),Z1054,Z1054⟩,⟨Z1977,Z6359,Z1977,Z1977⟩,⟨(R Z2873 u120 120),Z7832,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4394,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5520,Z1210,Z1210⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6841 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4702,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u126 Z1536 126),Z5716,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2482,Z7156,Z2482,Z2482⟩,Z3425⟩,⟨⟨(R u80 Z804 80),(R (R Z5018 u56 56) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 (R u98 Z1751 98) 100),Z5839,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2665,(R Z7592 u28 28),Z2665,Z2665⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3919,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1083,(R Z5192 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2018 71),Z6450,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4541 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5555 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2334 109),Z6895,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3254⟩,⟨⟨Z652,(R Z4910 u84 84),Z652,Z652⟩,⟨Z1583,(R (R Z5747 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u121 Z2541 121),(R Z7253 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3498⟩,⟨⟨(R u65 Z856 65),Z5042,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1797 100),(R (R Z5861 u56 56) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2732,Z7676,Z2732,Z2732⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R Z5102 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨Z2772,(R Z7750 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z292,(R (R Z4154 u84 84) u107 107),Z292,Z292⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6630,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u26 Z459 26),Z4587,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1391 91),Z5607,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2388 126),Z6973,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3326⟩,⟨⟨(R u7 Z720 7),Z4969,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,Z5778,Z1641,Z1641⟩,⟨Z2608,Z7490,Z2608,Z2608⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z5147 u84 84),Z986,Z986⟩,⟨Z1928,Z6126,Z1928,Z1928⟩,⟨Z2837,(R Z7766 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4243 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5307 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2197,Z6793,Z2197,Z2197⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4663 u56 56) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1478,(R (R Z5647 u56 56) u120 120),Z1478,Z1478⟩,⟨Z2437,Z7020,Z2437,Z2437⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5005,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R Z7527 u28 28),Z2648,Z2648⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1062,(R Z5176 u84 84),Z1062,Z1062⟩,⟨(R u7 Z1987 7),Z6378,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z7849,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4411 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5539 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6846 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3209 126)⟩,⟨⟨Z620,(R (R Z4712 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1547 u90 90),(R Z5724 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u80 Z2489 80),Z7167,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3441⟩,⟨⟨(R u1 Z817 1),(R Z5023 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1755 98),Z5843,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2675,(R Z7596 u28 28),Z2675,Z2675⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4066,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),Z5234,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z6498,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,Z4546,Z387,Z387⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5569 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6899,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z677 u30 30),(R Z4915 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1590 91),(R (R Z5751 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2548 121),Z7281,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3505⟩,⟨⟨(R u26 Z875 26),Z5047,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z5867 u56 56) u120 120),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2743,(R Z7692 u28 28),Z2743,Z2743⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31529 ok31529)
