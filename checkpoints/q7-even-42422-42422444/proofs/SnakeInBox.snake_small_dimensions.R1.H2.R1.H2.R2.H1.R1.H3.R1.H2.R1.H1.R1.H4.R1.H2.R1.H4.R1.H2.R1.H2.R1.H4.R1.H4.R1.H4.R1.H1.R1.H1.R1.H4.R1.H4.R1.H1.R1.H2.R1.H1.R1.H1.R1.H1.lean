import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35672 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 882795691481792544) (lf 90117)) (node (lf 10773348923200854310916) (lf 1080962878158569516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564335815) (lf 1080987070099095636) (lf 14564335815) (lf 14564335815)) (node (lf 16175177933) (lf 137999715991588) (lf 16175177933) (lf 16175177933))) (node (node (lf 352267) (lf 1035926877187244043) (lf 7674737340853250474026) (lf 352267)) (node (lf 3020201997) (lf 1026915280154820652) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 1080990369439334496) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 134704134553680) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 136353804124171) (lf 111057654497354) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1080983769416679476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004270019068054) (lf 1130496974353940492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211535) (lf 7231754255613330292744) (lf 3211535) (lf 3211535))) (node (node (lf 50029859659795) (lf 7527109335172172431384) (lf 50029859659795) (lf 50029859659795)) (node (lf 860289795624386718) (lf 9150539925943575281722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345441489) (lf 134700241584150) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375437) (lf 909804096851623948) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 118754235842592) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8043618180232095678508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1008926177660502106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 1130522264866586662) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 1026920779659116598) (lf 1071965570347876400) (lf 253969)) (node (lf 7449468971) (lf 963870387895451700) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 1117024664419237990) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105595) (lf 1103500668712976446) (lf 2105595) (lf 2105595))) (node (node (lf 12147925125) (lf 1117015860944044043) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 9150620987438333214772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 1103473178103300116) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 5682263784414951669772) (lf 3277083) (lf 3277083))) (node (node (lf 14832328853) (lf 963886878691065880) (lf 14832328853) (lf 14832328853)) (node (lf 13624729795) (lf 1080989267377553466) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1130517866014703642) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 7969903248337021779988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 117659287257099) (lf 972867686445547556) (lf 4630683653)) (node (lf 12349391012) (lf 9150503889449974857772) (lf 12349391012) (lf 12349391012)) (node (lf 1495239061920104516) (lf 125358687895652) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 1103496269324222506) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 114361558171728) (lf 1695879)) (node (lf 167129056116752) (lf 9150422829054728552500) (lf 167129056116752) (lf 167129056116752)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 17249018097) (lf 1130514570432561222) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782210711) (lf 16107159563) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515673) (lf 9150539923744552026166) (lf 1515673) (lf 1515673)) (node (lf 1558297154224209946) (lf 134700107284500) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 7305586270103599759372) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 117657945751576) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 954875279644983372) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820014244) (lf 134703328296992) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539301) (lf 7674611229068567592982) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 94566456066055) (lf 7674755353052736733222) (lf 581639)) (node (lf 102815948431523) (lf 131955758039084) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 138001997414448) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 116555346771975) (lf 7674755370644922777670) (lf 9731940489)) (node (lf 1482805) (lf 954862084163272756) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 134699301978120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 1103512764146368586) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 774702707247513624) (lf 84122774184073) (lf 84122774184073)) (node (lf 483381) (lf 1080990366620762166) (lf 483381) (lf 483381)) (node (lf 1810637) (lf 134700241125398) (lf 1810637) (lf 1810637)) (node (lf 3277119) (lf 7453250294686092181516) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 1035911485635477528) (lf 2885984291) (lf 2885984291)) (node (lf 1468216364241534982) (lf 131955086573644) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1108012517094375590) (lf 1130496975964553252) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359091) (lf 909809594409762838) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286727) (lf 3506559) (lf 972870983906312224) (lf 286727)) (node (lf 125905692565667) (lf 7527091331768779194412) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027366537) (lf 1026937270387376212) (lf 14027366537) (lf 14027366537)) (node (lf 15906480301) (lf 134701314867238) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887652990688889487364) (lf 131953475354631) (lf 7969903260431649685546) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 1080990365949673516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252525584) (lf 123153758896224) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2039929) (lf 16845832286) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 1026940568519524363) (lf 118754235891800) (lf 46732801122309)) (node (lf 105015777091751) (lf 8486511179185817124916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 675614717875765256) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 8412553050711841521688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17181425848) (lf 1026938375267713082) (lf 17181425848) (lf 17181425848)) (node (lf 140752589652176) (lf 1130493676758532122) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178833) (lf 8781623033578455236620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 1035911484024225803) (lf 7969759141945038684196) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 837764095804915756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1117012568717590618) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107217) (lf 137999850209318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647179) (lf 1116992771199516683) (lf 1071975465952673840) (lf 647179)) (node (lf 11745452199) (lf 1080963978207084596) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 136347898544234) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105581) (lf 1130534361105285182) (lf 2105581) (lf 2105581))) (node (node (lf 7822230218758660702340) (lf 1117018060974129252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 98964503085108) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 137998641790996) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 6272559594774731063308) (lf 3244321) (lf 3244321))) (node (node (lf 14765211796) (lf 8486457120597125791768) (lf 14765211796) (lf 14765211796)) (node (lf 15235375299) (lf 1080990366889197626) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 134700510019610) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 828747003898052630) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 1008900880973791239) (lf 891803990382477350) (lf 13221568645)) (node (lf 12349374600) (lf 8265096202707324796972) (lf 12349374600) (lf 12349374600)) (node (lf 114912724082885) (lf 126458199523430) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 138000118562858) (lf 2007267) (lf 2007267))) (node (node (lf 927837191354318982) (lf 1026932871938015243) (lf 1071975470918910040) (lf 927837191354318982)) (node (lf 3691405347) (lf 8043699249423435006004) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 137997836484616) (lf 14698569875) (lf 14698569875)) (node (lf 2105585) (lf 134703462727750) (lf 2105585) (lf 2105585))) (node (node (lf 7896026205551489900678) (lf 6715389545532692463640) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341787) (lf 131955758121014) (lf 4228341787) (lf 4228341787)) (node (lf 1126020867820241050) (lf 1103512760522489876) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244337) (lf 7305604284502109274124) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 981868290106933272) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 117661435412556) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 138002265882656) (lf 57731273252903) (lf 57731273252903)) (node (lf 3228009) (lf 972859988790083606) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1630343) (lf 918833289090400308) (lf 7969930279830390702118) (lf 1630343)) (node (lf 102266259734699) (lf 8412697176895033917484) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449747535) (lf 1026940570264436826) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 138002668585008) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 8781560015069509140550) (lf 1204243)) (node (lf 1387137825643986964) (lf 981902378591273012) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9002984002601856041108) (lf 1103512759717183496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 138002668699728) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507017) (lf 963869286504759320) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 100064014712886) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1103486372377247766) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195205) (lf 972854491231944716) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 1117024659184746520) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1026938377012543572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 138001058660388) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3252619) (lf 972859989193064470) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 774702701744422923) (lf 12348882976) (lf 548875)) (node (lf 15369347237) (lf 8264961094718503436332) (lf 15369347237) (lf 15369347237)) (node (lf 114362498449544) (lf 1080990368634028116) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438324303) (lf 1130507971215212582) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11611021453) (lf 1116991671687872523) (lf 972870984980430890) (lf 11611021453)) (node (lf 129753983254668) (lf 1116987273641803820) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101206735) (lf 1080990369707769956) (lf 15101206735) (lf 15101206735)) (node (lf 206716307046488) (lf 138004682702958) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12147925139) (lf 1117012563415990362) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841255) (lf 1008905281033994292) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 137998105296908) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162391) (lf 7231862342004387381256) (lf 3162391) (lf 3162391))) (node (node (lf 12550660251) (lf 9150422813661565763608) (lf 12550660251) (lf 12550660251)) (node (lf 4765294659) (lf 981886980462428218) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 137999044444186) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 828753600833699860) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 1116976278524854283) (lf 891813892295540772) (lf 1089541)) (node (lf 15503581351) (lf 7822338316140471222316) (lf 15503581351) (lf 15503581351)) (node (lf 119860593524939) (lf 123159664476256) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507124990160) (lf 138000118186026) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 647215) (lf 117660227526714) (lf 909835988728627270) (lf 647215)) (node (lf 16040452263) (lf 7822257255745224917044) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 1103463281693196296) (lf 5704933443) (lf 5704933443)) (node (lf 1941725) (lf 1130517868833275972) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856673923078) (lf 1117019159478976523) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416639129) (lf 8412553067204515938358) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 1130507970007253012) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 954846692342661144) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 1116994970223198266) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339076) (lf 137999715434528) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440993) (lf 82470351667222) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1035922479140667403) (lf 909828290939273254) (lf 11074183301)) (node (lf 58827831877675) (lf 1080980470344876076) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 136355549724792) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 117661972357204) (lf 7453376422963449479230) (lf 3288473613)) (node (lf 12148170915) (lf 1080976072835170356) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 1103489669972656136) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 1103512763877933126) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 963864888458182680) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 1080983769550897206) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 134700240994326) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 972854491231813644) (lf 3391797) (lf 3391797))) (node (node (lf 53328528744465) (lf 1080987066072563736) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295801989) (lf 1080987069562224716) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 16442441760) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 101165136936982) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1188959098322862084) (lf 117659824873524) (lf 93465468076074) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1117012562409242714) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 16442523696) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 119861129461771) (lf 972886377472131142) (lf 10134659219)) (node (lf 101716973625493) (lf 117659824635956) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130485979237498892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 134704670769240) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 8486313005409049673752) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823216672799) (lf 8265060181606887161914) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 1130512368188047382) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 101164465848332) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 7527082324569524437036) (lf 15235080355) (lf 15235080355)) (node (lf 14430101703) (lf 117661972283476) (lf 14430101703) (lf 14430101703)) (node (lf 61030076801099) (lf 1103492970386636836) (lf 61030076801099) (lf 61030076801099)) (node (lf 3449251) (lf 7969759136447480545306) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817895927611416) (lf 936857579513495584) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 819749698637578284) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 116556689129556) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 1130514568285077542) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13758734477) (lf 918834388602028086) (lf 118759604551728) (lf 13758734477)) (node (lf 4228259887) (lf 1116987274044571692) (lf 4228259887) (lf 4228259887)) (node (lf 16174948557) (lf 1117024664285020260) (lf 16174948557) (lf 16174948557)) (node (lf 1121531563521802424) (lf 1130512370872401982) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295441557) (lf 1035951068658057312) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 9150611980239078457396) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 1130485979774369812) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 101164197412872) (lf 3326231) (lf 3326231))) (node (node (lf 14698373275) (lf 8412634115505134338072) (lf 14698373275) (lf 14698373275)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 1130511268944838682) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 972878684514615316) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 918828887084204043) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 11208532105) (lf 8412634126500250615852) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 1035953272982913124) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1035930175722176523) (lf 936859785516154954) (lf 1433745)) (node (lf 167129056133164) (lf 8412553066105004310580) (lf 167129056133164) (lf 167129056133164)) (node (lf 14430150867) (lf 134699301470216) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 138001863393348) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985504407) (lf 136348502524010) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 8412670160794827784246) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905995) (lf 1130514567077117972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 7969660049559096819724) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 1035945572240769048) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 963886882180726860) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099008066820260036) (lf 16442064928) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 7969732112650693017622) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 131952938418183) (lf 101166210678822) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1008923975818674220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 1008926170412744794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 138001460478000) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 1026937272333533268) (lf 7969930293024530235454) (lf 5435957257)) (node (lf 12282388627) (lf 8043735278220454035508) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1130514566271811592) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 1103500669518282826) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 8486276976612030644248) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998078634) (lf 1008906380545622070) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 1103473178237517846) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 828753600296828940) (lf 3424567) (lf 3424567))) (node (node (lf 10625756950164884619280) (lf 1080989265095852056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311429) (lf 1080990368097157196) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 138004682096672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 891795195900248086) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1187977) (lf 1008905281637974068) (lf 101166479114282) (lf 1187977)) (node (lf 24741897609229) (lf 1008900881645305900) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1117012562812010586) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 134703329247300) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 126458199326731) (lf 936859779476357194) (lf 10403111059)) (node (lf 1098979476296204436) (lf 8265123228703135580212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 1130493675819008012) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260685) (lf 16845176926) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 810731504266543128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457315920) (lf 1130517865746268182) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162443) (lf 7674737324360576057356) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9150566961834990714964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098538) (lf 1130522264732368932) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 7969876230037792391194) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 972867685371379744) (lf 155653)) (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 14027382921) (lf 9150593983432754987092) (lf 14027382921) (lf 14027382921)) (node (lf 16175177901) (lf 1103512761596231716) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 98963160465415) (lf 7969885246033140170794) (lf 614411)) (node (lf 95119232770189) (lf 1080989266438029356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 1035951068054077536) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577781943) (lf 134704671424600) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 14362402942) (lf 1071967769371328586) (lf 1220629)) (node (lf 11437512784544503578646) (lf 9150566944242804670516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076770979996205891734) (lf 134699570036748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 666607517949919240) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 7822257240352062128152) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248542905) (lf 954865384040333370) (lf 17248542905) (lf 17248542905)) (node (lf 1153045214430691536) (lf 137998776467478) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391821) (lf 909804097522712588) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 1008889885857349643) (lf 828753601907441700) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8264979109117012951084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1026940576170016858) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436039342) (lf 134701315244070) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385041) (lf 1035927978913873974) (lf 972888576092618800) (lf 385041)) (node (lf 4228243495) (lf 8043600170231632674868) (lf 4228243495) (lf 4228243495)) (node (lf 16175079633) (lf 131956831404134) (lf 16175079633) (lf 16175079633)) (node (lf 2056429) (lf 134702925856830) (lf 2056429) (lf 2056429))) (node (node (lf 14295408773) (lf 1035953265466703883) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 1035926878798266420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885015) (lf 1130494775867523092) (lf 16711885015) (lf 16711885015)) (node (lf 3293467) (lf 666609712812425228) (lf 3293467) (lf 3293467))) (node (node (lf 14832328845) (lf 8043735262827291246616) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1103500666297057306) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 909808494898135060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 981879282806915079) (lf 828755801064947750) (lf 4630814725)) (node (lf 11141415048) (lf 918828890439909420) (lf 11141415048) (lf 11141415048)) (node (lf 1495239061920104460) (lf 126458199359590) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 1130517867088445482) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 1116994970222805003) (lf 1071971072872398928) (lf 1433759)) (node (lf 1466419) (lf 837768495193604148) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 17249018081) (lf 1103496271203270726) (lf 17249018081) (lf 17249018081))) (node (node (lf 6715326495144419672198) (lf 136348502573176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2039993) (lf 954863185017077814) (lf 2039993) (lf 2039993)) (node (lf 1558295504352788506) (lf 137998642167828) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 7674521151578461880332) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 8412697165899917639704) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 1008923977966157900) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 134703462531104) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 7969759134248457289750) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 94566456066059) (lf 7969903258232626429990) (lf 1122439)) (node (lf 102816082649251) (lf 1117010366875762732) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 1026940568922259546) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 134703730999344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 116555346771979) (lf 7969903275824812474438) (lf 14026940557)) (node (lf 3557187621) (lf 1080980470881746996) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 137997836861448) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 1130534361910591562) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 6862999526919656341528) (lf 101715094462613) (lf 101715094462613)) (node (lf 483373) (lf 1035927978309894198) (lf 483373) (lf 483373)) (node (lf 69825498701915) (lf 137998776008726) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 131951596748824) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1117004866230616140) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720617126) (lf 134701180649508) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391859) (lf 7969930271034297679894) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548871) (lf 14362402827) (lf 118753161773088) (lf 548871)) (node (lf 125906229436579) (lf 7822239236948668891180) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564237449) (lf 1080989269122383956) (lf 14564237449) (lf 14564237449)) (node (lf 1080994217999302828) (lf 137999849750566) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797105876965343236) (lf 131953476034612) (lf 909820589526040618) (lf 9887797105876965343236)) (node (lf 95119165653132) (lf 9150620983040286703660) (lf 95119165653132) (lf 95119165653132)) (node (lf 1513262256791076880) (lf 1117024664016584800) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1693419988264484952) (lf 16443179112) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10182836929063844724740) (lf 1035947767908483083) (lf 1071975465952723032) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 1008905279691817012) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1130512367516958732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 972852292208558088) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426501148682) (lf 8486340027006813945880) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2097342) (lf 1035945574522470458) (lf 2097342) (lf 2097342)) (node (lf 140752589619408) (lf 1130494776270176282) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211601) (lf 7674521155976508391444) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 83571944275992) (lf 765702103586127908) (lf 1597587)) (node (lf 12282290339) (lf 1080966176693501996) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 119861129756762) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419363537) (lf 1103512761730449446) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 647175) (lf 100064014286859) (lf 936856486981271620) (lf 647175)) (node (lf 12819226795) (lf 9150404814656219037748) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 136355549003896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2105565) (lf 1103490773510832196) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 126450951569419) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1117024661063794740) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 134702523645972) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 666609713886167052) (lf 3277089) (lf 3277089))) (node (node (lf 14765211788) (lf 954846691000483864) (lf 14765211788) (lf 14765211788)) (node (lf 8338874188302428700867) (lf 9150620990736868098106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 137999044902938) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 936831191234117654) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 1008900883591462956) (lf 855785095410728998) (lf 10000375941)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 16107880554) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007251) (lf 134701583761450) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1035940071326973963) (lf 12348883038) (lf 1187857)) (node (lf 3691405331) (lf 8265060178308352278580) (lf 3691405331) (lf 3691405331)) (node (lf 8043744303020015894674) (lf 134702523547656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105569) (lf 138001997611078) (lf 2105569) (lf 2105569))) (node (node (lf 7896026205551422750854) (lf 6862963498122637312024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959775259) (lf 1117010367546851382) (lf 3959775259) (lf 3959775259)) (node (lf 1126020867820175514) (lf 1130534358286712852) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3309873) (lf 7453178237092054122508) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 8412724187497681911832) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 1080983771027292236) (lf 15369609413) (lf 15369609413)) (node (lf 56631493189671) (lf 134704133701664) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309929) (lf 936849887629803542) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 918833285130780683) (lf 972868785286086694) (lf 1122313)) (node (lf 102266125508770) (lf 8486484153190006341676) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 1035947768177016922) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 134704670638128) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 7969930297422576746566) (lf 1543675923)) (node (lf 101716973740197) (lf 1008923976355545140) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 134704133898320) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007063) (lf 8043591147639215128600) (lf 119309428007063) (lf 119309428007063)) (node (lf 69823216705591) (lf 1117024661198012470) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1130507970141470742) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342661) (lf 76972793659404) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 131951596912664) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 1035945576267300948) (lf 13893165251) (lf 13893165251)) (node (lf 197919140266084) (lf 1130507971080994852) (lf 197919140266084) (lf 197919140266084)) (node (lf 3375481) (lf 972859989864153110) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 810731504870522904) (lf 972885277557686304) (lf 286739)) (node (lf 12148056197) (lf 819749697295401004) (lf 12148056197) (lf 12148056197)) (node (lf 118760544960648) (lf 1035944470984310868) (lf 118760544960648) (lf 118760544960648)) (node (lf 69826438324271) (lf 1103489671985922086) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758505101) (lf 98964502642695) (lf 8781623050071129653290) (lf 13758505101)) (node (lf 1433647) (lf 94566456573996) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 131956697022564) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315284696) (lf 1103489673596534846) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14295408787) (lf 1117012562409111563) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 8486529193584326639668) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549291054346960920) (lf 134699570495500) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3227927) (lf 828753600028393480) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 837753102030815256) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 1080983769819332666) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 138001058578458) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 747678908312502292) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 83571944439832) (lf 936849888569327652) (lf 872488965)) (node (lf 15503646887) (lf 963882481986666540) (lf 15503646887) (lf 15503646887)) (node (lf 119860459299010) (lf 131956429471840) (lf 119860459299010) (lf 119860459299010)) (node (lf 1153054011731837136) (lf 138001058709546) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 81605370723245044590002182) (lf 981886982408585274) (lf 936857586492899398) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 963872586918740020) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1103464381204840456) (lf 5704933395) (lf 5704933395)) (node (lf 1153058959936815324) (lf 1103500669115629636) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10256632915856606773254) (lf 126452293746699) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 1080966177364590646) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1103489670777962516) (lf 16711884953) (lf 16711884953)) (node (lf 3211559) (lf 7305577262904345001996) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 981902376712224792) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 102263037968442) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 134701314785312) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490145) (lf 7231862349700968775702) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 94565113888775) (lf 936849888703545382) (lf 13221666949)) (node (lf 32438747488291) (lf 9150539918246993887276) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724033677) (lf 16107880574) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 16443179056) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 117661971939339) (lf 7674737351848366751806) (lf 5435957261)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1103490769484300296) (lf 48933972254741) (lf 48933972254741)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 8043555118842196099096) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 9150566945342316298294) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 137998775877654) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 7453223273088327909388) (lf 3506485) (lf 3506485))) (node (node (lf 1297054836638023696) (lf 9150593950447406153752) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369543813) (lf 9150593979034708475980) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526567) (lf 16845094944) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 7674728322658879438870) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188963496369373188) (lf 117659824193547) (lf 891813892698193962) (lf 1188963496369373188)) (node (lf 3288703019) (lf 981879285223211052) (lf 3288703019) (lf 3288703019)) (node (lf 7449731143) (lf 119855224012890) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 16845176880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 123159664713824) (lf 8781623065464292442182) (lf 10403094675)) (node (lf 1098979476296319140) (lf 131955758104628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415303) (lf 1130488178260787212) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 138003205652568) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007049) (lf 810731502924365848) (lf 119309428007049) (lf 119309428007049)) (node (lf 11732412989545260630046) (lf 1080976073237823546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 1103492969447112726) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 7305793435686459179020) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 7822230229749414133804) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 8412697198885266473044) (lf 15503909063) (lf 15503909063)) (node (lf 61030076604459) (lf 1130514568150859812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 765696606027989018) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 117657945825304) (lf 972888576092618784) (lf 1106053)) (node (lf 125906229436549) (lf 7527109346167288709164) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 1117024663211278420) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 1103496269055787046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891648401540) (lf 954863185621057590) (lf 12348882992) (lf 918828891648401540)) (node (lf 7449485359) (lf 6863008549512073887796) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 131956697186404) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410180837560) (lf 1130514569895690302) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99516071190661) (lf 1035951066443415563) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 1026919679543509044) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 134700106776596) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162395) (lf 972852292611670024) (lf 3162395) (lf 3162395))) (node (node (lf 102815008776339) (lf 1080976070956122136) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1008908578226700346) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1103490770692259866) (lf 7181459523) (lf 7181459523)) (node (lf 3178841) (lf 7453376399873705295892) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 954857684640038919) (lf 7969903257133114802212) (lf 1409392645)) (node (lf 12416508041) (lf 8486421102795223040044) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 125358687731812) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 1103490771766001706) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 102261695397899) (lf 972888582535184458) (lf 1695889)) (node (lf 1369121227842879504) (lf 8486340042399976734772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 137997836353544) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 134703328591940) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171548823) (lf 136355548954631) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 8486457137089800208438) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 1103496267847827476) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 666609716973174796) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 117657945587736) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565910645915652) (lf 8412670172889455689804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820260004) (lf 16844718112) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424613) (lf 828753600967917590) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 131952939163692) (lf 1071957877524906022) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1026938374328188972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 1080987070501748826) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 134703328297008) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 1026937269984591883) (lf 7674755369545411149892) (lf 3288604689)) (node (lf 12550824099) (lf 8265096207105371308084) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1103496267042521096) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3285391) (lf 138002266046538) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233365) (lf 774702705905336344) (lf 48930482233365) (lf 48930482233365)) (node (lf 1126004372998078618) (lf 1080989267109118006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843421) (lf 1130494776001740822) (lf 1843421) (lf 1843421)) (node (lf 3522871) (lf 7305658327697637818380) (lf 3522871) (lf 3522871))) (node (node (lf 1297089471455625232) (lf 9150611964845915668504) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125908377182341) (lf 131955086409804) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1103473179177041956) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 8781541974282720559126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253513) (lf 1026919680147488820) (lf 7305793452179133595690) (lf 1253513)) (node (lf 3020251149) (lf 1080987067414741036) (lf 3020251149) (lf 3020251149)) (node (lf 16040730831) (lf 1080989269927690336) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 134703463465030) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 16107880583) (lf 8781587038866296668234) (lf 12013723795)) (node (lf 1499191) (lf 8412697181293080428596) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1103473177566429196) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 138004682096734) (lf 3293453) (lf 3293453))) (node (node (lf 972878684850667656) (lf 8412535036313332006936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457315872) (lf 1103500666028621846) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195211) (lf 7969885229540465754124) (lf 3195211) (lf 3195211))) (node (node (lf 55528894341157) (lf 8412526040109193527340) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027382981) (lf 8412724220483030745172) (lf 14027382981) (lf 14027382981)) (node (lf 1630361895557480490) (lf 134701181026340) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 7453376403172240179226) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 101166210138144) (lf 286725)) (node (lf 12148056227) (lf 810742499382820908) (lf 12148056227) (lf 12148056227)) (node (lf 14564253833) (lf 1008922873220038740) (lf 14564253833) (lf 14564253833)) (node (lf 15906676941) (lf 1130534359360454692) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 98965107064884) (lf 8781541985277836836906) (lf 1155085)) (node (lf 130303739125925) (lf 9150611975841031946284) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 131956428587104) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 138003206307928) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 1008926169741606923) (lf 1071967769371410506) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 981883683269722164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108004270018969750) (lf 137998104920076) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260687) (lf 7969669054559328321544) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 963872585039691800) (lf 50031738707987) (lf 50031738707987)) (node (lf 1556664) (lf 981902378993926202) (lf 1556664) (lf 1556664)) (node (lf 123709823844560) (lf 1130534358420930582) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457357) (lf 8781559983183671934988) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 1026904286984699928) (lf 7969741127546529169444) (lf 1335431)) (node (lf 10847144912192639614982) (lf 8412553061706957799468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 119861129592922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 137999850127398) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647185) (lf 131953610252342) (lf 111056983244848) (lf 647185)) (node (lf 7449468967) (lf 8264961099116549947444) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 136355548954730) (lf 15101206673) (lf 15101206673)) (node (lf 2056413) (lf 138001460740158) (lf 2056413) (lf 2056413))) (node (node (lf 14295670933) (lf 125351439925259) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 131953475797044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 1130496974890811412) (lf 14564384921) (lf 14564384921)) (node (lf 3178785) (lf 6051198665889813790732) (lf 3178785) (lf 3178785))) (node (node (lf 14832279693) (lf 8265096191712208519192) (lf 14832279693) (lf 14832279693)) (node (lf 15235342531) (lf 1026922978078392378) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 134700509937690) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 7969930269934786052116) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 981879285827190828) (lf 7305676356389798494246) (lf 9463472261)) (node (lf 101166211170440) (lf 963886880033243180) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495237412451287052) (lf 131956832125030) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 1103500667370799146) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 102263037575179) (lf 118759604600920) (lf 1695903)) (node (lf 3691421747) (lf 7822338320538517733428) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 2105593) (lf 1130517868967493702) (lf 2105593) (lf 2105593))) (node (node (lf 7895918115861830975622) (lf 136347898544139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1008923976489762870) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 134700107366420) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 7969669056758351577100) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 1080983767537631256) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 131955758301260) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 138001997414432) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178857) (lf 891795194289455126) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1237127) (lf 819754097288069172) (lf 909818391173873702) (lf 1237127)) (node (lf 837765199746654370) (lf 117659287928876) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465223) (lf 1080989269525037146) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 138002265882672) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 131955623518292) (lf 909835982688829510) (lf 14026940553)) (node (lf 3557187605) (lf 9150539922645040398388) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 134699302060040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 1103500669920936016) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507029) (lf 7527082313574408159256) (lf 119307280507029) (lf 119307280507029)) (node (lf 434221) (lf 131953610014774) (lf 434221) (lf 434221)) (node (lf 53332690034719) (lf 134702523662358) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 765688909446594572) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558381068294) (lf 981902380738756692) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9076870067985174806694) (lf 137999715532836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 936831192845123606) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 774702701744422919) (lf 118759604551712) (lf 155659)) (node (lf 12148121765) (lf 963870387358580780) (lf 12148121765) (lf 12148121765)) (node (lf 14564335753) (lf 9150611997831264501844) (lf 14564335753) (lf 14564335753)) (node (lf 1957999) (lf 134702523793446) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 131953475354635) (lf 909820590197129258) (lf 81000834017446539126980612)) (node (lf 129753983303844) (lf 1035922480751755308) (lf 129753983303844) (lf 129753983303844)) (node (lf 14027448525) (lf 131956428750944) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161192) (lf 16845832296) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182981044251920580612) (lf 131956026171482) (lf 1071975465952804952) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 1080987067951611956) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1103492968776024076) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 74773099184136) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 837753100688637976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2097336) (lf 131955758153786) (lf 2097336) (lf 2097336)) (node (lf 1153045214430691536) (lf 1130496975293464602) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244369) (lf 675621314274443284) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 131951596986392) (lf 972867685371478052) (lf 1597603)) (node (lf 15503515811) (lf 9150422824656682041388) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300482) (lf 1026943874704900192) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1153054011731837136) (lf 1130534359494672422) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 385055) (lf 954865384644313146) (lf 107764488323140) (lf 385055)) (node (lf 16040452267) (lf 819754096684089396) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 1103492972534120516) (lf 2007277) (lf 2007277))) (node (node (lf 84022336846697872777953286) (lf 131956831207435) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 131953475960884) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564368537) (lf 138001058529300) (lf 14564368537) (lf 14564368537)) (node (lf 3326241) (lf 828743704692031500) (lf 3326241) (lf 3326241))) (node (node (lf 120956615032972) (lf 1080980469002698776) (lf 120956615032972) (lf 120956615032972)) (node (lf 1613893) (lf 1035930177333149754) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 1130534358689366042) (lf 55531981545509) (lf 55531981545509)) (node (lf 3318163) (lf 972859988789952534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 882806693175001126) (lf 11074117765)) (node (lf 32438747504683) (lf 8486457131592242069548) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 136353804124266) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 138000118644778) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 131955086163979) (lf 130854232637534) (lf 1140957193)) (node (lf 12282405043) (lf 8486421107193269551156) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 138001058430984) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 134703462809670) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 7527046284777389129752) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 117659959017526) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 1103466581167652886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326257) (lf 8781343810401557757964) (lf 3326257) (lf 3326257))) (node (node (lf 104464276209814) (lf 8486511163792654336024) (lf 104464276209814) (lf 104464276209814)) (node (lf 13758931077) (lf 9150566957436944203852) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 138002668584992) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342697) (lf 972878684648833046) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 954862086109429812) (lf 891806189405732906) (lf 9739988966106397196292)) (node (lf 102266259726498) (lf 981879283881033772) (lf 102266259726498) (lf 102266259726498)) (node (lf 6375989323) (lf 1080990369036681306) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 16442441776) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 116557293273172) (lf 936857580453101638) (lf 1812111379)) (node (lf 101716973740181) (lf 1026938374865059892) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 1103463281961631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 1130534362313244752) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 8264952076524132401176) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 131953610178614) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357382577569822) (lf 1103489670912180246) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162439) (lf 891813890684928012) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 1116976278928293912) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 131955758366804) (lf 14430036163) (lf 14430036163)) (node (lf 197920146923622) (lf 1103489671851704356) (lf 197920146923622) (lf 197920146923622)) (node (lf 3408249) (lf 8781623039076013375510) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 819738704125280280) (lf 107758448312352) (lf 548883)) (node (lf 15369412773) (lf 1080963977670213676) (lf 15369412773) (lf 15369412773)) (node (lf 118761216065672) (lf 131955623280724) (lf 118761216065672) (lf 118761216065672)) (node (lf 69826438291535) (lf 1103490771497566246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988677) (lf 98965107228724) (lf 1071950177185366058) (lf 11610988677)) (node (lf 3288719403) (lf 1117024660526923820) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 1117018059967381604) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153058410315284664) (lf 1130511271360757822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136283283) (lf 1026943867054456839) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1026919678201331764) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297240) (lf 1103512759985618956) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3277079) (lf 972878683709308936) (lf 3277079) (lf 3277079))) (node (node (lf 12550627475) (lf 963882480644489240) (lf 12550627475) (lf 12550627475)) (node (lf 6644342851) (lf 9150566947541339553850) (lf 6644342851) (lf 6644342851)) (node (lf 6778806339) (lf 1130507970409906202) (lf 6778806339) (lf 6778806339)) (node (lf 3424597) (lf 7969759133148945661972) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 819749699241558060) (lf 7453376408669798318116) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 8043699245025388494892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516738) (lf 1117015867252473952) (lf 119860593516738) (lf 119860593516738)) (node (lf 140753663541456) (lf 1130507971483648042) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1187975) (lf 981886979388424203) (lf 108863999950918) (lf 1187975)) (node (lf 1071961176664260774) (lf 8043618184630142189620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6107586627) (lf 1130485978969063432) (lf 6107586627) (lf 6107586627)) (node (lf 69826975096895) (lf 1130522266879852612) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 100615582834835) (lf 16106995719) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 1080976072969388086) (lf 12416639129) (lf 12416639129)) (node (lf 9150593986187843240088) (lf 1103490770289606676) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3227943) (lf 7453151215494289850380) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 1008923974476496920) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 1117024661466447930) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603336999258325028) (lf 137999849668640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 7305649325995941199894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 94567060553772) (lf 972878685722574886) (lf 13221798021)) (node (lf 58827831894059) (lf 954857687458938924) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 136353804173432) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 16845832240) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 981901276059746388) (lf 891817186803892286) (lf 2214731785)) (node (lf 12550856883) (lf 918833288486420532) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 1130512367248523272) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 1103496271471706186) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233367) (lf 8264916047727113371672) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 981884782781349942) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810651) (lf 1103472078725873686) (lf 1810651) (lf 1810651)) (node (lf 3522869) (lf 7969732107153134878732) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884619280) (lf 1008889887871205400) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 1008918475173527628) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 16442523680) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457387) (lf 7453376400973216923670) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188963496839159814) (lf 981883683873701940) (lf 936849888971980842) (lf 1188963496839159814)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1117024663613931610) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 134706147213360) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 123159664394251) (lf 1071965570348073030) (lf 12013707411)) (node (lf 1098979476296319124) (lf 1117010367412633652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441649815) (lf 137998104789004) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 1103512765085892696) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 1080962876816392216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719070832476190) (lf 918836587021303866) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332689952801) (lf 1130514567211335702) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 7969876222341210996748) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 963869287846936620) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 981901274113589332) (lf 127008023044291) (lf 127008023044291)) (node (lf 58830516477995) (lf 1103496268921569316) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 972878684917268506) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 117657944915979) (lf 111056983244832) (lf 1204357)) (node (lf 8412526040113556504708) (lf 7822257251347178405932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 131955623444564) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235982) (lf 1130517866820010022) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 139275) (lf 117659959091254) (lf 909835981346619440) (lf 139275)) (node (lf 3154468903) (lf 7527091336166825705524) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 1117018060370149476) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056411) (lf 1103496270666399806) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235077) (lf 131956428505099) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 1035926877456089140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 137998641659924) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195163) (lf 972852293282758664) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952621714) (lf 9150503878454858579992) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14161584323) (lf 1080987068354265146) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 1130512368456482842) (lf 7181459491) (lf 7181459491)) (node (lf 3227993) (lf 7674737328758622568468) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483134469) (lf 954857688062918700) (lf 7969930278730879074340) (lf 2483134469)) (node (lf 12416491657) (lf 918828889097732140) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 131956697907300) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1130512369530224682) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 131953878687802) (lf 111063023206474) (lf 1302663)) (node (lf 1369121227842879504) (lf 837768493851426868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 1130534361507938372) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782161559) (lf 136355549077624) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 954863183674900534) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275530) (lf 1130517865612050452) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 666609717644263436) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 131955757875224) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565911115702276) (lf 1080980472492359756) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1099004218327990436) (lf 134702925594656) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 7674593214670058078230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 131952938418187) (lf 7453376409769309945894) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1035945573582946348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 9150593986731289870426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 138001863180336) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1035944471588290644) (lf 7969903274725300846660) (lf 5436088337)) (node (lf 12550824083) (lf 8412670159695316156468) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1130517864806744072) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 134703731245130) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 1080958478769815576) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998013082) (lf 9150611981338590085174) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 1103475377260806166) (lf 14832804045) (lf 14832804045)) (node (lf 3309885) (lf 7453232280287582666764) (lf 3309885) (lf 3309885))) (node (node (lf 1335331) (lf 1026904286380720152) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 112158642618444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1130494776941264932) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 7674755344256643710998) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 1026919677798285323) (lf 7969876238833885413418) (lf 106507)) (node (lf 3288703013) (lf 9150593961442522431532) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 138001998348358) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 16107880459) (lf 972888576495386698) (lf 14161207443)) (node (lf 34638307680295) (lf 8486484157588052852788) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004270019068102) (lf 1130494775330652172) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326221) (lf 134706147213416) (lf 3326221) (lf 3326221))) (node (node (lf 972878684850651272) (lf 1080963976328036376) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292335) (lf 8412670162993851039802) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401054597152) (lf 134700241502230) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260747) (lf 8781541968785162420236) (lf 3260747) (lf 3260747))) (node (node (lf 55528894275589) (lf 8486313016404165951532) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564253893) (lf 8486511196778003169364) (lf 14564253893) (lf 14564253893)) (node (lf 13355938164155175485482) (lf 137999715909668) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3416479) (lf 7674737332057157451802) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 909820588183601184) (lf 548869)) (node (lf 15369281699) (lf 6863008545114027376684) (lf 15369281699) (lf 15369281699)) (node (lf 14564335813) (lf 8486529211176512684116) (lf 14564335813) (lf 14564335813)) (node (lf 15906676909) (lf 1130496976098770982) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217674757) (lf 98963160465419) (lf 7674755355251759988778) (lf 42334217674757)) (node (lf 130303739125901) (lf 1026915281496997932) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502292496) (lf 1117015860944126048) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1117028512710705334) (lf 16443179102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801155093) (lf 1026940570868416602) (lf 8781623070961850581072) (lf 46732801155093)) (node (lf 101717107957911) (lf 8412724202890844700724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 1130507969470382092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293455) (lf 675614717204676616) (lf 3293455) (lf 3293455))) (node (node (lf 10404224882845061103626) (lf 8043618169236979400728) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17181425848) (lf 1008923976758198330) (lf 17181425848) (lf 17181425848)) (node (lf 140752589652184) (lf 137999044313114) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490125) (lf 7969930265536739541004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 7453250307880231714852) (lf 1597575)) (node (lf 10847144912193109417990) (lf 8486340038001930223660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 131956026818650) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 134701315325990) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385035) (lf 1116992772206690358) (lf 972891874627551280) (lf 385035)) (node (lf 7449600047) (lf 819754095341912116) (lf 7449600047) (lf 7449600047)) (node (lf 16174948497) (lf 16107159658) (lf 16174948497) (lf 16174948497)) (node (lf 2105589) (lf 138001460822078) (lf 2105589) (lf 2105589))) (node (node (lf 117110136283269) (lf 131956696973323) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1116991671688314932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043033) (lf 134700106907668) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211553) (lf 6124985642184786214924) (lf 3211553) (lf 3211553))) (node (node (lf 10335977612) (lf 8412670144302153367576) (lf 10335977612) (lf 10335977612)) (node (lf 14161633475) (lf 1035930175990972474) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 137999044821018) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 972858889681436692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 981879282806915083) (lf 101166210220070) (lf 10000343173)) (node (lf 12349390984) (lf 8043735273822407524396) (lf 12349390984) (lf 12349390984)) (node (lf 1495239061920055308) (lf 1117019165787357286) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056437) (lf 1130522265135022122) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 981896878013235276) (lf 118759604682840) (lf 1695919)) (node (lf 3959873587) (lf 963882482523537460) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 134699301601288) (lf 14698569923) (lf 14698569923)) (node (lf 17248952545) (lf 1103500669249847366) (lf 17248952545) (lf 17248952545))) (node (node (lf 7896026202252887867526) (lf 6641602569237720039448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 1035945574254034998) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 137998642249748) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211569) (lf 6125012663782550487052) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 9150566928849641881624) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1117010369023246412) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 134703730999328) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211625) (lf 936831191234248726) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1368199) (lf 837768495797583924) (lf 8781559997477323096102) (lf 1368199)) (node (lf 95669055742114) (lf 8265123224305089069100) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376005711) (lf 9150612001129799385178) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 134704133701680) (lf 2007269) (lf 2007269))) (node (node (lf 114358941221000) (lf 131955623100427) (lf 909835983359918150) (lf 114358941221000)) (node (lf 3557072917) (lf 954862085505450036) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 137997836943368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 134704133816400) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462601) (lf 7822230218754297856024) (lf 101715094462601) (lf 101715094462601)) (node (lf 173726729928748) (lf 1116992771199942710) (lf 173726729928748) (lf 173726729928748)) (node (lf 69825498701903) (lf 138001058545686) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178821) (lf 909804095509233676) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 83571340296216) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558850871302) (lf 1008923978503028820) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 66527500755045) (lf 134702523777060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506547) (lf 8781587010278994346006) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 774702707851493400) (lf 12348801056) (lf 286731)) (node (lf 11611185285) (lf 8043600165833586163756) (lf 11611185285) (lf 11611185285)) (node (lf 118761216065732) (lf 1026937271729553492) (lf 118761216065732) (lf 118761216065732)) (node (lf 69826438324327) (lf 138001058676774) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797121270329483274) (lf 1116991672695062580) (lf 7969930282029413957674) (lf 9887797121270329483274)) (node (lf 129753983303820) (lf 131952938926124) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085573325) (lf 1117015861346893920) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 134706147819630) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516071190675) (lf 131956025802763) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 9150593965840568942644) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 1103500665357533196) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277077) (lf 74773770272776) (lf 3277077) (lf 3277077))) (node (node (lf 10671579283) (lf 1080966175351324696) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 134700509560858) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 81370168950804) (lf 3342673) (lf 3342673)))) (node (node (node (lf 873787397950718084) (lf 1116976279532273688) (lf 90166933192740) (lf 873787397950718084)) (node (lf 12282355879) (lf 837764097147093036) (lf 12282355879) (lf 12282355879)) (node (lf 113263389532354) (lf 1035951073959657568) (lf 113263389532354) (lf 113263389532354)) (node (lf 140753663541484) (lf 134701583302698) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 647199) (lf 954865381221548043) (lf 107764488405060) (lf 647199)) (node (lf 12819226791) (lf 7527109350565335220276) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1130480481410842632) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 1130514570298343492) (lf 2007261) (lf 2007261))) (node (node (lf 10256524826167014998022) (lf 1117019160485757030) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515703) (lf 1116991672091082804) (lf 1515703) (lf 1515703)) (node (lf 16711950553) (lf 1103486372243030036) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 7010429357724455305228) (lf 3195173) (lf 3195173))) (node (node (lf 14765162636) (lf 9150539907251877609496) (lf 14765162636) (lf 14765162636)) (node (lf 46734412128323) (lf 131953878450234) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731139018789) (lf 134701180551200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408225) (lf 82469680578582) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 891813892429758502) (lf 13221601413)) (node (lf 58827026571307) (lf 954857686116761644) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 14362329194) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1103512761998884906) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 112158642372615) (lf 130854232637544) (lf 2214731789)) (node (lf 12550840499) (lf 918833287144243252) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 1103486371437723656) (lf 48933972369429) (lf 48933972369429)) (node (lf 3187075) (lf 138001997692998) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 7822194189957278826520) (lf 18143619768341) (lf 18143619768341)) (node (lf 32439015923739) (lf 8412697182392592056374) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1130488178931875862) (lf 15101305051) (lf 15101305051)) (node (lf 3375413) (lf 882782497342226444) (lf 3375413) (lf 3375413))) (node (node (lf 53328528793625) (lf 1008889886529028120) (lf 53328528793625) (lf 53328528793625)) (node (lf 15369674949) (lf 981896877409255500) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798918) (lf 134704670638112) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359083) (lf 101165136855062) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615563) (lf 972870983906361386) (lf 9739988966106397196292)) (node (lf 1417261) (lf 1080983768879808556) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 131956025933914) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 16845094960) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 119861129830490) (lf 8781587036667273412678) (lf 1812127763)) (node (lf 99517816152213) (lf 1035945574119817268) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1130484879725854732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 134704670687320) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 8412526029114077249560) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216672815) (lf 8043699252721969889338) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1103490770423824406) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 972878683977744396) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 6715425585324827770924) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 1117010369560117332) (lf 15503777987) (lf 15503777987)) (node (lf 197920146923620) (lf 1103490771363348516) (lf 197920146923620) (lf 197920146923620)) (node (lf 3424633) (lf 828753601236353050) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 837753102634795032) (lf 909835981346619424) (lf 548899)) (node (lf 15369281669) (lf 9150404810258172526636) (lf 15369281669) (lf 15369281669)) (node (lf 118761216049288) (lf 1117009263874359380) (lf 118761216049288) (lf 118761216049288)) (node (lf 13503516619794991923246) (lf 1130512369261789222) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758472325) (lf 98964502642699) (lf 108863999754288) (lf 13758472325)) (node (lf 3288719399) (lf 131952939089964) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 125352782151780) (lf 15101206733) (lf 15101206733)) (node (lf 9445854497302812229816) (lf 1103490773108179006) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147957909) (lf 1026943869403299936) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 1080989266974900276) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 1130534357749841932) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293463) (lf 101164197330952) (lf 3293463) (lf 3293463))) (node (node (lf 14698111123) (lf 8265060162915189489688) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 981886981804605498) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 1103489671180615706) (lf 6778806307) (lf 6778806307)) (node (lf 3473749) (lf 972858889278455828) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 837764092583575563) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 12416508069) (lf 8265060173910305767468) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 123159664640096) (lf 1679437) (lf 1679437)) (node (lf 140753663525072) (lf 1103489672254357546) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1302673) (lf 1026922976333217803) (lf 1071965575314260038) (lf 1302673)) (node (lf 1369121227842879504) (lf 8264979113515059462196) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107586579) (lf 1130488177992351752) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 134703328510020) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118207768879251) (lf 16106995723) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 918834387998048310) (lf 1515701) (lf 1515701)) (node (lf 1794139) (lf 1130512368053829652) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 7674512144379207122956) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 1026938372986011672) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 131953878614074) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727093284) (lf 138000118136864) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375461) (lf 7674584207470803320854) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7231862348606289805445) (lf 94565113888779) (lf 101166210596902) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 981902378054402092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 8412724223781565628506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 134702925594672) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 1008922873824018516) (lf 7969903271426765963326) (lf 3288473609)) (node (lf 12282388643) (lf 963886880570114100) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1103492968507588616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 1130517869235929162) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 8412490000317058220056) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 1080987068085829686) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 1130493676490096662) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 738667311682322444) (lf 3359031) (lf 3359031))) (node (node (lf 1297089471455674384) (lf 1026904285038542872) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 117111747289221) (lf 1080989268585513036) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 16845176864) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506539) (lf 7674737329858134196246) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122437) (lf 981883680853491723) (lf 972878685991010346) (lf 1122437)) (node (lf 3020251173) (lf 8486511174787770613804) (lf 3020251173) (lf 3020251173)) (node (lf 14027448523) (lf 131956026097754) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 138004682096688) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 126458199597158) (lf 7969930299621600002122) (lf 14161191059)) (node (lf 1098977826827436180) (lf 117659824799796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 1103472078054785036) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 16442523742) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 9150395792063801491480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 963886880972767290) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 1103496267982045206) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 7453376395475658784780) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 8043591158634331406380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1080983771564163156) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098570) (lf 1103500666968145956) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 101165405290522) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 972891874627551264) (lf 1335429)) (node (lf 1368103) (lf 963872586381869100) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1117009264277127252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235950) (lf 1103500667102363686) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139271) (lf 1008906381149601846) (lf 972886377069330480) (lf 139271)) (node (lf 4228243499) (lf 7822239241346715402292) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 131956831240294) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056379) (lf 1130517868430622782) (lf 2056379) (lf 2056379))) (node (node (lf 117110136316053) (lf 1117015861950873696) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 1080990366486544436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1103472078591655956) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 5534689831825006821388) (lf 3244315) (lf 3244315))) (node (node (lf 10403094669) (lf 918817895323631640) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 891794096388620308) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 972867685774458916) (lf 4630618117)) (node (lf 101166211170440) (lf 1080976072298299436) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 1117018066275729508) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 1130514568553513002) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 131953878056971) (lf 972891881070067792) (lf 1433735)) (node (lf 167129056133136) (lf 1080966177230372916) (lf 167129056133136) (lf 167129056133136)) (node (lf 14295916691) (lf 1130493675550572552) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 1103492972668338246) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118209782145171) (lf 136355548954635) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 1080980471015964726) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275482) (lf 1103500665894404116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1117010365533585432) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 9150539935839179931724) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 138001460477984) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 7305676347593705472022) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 1116987274648551468) (lf 7674737338654227218470) (lf 319495)) (node (lf 102816082665643) (lf 117659287765036) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 1008926171754922074) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 134703462531120) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035944469373550603) (lf 972885277960503364) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 8486457135990288580660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530389) (lf 1103500665089097736) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 138002266128458) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 9150359763266782461976) (lf 48930482233353) (lf 48930482233353)) (node (lf 1126002723126591642) (lf 1026920779055136822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810645) (lf 1130496975025029142) (lf 1810645) (lf 1810645)) (node (lf 3244351) (lf 7305676342096147333132) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 1080990364607496216) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1117024662674407500) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1103475378200330276) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3482023) (lf 7969903249436533407766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 1035926879402246196) (lf 7453376411968333201450) (lf 221195)) (node (lf 26941055082509) (lf 1008900882987483180) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1026943868799320160) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 138002266783818) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 136353804247160) (lf 8781623067663315697738) (lf 14161240211)) (node (lf 34638307581975) (lf 981883681927544884) (lf 34638307581975) (lf 34638307581975)) (node (lf 972895731106496662) (lf 1103475376589717516) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162383) (lf 5460866824533992112136) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 9150404799263056248856) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1080980471284400186) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 137998776385558) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342667) (lf 7969903243938975268876) (lf 3342667) (lf 3342667))) (node (node (lf 10773132750418740527108) (lf 810742498040643628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277897) (lf 1008922871877861460) (lf 13356277897) (lf 13356277897)) (node (lf 16175177957) (lf 134701181108260) (lf 16175177957) (lf 16175177957)) (node (lf 3359103) (lf 7969930273233320935450) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p35672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc06d8d870a76374a005c02923b200b400f86a3055e33ac146824f0d421a7c34e822b23420e0404d80c50362072c21b8435071a08ec317800b049a358c6ab8d4f1aea35fc13885f30a7629b2126c05d23ce17cc54785f308de1a7412682711b1237f429d8c6e849b36ec6c88cc91cde054c06a824c8017002c6af51ed8d420e328f3c2a1010239946f98dc91db609c406d8475235d002e6db8e311b1a392471f80db053601fc07784750a76002a675c69f23cd093e351869f049e33ac8d382af051a479e0f6826ca34f33ac7028e2d03be017c127826f0d461a7c8d380a1015a06c473b828d05560e048f0c2fb23d5469e73b8ceb1c5a093c13786a30d3e0a34155826d005247646d6807f234e475c06d8dd8a3af0a5c02f91ae99d733ac0d891e1049e0a0c72880811cee0a5477d91a50396361402e8dd901b63a4605986ff0d9e3a428e8c26f056d46de8db8730a32f06ec0964e9184de1d1415b4ceb9bb2465c7488ceaa32f479c1578e2d017e39dc8eb91e1049e39dc1418e5103c60a5417d91d1232d3a4611e8e90a3d70adc8a68220a3d31fe439851e78d421a7c1c091e5865e0e328f1c7fb0e39478612791db8d461a7c1478291055647560f3826ca3a71a748a9844f089a3b4c75e8eed07222ecc77d51a98ff21db25d9c46500c206fc3bec0b30e061b5c3b883e08db71c743fd87008017062438e87210da61b6c380877d0166002c20f424fa3523a42126c0ef00ba020434f869d23a602cc126824f1766061c5c8871b0ac61b3c39281d4a3a703bc02e91daa367074c05991ad0e4946a68dc8e512352018c05f8ceb1bb246cc73b51a99cee46e472891a904e238148e98dd9047a33ac8d9c05b01b646cc14a808123aa072c0e48efb1b0a36b48d2815323bf03bc8eec0b323b71c0c36b8713025d475634f838106160c246c28e2d02a647528ecc1c92331474e8d491b91ca2030c1578e2d1cee09c470291d31bb2475c11e8ceaa3af47540a6815902a6352c6c280f10285475606d91b300be074c39486d70dd601d28e9d1b91ca246a473b82711c0a0abc71681e305260bec1858d85047a33ac6ec91d180be088439886cf0dce035c8d991d102a6000c03651d180be054c0968221239f1c543ed8736a39704b403691c58e2246de3fc86e6a3571fec38551a9a372394434e869f235628845368255108646dc04091a8a35746dc8dc8e5101021a7c8d58861145e2a4c12a91a8a38720043f051ab9df602048e291c3236e1a7c8d291cb07020bec18b8e2d00be078c14e82210e6a1b5c38180b30196019473b91ab01a2035c7768d1719d60114064848d0135472e8d2869d018e0a4c15791bb1c5a39dc6d6805f235e14ec8d580d123963b8a8e6c44d0861472e2188eed089a345a8e2cefb1b0a01748e1869f238a020c8e58381065e3a428e5d1b7052646a673b91a91bb1472638b81e30442471e36e8738a38b158c8e186a50d421a7c34e86590c9e3b8c8a991b90a0e394452c8a1f069636b40ce802b086a11dc2c451c38d4a1a8434e86590c9e03140e581c91df636b42b1853b1dc6454c218850714b206ac2268588a383200c3e8c7fd0fa146fe06e81d2a37b1ce405986dd0e0d46ee34f869d236146e634f82ab04d146de6ec91b383621a7c34e81b3036a46ca8dac1e30441465e8cb8d84a36736146d691b181f206728d7c2b701661d148d6c7f90dfd46ae34e80df056e1d1436786ff0166118c23291a2a353036c15b87450d9e1bfc05991a79df6469634e847108da468e76991531dc5468634f80b701720e028cfc66f0d76446688c868aa33b1a9432c8647079e13928cdc21522a1466634f869d03394476337911ca32f0c2c74851958a121a3a8c9c6a30d420df4317863708f6189a3adc6690792157427246e38dc61d6a8c8c1ef03e2198a049c5610125463e10f8300a31b19942958692a317135c370c7990d1e1b843fa46e58dca1ffa8c4c66f0d79461e3f687518ffa1d428c1c66b2305461625380c88dcb1b943f5868ea3070b3417a51818cfe199436283330d2d45fe337868ea2fb07ac017517b8f2a135a8bcc6770d791d5e4008756a2ef15e43c987fd0f5d45d608c81a88a3b19a425c851d0abe0464273517387ea0eaa8b8c67d0a461b148b647e58fca190a3cac7f10f2945be3c887a190021e828b6c6650d2545ae32187a50fe21f928b4c69f06b60d7416d8266a2cf07d415682668127024c0d551658cae19248975163855609928b0c2a904cd457e2bc915d8fde1fc43d8515b8cce16e435884e483d307a40f3835ea2b30d6c1af915783ce455615582668a0b0e84282515388fa0e8421a51518cd60cdc1794bd797ae2f7c2f38bd8a29f0aec8a6c7310ff21d121afc69f06bd452e3b991498fb61c528a3c2cf05e54516060802e83d707a40f58662a28703dc265469b8d8a1a6a8a0c55908bd44fe30486b2a27b199434d513b8eda44e63fc87888a0b11f421644ff8a0a194c27f513799b214ec671513587f613fa899c39b089211dc216420b8436082c01751318ce61444347512f8ac21aca896c2ad04d144ae0f68264a2531a342d991278fda1ee63fe87b8a24b156435951238836150a890c5d9221d447e24884a501914476346911b8d7644663f5911790021ffa88acc330a162fb2889c6730d1d444625e84bf005d443e0f682a90469) (ReplayFast.packedGroup 6 0x6cc059808b19eb1bfc3fc86f28dbb013c04d409f839646ec35281ab0016193c32b85e5039646ec399824f013e3ad46d88ef30dba33748fc46dd8dba31ae23b8cf48dbb0a6c34e8ba70dba035c65b8cd9226e17cc6354ba788de11cc76046dda4221a7c34e86dd1c2e367476091f10be61cd45d38c6b0dae060c91246dda45247c439c8de90dba33643ba9218a4531a7c34e8d8b1c3217cc1cb8ba718d60f8c0c186df8eee02cc36f87089bd31cc439c86cf0dba1b9c3ba8de89de7002c75a92110c9e195c2f281cb2376093c399829b1c0e38f4662847301ae3bcc91480c719ea38fc1cb83e30eda1dd436786dd0dce1ce40388005044548a60e591bb1b1a36c434f838105f6089c7248735037e489e36b92258e0602ca779c6a30d4218cc7104eb583961a7c155826907020a0c185823e9c43337414d869f0d3a36c46c68e3d198a11cc6368ba9030637e605986ff0e061b3c36b86e70ee237a66f48070813f002c908864f0cae17940e591bb049e1ccc14d86a30d421a7c34e807b013e38846fc8633125a327c6368ba91946184475a840b1de60aac6c68e3d1c72060c1c880b307c61c0c90fc7e90ee147361558e329de7072c8dd869f07020bec15f87450d9e1bfc39880b3044e473275ac69f1d6a090471982ab050609a275ac1cb00ca1964327830b09fa05226fcc07b0d461a84204840d0c5e37e2723c30b048137e632786a10c8e1a4c352865909ca1a8c32b85b90d3e277c6488c111942143c7238ef31d6a0aac13485af050637e2710d2110c9e195c2f2829b0d4a1a8c35086590c8e47e4204840d0c5e139434989df243e304465087450a1e1b3c710873123e1488e39c87ad0ee947e6908864f0cae179414d86a30d4218cc8fc91f10e621b3c3a2921f8d3e327c5d48251057547e6040829b0d3e38746c58e2508d206fc64f8ba9016609448fc521180be018470b51cd8306362a04fc00b049e1ccc06f809f05361a7c90891cd243e390c70e82ab044648860ee826ca43f01ec02281cb00ca1a8c32d86590cae193c3238409081a16e427e8149028a0bec185802901e2089c12082f51c0e0a0c10e521181b6027c14d91cd1b6a47c60f18222a39b036c052809f0e721b743ba83e71b891cce005824f1c16017c15291e723e21ccc0e591bb243e364471881e31cde484411187390dba1dd48e683e71cc1473670592110d3a195c32791531cca17742f9853b18d533d634e91cc8e6733d43998cc901aa36ea399c00b049e47c4399921f1caa382c71881e323ce0a9402f86a30d421a7c32b864f047a18bc2ee8e73051a171c11187350dae1f6454486171cbb09445d447339ac633d4065809d23e2093c8f3800b1c160a9406180c5039236446dd80ef01ba03547348cc923da08f473985c7008a017c351869f1bca077c11187330e721b4c36e86d10eea4884016838f04da006414680430136114c72e52218d3a10d42018e651cc248661cb83e899eb093c8f3800b1c160a9402f869f19ea030c0d881c91b2201fc05987030dae1cd473985c7044607740f1921384da38c267ac00b1c16093c90c8cf52425487e34f82ab04d20a0c1c0921d865e090290dc5cd07c5486634f807f0102364471891990556485e014826ca427479c152805f0d3e02cc38186d70e6a485417d8381055638c40f19212a42b017c34f8221236a077471891f3855609b28f8c24f23ce002c70582a500be476c68291b900fa38c48f8921523e602cc67accf51ac6070c737521583c60a9402f87030dae1cd4909c2232423171c73951f1a3e234128f9c07d036202cc8f8c0cf1b75479e34e846f08e633e673291531cc133d68dd8d91037e39ba678c32f0645002e34f82af001606c41c0832f23d902ae5448cf1151d002e12791f1001602aa678c60f152d02ae350838d054202048ed91b9055e1a7c11b830904760e040e580ab2422479c67a8cf119f247cc65752119b76379466491f31ac5479e040827501a20022055c69d015611bc23a847323ce483e8a98ecaa3e3002c8ed91b9055e093c34f8e33061247c41c0520d81d203bc8ec8d8ca41736748a98d9ea41301b4001812ca40f022415b86f5240b1fec3a3520388ee0322005c00b046e47b2900c7e90e2547fe38991fd8fd21c0a8fdd149025947e638382bd857a47de36e874aa3eb06ec0df8d7e9bd3001c1f1400985361a7415b91af0e8a002402e80610d9e357c6b8873d22a609642f98d749b6301fc0408d8c99bb037c06b8cdc80170abc350869f00160e04184838c9aaf1fe4388400b855e33ac12781b1039607248f880810542002c6f28d571b1236c46fe80db08ea477c0a98de9047632fa005c24f055e33ac8f882a10102072c0d8800b1b76358c737847523e647d466451df80ba477a8fac23b1ca947ce02e803701aa054c8d6c06d1acf02cc126d1ad0dcd002e12782af19d6002c8f881e1054202040e481cb03620314351828d00ce1a7432b864f04e209346b38309046a0adc2ed874522a61b3c39e82590be635d402e91e69acf359c126c69d013e036c06f824d1b9a47346e44d67854202048f987450d9e1bfc6b38e8900ba11d405951f385420aea8f8c1c9039606c47188d8d1abe39246db829b00fe017423a80db01661bfc367874523df0a6c15f47218fb61c82126c2a101021a7423785f314da096439f86d30e02)) (q (ReplayFast.packedGroup 6 0x17cc6cf5137a26e32da66accd523d948de32b864f246717843135231852a0a5c703522f800a01c2916c47b0191476611991930c3d397602e8e49241a070c0994dcd872e006266ad1b90d421a8c6e680090566475c65780c50362072431386231b6218dc24291d90476176472382c10e921fa43758e5d1abe32d46a98d7f052a016c66a91ae9cbb391c02e8e5d1b6e374c6e2829508e246ba72ec05d198a0a548d78cd51cba338a662c05d198a39760a9807499ab11c42368cd51cba3b028ecc69d0cae193c6ad8e071b6a38942f0805d052a036c8a991af08da3862367c47108da1b3a8ebc69f03960c2c1c051cd81e647626e6d22d239a0024159821f2372195c3278caf23ae031406f80db0c4e373420185e0a45b473400491b91c8e475e1598297043e017c32b864f195e031431381c90bc236c41ef91d7235e39348ffc46d1c9132be34f8cae8e6f01940e58736a3f7189c23091aea3af0acc14b805f23ae118431385c3229e47c28e6c00905661a7c0d88cae8e6f0c2c0a14615a3f6017c3828737016618541144ef38ff21cf272ec69d22a648ec6b8803302a601b2726c69d1c7e454c71e4e2985561a7c134826f23ad38060598de1926a46d26ebc7e90e6933760a8812c98871ca45ecc7e90dd51cce02f922e8daf054c0e946cf9c32454c70b409f80ba02cc8ff813280131b3c00586d71c32093c399809f23da3bcc70380810d3a454c70b84730c9e195c2f292311ab62f6435186a10d3e36d40da80090c5e38a412885c517511b3e8f68bd90dae027c127873300161a8c35086570c9e0d04367823d0c5e17746218d7519b23b7c2e38cdd13bd310e11e869f0d3a454c9168c43151208345d48361163d310e34e9153245a3bcc621829b194624b472e8611198a357c91e8db68d9f1b5c399800b049e1a8c35086570c9e18bc2ee86cf1be6380477985c7051a378472e8a888d9f195c32386a30b76090c6eb86cf1de60a34055827104fe38f46808e4d0b9a03840228c91013616bc2278e389de71a7c34e82ab04da00b48e64caf865e0e02367c1df00be0a6c15c8caf04461cc436787451de60aea6ebc69d22a63b7c2e38c910b5e0ffc7574cdd82a63722657c26f04e246e471f4c4381ae034466e8c6b195d2f6636b809f0d3e1a745ec8c431aea48cc6af4c4397b21b5c04f87330016093c34f869d0cae193c6eb91530bca310c7039233855609b401691ed239b10d41978ecf818a0e02621c65b0c9e3b3c19191cd18853b3e34e915300ba0a6c1978c43018e0aac21a8e3d1b6e00ac1c784730b9a036c0da91d907d21dc46d8922698871a748a9869f0cb2193c1c080c5086a141c016826d1c7a17346214dd78d3e38fc70c82ab04d209b413780291b92476406d81b51b3e01fc8eb84751db52f6604086d7013e1ccc005824f0d461a8434e86570c9e18bc2ee9239246e48cc6eb81b51dbe036c5ec915308e63b3a91dc69d22a610c4685844d1d8948e634e8e191c52454c70b85c5193d391e06d80d719751b5e399800b049e391c36b85f32472036c6eb5239849e1b5c2f9923b1c8e11bc041873300162f640da8dd6a3b748e412c4dd78d461a8432b864f0c5e17749198dd697b309cc8eb46d7a47647b4723805f049e11bc041873305362f648dc91db1b6e06d405987030dae1cd491e8cc5047a39346f085c703be088a91ec05f036a02cc38186d70e6a1bfc36786e702a601b40028e4d0b8e088a8edd1b901b636da5ecd23b23da391c02f824f08de020c399829b0d4609bc5ec828d047a331406b91af036a36da5ecd1db04de48ec723824f08de020c399800b0d461a8434f869d0cae193c155826d0052476491e91d701b618bc2ee8dd70b8e31b464f841b01322f6291ec1b50376361a91dce47049e11bc041809f0e66002c34f923b1abe0aac134826d04de00a46a991d901b6353c0d991d6a47717cc91b52398e7e481415d52378d461a8432b864f0c5e17746c192338b8e327a917c03500d9391e0058db5049e002c399809f1ab6017423780830536036c0da87d8813f002c723809e857338642e68ec0813f027c00582b9245e48cc70c52358ff61bd2919c00b049e1a748a98e170b8a38a2918c0df01a238746358cfca45f093c04f82b90d3a171c91791531dbd48be127922d8b9a171c767522b85f646d28fcc69d1b16367c2e691531b390ae60e591bb013e002c12782b91b16171c6d542b9849e47e400582b90be6389435186a10d3a14ec3178c6e8573093c8fc81cb237636c4399827303c617cc14d82590e7a1b3c3a282b8a45316cc8e1c64323861eda8fcc1cb237636c404f824f0e660a6c005869d1c0e363402f85cd1c7a454c8fc8e3f1c9211bc8fec1bf0fb302cc37f86cf0e8a0afa04fc1cb2376093c399829b00161a7404f91530fb2391c7038e491b1a38fc23a86d39c9214ec0df808300be1b4c05991f981be035c721840319891b4e041805f0e021c0c36986d70e3a1cd411180130311391e0e5869f055609a413683810406391a3ecc24f00161ccc04f81cb0fb124d68fe87348fb346ec14d91f908de17cc30b87d90dae1cd449a8e252423017c8f849358d461a84317869d126a31bc8f8853b1b1547e6040869d22a60a6c70c805f23e21cd436b87030d3a454c8dd8d9f05363b6c23a81bf01663bce06d8dc89cbb1a7c72e8c9e9d6b) (q (ReplayFast.packedGroup 6 0x38fc6db8d01086203540198437251a3ad2919c47b0cae193c92d82ad2465484e238853b00fe1a9434e86a30d3e4b2423f8431086a00b41c7839b08be021490992cb1a024b36156826ca59701fc5d9c0d91765484e34f82930532484a964c05b0d3e372471f80d524b60ab4963c26d1c32079c1518df39be64a76059803725394b169438e60a58734446358ee8a583345c6358eeca41b3a9474f8d070a764832680ce491a02390c29d8c6b1c7d1c469108710a57f016c003806e8e131c2405952bd9afe14ec6ba5293a4b24a4a95dc05b25494ae635b8374a3471a748d152b78d3a3a6475291530a763a6a95ace4d0a763922949ce3505423aa22b6c6b70ad94a0621b8430a4ff0544037527782a204ba938c05b02a604ba91ccceb247236b2212c5f30849496614f9280a3cf02cc89cc6ff0ff21b9c02d92429ce71b9c9218eb89b7710d471f4d838aea44e2388cd8324ee06c406280c300b61c446c88e731cb2072c0058dbb1ac639bc313928702a603bc2e18e6108e204bc8a583e69ce7360c38880c501861a7435086a31ce6479c73b8623250e18dc730846b24fe3992739cd8324b61c44718829f24ee36441a68db103620314061805b0d3a02cc38087fb0e3a1cfc7398e6122a639949438e770be6097400981869ce749dc6c1925b1b621c44718829f0362016c05987030fd21dc4062869d1ce649641f1838f072e49c292cc0c50186170c2e292929b8b016c6fc4711a4b2360c06280c30c4e17642e1871124ee496c6d881b100b636dc6e28dd3052a11c4958c6df07cd49666c1800b1b0d335613882b68e231a846c180c501861c443118cd4a34b054c92c47119b061a843888cd580160e2a5d3cba71da611ac77147118e2233548d2827125614ace37f80b2a563360c6fe82371d114abe37587e925231d2415f520d98d63a6a8d2cd830e22496c7244cd59b061c4492d8e490d421a8c6c1863724b633541478c6b0e220a546c180c50186189c2ec927724b636c40d8805b1d963b6c23591ae99ab1a8466a838a8e23360c06280c30d3a1a84351871108ea11b423891a50c4e176494886368e2349dc6c1925b1b6206c402d87110fb2331694482991c691c466c1927724b636c40d8805b0e220a543ec47119b06072c92d81b100b601ac6af920d02a61c4466252ad83c646f2905c69d08da11c490552ab8d3a11b42388e9b22a63a62954d2a9054a0a9c70852a99c5a0a8c754520fa41e3b6a6c1cd830396361a953c77107c54a96059929d8dfe1fe43738070a4eb0d245cb4dbf8b9a47c26dac5f31721360e6da92770362016c6a78d5b1afe01fc6df9275253a361415292a50b8e360a94ecdb524ee353c6bf80c50186356c93a8dbf00fe06c402d86270b864a748de82971ac546f68de8222a54b088c39c87ad0e0e02cc94ec0d71ac536fe061869f03ba078c1368d5e9b6b36d41b4812b24ee07326dacdb5253a36fa904c297018a030c31385c3044645368a682be9b6b4a746da9209052e36ea904c0c50186016c34f8dbb01ae4a946ec86270b860afc3a487e90e6a088c8f89208a54b183400452a3800e01c23f1c7fd0fc6190a6dad29d1b691c4637387f90e2204ba94ed29d02a603540d881d2a52b016c94a52a1869a0dca94fcbd90e914a7639487e90dd64a6e0a9929981aa4a5e02d8074a52b00dc03652938c4e39da948d27f1d814a3e352869d0c9e1a8432c808100fa020c6db8d011c7e454c63585070b12390c2ba88f4a51b0a64718522180d64882945c05b23594a2614f82951cb1093602d824ca50f17643135285806600d467e819f1a454a0e02d803900dd1b3e34e86cea5030a9c728527f893210c293ec5750915488606a8e471b7548269108db6a397016c38b87ad0e720884009800523951c5e02d86ef0e2e482293dc475234924d649a8226a4f31f6c3b052778392361a93ac69d08da11c46ba91531ae1475672c82ff1ac51c7e900871e9bcb1a7c6f291d51c6149ce6d6834d1ca149c621a8e64a4df079c147526d81e21cda3bbc7630eed33d667a80b2a4d71c0405946db869a02cc36d8186a27302cc24591390dfd49a6718834d1cb1499e1e1820aa4cb310c0e9526380b60334044806f24c32f6437b525f869a095a92ec08104ad496e34f9254a4b3016c06a81b503a604b492bd2010e5134768cc80f32376347468c81591aa51d0e3c787630df91bee3a187ad0df549560f682a904d90936126806ea4a70fcc283518b895e143c8c552518cde1a32927c8030f471ff43d147ef8fe21fba6b5cd95237635aa3c9c7fd0f25493635086a30192188c0718636a497070c7525241865e0c82675cceb1b0f1a841c54ceba48247646c88ceb00121a841c68d8b052e017c91e869d195e03140d88d87246e369c06d91531b3e020c23691ae99d7335491e86a319d647b411b828ca4830d8c920924b0d3e0cdc1b28abca4971a841c3474784ba1cfc3fd8747057d4906137869f237248f48ec8d8d1b260d048eb9241131a361c6a78153196d491634f9244a4931a7c91e924783920e02922c26b04d200a40619198a48700e40385241847a36441388d88a377071c8dd523f806600d4683819f1a6148f61598008a3b307248dd865b0c9e1a7c00482b3195e0e048ec83229a3b054c0a88d1ca477114c04d47ff90021ffc8c4470b8e161fec37452399b1a) (ReplayFast.packedGroup 6 0x604771927b037e01fc02d834d0d6e399406b876181661c141bac7db0ec20dd212ec1830526060429d8ee324f606fc03f805b05563a6c73286b701ae02cc38287db0ec20dd40c1853b05560d2474d4183830214ec771825d1c7e0a8493d81bf00fe016c0c18dcd0165060e0c0853b1dc6097471f82a10e221a7c38187e90e6a060c74d838105f606140058e1883071c143ed8761030509760c0853b1dc649ec0df807f04ba373606b8e649b9348f474d425d80b61a7c92d826d1c32079c1528df2830b016c8da41839dc60d340df82a12571060603f871100b61a740c181850302454c23f8431259e10d476584371c920e3c1cd8eb9007209747748c6b1a2203343a38293056239bc712827503c6095c0388bd90e811d1e23f869d086a009c37ac6f50c45097603f805b01b2119412e829305663a940de92a484bb119406c86270b86122489d825a830306140c1807f00b63b6c0c0825d05260ac415982ad1cde38947528e4901ae078c0de8dc91d96373420e87469b9b016c05986ff0ff20fec7394dc988d646f42e48ef884bb060423d81851db6060c03f871100d61a7c73784a11c9209740de91f51d4a475c1c08317048d097614a80d70c4e170c02d87071d964a1c71281e323e246f439a841d0fd21d0412e470781ae11ac6e24181830a3b6c03f805b1dd20364231818105260acc1568e6f1d4a39240de874a830306046e443e388c6016c90c425b80b60f8a0c0c1851db63ba405d84811d960e5c3838ea50302392412d8e0123e92ece8a691b484b7061476d80d9030601fc02d8bb308c6096a5d9c2951cdd0606388869f07020bec77480d900fe016c92d826d1c4a07740f38dfd006e01c437387f90d9a00640c08dcc8e0f061405d846301b2060c03f805b037a1c1c724829f04b702cc37f87010ff21fec3c4873f091210dc20d84390876096c75c8d110e7b09bc36e470780b61a7c92d826d1c4a079c151929d1bf9061603f81bf0e0e0a4c15882b3030a4adc72c8e111d623a9a0c2c185090a1c1c15682b10526031c29d81bf030601fc34e873d22a610c46358435071e3934682849900b618742e18eaf1766385a757c05b08e2489c7574d0581ae03346824eaf80b64a9a726c53b037e01fc02d8d011c9a0334019847125491cf615682b10526016c71f8e651c32035c0f18edf1d623b041fd8eaf007201c437387f90e7a3ad613982569d63035c23885c91b892ece0f1861d0b86088c8de87350ad61fa43af8374830b1c1c1598293018e14ec34e8185256e3a6c74f8435071e4b2a0c2c7070526031c29d81bf00fe016c34e81851766454c2188435086e0e6c75a8e691d8a3ac406b847123cd3ad60df807f00b603642338e7f81661bfc3fc878909112ece02d8ed71cca0364233874b81661bfc3fc874504e60aea383c53b037e01fc388805b176611ec31186270b8612846dd8e3f1cca035c14a82bf0e921d2c3f487ad0e6a1c1c8f880b31c3211c49438ec09b771a746dd4bb39766372631186a10d4618da5d9cbb31b9214ec0df807f0e221a7c230847f1d3639fc76b8381257a036417d80ef013e0a547324dc98a7606fc35086a325b201fc230847f1d363b5c71f80d924b638647148e649b7710d401386f489431a7c136802509412ece1b48d868deb1a7496b843089431a8c34f826904da03240f392d084a700541f041858a7606fc03f8185259e3ad472641859dae119c90941838306061412984a1176602fc15986f51d492ece6bf87110d3e2ecc752838105f646946e94bb38d3e0d3437a8e49004a09b2250c18300fe016c6dd8bb3090a128414982b3055a483471a92ab1cb20334019827519ea0222250cbb308f61c4434e86231b9210c421a84a1004e03226e4cdbb0a76094c0c287110d3e4af46e48e9a9d1311c46e24bb39b7601fc352869d0d463a2423f8431086a0e3c1cd845f010a493414982b3241a2ecc95b524d8d463a2434e847f08621a9421a839b08be009c388924c9d1336ec29d8253030a1c4434f92bd1d360acc6e4c38105f646946e44dbb8a761a7434f834d251a009401380bf018209b46dd4253830a060c03282530dea3a941598e01a3ae3a226e6cee900fe118c6e68e49053a38026e6cee908c601fc7148e6e8deb01fc38886a30d3e0d34724925b055a09a4967826d1c4a3b6c0ee81e7054637f401b86f51dd211ec96946f580b6036423191bd0166170c38086270ff612043688dcd1d95094e032928d04a64b5495b425380ca4a3429d8185030601fc388805b0d3a0f7c23892c925b6121423d92dd241a3a6c0668033086210d421b838f01161bdc37a87e90ff61b54380801904a602ca96ec47b0cae193c34f82b30702189c18b85e0a5b714ec032928d0d4a1a743518e7f08fe10c421a838f0736117c04292db05260acc965920ca5b71a8c29d8e7f08fe1a8496cc6370c4539fe74d82b31cfd4b5e25080c8a5934b249678e3525ab0acc8eb91eca59338fc74d82ab1cff475c73f528d8a76060c03f87110d461a7c1a6928d256a496c156826904da07740f392cf1d824b2423c92d381924b460718290a59f1a7c156826d005a1a7423f8434a593016c7608ed71c32120406c84670546189c963c5c323794a361a681831d69484e02d869f1c7e3b5c92d82ad01b24b1a75ac47107be14ec03f805b0d3a484c242847b2466)))) (q (q (ReplayFast.packedGroup 6 0x193c32b85e50d421a8c3198dc91ca10616063871100b61a7c0c280ad037e44cc7128e6f07020bec3b68bb31c911db6063869f04da09a40ee826f23d506163b6824b030a1cf6918829d1c1506163b68711018e1a7c39e838105f611fc03f805b01661c0c3f487351bba061470c4ddd80fe016c05987030fd21dc41cb83e08edb1a7c063873d08fe01fc02d8e9504da09a40f3826f23ae1db414b8ddd006e01c4375c6eb0fd21d24160476d818e016c7328de5072e00dc03886e70ff21db41f051d7818e1a7c74a826904de016c05987030fd21cd48d78711018e1a7c1c082fb242a382a74ac05b1c62381c14b87d88e7b11fc063807f00b61a7c39e920d04da079c7268e111cb237ac14b929c9c9b01fc02d825d23ad1cf623f80bb00fe016c94480b30dfe1fe43c484891c9a10dc74d8e59087610e48d78d070e7a3a52906c47f23cf01fc02d8e311c6a0a648ebce4d0165474e34e869f069a1adc5cb4ec588f612047624db58d3a1a7c7658e491df6454c1a68db51db50d260c0807f1df639241a4914d1db539f62408e7ca29b0e5c212513b87c200541cb81331ae93abe34e869f1d5d44e60c6800300e144ce0de81bf1d49060e38187e90ee21c043fd871d07c6096c0c18e9a9d7b119475e4935926a02ca77cc29d23693b7e3b78ed38ff61dea753c05b1d4d3af634e846708c6483a75cc05b01661bfc3fc86e700e200148de4eaf8d6e49d2754c34d03153a9e1ef83e107ce0e3c1cb8dcd05723b8a739c0150311393602d87010e061fec3f4871d0ee20f840c1c1bd030201fc00a8397031a0d340c14e398d421a8c719c2b325b1388605986ff0e061fe43f486e70ee24a8c1f04e01862e0e026e6c69d0869372602d806b1c62381c2e68e209b7f0ac496c4dbb85624a1a68bc0751a23310c0ec4d0b80b64b1a682c2b925592ede8e8826a8ec30bfc8e5425d85320a8c70542578d421a8c1568623094218da0c1c3df1c7e48cc90941818d3a06040c1825722a63b2c12e8bb706923a943b081b31ba51d8677d8761054211cc03f805b03c617348de4349976e01fc0de834d06912ede06680d925850d2677d82a10d3a454c765847300b602cc37f87f90de639bc6e283491dd231ac23b82b51a210d2635086a30d3e12143198bb70c1e2eba12ec18103063bec34e825722a63b2c239807f1c92496c71282a50b9a0d2412e8ea5037a34121a4c1830691341634e91531b8a3b2a12bc18304ae0d2606b8e6e84af060c76d825706923a923b0c00b1c490d260c0800884bb1c4402d869f24b60aac8dc8e2504da0e0413782a503ba0bec11087310ff21d1415b8e6e84af060c0c08efb08de01fc0de805b1cde0a9c3ec41838302060c12e825706921d8406680d9001648323b0c25d0302060c12b83491bfa0a8493d81bf00fe016c34e80b30dfe1c0c3fc87e90de61e243b8800b1cb24adc1ba8e9f0ec2483215ac27505690dd602d869d091210dc1f0838f08650d260df807f069a341414f927b00b602cc1a487050d6e0dd267ec49b01910d2693d829f00b602cc38187e90ee21bfc3fc87890de61a748a986a10d461a7c7698e7719fa12141a48d0a99fb1a749608eed0ec309d423b82b5a502373212bc1831a0a06040c1825d04ae0ad434e80c7086a0e3c149927b037e01fc02d80b30e061fa43b88009030237f402d92b72436384215ac24b06d20ad212bc1831a0a09740c082570d3a060c8a9876124f601fc0df8dfd0542016c05987030fd21cd46df80091c211d860048e9884af0604327869d0306454c32b85e504ba06fc03f87110d3e0d3414f82570d6e2eb45db8cfd0ec2036470047618d6e49ec02d876099fb11dc6dd425784ae033406c92c084af38b40f1829f0d3a49ec02d80b30dfe1c043fc87fb0dce1cfc12b8e771b9209d41cd8d17089e10ca1a4c05b0d3a158c1f08487071e10dc219425d830209741a4925b001638d21a4c18104ba37f493d81bf00fe0d2467e829305564adc7088e590b9a340606b8dc499fb0d240c0825d1bfa060c6808cfd1c0b0a6c1528e0a99fb1a7434f826d005a10cc21b826904de454c93d81bf00fe33f2700ce1d0b9a3b126fec24f1d510d2612e8183030249ec0df807f00b639447038e35054a37f46809227069137f60c08e511c0e0a9495a81830d3a031c21a838f259639321a4c7130e221a7c1c082fb1cba357c8eb8e3284bb060c0c0927b037e01fc02d869d04ba031c149843507360d2492d8e391c6200e406b92a48693060c34e825d018e10d4016869f069237f41354d0581ae03646828c6b1cd137f634e8183086a0e6c218817f0d4a37f463581aa9bfb1a943518df38132117a6e4c05b24863af21a4c1811b92394212ec183030249ec0df807f00b61a74680825d24b649640598349226644e471c4349a4b6394435b86a10d461a7c1a48d0b8c662eda680c7110d3e032c06b80cd01b234041368025019211dc734425d83020da4954869d0306454c93d81bf00fe016c34f80b30dfe1fe4379825d1b9209a4136802d1a1610ca6e6c0330119342e21b826f19fb016c05986ff0ff21bcc047809919fa342c2e68dc49b931adc0c0864f0d3a060c8a986570bca1a7c95a8e070b9a0d245d6425d80fe1a7434f8e5104d209b4137802d03ce10cc702843723a600dc0468d16830714ec0c18dc90a76097471f81830526) (ReplayFast.packedGroup 6 0x1eac0408df88f5739447038d5f0d6e0bfc5b1477ba4ee34f23b6c03524fd1d1e8d486e68da70604388869d0d3e36543698e348e3b0604388869d0d3e367c71f86d3a42e06722b6c1c1038a35fc8dd8da6856b020c02d8e7e8317016c04186df07c506069108180830b478c3b7418381b2035c73441819b0e00246c3818108c2060c388869f05660e0431382fb030a062c3a38233016215b415a86cf1c4915b62b68e64831706046c384611c71061615984610e22062c21281850e8e47fc71f456d88da39ba250c69d241d10962308256831739a471882ad094106060c0818b0011094e8a985e4830b390c1558184831706040c581830e221a7c159838104a60a54212856d08f6189c119818b04a60a54212807f00b647f4712456d85f601fc70e83171af203bc0dd809e884b062c12982950e22060434f834985660e0417d82b580b62eca129c71103021a7c159838105f6062c0c1805b030a11ec3a38c2504a64a1c18b876d1c79094e0c5871103060604159818508f6309431385c30e8e38fc32b864f1c0e178491886d2830b1c4434f838105f6016c721925b237209b470e826f03ba0a5c8f541818316060403f805b0d3a44cc0c2925b198a02cc38087fb0e3a1dec67c834904a60ad46fe8e9922a63a6c7398424856b44cc6f04253869233e40c1913300fe016c0c5818524b6331405987010ff61dec37f87f90de6060434e82531d3e37f48a68e9b18d611dc15a8d06869333e40c2925b03021a7435086a31ca238d41a48db50d6e18bc63b4349830a496c71a8cf91ca244cc03f805b0316331405987050fb61eac38087fb0ef606042b6834899f3060c899807f00b6062c0c2925b198a02cc38087fb0e3a0ac467c8de51d3e11ec3138dbb0b86371474c4de58302378603f8ea899f30ac492d8e4308f6189c6dd85c31b8a38f20c2d133030a37921a5ce9104d50616899807f00b606149448de0830b060c89981851d8a1c4412982571c69094e899818b05320d2a0c5c18b04a60022612c2ab0941094e0c581831cd201fc388805b0d3e11ec15984a10702189c71882fb0b86094c9628e0b053a39bc0df893484a71c44159847b0c4e1a7c1c086570c9e0f7c2f083091ca9062e0c58e591cee060435086a31cde1adc317869d18ed062e72c81bd030639a423d818b24b60ac412992c48317060c734847b1cb206f40c0807f0e22016c12e80b30e021fec38e825724d2062a129c2531c61060e75e818288471a7467c41838846002424286a10d46108c31981830302309489984231bcb4aa403f805b1bc302cc37f87f90dce01c403f805b01661c043fd871d0302000c0c44c25a4b64a4c6f081bd1849378634e8dfd1d3238d48a98e5c984b01fc02d80b30e021fec38e86ff0ff21b9c92d8423030606040bf8db51d5e30926eec05b235d30969398e948847060c24287110d3e108c1598381184a36fc1848e7c984b309471c87110d3e0acc1c082fb00fe016c2408e171d960a5c0df8e290166378471e4c259cc2120471c4423830612140c0807f00b63094211925b1b7e331424091331d3238f4059834d0e021fec38e873f031a004c75a4423a266060c2428c251bba060403f871100b61a746f28e991c22454c12b82971d3638d405981e30e02342c3fd86270e3a1dec05c91af04de09d41388d071bd6013404d8437084609440c54de5890a060c6128299030612141a58c249bbb01fc02d84812266385c74c82a30fb1309603f87110d421a8c72c8e61037a120412b8dbb1c62382c12e81e31a1618dc30e4183890a060432b864f0d421a8c1ef8e330c66060c00591a70bca37720c1d1331c66379492d92930302060c03f805b0d3a02cc37f87010ff21fec3c4877b184a37f471a914d09124a0474d4c259c66379492d929300fe016c05987010ff61c7437f87f90dce060424286a10d4618cc612834d1d29309634e8c249bcb121435086a31c6618cc0c183df030201fc02d86570c9e4aa42f28e4d1bca02ca726c7030fd21dc47534e338306121435086a31c6612140c18dbf226606126dfc6a10d4636fa0c2c07f00b606149448e2084a701fc02d928901661c0c3f487710e021fec38e824b030249a4129818c830b0614726825d052e3842726c185069701fc02d87d8830b396471892cf1c99060e0c28183001644cc1a54e5d9d3617cc637434b8302061492d818300164a4c03f805b01661bfc38087f90ff61b9c38e8e5d06963a560c0807f00b644e272ec4850d421a8c319869d1c6a30967288c770d6e39220c1c185018e1c4434f8183226638048fa418388fe061492d80c707be0604388805b0d3a193c34f865903060e0417d83170a0e1db472e8c2504aa2e1272ec07f00b602cc38187e90ee21c4c89d476d9c7e357c1cb8e5d0e321ddc1f0418388fe031c242807f00b61a84351876d251202cc0c185c31c0b18dc30f476d88fe061492d91e6830b0f7c24281810cae193c35086a3030a18cc2f2876d1bcb06f46fe8ddd8d3a31dc637860f18d91db60c28009030a37243b6824b1bca37747124de5849637240c08ddd1c22474c7164ddd80fe016c05987010ff61c7437f87f90dce06040bf8eb900e217340018dfd24e606326e4d2a91c0a469a3b6c0c70d3e05fc24281850eda09b401683df00fe016c05986ff0ff21e24241869d086610dc244476d87be)) (q (ReplayFast.packedGroup 6 0x2cc2368ea4830706043888183049a496c66282570ada1a748a9841903021c4432786a10d461a7c32c825d234636748dd819d005610d423b86330942141c35b8c5284bb1a74388805b0d3e0ad412e819d244200ac07480f3086a10cc2308477086e0ae40598081251e392215cc05b0dfe1c0c3fc87e90f121c4c244877b1af109760c0805b04b90ad60c0805b237609766c88db11b5a035c23980b30dfe1c0c3fc87e90f121dc412e8dcd071e0f8212ec1811b5a11cc6c880d708ee0dd46d0425780ce11fc15886f51b7d09360c0856d04ba1a740c1915308320604388869f049a108c6ce8e1701ae46ec0ce80f30e9509360c1825d03161a748a987110cb6193c34f8659049a46ec0ce8327005610d430a84771af238747768ee90a0e0bfc35b8b4c849b09740c584190302016c6d68d911b1647e423980d71d7237a4007822283171a748a981810e22016c23f92cf1b9a00ac1cd91991b3236446ce8d8b1b1a00e406b80710dce1fe439891f10b9236aa0c1c18119d6060c0c5925b1a7a46ec66e81830316496c69e869d0d3e1c440ce80f3244246ec92c805b04ae35d469c8e3f006a0544040824d016649ec76d42578306062c92d8d3d0d3a1a7c388819d01e648848dd925900b6020c12b86cf0165095e0c08ceb24b60ad402d86ff0ff21b9c12b85f30eda349212bc6ff0ff21b9c02d876d1a95062e0c0856d0306062c95482570d3a1a7c388819d01e648848dd8db703064aa40c5825705720d2c367c46d08de3bea1a5d24501061a7434f8711033a03cc07492212376016c05987030fd21c4c1a580830d9d0d2e02d8d631a522ecc70542b98d3a1a7c388819d01e603a48dd87151a0d095e0c08dad1a7a36446cf8d9d1b16020c237856d01ae060402d869f01661bfc38187f90fd21b9c3a2873504ae353c17f822103ba0d2a12bc0d70d3e095c0148bb684af01a40c0805b04ae4a540368d89006200e40f3802f0732366212bc71100d2016c0a6814305f648bc110418b83060604675818b24b634f48dd922119ba496469e869d0d3e1c440ce80f301d246ec1ef8ba7030233ac02d8257010602cc38187e90e260ad415c85f324ee352a15cc05b24ee349215acc6b1b09095e02d8e3f1aea34e4040815123b9062e0c0856d03064aa40c591bb24421a7434f8711033a03a407983df174e016c15c80b30e061fa43898cf903064aa40c591bb05721a7434f8711033a03a432d864f064e48841ef8ba704ae0ad492286cf84de377215cc6590c9e0f7c28386570bca020c77182b911f10ad673291d51ac6020c04f4257831646ec91083df174e016c15a87ab1b6a0204682418b87be2e9c0c08dad1b3e362c2b685cd010606046808d9083070604388869d0d3e060c0c5825700ce36fc1588dbb1b3a067406480f30e01095e0c0856d0306095c8dd871124421a7434f819d004603cc67982ad04ba016c38b8e07250a356c6918e250102054436791ac8e2f060c0c5825723761c44910869d0d3e067401180f319e60ab4015825d0e3a1d2c39c87171a311ce630e864f0d421a8c32c83f90a02100431b471783c6020402d85c31a1647c423687391afe350c3d682ff02a21c5a679c7110d421a8c31180c90e0218da3a5cd7119e634da380c6a50e011c766928cf31abd095e12e81811b3e060438882571b1a020c6c880d700b615b46d3920b0e95062e0c187110d4a1a7434f871d033a008c079818b1b7e0ac4064870181c606ba0c5c1830e3a46ec38092210d3a1a7c388819d01e609740c582ad056a36de70c8d199aea34e4679c2ff02a2472a380c1810ad90ad61cb846b0106097434e869f0e22067407980e92376016c05986ff0e021c0c3fc87fb0fd21b9c36887130e6a0ad46798cf99ab649dc6914cf38d3a1a7c388819d01e603a48dd805b03c6006401a8d1905fe46d215ac69d0d3e1c440ce80f3237634946af82b51c0d1c760c08d9f030236440c0846b01060a6406b805b0ada1f620c5c3df246d060e0c0871100b61a7434f80c708c211ec24081830ada062c8dd819d005203cc1368cc50e3a3b046b88d37010633e238ec69f018e1a74388818b033a00a41368cc501e646ec0c0856d08f633cc2e1871c998b4a246628e308e3b1c747218ed71cd202043834cf38d421a8c70242b582a21cca0c5c1810ada11ec0c1848108c202ec063805b1b22367c6d08d9d0532020c15a818b086e10e421d85c31b3233cc027809b04de47ea683c05b1b0a394471681c105fe472468347158d3a1a7c388819d01e603a48dd818119d6016c041846f0be6381c6928d5f02a20bfc09687150fb61c1405980d51b6d36d60c0856d0d3a1a7c388819d01e603a48dd805b1ca23bec683808124f61c543ed8705016603546ec4d3d830248e2612cd5f234a36da3d5c64f0cae0f7c2f28e49184a1eaa683c05b1b0a352c5d98e2c8e3b036423080c700b6062c38e8d751a72020467cc03502a246b266ec1c11b0a35d4635c5f31abd2ece17f8cdc8c2b46ec32d864f064e0f7c34f80c70d3a1c440ce802904da03cc07480d9090a11840c0856d09062ecc0c0856d07be193c32b85e524b2016c77d8e491c4a35fc6a180810b9a078c17f81510c2a2d8a5d9d25901b2016c5d98c25010202cc37f87030ff21fa43c4877106e9309672885cd1c0d2ece1ef864f0cae179492c80d900b6) (q (ReplayFast.packedGroup 6 0x1c9a6b5c03900d9358e87f847521f9357e21f808a9ab715dc0ea4d5385121aca6a7c57303aa495c0974d4b852e171c8a782228c4b0acc3124d438d520e3269ec029043934e60888205005d095e12b80189a6f0e641fc4d31868e061a694c3830d6534960f5821c9a4701c468ed1b718d5346601b80709a2f471c37792969a1711e41fc4d078396341607881429a0316448944cf9894618da679c4990c6d33ae1e5860522ca16e2673cbd900dd338e373929699bb038c91d4cd982a601b2666c1b302b200d40364801810209c40f08800873f4714037439d873e0e743314935837e1de212cc0d7052a00dc13881e104b224d43a04cc98d8244f2662c7b30af1330e15b8cbf926a1d22612c153184932ee1138cb7a38e1bbc03843258d0a0c7a18ec31d0caa0c9265ad22307d124d65ec807080eb016c03a46d380be1b4a38ac05b0e29200614a91da8ffb01f490347fb80be46f23fcc05f1269128602384a08e0f020c38347f1852e3ac23f4c0611bd11f9e040925e8fcb036424347e188ce49f23efc299057d1f7623692188fb701f493147d58d3e45623e7c1b524e1096e232825a80e3016c038407380b601ca037c05b00dd061e03f81868443017c110408d80fa023212cc08104b1062603f8188831b01fc0c643e580c20f92044c07d01111086041842087c301841f043e980c20fa21f3c06107cd089602f82248453017c114422780be089a099c05d026504be02e812e82630174098412d80ba04b220fc083083d022e03e808a811f01f404746938cca1a4a3e4c7f10fc91d663f887588f771fc43dd47838ffa1e0a36ac7e90da91ed63f487c88f3b1fa43ce470d8fd21c323bcc7f925651b363fc86cc8ecb1fe43bc47558eca1d523d9c7b50f651ea63da87a88f331ed43cc47878f6a1e1a3e6c7df0fa91f0e3ef87c28f0b1f7c3c247bd8fbe1ef236cc8010db11f2e40087ce8ec71d8c3ee47ad8ec61f323c7c7630f1d1dae3b1876a86cf1eb41b3479f8f5a1f2a3b4c7db0f3d1cae3ed872a8da31fec368475d8ff61da2397c7fb0e5d190e3f386428db31f8432143678eba0d9a00cc6d900311b5636a80188da31b4400c46cd8d9a0062036c0d500b601b2657c05b0366035c0ac803500d931ae02f8ef8984b03bc02e9196976f157c8ba418b8366062a5d9d23d195d2e9e33d918c8f571b048b6469b8cca1a6a2ddc6670b750bde33582f68eff019c890423580ce08d21adc69f06b5139e33484e68a931a742a4454b8d3a152a2a6c69d0a99151e34e8546828701940a1414980ca05220a5c0650295051e0328146828b01940a245b98cce16e22e0c6670b8116f633385bc8b7f199c2df44ed8cd213b2274c66909d1139633484e489d719a427542f58cd60bd217cc66b05f10bce33582f28d2b199434a46998cca1a6234bc6650d2d0d7634f835c86b31a7c1ac477b82c649b23b8c66b228d1db6033910e8ebf002c671474b8016336239fc00b19911cf60058cc28e73002c65f4735801632ea399c00b19691cc60058cb68e3b002c673471b856648b238bc15f03a901b6932806c831701fc0c547158aee345a389c60905191a4e291867d0d251c4614c80db056d1c3e902873e80eb035c03a43f980d20fe235ac6b50d1d1c0e151805f037a4a8438191b48e0b1aac1c347038e6a1fa43af47018ec61dfa37fc49908ad1bd63fc871a8da746d4128914e8d9f01f4068827f007a022230ac02b07b915b60058ccc89431a943238659081204a420684e48847017402f8d5a86eb002c89b434b87e6140a1a4c0df057d0ae61568626856b16bc648422380be088a12ec05f241102ce38280b2849b147c2c6418b81da061a0c1c5310b19060623c80c88017060c8ec8183056a060c388869d0d3e06040c5819d005610d4063800a8317062c0c0c1810306093400442578fb61c3a126c1830e221a7c159800b87020bec34e869f0e22067407491bb001609348d281c31ba509366a981b91afd060600580a1015a060c0c0871100b61a7c6c58d91049a46e4155826d04de0e040ee91e0849b060400580a1015a060c388869f1a7a0d246c6400b83061c44126922104ba095c005425d849a1c4434e869f057206740158435018e118423f8dc904b90ae6126818b830606046c58d91052e062c004424d83060934388869f055e0e0418491ec856b1c4434f82af07020c240c08d92849b48840c187110d3a1a7c126829307020bec15a91bb033a00a4074826d0e7a309215ac1811b160a5c6c8424d8306002415a84610d3a1a7c1268711033a008c0c191cd056603243808e38856b060c126923d04bb1a7434f8711033a03a401491bb0306016c1c0826d05f63474612808101661bfc38187f90fd21c9438981d3025a354a126c1811b22367c6c5824d08da369a126c1811b3e020c0c1871100b61a7c0598e290e0634f46c687e905661cd4915838083070604388805b0d3a1a7c0c18d951ad646ec0ce9221005200ac07480f3049a3a6c21a8433018e118423f8477086e1b4c13692931d4a02040e182b9016509360c081831ad6365434e869f0e2206740798d3102a2488491f8ceb01060934708925b1c6a33142f98dfd04ba492c945425d88c211ac6dd8e98849b06040c18d6b2496060c72c81811ad6365434e869f0e2206740798d3102a2488439986e70ff21bfc14b808300b6) (ReplayFast.packedGroup 6 0x1aea8fac1e704c90d3e1a787e28fff1ffc3f551f1895e14fa8f6d1270d1947ae1f6802ea3b301948ec51e789823b128f0c5930b6910ee21d84391e6147763f6879309ad374e6e983e0a3b73ce40ab8f1ea3b301a427f51d78cfa45b28eac27124b9474e2f98800a39714ec20f51c980a204a28e3c5d904691be639086f9011546f60dd80ef030d46e615580c8a36b1bb403751a789a6144a385c4d30e1601ba8d1c0eb01de3c82385c70b0219465e22a809b0c0612aa8cac455124536266c4806ea31b00d4037517b80ba47728bac1bb030e1c7c097516580aa00ba8adc5a522b31a0c331470f852a0adc387925ca29f11cc2e283e8a29b071c07c814aa28f17e489ec36904960d6289dc6390d7144e61bb82d506b115ae2b586110d7144de2b08099035d44ce21c8578a2432b0c1b28a2ea21f16442d950ff8b2248a2870c6c507193fe61a1869a9df708341794931822e24c274fc11f12630ce417a492d8982152247cc3cb0b711ad635a893111f21b0449648f98d6a24c434988f89d37139474cc65d0b711d6e25d875a9cdf12ec2724e518d8a1aca34bc6c5068a1a5a71cc5b10f761f4a499c6c10d6524ae2ff86369247038c04d491b8f4e1e14222490b8ac615ea465c5510976139a35ac6b5125520a63f6917e8d6b242c491808300fa38cc3eb87870d6a232c728890b12461ad44658e330fae1ea43c38e390fda20a4499866f1cde4654041807d09d2237e1d684448d6b3a6446f8e3910061fb4499866f125a180424c86370c621b1c306891b0d721aec28586b49d33242c4918e330fae1ea44148e6f0aba0f242754e399216248c3e88e389cab1e4c3dc85b10c7a1352728c8df07661112726c79309a9242e74c891b12161b1c496490b90523a7c3f687a31d32246c72a8e9b1196242c77d86670d65242e03f80830d3a394448583d51c993f7e25d84ea9d373bec74f87ed0f463a6448d8e550f06199c414808300fa11141d68e111ca301fc04186590d3a13ac7284e999d3e1fb43e88e9b075a3bec2dc858f1d313a6e0418e9f0fda1e8c4148fdf11be142c3e8879301023a6c26a4fdf926601fc0418e6f1d82242c2a883cf09d53f5634285069eeb1b243174e9f926619bc8ca8e9e9df717fc4964e9f9d3e246c41489330cde1a3c28588df11f20f3c25c84e89df30d040be4eed842a0be2774c6c70d653b5e03d817c9d5f1b1c752c4a30b193a7e7578509125a39a625185849c331f342fd48b98972139a440c3d50b7d2146342813d064120a64288e6912163a7c48d810300fe020c2ad882911020d8445c869f0d961acc334866711be248c70584af1d7a1e9428487950b1a136424b83b311952146428892c905339a44858103024a045c46f88290a1e3af2428ce69121601fc0418e190c061f5c42887a906ca382c7524e69810601f4734892d0bfe3864300860312461f5c46588510f0e3b5a734ce691d3e246c77488b90a9e3b12774c54f0d3a0d8444086cb1dc719ac3594ed7888a0d941d98ea59102049446f4e9f82063a9446f850b0106020474f8ed69db715547624ed792663a9446f850b22fd1e063e587809d4b3a9425c88f89d4b3a94499866f0abe049408c88811052144434787f50f660d842bc88b90ac6242c762c1990a913a9675288df1d8a144447c851d10513b2e1e7915a9d8b3a9446f807d1d963b6c4858ec50aea23e476b855109761524271819f1ea13b5e03f807d0a323b5a762c485126619bc762868e9db724cc337807f0106158c71685409daf3dd40cf8ff89d973a9446f8485075a3b2c2078ed70abe139276bc933010612ec1d184b912160fe42b1847d21f93b2e75288df0a3223e2762c7ed0fd61f4488b86b90c1a24b470c86c90c593b062b185409cdf01fc04184ad097639ba75ec07f0106382c75ac4af1d6345ec3d24e998106020474c4e9f9d3e1fb2757d17f12653aa6364838c9d4b24cc285866f1d4a3a9e3f6868e9d4b040c04180811d3f1e4c3e884d71d3718f474cc5fb12553a5636486b29d23083417b4e7d824613aa73bc5a30b4200ba739c4bb0a8d39be2a1890a9cd3130447c4e65824a0bda730c11909cd397610a82f29cb314a42c14e5580fe020c2a785571ca3242c726ce0b11bd39260b881a89c870b3c1ac4e3f855a38f60f382669c7338cc4954e35866e1dc2719c0830102385a718c7ef0fa538b671287a49c5315543594e258fde1a3a70ec4a90191386604180810bfe248c4958e178b2617ea708c6cb0d65382e25785429c0f0aac1aa92469c0b017c3ba921f238e489400782228e4f074c39380889bfb48d43b74df9872e37ae1f48de98e8e01c26f2c05d0fba452c0994de18072377606b80709bb3156c0d74dd38e8e01ba6e4c60908b9162e29885858b161aac2c24dc5838e058c0a14dbf836e01b26ddc335029504b60e082ff025936de260854f0a8d36d6069803f087e02326d8cfdf1fc211c42008fd49b5b36b4233847121c136b687c846521c936ae01580f501ee0fe46d3c5d10baa198a6d0c55f0d65367e183830f074b0e941d186628db7020414f86da9b3b46dc1114d998f921e9429e4d9588ce1de26c9c065039603226c8c033087e36360378d8ba4c2022a6c4c6f10f1e122a6c2c0cd006601ba6bfc537031935e61bd80c89aeb146425c875a9ae30e441f0471b8396019438d4727a46a))))) (q (q (q (ReplayFast.packedGroup 6 0x2040418f611072181c14289271ea638cc3eb8787088a16bc7c1409d850e09a403e808101063d8430191611eba21ac04e800f06aa18a47c28f831ece0d946a543558d5218d4301807f00fa020c7a580811ec21aa48968355071509a64358443266a09a4427c47708fe18c2134c2870d6221ac41c8437088609a44a0843084d301fc03e9161109e031c23f847d04ce09a401681f5086606642a48f471e9a3d24329885c909f10c4217802d074e3b141354841803e008413380c7085d20de2e687e8850f21ac99d883701c61ac4354858926720a1c04180811082422c84390070aea4cda420c0b90d6209a4813836510822134423856310c520de99c8287266a20e421b809b00961b74358807f010617fc1b28837109e409c71988470fae1ea42a18e0b095a13ac41f50278332152a143c8390d621ab435486a3010601f404086070c06354c1438927204e38cc3eb8787088a16bc846533b90d620e421b933b017610c404888fd12814cee41c84370886026c00f8021086610bc0638267128320dc48ec6b1121f06642a488e78cc20d7a221d33910721ac4041807d0c0e180c4938e330fae1e1c222844307661214473933b123a0d8442088bf2662243c2b18940a6730d9499c533b8d621aa472c48fd817202ec133802d085d21762e685e50d6921061b2933910721ac403f808300fa23f442e85ff109e38cc3eb87870f5211142a083ad0766211c41f84bb09ca146442048fd90721ac403f808300fa181c30189271c661f5c3c387a9088a15041d683b3121e239c25d84e50a3223f299cc9370c06215a41bc36106ca20da99bc36510994cc60cc931890734cc441c8601266b0d9442e4839a6620d9441c53318c061824466532f85aa0c7a435c88d0d6201fc041807d0c0217fc443886b10fa38cc3eb87870f5211141d683b310de4cc443b8543095a4cba999c51909c94cc635888870bfe21f471987d70f0e020c03e860110d611141d9886f075a12ec997c4e50a3221ca996c67b24e14cae31c85faa653149427f53279c621a3a992c65f0bc136fe0ac80351b7d4c8e167835a87cb0e441f2532184e21c4298fc47f263b0ab431047e99bd61fa298dc3b323c11f6e01987daa63312ec2a453178cc60e7498ac5a7005d446633791190d71107e1c98439083d45860f69160a6274814136531181f21cda987c5df0bb60c6c340814a8c3f079411a461d8c3a031c30f530da43e0f82944c6710b224a24346530b91a2142c479530980d2019427f881aa54b173495253078d861aca982c561035d4c0e32586450a0d4c0625784d49c9b12bc72652ff8dca1ae2393c0cf0e4d3d7603e80831eb915fe2c0857f0d654bf60e1812ea5c307049704ce799ce1ca2368c08103c61b4297dd1d911fd4be62af88b8a5ef10f404552f58cba13aa956c5c9052e036c70283e90022005c956519980d2019c34085e09b9b030405e806900ca018c01380230cb2193c34e8dcd2332141c1ba88eea5e7158427552f19a2201ba977c6e700dd023613f808ca5db01a4032865d0ca2141a975c6610caa141a908c29d24214ba63ff9250a5cf06d40ec48c186c22302972c6d90fd54b8e2cf85baa5c30a8c3b045e38d924a1a2efc5e30ca2177a96fc01107d14b768398275212d4b6e9448690a5b31a0495b52d78cde1ae26f9c6091be54b560ef92aca59f1acc0608027259d4b4e1cb841ea3bf06ec8ef52d18aa21aca967c601085d37ae00b80051bd54b2e2c885b0a59319fc1999236a58f181c35952c5820e136a94fc06900c6105215dd29f05754b0e03480650972140a8e7c229239e04ca786c153201d3c0e03280631e0e3c0c78652c186864afa781c14f1e054afe0338063048d4af635e8cc5998a202295cc01b004a1814304821c915b15540cc81a8902f22b44338107102d4ade0348067256b167c2f052b38dda1dcc95f83e0a55b0a5c3fd47e98fd2088a955c26d05aa0d6a954c1c709ea05a40a252a783be4a9615282229c030abc70052a3889e0e6c21652a181da06220c6c53b03194a760dd80ef02654a4e1d486628c6318c43548634a51f03f427c814aa27f19ac89f528d88fe0ea4217528b8f9a1e9a944c7ed0f7216c2943c69f0d654a16338868aa50312e4685c6850cc5105e2098d0b082d18fe31f82e8a4ff164c2d8527d8ab61622196c32d2305461e8c382e8a4f71aa41c552778bee470435c424f849e0acc30f52758cde1a2a939c63d09a216d2938c343246d49b63589269835606a4025809aa4c7167c2dc525f8f0e1efa92cc68509f9495e2c98e390bed49362b1853ca497182404c828ea48f0f0c1e9802e8c2b007430a52438cf648da91fc20d05f136766ce8070a47741e47b88275213548e608184d6a46f1b1434a522f8766190e321922b8f32135222dc56108b548a603d852507e6104a913c52909c9488e1b5911ca443164c2d9521b8cbe0bda90cc50d242f12bc26b5215883617ea909c6b10355483e09583029bf311ac6fc46e38dc60c0a3fbc68f0dc71b8c3fb520d8f321fd4889520b8ac614fa904c4c10a99481e3e488048a4f19f42938698a40b07cc0fa8662a3ff198c0fa835e925b10bc21a85531259437e15181c52449046e19c811b05f10e8e27c83a307f1405686f85710aee405286fd0df0aea404a8fed1fb21fa15d480d51fb8ae215dc80e51f98cea) (ReplayFast.packedGroup 6 0x18149f254518d3e00bc16d9316a7af44e41bb93d6a89f0d9452f544d873610ca9b7c4b926dd2da6337867316d1512e427944986ca2a3aa1ac60507aa51242dc855d07aa13ac30293730cbe168c1d49155086a03cc23b9434a89318141ea8e98a88f050c28354458c1a18baa21c603250d50b634f942ca8830d9452b4c238ac6308aa1fc6010ce94dbe28d936ea87b05fc1b486bd249e3b02a1dc563186950e628c8af6a86f45841ac4e398b264f242f38e38a82b50548aa54358aba0f5c017839b08be50ce0cf84eaa2ab0d7c8aa835aa8631954a11542f8cd218042ae85e2a85b0b547a6542b86d20d72a14c5a3040e16eaa13c5ff24c550963408662a847158c3d288051d824d5e9ab9188a843183c9e491c123f1507e1b28a54a6634cc41334adf95b22b9c56d8adf0ac648aa9d7c5ff275e10caa0ed15f24e9506e2fb91c125ad50669bf84fca3db47b493f4e31a792179c718522ba7924704a0547bfa4561efa9f5c36514b124761d99344909f24749f58601109e10c2a0bc593146e28441d982c50db219fc3c884d8a82b19542ed5413820e135a998c5a32661504633793490ac6142c3d487a310121ebc35c93b50af129e61b28a78a81f29b41b28afea7ef2ca49f6c365152544be1b28a908ceb1a7c89745fd895e16643078675279217f43e988030f924fdc35d45fd8b3212bc3d187d10fc6382c9f685fca81b2024a05c60f0cea1ae29f5c91d27d550261b28a70a80f0d945425405858a500e3f18ea6a8030d9453353ff87663952534c36514d14eee11993baa7d74ff49f5513d895e164c33793490ac61e943d387a90f921f3440482c31c2e44f48c453fd8d9233ca9fdc36515314fe61b28a72a7ef0da41618358a7eb031c0168266a7db092c9f653f394e24d2453e53f18a1210529f7c6450c92176a9f6c17f05860d7a9f5c6c927d34eb421853e78c1a18c2954c4850c61247695486030c0224729d9c24b1c2d49ce3cf8774a3874ecc3df467f8766164c17392732636133c8e1433385aa44e41bb867f0666458418f45338a663fe248ec6b1278e24729f2c5530332152432e86610faa16fc22781aaa7c7197c3ea53e18d060c8a9efc59f0d064eda9eeca9127b70d9459353d986f203229ebd161265d4f568b0832f265d4f4e597860f16414f4634093cf87e613f2316c4990c59497e222925f0b694ea633893a8a79b293c1b28ae0a4e31954938490f8aaa243a949c3a725254f2e2858c2ca793166430785f6a78f0a140cc81aaa78b0d9452753c38aaa0664943864b0a914f068b385e0a77f11fc06453bd85aa0ddc1ad53bb8d064cba9dcc4ad09ad4a162f39284a76f08cc2f053b58c1a121431653b38f32136a9d8c3a90b514ebe1d4839b0b714eb623b847f0c6549ce34787ed0f721e4c93984d4a75711dc21753a98bce1a329d3c3b31ec14e9634085daa7470e8423e842ea5531a7c2aa92a8a7430844146539fa2221394273839b273b044c017539ba69a467a9ccc97922622ab29cbc43508ee117a8aec57b22ba1a2a1ebc55d07ae39f29cac66f1c494e4e197831c847f0a0c11f5391818a050a9c7c6cb271b125c93e538b8056008409453898c1e31825cbc361172d4e1e0bf81aaa70b0b1417450df8132437a9c1c66f26f54dce0139372a70307e414853078cca4c1a9bfc65d0bb54df6261802ea6f7041c8c55379827a4ca299dcb19165e4cec58753778466177a9bac19103553a5634f86671d294dce0608434a6e30ea421a536f8cfa13f2944c5990cea4a229b6c7990f7d4dae0fa81e70b754da6337850b1c5a4d229b3c4c5005d4d9632e865109f94d8e1e59262a6c3190426b535f88fe188a9aec7ed0d194d6e9a484af0a163ac299dd33b26914d663f68690a6af0da40bf835aa6ab167c9aa4eb59d6a4d229aac67b0bb54d4e3078c80a6a3183c6084be58ac62f929a7c56318d94d363078b1ea6971e8c9265349895e49329a3c4c50cc54d162578e0b22de13529a1c4c5027e3f529a0ce550fd94cfe06f8e7e92671994499533d9d824cee2c98e199c321e9a370c6e109b54ce628584da9ca3199472852a983324aa2944d2890bf94cde3ff868e8bfb166430785fca663079c2df52fb879616fa959c3cd08bd4aa62a4864b1d2934be6a08d2f0d6e3522944c7c90fa54a062e49118a44f0cc418e4e319c624a128f3c2110b81471e284850b25f5465e3379128a2eb1fb4345512b8f261f4426a863d0bf5437e1088290a11b0ab4318508b87fe090a843c20f05213e167c285710aee3742813c3690715401e2858af49f0b373c2ba8eee9f07142c28689769a73084c69c4d4f8372353a36dc1bd0db51c5606c87148ffb03443fe4f6788fe24b27b0c5e725113d7606c92b29ea7017c86f471781aa1c5a6f2c1c31bc936ae2408daa811b00f404646d180be1b420c6c1bf03193d3633492809e97070c0994f4981c6465a6afc0d31abd3d1e07791749ddb00ec0444cf98d8e33e2679c60119e536460698d908fcf0a7c3f347e181ba1f82762c0db0fbd1f7603087dc9c03155c9134df38aaa409a6e2c5512661107e231841e928315846f9485d83963802420c0f9255120e615891c68c6b15548f3452781f23712221c3371dd90cb608b832c86ab0d142934287855244aa142c8fd1082026a134c04d043902764359339050e09a404e933500fa)) (q (ReplayFast.packedGroup 6 0x1fb43e887930f061d444218847146a0d1c539859b0c7a12c4259810926720ba41d683b50e4e183c2b247278bf21aec14f856983c21b543a0925c8213295c31e84ad14e62114083810909a2254c292856927a229aa2b4c60f281617e435d856904960da41ae8359032a0b6c9239013202a1c9c223459b8f261f8c26a8599075a1596535942714dd0b961058365148e142c536869f05aa44e4539824b22c219bc17284ad0c7a4564535860f264e17e2172c66f0a161a3c1b283770fda1fac3c984d7020e0b944a986d906621664997868314d500661ec8a4d0eb20d9428584af068e4a24a4288e708364da44308a19058a19cc712868f0fda1e4c3f184d509ae166c2ce88630f4a0ed40828019241614f43908565030d239e1b2850b16d22a4c712868f0f621fb44738e4ca4170d94257920b22462a4a944c3650a1612bc9de913902fe092c9058a931486106c89187a50f4e38943e6932a91cf142c2b1913326d11d662578a7906ca28dc53f841b0cde4dec4aa948d14220b142fe8a770b3e239c3d2875914b20fcc34085e1043e0c14095932891cf448c0bf8a590a4a239a2fec4af0bfa092c94448e7a8660fcc34085e109fa4584473548d86ee0cc41c486c914f5522e34193c4a91317fc971543d8bfe17029e2c3f30bc12936a45948904164f1420d941f0cde158c915836514a2293441e85ff284e4b8c1e983c328b64e5c99881e9287a0d62a45c20b06ca28c2a44c20b28f5521e3c28796a90b12bc28583651412290c51e82c50ce64da42b18e250d1e20143f686b90be21f8aa41c1870e4200628afd15f0d1d5206a1987d50b7e1ac40d453e59676382c56a841b165131765e993e518ba448c643520b8a16482aa3fc4af2245482e337920a80930124121547da8661f542dd51598cce167c8ac547588364da2905ce2d167712bc90548f9842e1702265c5a30b42516a22ec6730ce22cea1ecc60507b250cc47c43d98c0a132c0cc83d928ea23e21ecc5610c0a008404b83d908b951ee1b28a48a8f3301428889b0a8ef0b143398300a8eb168c2d092ed28b550ce32f85a322a94f9662e84af1805132e265860527ca37ca265c3cb09954cc69b5910284c74e5c1ac41f7804a07dc13180c8a207440ca2d514786ca298a265c5610c0a082c9b1947708ba025c99884cb227214d4343947500c6105a265c60528ee158422e84cb26c650cc3439475228e018c032834102ea067c2dc865f22a951de2d085b8a8eb1584302845d0996025c8a3945a96c719bc339867116c551ce9de83770322051418e5331a66202fc131945a8997197433084cb0b7e51c60ca87d484170f3c105546f90f2516a96cc5ff0cce1a7c97192d90d0207aca2d546d9652158c57f546b8abe1424276811910aa2bd2550c6731541082e6e2820aa8d317842ed82310c45519e57b94658ac62ba2105c55f2696082aa31c3ef0bc2176c1d5823126bd440e05f826690ab3a64575420b84162154881812515e53a66288896884173a642af84eb0cc212f425f946305ee082c10d80b5013606baa31c85522062bcaa30caf91596448c5854e998abe181474c85b90b82197c2d087d5033e117274cc6050abe3a64275543386624e7a881c8550abe17fca1394330b7219742d185a109d610cc0898123024a00bc8a280bf10ea2254434888510f221fc31385630c1e106c8815433909e50caa2fd39706b5516e9cb802f289706548aa50a78aea429a9cbc2db05ba00ba9c8d15308624e4428349959376106c4ca445da72e1172a18c2170b79506e1d5802ea7eb459c33148559b8a21529b7c5ff0b714d561cd842ea6670d9454a51478cce1a7c16d85a30cc542f625c855f26653a561b28a7c90ab21541e7855f06ca4d2c5324855879e2152728c68128a1331666286b8974f1664307914723f1215642a855f174e0d94538936f14ad2e9e42a944b1d2a0d9485e8e51147e2a5420d86c5174e4fd2728c55f0d3e18147288a94a17b0d94548852b1ff121569aa944b1d2a157c42a90bd06ca295c9a5c4b9266542f6a2483650ac628fc20d93f50b3e516c85e94310c1a4b5ca0d88030c7a4d2aa18ca150b3e51744ae85bd226208dc3f794310bb951762af81190a5a13b2a2dd3bd22721a0ca168191032a4584a2c54578d0608cc2cf85dc90ab4d54a258e950abe181422e88551d370d9453748558c0a19bc2af856310aa0d9474d87eb222e502c9b18a8890ab025c302836510aa515c2dc54338bfe157c22e85b90b82197432f94330fa924ce2ff8932a8b30ddc16a8327265e0cc40a254578abe19742d185a1273a13aa9f1c5b927c61702a25ce9528a9461e8c3868ea86b12b4272539f86ee0e129b7c4b90a36139274ac55f0bfe3a5274dc68f0a123a6a9b1c60526c519d633386050ce94d56a25884f083237148a9945706ca4e7c9b79435086211fc9aa8a6514ae4fd62b1922b15114e7e1b2884f152e0d94a2b8dc526e6157ca25884f27ea50d4219802d00424e7c28c8a56a7eb37149b991530abe10642b18a950cde4fd49158a890b3e51642188433018a00b40158021074e0e6c9cf84eb0a12046434781430fde508c32a850714c1516630283d50b7150ae125942aa8af213ca2ac36514f54fd689c945508624fd4219545587aa181489c9331018e10d41d485b8a7ab0ddc89c868527a9514e2aa890f278e) (q (ReplayFast.packedGroup 6 0xe123cbc19103f20b3c49889ed202a2f8c4a1837912661e5c899c33705e91e5e0bf8561033e50cc3cb87910f7a1e848f091331c1550de0e88e7ea867040c08b921913d9493e2b18b3b249e45e299ed11b14a64db488d8c03183e0b3c9068931280a2fe499e8b41281b44e41bb832922c24a2c3429472a67b19ac60b940d02fe50cc1b48e430496306ca088bbf08364cf2a19c17f0ac619ac8bc88030f463b0420d8bbf18365046364943ea81b158c167866b182e4c8c1af87d506d2092c3b891790706200c3e88c1b1c2e50fc20d8bbea80b0b3ca00c1990faa45429f2c4ad1db54f8e1b28adca78f458412153c586ca2c629e0c743090d4ece2579330a75f01ec20951f186ca2c0a3b2c7650de538b671691f0a70f0fcc9e085dea6db0d94572535394fa4d361b28b0ea68b0d9456d53318ce650128a3d14715e94cbe198928aa24f1a2c8939220a65b143c4da532b8a222682994c24b0bf54c9e9b691e0a2e30d94583511ba2e2446a97dc36516194b661f985dea5170b54a1b932ea237446c19d9270a513317c5ea8785180949c69f58aeaa4cf500457c520d8052512a8ffd3531919446e8b8911aa3832bb452dc36514b529a65348afaa2d72a1c1b28b1aa237446c19d91ff22d6210c8e0520ba29a051c01482dd22a947fea278af0a38347048fdc36514c134f60288d3ca383158c1a1932d0c3a4d34866516b94ca0d9457b511ba2360cec8ac4e9b9d362c028acd44115d13e067c0836528c944ee1b28b0486771b1419d838ca2670eb422cc41908b1446e0cc8edb0cc233f61af835b22aa009467e837b0332024c8dc8df3884e37ca35fce5d23821afa880cb2d06ca2a5a80ed13b0bf11eae33e85230f5540562868784a02751245924869a70e21a27f0c563184d3e062b18a569ddb158c4d94e5d8b2617e2726c69f23fe455267ec55503324f1c2a5445188a206aa5e4c36515052b7e2d2945a959b0f24a2e4ac588fe4a4c21a4933891a33f247ed28b0bed21a642391f08f8f106c220478588360ecc98093450f2e05fc3e693b306bd1c9e3d087b68d370e941fc467587664c049b685b6875f007c01483ae8bd306a4265c1ab076b012c09443459246026c070841084af17fc9b784070c6d006612b8018867f446c34743338aaa06641c1928724da23f46f9421b8c0a4bea105d18b13a1042e3fa9130810f03f40a3401980321a240854019810e082c00c89390436021c652820b868a0cfc362869315e1021e043810b068a0cfc4218b00810f021c0858345067e0686362869315d5021e04386750d8a042a043c08702170064167919a810f0d1410586c50d26132c56b8af728ce0ccc34f8af3275e24cc1da81a302fe06848a693e50f522024a058ac70b56106c43491011f0240747d18fe10bd2021c0a780eb0f8e46ac08545fd88362b1a265c6c50d3e0b3c19d869505e60bd434d866d0faa040c284817f03420e244998369099617f43d28795242e3072265c5630d7a200c3d187851d82106c5dc433f859e0cfa10dc2cf0436132c2ff872726de2b142dd433f867e3972562c19524cd293626186629127224c59d48e78ac619bc2858e250f4a201459d9189112705fc1b4932288af0eb422b4785895e1e4c3d184d509ae2cec1d6810302fe520210dc12104360bda2b2c56516750d1612b8344875f04a40d4434585c20ebc3628365068a1a4c52f434586ca1e1417083af0d8a0d143498a5708362994434c5632456298436286750d1216ac34f93af12660ed488081a3034217a47c08fa3203a1f1c06792351dd9211e3d287952601210e1a18ea88f0b0b841d786c50cea1a4c1b28a328dcb013c0d6467b846e17822fecbc928fe2fc22b2c7a928190f661e985bc868b0ebc1a29455076b17fc938947c868b0ebc105817f03321b14199867514f251ec1b28a3714fe299c508841b095e0b1470585fd0f4a29dc3ca867b246e45b41a28509282625521d7c01904af06642aa94530a950066105801904ae2b6457c8b03160a2c042858aff0d920b9455183af15fa509c1d683d30786444c3f6879309aa12b496c8ae8875f1b2430790270cde1b948fc42578032095c59383d915a6106c587820b15ca223c5978b2b0ac64d24393922b0f4e05fc5908785284e4ebc1d6934523f6110212bc3d90032082c421884711ce095c165cad128ea2cb2164c17f0351095e28584af0bfe1b2417288690836504444a8893112e2ab4393867302fe4f949a287a5075a0ed41d787ef0f2a159489884d705960b2412b810a90d3142c4348a9d15aa1c9c2b1817f241a4f9498087a9075a2024a13940b1599239e1058ac510da2b9c20d856315be2b8ca1385ff0e4e0f4c1e1817f272e4cc476083590f520da44049188908f2b844428acf165251b4592850b0bfe1b24393941102fe4f943d287a30f2a1ebc89993009087082c56d84af16162b2c20d8b11161a2c2c43c85ff0e4e05fc0ca94610f4e1f349e48b09284e4b8c10392468eb3041c90c47278bfe51f49f182db05ba491a2cdc681278915969f185b902fe163c8b5912285cb0ddc1c5401987b20064a04820b06ca294c53e8a4105ca2a62258c3f308290b96548841b2666158c9a485ff0d9248ac3d38a8b0f0a498c1d68441090a18da084c22d0bc1006610583d9003250041b28a4714da0b9450782c50ce6142c34787eb222e) (ReplayFast.packedGroup 6 0xdbca1b5015865e51ca716c1f7155117f671685fc9c6b2b8c3c28ad09c5b0dc45fac1f715e517f64d1810b0ac60dc488d85351dde2bcca08884f0bfa43f2551ca6b06d20d6c0bf8e2c94d719bc99b49a397ea18d41b8940f17ea4f545518bf50c6a268c33484b90a3a1afc90693f906ca283c4a991310fda1fac3e89117174e38645354aa397ea4f541b88bf50c6a2bfc4d1866909722c1428e896b0d7e483455191310fda1fac3e89117174e2bf470cc6811c9a06440a185190a01268e5fa86350d7e3864288850b134607dc5fb4e1986e22fd431a940f17ea4f5435f810b0cde0dc45fa8e190c6a0d945238a0f058a19fc51a93fd14dd19fe34787ed0f260ecc33f84da9c3318d456c850b0c6a2bfc2c98df306b2092c8b08e1924ea1fb43f587d1222e17e45d3860d25b22bf270cc5e715fa1a049c34df386d21aec35686a71be6467c74d860d1ee937ce1bd837910ea179c57e8b011eea18648c286368d771aec4fb4ac9a8220ecc56446bb8cde2c04a088ac907661a3c3f687eb0f721e0c88b931b0d760a0430692a9088d2fd61b88bf51b8a456269cc32f18e532760fb8b0097eb0dc45fa915898e71b241c34bf58d7e042c1b881990faa0d6c1af8bf518e60d944014c739db6192c256836514be06649de859326620ccc50a4bf58332092c88d8bf518df401c56b4bf58aaa19bc5788b5d8d1e1fb43e88e170832152a401c50b14891afe1b8911b03ea2d7463793d50cd212e45fa85630d7e31cc0bf83650ac62a4450b85930cee3274125835906d21af440187a31d82106c6ba8a40993b2a54a178a41083638647604c7386b60d7c7268369049619b434086bd10060d943e88a91151631763078e5c8d7f19a425c8bf50ac62c9c55586770d7e05fc62e824b06b20da435e88030f463b0420d8d7515a531765938c5d16561f5ca1787a915a6106c76046bf964e0d6c1af8e4d06d2092c34093d30d7d317659385930bf6106c62e8b2a98df446c1b8914698bb50bc5694bf5a7f62cba5aec1f522360dc46e28727a3e229c21b8cb5503ea042c1b8850b11ce185c39383371d5231ba5aac12522652cf68f0841b0f6e1e842a049eb8a3222e24d5c213040a238c88883c109d5238e1028213005d1c9e285861711ce19bc3938b671262142c2f39151066e07e417a81031d5240544868b51138a31b45e58d3922620efc2d287ed0f26135c2568c270d02518a470c683046616943e4c3ef0bc1185e33781990faa0bdc081868f0fda1e4c9f284d686e3042c0fa940112622d9c3e48bf511c2238c4d58b3d0ac6144489887ed0fd61fd43f787a3222e1ecca11918925ae15ec2bc836906de0dc423480dd264649ac384817f1da61d8c29f84b50843108421c8f610c2d1f260fa810b0f922d5428889ea96ab24c419b8ea9135927ae33787268f9319ac34f85e722a20cdc10282131d522394608945b0b4a2fb43408a4c8c5b106ca11410b83ea18b408587c913d62d549ea8a6496ab27ac1b28a73a7aa2bda4f5d3f70a1627262c989e706ca27224f3ca73095e224a4e4cb05165a1e143648cf315a91f26085819906b60d7c3ea8edb0c961f22449ca05266228623e4d10106674584a0883330481042e31681f528022d9c498810b18e62da44f38797a896462a085cb671262142c3cb84af066e0bd408184d71d521e645b6810b13d51e5e498866b13922d5463b9131282245443f68bcf03f21ee498d462d8c5a507c5734727a24e07e48a8462d983a0a1619b8ea883eb446c00c81f5150a0a1416793c4850b006488d81f5181a2a1463e8c9d050a319c9e2893116ce276c5ae88930f22486408182f70faa05fc927836919320bf6364838a850b07d488d8019150a50149e241f5a23607d453e8727269907d6393911b267a07d454c8a031522164c14286610c9a0b5450b8edb14e212bc31687a527e6106c54a941114810a1688d8a9115320a1453884af0ac60bf40bf8b3b0f4a1e9c3d487950f9a20243ac8ba712be2a2c3168a1706ee0cc4341928a8c5b0b1433b87c885fb4ef41ad8a1706d20b1433b920722f10a1688d863514c507d699e872703ea0b5432682c30cc2446c3cb836522362c9c55585930cee3b6c58184af0ac61f243d2853d08362caca088ad283ef0d0475441f5a67a1c9c88d81f527b6446c3cb80190b260a141b293bd02fe44e41258b0326762cec20d87a715a61f342fc860d03ee2caa142d11b0f2e0d942c9911b00322aac5818677095e158c142817f1676493c3d283690f920d6417e824b22c22cac99d841b15a6388ca0842858ac60d6c1af836904964cec35f841b1656183456981f78d92180431641f586ca06641af916122aa1f542aa81f503562bd4142920883eb06641af81f506b60dec0498df303ed1e5e1b28b2e8e4f0b3c335933d22361e5c64394051c6a07e43ea817f191650445e98c5d0e4e4c6a3cbc79716cf0b3c498920d28191e5e99e9405059e24c488d8797288231c45b389e511261e44a2748938ac6445c3d0889322f1510688d933d280a1e5c16789310cd6510471a81f90faa05fc59d87a50f761e5498d9449289f4864a25c103226551264ce941113d1510688d933d280a0b3c89982cf1262271c2868e3503f219ac0819015179a50cea088c74a84b130c2d29424a02b0ecc8e1931a8f2f0b3c6548c7922a21f543cb913305e2)))) (q (q (ReplayFast.packedGroup 6 0x2992105c84904f6082c0fa855f0b26042c16a911b06ca285c42f8a711532158c33b8d7514824ccc20d922b24ee1f2c545484982160b3c88d827b16060b54555888f041607d42af8593165e158c33b8d7516562b4c20d922b164249dc3e5c60d13d61bfe36482dd05b6197c091802f07ea50541a9c353071509ee6e281f48417446c531911b02160b3c1b28af48217042c1058a790f964f5413d87cb0dfe164c0858dc5041648341b28849109a299c5088a7f0ce60b144ac92510fda1fac3dc87d10fc61d5c25a84b703fa106c51b942f28a9256642584b90abe19a434f85e714ee1a0428c8663117213942d2812328a11f2e0858a5906ca082a37fc20b0216446c74a43718b4a4c52199c60107921bfa13dc20b021629e413d81f50416042c1b28a5f03ee29ea170c95903ee445213dc27b0b2607d4105810b27d651ec170836524ce12bc9ea9331142109ee76d864b095a07d40858199277a0d7c1ad87d50b26082c998833316ad04262d381088417042c105827b16aa2c2a13dc20b0abe19a41b8827b0216483434f87cb10f2371457c89cf0a122bac25c88b909ca048c1d68a73161235d471c841b1595273e105810b0f9619a413d83710cde483457584b90a3a4f5434787ed0fd61f4488b8ba71c322c223e5cb55041709ec1b8866f0216082c5858bff1262273ca00879718b1082e13d810b04162b6c3e589ab8a1e25b40fb8b0c934706641ad47cb821609ec1b8866f0d1e1fb43c98b0d0d9233cc56583b30f0a13549f28af8841709ec1b8810b241a1a7c105893112b20cdc17981f913463aa491087b7222e1f2c5d389ab159b143c4e84a5f9492143c4aa49a392b2142433585e71356143c98489a3139926ae33588d717fa268ea1288e292b34cb45f3420b84f60dc4337810b1262256419b82f502063aa41058c0092b309ec1b8895902160cdc7548c5a92b70fcc2d285e092b319bc0cc855506be092c5ae45b5875a50d21b8c10b19120dc408589591622157c2c985090216049417b88cb1172139c27681f90faa12b41d6817f0b6a1edc3d08c2122460f245ea495986e209ec0858c051622143c49889d486e3042c644810b06e22d5458846bf96aa2baa1b8c3710a6e042c9448b110cd65044646437182162c44a008c5e84f7042c88d8b0f0216446c0fa812505ee157c48f920d1355042e35f827b06e21444285810b06ca297c4ad851d149d042e35f83710a161444284827b1346042c1b2874112b214745064959a41a1a7c407894f0cd2157c25c88b909ca048c1d68f6112b229ce34093168e83158c288853710062544a2e8119159a0eb45db83c1146610cc0bf841b167a0b9c7d1410b8d7e0dc4288827b02160d94532851d12c10dc613d89a30d7e0dc43a083650ac619bc449c68f22022a3a3a0c37127da09ea1b8c27b13461afc2c983710e820d94449851d141a12bc998886106ee1a149974a0d83ee2942449d3d50a7f158c337853f095a12bc431868f0cd2158c34f87ed0fd61fbc88087d1222e508c42d8ba72312106c5448369147e1a041ac83d7240a2b7c3314863929e294436a8a0a8e831d041b281f714c121860fb8a148e83158c906836514e625445308a0d0dab4404898453f8cde14fc34744218cde21a4530437184f6268c35f83710216108428e836512c24f5443188610b2628644499131096a12dc3f687eb0f721f443ab81fd083635d452141fd8b260d1c2fb8e1704960a841ac836928ee078c92e87411bae1b5490881fd0bce443a210c27b06ca299213dc6bf06e209ec288850b08422bc4443c9730a3a2b82210c9a30842158c35f837104f614442858509241a446c3b188130a3a220e0fb8ae29027259c40986690abe12e445c8d7509ca048c4b283ad0782106c71c8e5112e11d8e284853718de3a64a35855f02322b341e083d1035e2b1c2198923083647f487c44218d7e09ec288837102162bdc28e897884f7268c35f837104f62bc45fa8421083a25ca380c4af0a7d10862b1866f1106221c55387eb0fea1fbc29f91170f66508c25a91890d7215ec2bc8463054e07440e787090e021d8c2104aa7a2624f54553453f8fda1fac3d1911726ae14fa5fac37104f62ca220ec1f7164909ee1b8827b083a07dc500441d84f6268c35f8371128e10745fa8a011c5a50bc4f8841b28461fbc89893d513dd38b69ea90fc97eb0dc4502441d84f60dc44fa427b86e2107413d851d17e917f628e8af684f710744d186bf06e209ec2fe93d50ac619bc46f85630bfa19bc43484b90ac619a434f897522621fb43f587ef0fa2445ca118ba72312106c58f836915a21a041ac83d70cc648142d291028bfb48342fe8a73a272458480a45fd8ac619bc2fe88df955221a6880868e8bfb158c5799101226225a213dc37114e610742af859313461afc1b885fd09724e643f687830fa22cb4a178ad5083617eca1c827b11be13922fec37115ed10764d186bf06e2042c2fe93d521fa38b487e81f70ac62b8c44688891c6a44f43c2841d10d21fb43f587f50f46445c3d98b3b231215ec2bc81b306de037473f48698ac24a1458f852507e601ec2098415075a114c43450fda1fa2a7c554878527fa2a7287ec56321fa444c880c6c90fd6445c8139188a1fb158c571888d111225d489e8785226210743f687eb0fea1e8c88b87b3167646242bd85790366) (ReplayFast.packedGroup 6 0xf049cb410b87ae00640c382cf02160414534916b0ac645ac337868f22022f2458b41bd8032061c16782c3021604148b583d705b629a413d8563095e06f21ebc635078b041400c8187059e47020dec66f0d1e4da43f687eb0fa21f8c88b85f50be240720c3c18727aa0f5a0c3c1bd0032061c085810507ae14741e28019020a042c0c38dc5037a29a41eb916b0ac619bc28e868f22022c5c1b2853e87af06f400c8105238106f65aa818787ae4f541eb86350216041400c818722d60b6c53485630cde2a8c13d418787ae18d40858105003206f420e842117e6142c0c34421926219ac47389a722621fbca11841b181650445dd4187a41a24c400c83d70c6a04145f9810b030e1fb43c981bd083a1f443f59117174e318434084210322050c22084ad24a51106498801907ae18d40828bf30216061c3f687932896135a210c66b0faa393417b84ad247110760858673003204141eb86351262303c634879713b90f5e906810500320f5c20e8b67227245848b58c23277a0644a2c868302fe29a452d8add0aca2c4a20ec105003247041eb8019020a042c0fa911b126206f429a920b1882308c7f4841d22f220143f781872262239c4d3441d86d20bfc721916120d50f5e00c8105280247021e2c51112ae0d944b742db8a1609ee9f18a4a84e714444d3420b8a2226da0fad3cb17d106f659c8b4f11ce2d7a0c3cb4f2262270a085c019020a446c54293c5059e2d540fa410582160b3c082818714f22c2a0c3c10502160b7416d8661030e157c0de850909ce1394091820b06ca212c210420b830e042c330855f037a1424273812309ca041416782db078251ba0dec20b037a061c2af8593020a042c16a866104f60d944258a1114ce29fc339868f0fda29643e88a7b285e28dc20d93c90bee29dc30685190dfe139a105c1bd030e041408582d5059e0b7432a866113f22a94339827b15d6147434787ed0fa22bac57c8b0d285e2b2c9c8841b1c2e09cc28c90a2837b446c082810b059e4d4a0c3c18703ea041408582d50c9a09ec1b28a491422299c33984af282e504453d4187830e07d4082810b059e26ac56d418783ea041408582d5030e09ec2c98365149228449d98a66830f07d42c9810502160b54167864d058627e45528adb0ce609ec57c84af0c864bec1d994111595041608582dd05b6198488d8187020a157c0de850909ce139408c8123041614441e0882b272d082e49c8420837b042c0c381bd078a082c16a8b6906ca29b4549856311250f160de8187223644ba0dec105030e042c167911b164e2ca413d946d037a14741e28972837b0b3c5784105830e042c16781f5020a142c9e6410582160b540fa818716d20d1c1eb827b06ca29b4549885710a6293c50984af0ac64cc434785950b2e1fb43f587930f46445c98084d7167646241db810503790f5e0858187059e10741eb41bd837a520a1ebc10b059e061c13d946d03ea2ca44b98af1078b2a9c8808b2484f7042c105c6611db5061e08582d505ba0b6c32f86550cc2082c13d89cf07ae19fc2af884d06ca11043378187141e158c34791011429061e2c9866f068e4cc434787ed0fd61fd43d187d1222e1ecc71987630ac612dc2b592d7231215ec2bc91010c2602ac0db80dd10b6216493591e3030e150420c841b078a28fa3b1c55f108a1d8a220c51d0abe164c9fc8961143244c43f687830fa22a5ca178a43083617dc30685190c62139424283ad088119fe1eb820b0cfe14442858365141a253a33fc3d7139e082c2c9810b05aa0b3c32682c306ca2124337867f0dab2184390467f8b2619bc99886d5141a12bc33f4721941e282c9bd89488dab164c33793310cfe158c25788628cff291c537867f282228d21ebc27b02160b7416d86550cc21f2c434810b059e0b54105827b139e1f2c16e82db0cbe0b0c33086d513ee28144f7856307ad1b5613d87cb0a3a273c105810b05aa0b3c16e82db0cbe0b0c330882912b219bc46f83d78cde14742c983470daa204c3f687eb0fea44043d187e3222e1ecc4458975111a222425b9189281615ac2bd836f036e2c7c0e880b30e42061c2a0841908362b441e2c3d7005e0f148b948138a3a1334898851910251b564b586d5160125662c98b0527322cb43f687f5285e1f443d98ad50af2106c24293e70bed20a628e855f1052158c43a87638a321d8a414c593160a2ab49cc8b2d0ce61fb442787d10fc614e470b943904e6428a3e5c20b02160b3c3e585110a16220c4b347cb939e082c08582cf05861f2c2c989590cde327444184af0fc620a24acc1f716591f2e105810b05860b3c16a8593139e285c337827b05ba195432686610f9606440a18a5f0d1e19bc3f691010fc62b8c2578b008f97082c4e7810b059e0b0c16a8593142e0b7432685e90d56158435d87cb0ac6256420d89650daa2b424acc563227a256489889668d772b6481386ba942f2ab43398a1694bf164c28383f316c6285c2b18ad915fa2c045648f60942f2c145739399095e4b924e7c63504f525663f687eb0fa2445c70b942b231121a62af884d8a124b0c3b1c4e709ca048c210c3c1005d09ee105810b0cc23b6c3b1836514ae09ec5328563084121264f38a548ec7042c16786611db6519c16a820b1542446c574876315ee21a457947cb953e2a7420d913c8e8312bca01427b8e82)) (q (ReplayFast.packedGroup 6 0x30a41a98c4c92b306ac0d791cd1b0d25261cd802e92730e6c9d6842c91bf10cc2d0839b0b7d22e61b283611445224e1b183611409222615386b70af615e40db80dd03a61ca4392872b2402222402e888b825e00343bc48899fb23d74783488381d604ba434c8691e0a05647d64869829e0544785486388da36b2430c6c9051a47cc1c5485b86460c7c42cc1cb0289215e159862690a713242aa86170a9210bc0cb9144830f061c614484d83261522371c66f0dc645fa424c6830f0a198a422c4bb0c2d20fe191883b81fa198a415c685268d20a6088802e90270b44169802e8f0b0b5c3c24805809e33723eac3070cc51f2e27b84f10cc51e5e26086168f0b0b64017433f8cde0cfa3b1c66f25fd1c560af87148e832f945f347218d0a131416c86628dff157c888802f0226139a36ac55b1dd11b0e5c1836115cd116e04c845a8d773bb44da40f581ea03dc331441d8cde107233fc5611b91190e35581a88c2f15542a3460b81e606aa2fbc091035517d626485488be319c462445cb8b961b622cbc3791af116562ad8e108a9b006c013806300d20f742094541948a143c4a8410b8216006429480190a7f156c29cc6cb0b0d14863378c52896f19bc3398b6c896b45340d4449f8bce2c7a24ec4970b0912562ad85828883092c220445783321532220c4190bf50ebe2c985f686a7106c5e3410b8216006416dc6cb094649f2085c10b20260064365855b0d3e3b8c9c7860a849b2d8c345410b8b260064365824d0ab6042c33082c30c9a0b3c16a83af1db60d4c16d88490cde1d0425a42dba87e11041b284af0b260b6c2578593155a127c56a4441a2760d9435d435385ba0b3c2ad86cb0b2a28341a985e8875f1a7c00c855b0d96042c32686b305aa0b3c16186610b2609343058441075e115c4248a6f0cde1d0222bc52106ca12bc21b85930a7e0b6e337940283fb12bc613410b8b260064365824d0ab6042c16d854108b21254424866f03fa12d422b86d513dd115e25787850b2600642ad933113e2127422b9112896b12a452b41fd8cde164c523883b107e27cc5059331096a12dc34787ed0fd60e2c3dc87d1222e1d5c1b481fd0a721af224ac2db241a00642ca85970be20d943c280190ab612542548ac6892b19bc00c855b093a12522f8c019241a0b6c4e485948b2f44ec36583651be60e2a2cac6cb0ab60d9443688830bd206441c58379078a49f22a0c10b05b6164c00c86cb049a156c22c83af0a82279c537866f0f0a12bc2ca93311412060c39045958d964e344f8454185b60ebc00c85410a41150e1b28aa88a831e141b2938f15a114fe365938d15a914861b28b00875f0ebc52844598032114636582e4875f0d9457142db833233f2085c285280200642ad869f0d963b8c126860b0a422d9c00c86cb0ab60b6c5a884af114a0ebc3d2810a85b71484498866b00321b2c2ad867305b612bc71287a508a220b4085d151066e07e43ea838b05ea11640bf819106f2067c1d6810b0a851146339869f2316040c228930485b70064365890d05b5148600c86cb11ca0b6e8a887d5071606441bc82da893f19cc91744958d1e115e30087ed0f264c0442784568843238c17943afa72a2db2126c019049a1984161864d059e0b541d784210d8e50fc2a08edb092a44bc2ad9409095212bc2c9849f08b2190c0fd841d1531127e1d98bc6892b2b4c5938aab16062cbc1d98593095e19dc3214421849a193400c855b0d3e10843058e1088a3156c359845524f911060cc84510a990ebe00c86550d8614bc8b6424d8032156c34f84410a7e148412689390d9612541d7849e8953147c75744959522182c77193da875f12542548595075e064406483790715165625484950d96156c34f8ee324da49ec0c893d8849b0064220853f0a4218d412686cb0ab61a7c28f8eaf0c163b8c393878514820d94569424d888214fc29080190c6a156c34f8c17177e2fe420d824d0d96147c25184910c1610c476c86b28a430064361852123ad14fe29f84408acb2a540fd8b2a8a834db4529453f891e006224fc24d0031123e24b824d8d96156c1264459a64e4c02220c4210882123c22c8c4d178e1e1461443af80321b2c2ad915503560ebc00f8923071a39242c6445980321084365855b03321162247c42108822fba22cc7d522aa06a40d5801f12460e342c6817122a20eba220c0190ab61a7c98388430c1510869c78018883b19dc5a543d79da61e2a085c10b08b10f1624a8e1c85b7042c93e4183892e060a0dec4af1489061e2578bee8217127c24780c88033041400c810b14ea06f40c3427b82560c120c3c187020a00640858a7504f645c42af8509024a22e4616427b830e041400c810b14ea446c63e8bfb0a1e272c4989170830f041400c810b14ea06f40828019021629d48b88b55020a00640858a75030e06f61679170830f0414085801914ea45c4082810b00322fec0c38c57223631f463f866f12621e5c4e541878032041488d810b18fa31fc5fd8a7504f645c2085c105223600640858c95030e142c2888c09187614744eb4187803204140858a81030e06f41678b54837b006488d81050216325464b8c09150206f400c911b020a042c64a8c9718122a040c3827b859e185a0decc6311ce061e1b28b148217061c32a8661078a06f42af810b0a1222e427292c30246) (q (ReplayFast.packedGroup 6 0x9ec32e8a4309fa142428f890684f70fcc4868a390d2a290448189f10bc2087c1198a43147a28243378593058a246451888f70d1e4cc43f584ad0a0e1d5c13d49198972146427e491780aa0872486c6951482509c2ff83cf1462290c67c88f7120f235451b469586861b1434a867d1465240e1428a3e821f204c017810f05e923ee2ab84a30d8e396247bc50b0a1e28dc519894d094623ce03d8aa491df047c29684e891db04948c148d591aa44048bf48d591aa286c1b0828513e1235651985630c6a28d2465c65d0a91230646089550a16253a463ca5314fa14344af48c18a22143c52445418a82298a459d11109c922c610a8b12912b1b24a4486370c5e170423d862705622226204824290e31db412048338652460a40dc0df08ce46ba3dec5930f7a1f3457c85b28bc7180c2f1480b88da119c23a90fa8f231ee43c985b705ce13623b1c4711ae11c2e235839707c11c0621e8d8c8d2f15cc0dc87168b9700d438545798aa24c6202cc8330d2e142443880590206240c410917f06c21fb43fa87930f661c042e587630af21834242863111f51c064588dc511e64ee446840598d2e20cc438880b12062084284805911121e440a6917f0ec629ac3fa87b30e011e463c8881a9113172c2aa81a903322302419c8ff017a48dc1a188fe8f23019478187911f1e054c7c6479182a205647d746979066240c3c8917f0fda1e4c34b88711112172c46588d1112a206c083836109ae12b4479489580ca018c0bb488980d2019c032806321e241ac7f48f1b1f4e1d8c535889508e60f9c07581c102a21dcc43ad149025d1e4641988210d2e0194031851102ee206a34bc9030046006c43a8129029a208408180bd10e223443c888890d2e23fa444c50b0cde1a3c3f688c70f264ee23c8c82100d2019403185cb11de4b0425791c711fe43c426b866f26b61e443c9846b222e1ebc35e888925ad21d605e882100ce22cc2e592c110e223fc46a889d11ee23b443a905691ef29ac288890c91db235444e89070a220d0440d48d580ce019446a88ed06d20c9c16a88c091db29ac288833110352356034806700ca42d482b831d16720da497485e10b9223da459c4bb118e21c2433c555033239221b9cfcf1e1a3c5a05ec0bd120623b448b80bd11aa22cc41088670d1219b402c880b10361a3c53587630fea183415387b30af615e40e781d108d202cc93c891905f60d841b9491980d2019c2ef868691db245c05e88d510ce23b444e834100ce01947e7905705fe2462476c8ed06d224665358902922f02f443388210ca6142498585111036157c730490d8232206a483c06700ca41ac17f8fe891e73b6c45848ed80ce0194913483586ca20d2472c1b511af499494b48d5916602f446080bd0b96194c76d48c79db623061b088b0917b0d0495f48b3817a21c244fc27d235d22562e6928090eb019417f8fce90cf02f4419d2c111fd1c0615385790af611a406e81b72365172e41089030ac623ba180c3cf26dd02f605e851923b102f605e91d8817f0d040bd40bd8d021a1433e866d017a24bc44788a7058a20844a188e900d2019c011801b0a4a20bc09488c1017e18d448840bf820e158c3ac84af1f263e7c2e58790817b142434086850cda1954410883310da225443f868f017a18d443a85630e0102f634787eb0eae225443280bf017a01a41c08867058e0dac19f83010b8e173486a48338cda1424410868f113e22cc29287ed0f2620cc45e88e50eb220b2419c8ed0eb220ca45ec563220122ce33685090d1e1fb43c986510c8a23544868525103e041c99c8361075a22cc9b79411120e0ecc463489f8c8a194c6e686350aaa185c1b088bd0d924b3a43cc4c10a0d2086410889f00ce018c425c32f048d2086034806700c64afc410841304860eb419b8879167a2464584891f06ca3d844258211122d208695f8b09123e2cf448c867111e6019c03185090a4a146441088d7048607e419b8879020e0b148c34b3d91e64bb48cc4b3980ce0194597c65f0ca20c8a589c2cd22a12c26479852323b12bf68ee868a95f339740fc824b05192bde3018f7495d3181c97a85be95bf0f3c9314ad9855a4814955434985360d22563c14f158d19fe04c867e88af155422b43338aba0cca569c6cb24f922063028880811b034404641978aaa065a533c60714cd1b4e2a88e6e84ab09543694ac98b9a32d49524ac7836a220a555c1531eba45243e780150006374a553c07f23bd28465088018954b0fcc2928414954714a42c34aa18b7250a49234a9f83f216da54ec2d905ae1a0c95b859f11c2491ca1887848fff1ffc93a4a998ac645e2048c09105212a4e06180c50c452a4606b8a9090571e144154a9188da1b6a540c0e1013529e62d083c70b710c8632f8651064129de2eb866294eb12bc26c4a738d061782536c4bb097e0672533c5a3041216ea52fd36b04d9293e0d781ab01e64722526c0530251292ea1d8c28948f00bc0ca945e9447130c1d54a178d0a2932423c8472691284e187866294231a7c36a4a0f8bfe16ea506d077213209d47b745f58d3a17d2505ca0b20de3da413c902c9417282c138827f1ec5282e7aa8275205117d63c289e6832f065c2fa49e78982342a4eec1c70289273e853900a939300fc6af49ab83ce09aa4b9c2cf05e925ae0e380f9028525960e4819c86a7) (ReplayFast.packedGroup 6 0x45927d7cf2d061a3c7a7d6c5c91e793e9e01b8f9e9f4711c479d4f9f81b201c27c9c0df09153e3e78d8f3c9f1b0c3479647dd8b8a1f748a792730bd51fe611387f923d200049774b4f854a2d3a51bc449146d3e0e23a8f3a9d5f171c6ce8eae9edf08f47964f69838a3cea7b1cf3b1ebb06e47914d9d8002003c6ce4f55a52e3bfa3b0cf1f23b61d8278dc3490b8a11943a4921f07cd3c3611b8f2c9e17059c796471fa53a1c7c8de4f078c0249b2782c50f0a222fea781c6031c693bb627984ef0cc5187e30f82489dd3444c5af46d781aa1b5a463c8c1118d3b9e0a08ed78d0a1402426c55510993b4e1c8914e8b9b3bf476685cd1c4d3ac602a83dc9703013c333866907362e02481c43912053abe1528eb890eb06ec43a4d8981b23622715cec7096a34d270ace150b8e17247684e159c56171470a4ead896a32c2752c17119951d0e3a184889d3311349d14dbb802a0f8229ec4af1d6214f20bbc17d1b7605da74ac233048d39be1f993de91fb106c47e853c9cc300cc3a38b3c9cb3195432f85da9ca3197c2de4e4da5ba3db2724c23b0bc1390e32a93248fbb3c942d78f30830b1f740c2818c9c7300b401582de9c6f18142dc43d58aba0f5497a88809c6b08341464e2d8a4a3b5a67ec6650cd219ac5958cfd18353896324864507e64eda6e4c5e713bd357e333866b15eb127c58b49a981b2035c733422583be089246ad1a90f35133e0cc93bc896b12d428486af0cce1914353864b1b9226a42698d5f020e389428584cf136e272c27e8b410b05133e4d484b51b92134c6af81071c4a142c26789c10a121abc32286a70c9613f457a8b410b0623544e644cf935212d46e484d3099e357c0838e250cde1e449ae4e258cca26fc4f485090c8a192c6738b4109f9381606f82b69abf1424332866b1f0638145878d5f1655381633585090cce143c4b48e0512dd26a66e485090cca19a433589a912ce2b942888adb1abe2b8a4d4cdc9096a142433386650cd238944d089a7135e2bd446a89a89c4b12d40ae8e8b096a339411e82e71bfd235617388d49c0b19ac332897715ea3d844b84df3854a0a5c73a4dd383be363614b82229af31d1c0394d0b8a123e146e585730aee3b9a5c0c44f07b92d061fd8eba8b97036494144b58a1212d4332866b1b922bd413985cb1be62a4633286691835172e68580c30a122bd413986a70d5a18dc31782ad05660ac432683590a12126435786450c9613f4280840307f64e8c2a391b11096050c0748a91199e3a4c72b815d01ae172a548cb4109a6384c02f8a90968319943348b41183e0dac5c04a9199a23adc72d8e371d5a2a446cb4d0b8a122bd41398dd31c0a14246c68d0b0c8a192c06286a70a02364c1c54d0b9af2342c0644dd38a121abc353858684e7142433382730a1e38946af8dd313b13896287850b1c32179c4e542738a12199c3348dad1abe2ff42f3827317f52ff65fe8511135137ce6f98b2a9c3b25dc0fd89da9c33142c28789cc9c0b19943348c1b0cca19ac6f98f83161d374e6d685e71ba52b362858acc9be7199467e4dd38a1e277a6e4c07b0206142477c4dad8cce19a46d0cc0b0bce30426c6c6a70d5a34026bcc6450c960194034850295eb191432593ce896b142408186650cd219ac25a8af517de041c6c689be896b040c6bc850f0a121abc6d089bd00f605f40bb8335096936866bc850b0a12040c3578eaf265a363603d8bbb02fa05dc19a914c9af314243348bed1abe2f9c0fb932a9abf1abc3538ea49ab7143c4db4d0b8c8a192c1f8c3f109f93406253863699fb041c4f44ce78d4e1ab431b4cdd8c3618ba35dc6bb13811f6606f87d899b319a46d04cb581ea00ba64ec669063e0c8c0e5883f1e9a051264bc7f30d193236902826698df39548ba4c6184c20d7a62fc04b2739316e1088c598c0e16ea62bc55d07aa1392415c82b005d277606b89dc83af15d40eb4c4980b6035c14a80b2803f00b4012801f04c530ee15d9294985319a434e92d0981f158c96b48b38abe22ca540c04515012ffe026892297eb014c2724bf38c0a17025f2c44d0096248a5dfc55f09d52eee35781a8976f0a8c11343ab88520eaa5b4c0db08e2005a5b3c5c9002d2d76040807f1fe52d56340810912b600ba5a7c473106d2cf6066807096730cbc119824096132c2483290e70b9a4412584cb0920ba17148334b098b92171c8744ac988e6077c1c88ac895f30acc3114aa581de04ba551c72914fb487c3854a6ba40a09920edcce703b5294e0da8cd89483155c5514a3d84ea0a5415b41ff86c207fa51dc5c90fd128e61cb846b07d128de23b9354946b2804519c361145528c68fb8ec48fb30a6c3ec470f83c209c43874a099e563c944008f2893bb0a5415f49558ed61bf24a7c0dd1ab5253607c89dc9287011c09447fb88fa0e841fc473b8b8e4a9c39d87ad0bd5005e70283e90022005c3fd492f8bfe3dd2182c05d00be0c1248fc603051924360b1890781e2051a0a4c1cb029123de09e817a91ab19c4680469581ae330a13dca330d2a290413d86510d0228ec2f38a39147e17fc9b783cf146223542858cf9146d235634a8a4104f61a0451d85e7147228fc2ff8a430c8a193c46a86d5146d09ee51f8695148209ec51d85e711ee28e2481c463091123de48189f10cce17fc5088361143509ee34a8a4107e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc8fb83151e5e04c478f830d062d04c637383151e5e08dc79286ef23ee355c0e0831705f604c218bc76d1e524c847914315846e3c9406583090eda3fa479441ef83de0c5411a4221852e42d4008800d17b2375c94b8221029a476c17d814283b33c7c0e08760830b05ac0a2814309e213dc3ea40fd8b8628dc1f240a78ae6076204fc72917b2004a008c0a71e663e8c79d8317014e3ccc07481851e3e3d2c38c8777038603f479583e1216a004404f4317873e3c9c0c28f1f0386029c79980fd05f63cac79690b5047608dc77f8f25006e01c4378831725761ddc2e192de873f3cac0c28f1f0386029c7998f23255a3cf218dd0151e4d029e0538f3708063bfc1fd8f31007210040c291db1e3e03a479d81c3025e45243bf40a7814e3cea0c6caa7025d029e74481851e3e017407e81c308ce063477f80a71e46222c3f0418d830a3c7c07e80e9063604bc0c6917a86370614835431781fa1db47948081257509b66f08f30844337740028220814f10140538f22831b452400091b4830b03e40d34177886a10bc2a985488267171c79e40fd81fa419c79f40ff831a04ca07ec177052603a40148185090211fc7998f3b1e6a03fc11a82fb01fa3c7c7a5818da2961c2a07ec02902ee0a4c07f823519de33b407c80fd06360c5c7978ad9073d03fe0c284811e6611fc79a83971e7605dc05880e9005600740118cef19da170c1f4876f23c609b41a39397031a174c07f8f2084db06142e1847f1e6a3cec2408f3302ee0a4c0748029001a09b4794829f1e5e0e0442e82fb1bca3c7a0c2c293005206141368f29052a3caa0c2c293004605dc015801d19de33b49cb81850c4e174e2e98a76830b00ac1a38177052603a426480ff086a3c8479a86270b86176479981851e75227e0dc8d828e8b054c0da800300d90e7e14f8f28845311946b8412d85b203f4509401381aa003e0af806e801b004c79b8fd900263cdc7448f23001a3bfc0078f2f0396072478f91a31e7604b41148d4f1e7108a60068eff1876404a096cc3b1e660554114400f80263cdc7448d7f001a3bfc0078f2318763ccc3a28f2700be06c415180b30e563cec2ba81d9080a227a053c1551e71003e0098f371d121d14793807f014e3c840e381c91e3e003c797400d9e46004c79b8e890e8a3c9c496807f0002003479081c703923c7c7978153073e04b2496c0131e6e3a246bf87451e4e06c44968eb89d1303747914d7f8b861d1479380c501863cf42e386271e7d30ee0098f3718763c7c0e38f2100fe06c43a28f2700be3c8c06e81cb1e5e0a8c65fcd831e7530ee0098f371e46037423287451e4e017c0d88c3b1e5e0724790807f197e4ac43a2817782ee3c9a65fc7451f5a3c9a61dc0131e6e3c8c23280dd0e8a3c9c1518fad001d004e7958f3d00263bfc79187451e4e06c414b80db08063ccc2e48fa3002d004e79e906f00251dfe37680728027004c3a28f2703621dfc79985c9002e24b61518f2f125a4354553d1c5252d24b60e5906a8eff1d14793801308020fec798803902ee2a9c3a28f2700be06c48d6807f1e42071c0e4877e8027029479d84711e66004c373929708022a9a3bfc7611e5d004e8f486f51aae02c43a28f270efe170c90882231e520774009892d1e3e1f3c791492d8362031406181c71e423cec2368f35074209b421a83471afd1dfe6ab892d1e5e1dfc79d492d839607247918f1f23461f3a3bfc0a501621d1479381b1018a11b479a83a10ff610043b081c712591d1679190a71876054c78f8f2d061a08dc7928037038e3c8403f8f2b03963cbc14c8f3b0e8a3cfc06a81b1197e4c84794876d0efe170c7448f32a16b036c7914c3b9e5a08ec85a8c3b1e4542d685a8d5721ab06c40e581c91e3e468c09750b58dce429c03a8f2a9f07119c95d43e587ca3cc244fcf39154e3bfc0d88f2302aa3c7c79681c7047608f47908f271e563c9403f805f0546036c44f4aa79e72057c79147459f063cf43a28aa71e4d41ae78f8eaf82a63c8a553c2a503623c8c06a8eae8e8b016c0d88aa720ce3c7c0e38f211e4601fc06a87790e8a41aa84cc4011e6d2a9e84c8f23154e054c853d0151dfd426680a8eff1e46054c61d506f81ae3caa553d0151e7611d40e48f211dfe03548338aa69877030c7958eff1e5e0a6406a8f0d1e4a30ec13782711e5207b4133506b857e3caa833c29b1e5541962ec848107f140a60e5814aa03b0ac424086208fbb3cc41c887dca02b08ec7965013880a3cca805c0df120508a62028f38801f070402e82ff001e489404f8dd7002608a2007c00d001e473a7f9cf1f062e3cba41dc0fb10753fa614a82711875360e2338d829e173dbc792488b8f1a1e24900888a9a2f3cec8d48135029a032c1f08011000e3cb4037830d06162f647938f531e5d2ede0db82990ef104f6040829f244904d609e8135044f05ac79641e3a36e089a0bbc2971e5504f67ec8f3708063e8c799413582fa0c347938eff027a053417d80a508c233bc676817d061e0c1c1858f2f026a3cdc2328f33252e1a6c37385c3176d04d609e81350272078c072817683c704f409c8065029a0bec052846119de33b47858eff02fa0c3418783071e4e078c799869b0b860fec79892830dce2ede8f48bb683c70294058846108e63cfc06482ad1e52078c68b82209fb3119c79d439d873a) (ReplayFast.packedGroup 6 0x3dac7ab82711ec90e1e3548386862f0c5c61a431b892e450218bc50d17dd0c565c6836115e50bfe4df82ff265a269217fc50b13410b863658388844f0f3c274865d26dd05f630385be826319443298eca820b195434081050d7e04c4082855f0d0219141b28a590bc630ca098c10502fa04c43408b87058e0dac1708125044d0b862af866d0ca6139c5df850907fa45fc19f87eb0c1a1d5c8c785de84db1c340864255832a0d7c14181a6820b04143408c2d0caa466c0739270844f0d8457541058d0219b408287ed05c21a3a082c2270d0204145f3865504aa1a0452c817d02620dac996833f0c1a2bdc619425586c224c457542278d0205f40828be70f261ee43368655044e095452c8c21095e09b489b8bc307661364618931b03f20b9c17b8aea84db1e4c3a88103022e136457582c50fc616b417442558d02194c12a42278d0204145f38653044e095676d8b86844f1a04336865514b226d4610937b23162bac0818e90820b09bc3408363020a2e1a110c2f7075a2a7a0f2c55f03b3139c2038bbe836f180c0c0c6c919b105f63418681168904d6321838c82670d8c55b41318d0230da07fc60908b503f632f8651063d039e303821125c502ee227944c815302a48388279205d02a613f82752055029e226892300424eaa00bc0dd1b2900460278948801b02a477f800d1e3e3abc0068f1f01523bfc00886ed0e563c8c0da86d6802303fc06580a91ea9003605d80111e6613d40548eff1e56003479382210e5202ec0088f331e7613d479c80a91dfe03fc0658f2302be06e405340119e5600347938f3b052e11c47ae80ff01963eb400b400d802200340738f8d0285039e05d80a901ce3ccc27a8ef881cf053407f80cb01523bfc671814d1e5603fc06580a91dfe46a4796823701ce1c2c7928f35252a03f409840bb81763ccc008800d029605140a680ff019602a477f92971a2e1b9a05dc011001a05141138011001a052c0a28135029a0bec07f80cb017602a477f8cef19da3c8c0be8f2b061a0c2c18783071e4e3cbc34d8297036e170c3fc40ff9ec6095479481d903023ccc0348f2b01fe3c9c14b80a91dfe42d402d800d03ca48940418f3508fa03241568f3f0266170c6ce413381fe3c9c09986b484ab076479580ff1e4e0a5c0548eff216a016c040922503cb02a477f8f2b01fe3c9c0f28f3717b207b479881811e660ff411041ed80723e7a0f2c1d903023ccc0348f2b01fe3c9c14b80a91dfe42d402d800d08f2079406482ad1e52020412a922517b207b212ac1e503023ccc0348479001a03241598f691e5d079679f81811e663cac07f8f2701523bfc85a840104421d248f741d99e763cac07f8f27052e42d40548eff03ca09540ec8f2f03023ccc034800d08ce11d42368f371e7e3cd4159920284ab06047998f3b08ce42620f2c1811e6601a40548eff1e5603fc7938011001a07940a182fb1e76119c23a846d1e6e3cfc79a9203055a3ca463591e90dce07b66f083fb1e61079605781811e6602a477f8f2b01fe3c9c85a8011001a053409a814b09ea3ce479d82210e52029c791418183ca02bc0c041e581fe3c9c7d68f2b052e02a477f90b50fd1060679580ff1e4e0a5c0548eff216a06042e18fa30fd1060679580ff1e4e02a477f8f3d0b921ad43f88f3a82cf016c71040ff81fe0ac479f8f2b03023cdc23482a91e5202041578f2f0526019c85a80a91dfe07b479281e51f1e3ccc79d80a91dfe016c00881c51f061de4018878902cd07b601b82711985060607f82a91e520ac479f8f2b216a02a477f8f0d1e4a200415585f30e923cd45ec8a3704d903fe033800d01fe3cdc9018f35030207b4799418181fe3cdc033800d030107b679d80ff1e6e019c79e8f2b01523bfc00680c908f63cfc2e2829b1eba1c1a07fc0671e5602a477f800d1e7a032412a839f1e663c6c79f81ed08fe08d479d8f3505f60c5c7d780ff0e16000c3bb86f11f3d09560548eff1e7a3cac85a8011001a0bfc79985d908fa0fdc79f8f3b1e6a08cc116814b04aa0c5217fc5c301523bfc79590b51e363cfc23f8f3507c61dd48fb89dd05823ca4137916085570a5466a425583863c7a112c225006e32da0b3c02f07320e8479889031e6902a67958f6f02ce3cfc03180a91e6e039400683e508f20324792831b1e7a0a4c85a8f230b8e077c1118d4b1bae09c43a48f291d8a0aac797416780c602a479b80e5001a0f9423c80c9216a004415882ad05663c9c7948f2f1ede3c941208a090e1e095417d82ff1e3e059c0a143e581523cdc0728f2300c6003479983e507d23cfc23d80c905620ab41598f271e523cbc9088dd70e924c8478543e99e6602a479b8f3d1ede10243ee43e581ca3cf4031800d0b9217147938f3f056248b2054c31b1e4602a478f83e50e9a1e3c3f08f3a87cb3c8c0088ec51e5e3cb40b3873681530a5c85a8f3d1e4606d40548f3308ca2d9a054c3e501523c8c0da829700be42d465f40a99e4606d414b805f216a02a42028f3902aa222c7c943e59e4615d479d41ed9e7e11fc79a8f3b072e020c0308e8908c207b479482951eba1df21cfcf2b216a120423e8f3f1e6a0e7c0f281ed1e4a474c794439f88fa3cd479d84811e7e42d40088235062e0c548534317838607147f9431580b6020c14d8461267e4aec21d803107324512098c2371e4a)) (q (ReplayFast.packedGroup 6 0x117425592b90036008c094802525da16e489b821c88bb016405e882111de1424197806900ce019436493fd0f5e15f4976850704ae178425684c108ba135c40c8825104e207c2f3867488bb21b446c88dd1136117416285e721fd135e3d891310fda1e4ca0984d710f621fc2f38ed28f63226445093a711451ebe3d787b10f261fbc347863b0ce6219440a94131135205e29f81ac901f0cdc76f40279dc6009a20ac6c91255009e494806900c6009c95f832f10ca19cc49e87ed0f264a7c1a0850911de21b456980bd0a6a10541d68410882b01a403284d5095a141a013c02700ce018c42584150d7e229220ad2bf065e20d2013c06900c6009c20a41ada3b20162013c9290ce624f43f6875100d2019c03180270046006c01288ef101e1044121824707ba07e410e83411116026407f856106c24e140d6881703324dca407c8ef125219cc49e87ed0ea2019c0318243048e07e41088341270a0d9441e8107101d24f6034806327e21a3a494ceb9127a24a275ccee3111e019c03182430422217e1b2885e927b3b8c2d5893d00d2018c01284111d721afc48b4ee380ce018c19b82469dbf1b2c1c64ed7824a39943308bbe8aa315447ef4ed380ca018c0a781591e11335666a80589d9704942764eb980ce018c12143e981320fa22a6c06900ce018c20a8243092e08442a640a1814201ba74fd1c5083d268e0dc81d491df14642948058913b0b3c4d146e5824a2efc33082f486af014c37243398cc60d5c535411d8a5a04720bcc6731139047e1a0838c823b047c19c811d00c601940bc411d9d3e198419c8eb9023a043c1e088ee9d730b4474f44ed8abe13b2401c80314b13abe92a828c9d23519c5754e898d4e1abc2c14e738d4e0e32728c3611439247620d891c942f4444275482b942e20aa17fc31705fd38b626987f89c531a7471448efa22223ba714c66309931324714434b8696130c9b34e29898e00ba710c6090635253e0da894e9c334454628418d82ae063240dc1c3103537f68ff8c849bf311fc2174db5845237f46da493580fe24d215dc0d70576378265ac063008e32d26f2c00d1f2a09d47cb4c1f983e14346474d9d9eb6412413a90449b2b00d406a815900dd360e0408295244929de53b8caa9af335c401c8d7898df31bc76f870a9a2f181c68b8a67248d35fe1d991c30bc5315e32a865f0bb9220662b865d1101353e29288f69a97142c90b4d178b7239dc10c85c099df080c107802e99db145c2c342a39916143460d429f85460a7c8214cd5817a4b0a662c6550c9a196c3309312998703ec8144cbf8cbe195432d8661240a495496685dc95b319cc3378b4c8e0f154456c434b8d020d2a16cc2d90e0d1aa610a86a8947b00e404f40d181a228f2624c081189122562ff889490a700a4429410b8b56042a24ec529093931be23592d2823b14b408e4c638c12437a22dc68108b530ee2ec901c952336b45484b3d80662cf24adc68112b52ca63018290964f071c8d84b258c9e195c30e85e109022be46c348618c06218241fc2d9107d214e00e8852954b035c6fc49e78d3a279a2f8c66f0be1060e2ac81828c3f187c12347e580a245f220fc1bb15490f5e23684390aea107c1eb87e4963b014401791c9043a0f1c4594b15839246e2585c1551a9d2bfe091811306e12bc61d9850b18dd2b869a08690959f180c66c4aab8d8a475a3b0c761164927fe36485ff1a011d863b08af0910f079c96648858ac64af23b0caab16161eac59387610a16144444347618f562c9c55589ff0c061b24585888518c62c5457b86bf19e611ec2538acf165219bc61d856315fe1a7426087610f2e15544268ae1274628dc35980c907ca0ecc755861b1c263aec2e48b1c98c71eac5938aab13fe180c3648b0b0cce2ca43378c3b0ac62bfc274c69d1c51047608e83d109d130ee57b86bf0c1a1214662452f8a5e3fe2614c60919b10b2608182c897ff0fcca0c4bfd84664e4a555caab16492f9e5ff8a4e96cf293c1484b45897213f256cc6d3146e39ca55ec667258d2aae25186c719f21ac42c1851f15e12a9ea34847b274927fe4ff836300322af2550c60727412a7e4da876d06b129de650860f194928b625185349427180c108948905724e82504c1a51dc515762ae84e493bb40147dd81531e2526d6157823490a30ddc16a8850934b045c71649a186c228b23f1c2c70fc5255623284888ba700fc1dc8955011511ce030847285bf08cc2eb85d323220b7a496cb2b06c22ed2481c12309c6506a47cc46515550f2e1e58bf291ab3b5c92c813f23d5222e17891c890031b2c943479b8a261e6c3ce91a90e520f8405780a503a91fe6238857307c22354289409f813e1a5a3f8c46d23951fa60d5804b03511f76028804d03591f566f4870a8eff016c14b91ac8eeb03dc9be47618c0630a21a5c52506951be623f92a28dbf01ec12444739da611cc36f4189807e033c37c81888e9b180c783463f9cee16f22d9c7b90ea218fc2d947198a4a4eba387cc692712318a386c603210d1c1e1bb93bd01f2490236bcaa1285239dc92388f88d7f1b2430186368d5339448cd466da43616f22f1c3b30b610f662cf83d88b5b0ddc170447d87e64dda22dc5a507ea176a21dc60319f10fde1068b1287d318241484317862e143c2888be687cb019c15893be873f38645fe40a98152) (q (ReplayFast.packedGroup 6 0x2fa412286670d06167c1199457256a2c945498481004a2be45fe406786ca0d842e08be9048a199c033895d1612263a2e0cbe9048a31b430382110b820d841e98bc31596263a584c6070ab62002513c5090a7d0b6609c82d893fb19c434787eb222e1fb43e88793020e4b1417483ad03f217042de86070cbe2a5c5478ba7145523763038e1085b309145f482d9042a0844584824505b208445f48c6c908f27f41b18019157517d61b283610032289a16ccbe911ba2b345898be9048a0f2c2fa85a119da181c2e086d7075a0b645718b0d165a214c5808cdd108d0b661228ced0c0e1b5c5f483cb0bea168446e8e6f0d0a0d844298c110ce20b644c78b7f26f62e4a676cbe919ab31b4584ca0100321c861b18abe8beb091433385bb0d461a142de83d307861d4c33187210a9a08ac1e585f508662c4c5f48c5b11ba39bc30e8cd509f230445848c6d19b92b365668c010a2226b266ecad10ec2106c5804c6d86ca0d8400c8a2a98232c7c6088ca318da4e0c4ef4cd5848a16f433385bb0d461c842a6822b0d0a0f4c1e1875319e1317e640934f194530de10b8207005d2c768a9840e85d31a3c3f687930ea24d8417448a581ee2932336c5bd0b82197445241158b7a19b42d085a302292b2e3038a6718b22c7432882d891cf02e406384aa8b7300741ed8acb14f2199c2dc865d0cae19444734bf582262efa5f4cb5504892f0e03d833504912eb62858bc296ab0cbc481c415120631ca591d08d04cd2c762a688130b712c5619f8ea70f26136c3614aff8d920da4a22833e959717042dd83db1025291e1b28b22942f356c5f449fb9396142c4d349c187821bfa4adc54f0d6525261bb8d38927b2a341b18bac926715540c992689257130442649298a3212e489a934a89974e2c2aa88530326132a093c127064524463648cdd0191243e56d8b0726362b2a298c6190a61240e1bf837d11fd079632e882703c923fe24984a7019123de2a386af0cc5049e166830b028a03c417a4115824e0452477c55f0cba209c27348ed97ea139a474c66f0ac6457a473c7e509d5012602a80488ceb015420845318c360322122c3f70489127e56b850f12d10fde1978ea8873b30dc28889c0848b14c409c82450a620e742f38c81065e23744ef83f70a2236b4608851909721a142f3855f11da4d2c24f83c107a20d8437f8e851752481489c43f7848a0e742f38c810a1614c446e89df194619bc473849f07ee2a24085867491cf4dec1b088e398da133c5d448dd865e149403d88f6848b14c4197824488af106422b467586c62ea2298c39d0bce14c4622458b8abe19843a983d11cf914c619786830466238433a88bd062905ee6198511137904e628f853e822b04540174067865e14c403d817b0272019c22e858a80cf0df403348d996360d845d248d58cba17721cec39d114f0cbc76f489d86fe169e22e8ad2873b31ec1ce8833024a302c64d85a717420ddc473889d18c9169e1fb836315050e7658b839d192219c42d389d90a2230f4342832f114e302c6d6855f097214649a58e8507a20f0437f8361240a44e45d048a786c24dec5d084cf18c9169e03d83351a9e30f223ec07b023214b477c439d962e22f445342458466256c3418e2511660fcc23e86570cbe169c07e8af908f64d0c8a28077048a0e7420848d195720d8c4fd48bd86ee0cbc9dd4675859a20cc33a80f1064520fe41f885a916708cca4546758cea2c4a453c3611741229635884e491470d0476f48a1859e0cdc77d489b8aae33b244cc0990ac206aa447c6cb071521fe19b923e90f7156489f4879a40a09aa436cacf003121962af81ae90bf0a54821484982a606d46b5483d8396141a41dc125106520d60e481a88037006c50b482f803638a2264c01b099120ae00d882a8697006c1a547e580361f92416c01b19dd20a600d8d16904f006c57f482580362c52410c01b1639207e00d89028c7f006c31f477580361dd21b8c01b06e1206600d88d4902f006c9014011803600421cec01b0739205600d88489027006c73b47e78036317a3dfc01b11651ec600d8b5484c7006c131410f8036043a36bc01b0dad1ebe00d8a468f33006c4a445f5803617d22cbc01b0b2d1bfe00d86fe8f0b006c40943c580360f123a9c01b0f091bee00d89328ceb006c471463b80364e5a2bec01b28bd153600d924689af006c8dc40c98036032222ec01b223d00be00d802e8843006c88841ad8a96131c9d54149861605220bcc63d0bc503061d98af10c7218ec3df85b0817b4ffc8ba40b58a1e4ffc9ac406980361082033c3410709019600d890f1db609842644063807a09e40f080890df61f9a02cc01b024220a2013c0f10289009641d814480374b0400d402387220ee200dc8bd00ce018c1238ee300ce018c121832f03f2006c4538023004a23a466a806300ce090c0fc80230a7d0096771888f099a06b42a6885e804720bc771888f00d2019428488ef11d2041c9c287530f32485c4888023017a21e402c40238a3e23fa00dc32f00c6019c1218ee3004e205c47780250a3e2344013849700363b8c01188ef0252373405a8dd901360a242bf86450a12147c0bc868f0fda1d443dc8027092e128c77181f91b9a01a4033857f0c92199c2f087b1018221ec43f8d5f221d03069c281071059009620388ef03f2121406080b500b2) (ReplayFast.packedGroup 6 0x1a0413d84c789860efe549944682130424432420b841630b21d5c5a507de0efc26383aa90cb244419b915105ea084c5024643816e24ca0bac175229a190c08f413792620cf4169811700f604dc1c28cc302e9043e087802900d11aa65038a508887326c2f38ca2827724dc71989268243110c8cd86a9024204ea430cad3080e14fa3e4cc3d0bce311239dcdc913b10d2e19b866b041a228477d8cbf051904ee1e18784826f23cc09b88e70d020fcc084811b06960dc409d818f261d046e109811a87b3085c1ec41838d96060a38ccbed0a1e26f2386cb570a162cfa361cc7b0bce3202327c06716b6179c5b046198562063a26ac50b15d5066e2cb819a826f1a0409b43cd8d022ffa09bc3f30e3204241df83cd005e04dc1a541fd83fa135222fc67316910d3e0338b3e831f11ec3114181879e50f2082c18f0d7e063c0c081050c06124c57b86c919b2215c6c342f78792117a0f2c5af0e7506060c786bf031e041430184a703020bdc75481f70d9218642af81e519b20bf432788350226128442682370f9220b20c0c18f020a180c34f8180820b04140c784990d7d04161a78105031e019c1068f030eda0cdc120434f831e0d3c35f457d984630b2262c195005d0d3e082818f11420bde301820d05223c0c335884d24aa32fc20185df05ee48cc3158a08820b063c033834f10ca04121a7c60301ce08448f38aa10eda222435f4105831e1afc0c7849315ee04140c9c85705f904160c78af70c3604142aa8192820b124c0c7860305fa165c21d868919ba2ff403381050ec22b0c5828ad515ce2ab458d85932226106c48e83b3095e19cc3f6834f225504160c786030c320bf40e584930b2e06c47548689087633745fe85c303ee12143868067020a15f411e82370d861a041f987b1098a141a361cad90d1214d448786bb10d20ba4361457d8c06247c4269255081a100c812902d200640e481f829716d104160c784930c060bf42cb843b0d1233745fe81f7090a019c0fc891f10c221342be840315b20424082915f11b21aec1b085c11705243e347915f0fda1ee45b88361121e1d82386c0950e19219625386be909b3abc121457d95ee1a041f98109259a098e2cb82fc833700ac00e82630afa097c0cd80c88b73213c2a5436b8bce26da180c67115950a162ff855f06020f3c2dc865d17ea204a0c7c285031e1b2449784150926215c1c5428585b600641b5828513f6224a1b5c28511f60a141b58509163a00640c7806716be2194092884d11a10dae00c8285031e287c4fd836a943f0064033845b13f70cdc372428585b6063c142801913f62a1c1b18ba493f7179c49e428585b6063c0fb839f00320a144fd439f873e179c48c49fb93f60dae50f836b0bea179c16c8ab8943f0cfc2fa85e70c1e0b643b049fb80ce116a4fad3a3146e104a4f0cc830a2227824f7cc130a16320a48ccf0513f521362f385f4831f063c47d884c90cb13b436e88648dcb049437282f511630f441e08784909b0a140c7828100322132449c89322412136426836306c227d2426cab306ca287a22dc8b106c60d844f742818d020fcc48c41ad88b6084c1028280832723fc0c981ad1099130649584c1032e511a529c5df27462e6a0c7c2db031d269619e89a4940b1dd427e49118cc213f2298cb590a162d0a22dc2f305f204843c2427b8d020fcc084827b0bbe08dc22d8e5900b20bda140c0590f0a0bd213dc45b1cb2016417a418fa7fa00640338b5f1d52063c30c86b10a620cdc0fb8631122223fc201823104af2f9c121418f8d12019c00c8b5f19ba3aa49fe8337031e095c56c868f0fda1e0c3dc86c9071607243a6863717fa12148b5827b140a16bc223828114c92816361931b189d095e033801916be0fcc636868107e60424033801927fa3aa419b868916be33740c786c918220e2c1b481c903961d34283863717fa197426184c5080e10348b585e1005e087c11b803104ae09ec50283b314aa0d8c5c14a05a0023c445298fb284f709ec1b18b7484af019c12b86730fee28141b18ac284af2ccc556418f8d12019c5af8cdd1d520cdc364859f0bfe509c497841504ae1b5c30c83ad0dba0fec306818f034e30441c5810315b20da458a4cdd83ee1b2428482ff07e63044636c5311223177c318823111fd186648886191ee930461c581cb09fd2e6e2a3865311a92dc65b88b7b17324c6c5cd4bfd8d922fa657f838a91a30b644684b5f817202dc1c082fc8dbf0d0436f46e18b5e1b825a3c8ff0c612cce50c81fb16bd2c7624c83c906661d6c58e4acb8ce62d1a50ad4870889211e0ca81a88beb17d442345438a8628523fbc7f728ed28ce390836514652a6e53d836317392896554836116651c863908a00940f0d8c5bf49fd95260e0224ac495100a3762471d30116011b8617386e091632a6c1b28a068b83041c287868f05d21fb42d78793258912f6541836317410b661b08365144909161248309048504561e782d880cf091403383cf022a2fa425e84810b81045610a8114897b09140338be9097a0f3c24091fa897b2fa4033824509720f3c2408e0118d90b662948e010cda12f425f8c3680cf09144588be905b2019c57945c194020d8c22c8abe8903181c8f3406785b22fa4290824500ce12042e0850f06ca0d849bd89fd11c517065f482d917d91206033814d05b2)))) (q (q (ReplayFast.packedGroup 6 0x19ac17c865b0cbe0b443998cb505a619841f68241077e08d40619446877f195433083bf1cb106f617f85350c3a1cec17f85350c3a4434848904114ee09dc0de473b803a29dc6558a4b22151cce19b8248837b0c045228afd037a295a398c3ed0a0d16d62da8a948e031c0454d86a906c6352c5c947238caa19849294701952e29ec5288eb514dd1b8624180c8853b0a9414e90948db31a7c44786c78b7a0022361c1b3036a1cc48dd87328d733bb42f0464fa77a0ddc18ec94d063918b621580c8824f08cc093461f8a7630822e3c61f0b8e172485b461fa09e171482d460b855a09922e0d0211e3a054c7f5431fa0463d6413c9042824f0b34341831f06fe0b3434181268b7b0acc4fe400d806a00cc00641d183a230ca2dac3631769031e0638ece898329dc26045b18b2235fa1b8d15b06e220522d1c8ef285915a61b0876082f305e43c8445f897215721d7c59323da117c91042a19c660ebc70b82a10ad1135626a8ad68af7164c2d885b50db115ae4b3850b12d9136e0918113102503fe4a0879901fd131e07382110c0e21c414644c384a23172260c61d2191117e0fc83ad021d110647f863687eb453448381a8839f03340e743d98d3e21b2060c50b0181046e32e811a822f037408b43cd81aa23e21b7c4e111490d3e0158852868f1a944ac43238626330a13dc4df103d095606b877e83b703bc43a41d781aa076a0e7c03f0e0106b616e825482eb036c5db40178372005a08dc3a902ed045e0dc81d6821f1c4c220867e82131b1ca21406980d20cb4034811b021e04241fa84c30d02149427e410980d20cdc03d811702e901a60348509021201a428483370d1214fc37282fe80d306b40348322835b0cdc0d681cf1d5209ea0e7c9fb101e0cdc00e8689039d0cae09292f886471a0c16682330656460c18f8323022221621a2cb770a1e261219ec2ff218d07360e6845c862b014c1ee413f9dae22c47324069859a1a0c19582330646238409f806884f70fbc2d2802b0d0209ec26393a484f71a0455388f2839f14d4863410987e61a04084418b9c921042087c33d0f0a043a082cae306c22dfa01ec36306ca2afa00ec03d003a01ec1a0812111460412090c2110491041601e8121020a335200ec03d068a156c365827b007a04841a28115020a073c09c80670d961a24343801d0ab6218467583470b7a197c2d1818b06290d1e2ad8217068e293a1a2c03d024204140338cd514ce316c63184810b420eb41e7854d159a214c1a2845f0d1e1fb43c981fd17d90d1601e8105024233542408211039e019c550876d04860ffc205936518b509ee62d86571579062e36b86a3153e062c31f80770485062e33382170316293c1d28344803b1b2c675801d04f5073e01e8121020a039c0e78cd507b2039c9b1812104f604a41a38dd884f709ec1a3c92315a509ee2ad860b1bb108c611889f306c62ac2118c3651ca1073e01e80e70242041408a8cd4831751c461b403d807a203c09c86cb031613020c7c6cb0317223c1bc837b08ba49f201ec10500ce00f43278b57031e073c03d8341048e08c40c58b48839f019c5548b5b0c9e25f428881cf069e041c25b86e105d1073e1408b48831f00f408280670c9e04dc13d8b48826f01ec08b833d134a05d201ec03d026e01ec03383410c3e091c1578384826f00f4339810500ce01ec09b834108fa091c1c2821f04620da40c591150fee2bca0c5c52511e6063c1e6403d8ce604140c586c30e76144489887ed0f2600f42f38c9f0b26073c57a85f506c24cc42e08ba9095a36843e4826b8abe14644f5934b11da044c1e0863b105a00bc130835f033e0a2a0e7c5e7020a1cec3618511039e21945d441cf8bce1a241b18a8913f621fc1068da102060fa426d83b317ad00f6082818b0e761b0c1358af5187a04140e78ba10c6a0d940828c931922166489887ed0fa21e4c3c187510a221a2463287591b42157c6ba851913d64d2c5eb8103075a513420d9385088a428c2fd803d052a1ff2135c1050316073c4328ba0839f019c1b1836115062bd419b820d035a0904016876d136a0e1c71a418b820a062c4de810504d619cc0c5817b0d1e21a43f687d1027613041a385c117da19cc34787eb0eae0b1418281050c5a073c6e28c26839f041429b81cf03a33f8462941cf820a19cc34787eb189614dc3fa87b3222e457c2bd80dd039e314c0e8856b15321ae48a9836f0fb239fc20d90a48c5b041461944c1820a0d1c1b08b8c868f0414579418b90d20414135867307e61a041408acd0d1e1fb43fa87930f461f443d9813b0982042c0c583470c5a278c4d68593266212bc31a89c48c5b19cc34787eb0eae0b14182828107e604142e08c15183a07441b3c63517ed0746339868f0fea1ecc3f591170fde15ac4858a99181e23a40e781d106de183473f8e590c590d1e4e885c11801062e1378347161a2b8c1b38b2d0e46062c31a8b008317485c485818b16751306339810509820d845bf85c1131d130608286730d1e1fb40338761157e2b8c2c987e3095e13045804869820a09ac63d89d9162e44c41b087ed0f2630f45d085110502302ca098759095a3b6c632434b80322342135c10500ce1a244fd833704f614d44329115069606b4016826b020a41dc6258b8d04a22982432c8a100310d2e6a1834a84f70cdc0d683ef0056) (ReplayFast.packedGroup 6 0x2f8463b82c9183903f6198838c80cb019419783210c0e12045508a6702fa07f407e432180ca0164190837d06fe22542d38cd48643019419782e100321c141c385bb0dae0c841a780f1164e06a21a8c55f024606ba19ec6bd0ec10c762ad9268860b0b541bb913922c20c72152c42f108903f692a8c5914ce47cc07e417d86fa0ddc52f410186ee47ca032c059020201940c08305144a181c0be406580b2040419e8a2502020cf418282a500ca2cfc5b28b3516ae2db4a3a8b50867b19b4182c101054a016400c845a854b199c2ad865b0d960a943038e11250e1b1a152c65b020201642a141fd87a60f0c3d741018daa04041e784da83471d841b08bae8203040437086d50c5a225400e86730d1a1fb43c98059020a120430383ad18b2213432e8651081601ec1ff84fd159a07f2080c6d50c0e04040bec4db078e0f6c38c82610519040631686d50dc21a7c303866701ce2a8414882610eda02540809287034605f42d087af1a52131a0d1c3c304820e0c3d741018c0e19b41488095010a2a84073801d0ce61a343f5875711be024413780590d5606940d1838b071a0da41bd84d706a20d0456682a502fa1974409810102560c0c162876127362cb2152cacd0c3a19cc34687eb0eae1fb43c98783075a1aa419e8731058a51dc22284470dc64ba488e8305054a020c242881b1bfa120c1fe89ce8e33157c37f802f09c6211a336d4890cda247a370c6d5069e1c6462c46d58c5a016444a8cd48c5b289c32d855b0cce18b43038e1110021b1e3638d868d7b0d9435e465786c62ad2316c62d0cb60074339868b0fda1e8c3c9855b00b2195c370836516022b4457182c90ec1195e32b865b00b21b5451944db8abe05f426d8ae8867b0cf45e547338a162f52398cc772602307238cc60710260254148470186c22882370ca8f147e29441648a6e8dab00642ad834f033217a490987e912463b7c43385848d7b0d8451446a991c62b8a032c5550332232c0be83d300c91a6e4f88363155d0b26a3f82c9242d195e33385950cae16fc6c3834723421b72336caf70d7e11ec15c465b8bfe199c36a8657141d04ce09989f88c870da4907462d879e14a4336462384fe3db2034c50b00d104de3658136816f06a40d7804d016d12f625e8a628c2f17fc67c45b5938e106c4ce45b1876628722d2cb9d16e62e840608b7e89932d2c33c8c46897b29642888950841b103c20984770419110e60183b317a510a6295918087db3b9c22e425184a232521dfcc0d0a1a31f21d5c02f0eea0e960788500867b4c045de431d863a0d6a168c2d10d750cee1d692ca866f2ddc2858b86865b267c4d880c113a90be638c8c5085eb4a3c6d342d3805605da128cba304a22a1210ac3a5228a1a6a0cec4c90a9102de0d7809b016e0672109cc1d26a23052106c0e5095508166d08c1a837b110c65541378d3a256a093d161048d016602c832d024d04d653b90cc824f04dc02c409383863fda02cc80f066e3aa419b805905ea195491b82d3037a083441982130f0a19844b98205012618b40638127136a1b9429a82ff048e01e409a83a10c2e16d40e8801d221104d609a8617073610a4255840e826b259409a4127818e197c32a83ef28d1024e19b805905ea0b4c0de883304261e141f6862d01261954330883c8127050c9754059866e3aa402c8337273e049402c92c9012614d417f821500ce0cdc093824fa592130210ac059024a024c964853505fe0852126c5350679085619b90c6812701640de8213040a024c3ba8818812706f402c92c9041a024c03385b4822329dc1274093837a08141098059022218b41be833b041a0dfc342812525920bbc081821503f20efc049824d0cba1cc42d4424d8cd620aa049c50906d219ac27a87cb276218743cb8965049a024c37d86e0849b0eac126868b0fda1fac3dc8793222e0be21dfc61d00110cee1f988b30466177c2d291450c45093633786711279016619b8ea900b101a628789d480b309340de820500b201a417782130cd60efc34e84c906761a1c9498616877f0cdc1268125077e3fe417f85b0877f0934092833b0a6909360de820d0032093217cc3bf05f2443c62f86bc849b06f4102805907da0444126892b028612f427f820d0c8512f6088824d1256050c0de820500b20fb403484ff042608341028775024a016410a81f90c2e14245b18429003a2a6c35484bd15e2449c5ed424d837a081402c83ed066e09341c28d0709fd09360de820d049a190e29185b4849b06f4106820500b2049403482150c861944284801d049a1fb43dc83ed020607e432d8a23075a16dc25e465b803a09343f6879308321c02321c1bd040a084c3ba805907da18b468385068c5b0cdc1c24069837a083400c8337248606f410680690b6916c60e890c487cb307c4f642a3854627a21dfcc0b242e31921d5cbdf193232842d88c1a85f3328c8878c9a85e724ac316879685a33c6480881531fa10a1e1d989ae837b0cdc75483370ee206f41208d431d5d08d65258c54837b19ac19b82f905e6196c32a865f05a22c4c3998cb500f209040de8235136a0e1211ac66107de39641d5864307ca185a0dec3370ee2090414389fb05e6195491b823516261ccc17c8103037a0cdc3b8866b05f20bcc32d86550cbe0b445898cb507de39642de8384846b0cdc17986551626)) (q (ReplayFast.packedGroup 6 0x44c13b802f042a103494983f705410b46334807705a208ac02b836685a3108400d840b09cd01461978e9500a109a635585e8812738744af4051865e014412340578ca60c82028c4b306ee4b2419782fb10ba014417f85351e2a3f341ed900c80a312cc1bb885d06320c4411592c9065e19a46a183b100ae048c0898277005e138c949824900a20d7c422819f026a024c03382d106e504d630e82350269015e259866906320c44115855f04d2015c210801b0cc60f042d4426984560cbc134824889670cbc1c2449d8d763a44083874117e1116e827847120ad0dce78b90ad201e0dcc6b544578a1214fc17f43db8e8a46921e3c56322ee485a1dbc3e900c90e263338388870f4b241c343b18d920df41bf844087131a0c54e82330b3e515c592883e860b0c1418e43518d062a7456f82330b3e1a8c64e4269843a09a41a842a58d060a921c3c5ad06390e069eb868506090d9e273840b09d50d7e147829103ce040219ec519067a09da1a3c8e10b150cf609183d1177d0cee32e8b2f129a1522196c37f07110c8632e8661107d0c7618e8a0306c62b0218ec36513410b6e587900715c90b1e5d68bb880a3014410e42a5a7c203c442d42a18c3a120a130c22b04060902107c3f326f1007e130801e812b030c062862680af0254107807707a2048c02b428180520b5c115885a84ef27043df41d98132158489b81d90355025e2b08097256507ae2b09137035603cc5268e20837f06541af41bb83d600ba0d1d261167902fe02c80b4817b0264365834710f501a60349478816b007405a80bf093a02d405f83c9016a02f40d187ed0cfe106489b81030fa2492c1f4824b03f2385c2d98760812706ec0498fa8837706ec0df8fce83b303cc52641a3a4a21a4434686730e0902fe05a80bd013215840d580bf016a02f404c85610c120a441c28341149d02fe703924a817b02f405f8cd4831f15ac287851115b505f632b89f6817f4ff405a40bda71e02d60be80bd017e063c0d180b50da9068e23e839d050242f41d68f6113c102d628485310ce61a343f68277065a144405a8c04831f1b1c58885fd0a2225e205fc0bf03b202f425b8ca723da0eb485e8c52817f07640be86910fda1f4405e818f04de1b1c05f88cf17822cdc72a867307620edc1b08b7508b6164c8939331095a12bc2598bcf08ae0a8205fc3c7183902f60c781d902fa02f405f81a308fa14441528361131e09ac0bd42a58a2225d20d1c1d9031e02f40d18ad106c22dcc1358bc4834707640c792510fda02fc05e87f30fa219bc0d182c705b647b41d690bd054a4ba46e28fe085b709ac62542c786c249443f687b9171a0a0485e833b1751068e0ec818f017a068c1358af2854b0da418e41a3955249443f687b90abe1fac3378abf058e2bcc28c857b034502fe0be81d9017a02fc92887eb0fda1ee43378c8516ae0b142af857b0a3230ca05fc17d03b22c3205ed2510fd61d5c33781d902fa0a9405f80bc84ef01ec77c81030dbe07e42d940bf8a122b34386834100f60b141c28643017d02f613b82a50cde063c0ec817d06420d041c2836925d202f416d432183b20b6c33781d906420da497480bd8ac60d9c05e833c86cf0d9c5f6432183b249443f6879306422ef44cd8759067b2f1431a8bca864349443f591170fda1f443f9866f27fe2cfc60a859323da4cc4256831d15323b6c5fb431d8cde449c0fc927b0b261ef414686b70496507421c85fa85b749443f68bd127fe300213bc2a503b205f413b42a582fa07641ed42778b560d842d2418f83b233540bec6cb1482063c45181d90ab6223c76f82570d962b4c430853f081a142438e86910fda1e4c3d18277054a090c157845d106a132c0be851f09b62f12152cd53149d09de6ea8ebb19ca21246c042578ef64c440d4418f831e1b2c520888f1146156c29f8ad3094a103418e81c907020abc12b41d984ee157c36481f705b60f4c0ec8acf1b0e48f41c0883502261afc250871c83b309dc16d83d316be07dc334855f0d921a24449838b06d2031c88e860d00123dd4318874d12d60724536892907020764157811312ca294c15288450d0e0c8216dc8fb04ef09dc30181f7067a2bdc3068387065a0b6c339845b0f7a325a22dc5b717b90e1e306911d06d20bf219ec43b04ed0b6e59b80b5168509de16d838705b600640fb868904ee231c1b283630dc509de16d801916be1b2413b833d0c621834813911c867b006409986c9090a50741c58aff0d6218a43a681c911fe0abc96c8a531f0109de3378019067a449c8f6859308b649443f591170fe61f0c3f687d1026617d43078e312446173c2fc8c0f18de09dc2d84387870e1b1a382c5311aea2d32371cab70a162ac2370c64b0a8d1b5e910876089b30ecc26c46d58e662f02363cb1115ce030456a46bd890a1afa099c8b9026506762aa819c823711fc08d426b897209aa354c05d103509ee089827a85bf016416f466d80b2349219cd2450671196e06e889e892b1b2c24a46518d3a23da0c4c1b3031118b60d581af01e625921edc3db15a116de64480c1183105e63dc81788a8730c428889ba89b719bc284851f017a2fb226bcc0f276a23a21edcb0d01822b8a1c3c365070d0f4e36483d8878f030405e867316b10e1e53f8a43018229520bcc3b302f10e0e1d985b6864338e4949417d994e) (q (ReplayFast.packedGroup 6 0x383c27a894d1fde0c6482883a10ff61f942ee9023259a018c821413d804a3d64035815f20aa05647c889dd01e203540a681831a0e25ac02480c3209e116c09e414180b204a209ecfef022f412c08b904d00a6138c09482ef059e408c0318cc52085045e1c88e6107c10096035815f20aa415c0dc81591f22277407880d500b6053401281cb038e3fbc08b804908b6413c03f904b009604f40f9802f071e0f8490f92250532411a09ed04f20861b6c09e80152619045e0e38fef00fe072c82580c30096415c0dc82d505ae1d4c0a0838f033a045c821829f069a2e1429d90510742413c22d877c822f08fc13240258096197c32a89dd029a38347078183004a0c4c16a82d7064a13d4825819f071e413c22d8fef00fe0f8490f813d244a410c15392cd20b50396395811681c310fc9e089c88197101482740b9a5323c4a047c5eb04f617b203cc46909110006072905320ae00042ba9004802f29f437b4001a0ae000482780171eb2401403e806101ca414c32d80e101ca414c2339047052a410c03c878d0f16487c91a808f0e164142047c0e520a6032c05c8247011a408c71e826f011d091e21b843f209a0e6c6fc40e1a0b6411c03e806101ca414c14d865b2009005e07082468003415c00b8000869334446c2401781ca414c23380170f1a1e2c5ec9235208e03948298299052a412c1a48f591392413459e835187fe3c4a1a4d04301ca414c0708f131f4e408c1419156802f0394829800f9f26411a000c0e520a6415c233800f1eb203848238f931e26016c80280e520a6119c0658789000224d40a6815f13ba3fbc82a84f51299000602d878d0f122f6400b800100dd01e60728f9320a5003e802807d01ca414c82b8467001e01e400b400f81ca414c06586e70f12121c21f904d07fa41541ff8f130066003a03cc05b00f23c4a1a3c76320ad03960728246845f06e482b4183a00a3c4c4ee81591a0a3e4205ec0bd030507ae6a38d450d65060e04c86090ab2060c11781ea86770844032432d87d2221c92543258ea60c92190c6c30e6903fe19683211756328436480ff06670dec1bc8603088103fe17e8ca0812f182437d809701fd0c861b08320865b2a2c1b2832180b22c8218cc393087a1fc43b2808a8623138c526430986121db2182c839005a419217bc0d511ad0b865b580b516b50b464098e368543007488e429da4a21fb43e887a30ac6106c974924d1d820da431e817f26520d72140c211076d086e2cf821b00c9086600e919684130864104802e84a701a41f2412788e2049a091c061010611ac91240b7835e06ac0798942809313d40a3402784f602fc34180bf0abe0a04024802709ca2efc09188e1046629cc334829d1029009e02c80bf0b56196425c88fb28ba009a024c0bf0466094c1408a730732012425d84bf09ba13841e883ff0dfe39a42af82430406006405b4049817e08cc1408a730cd201241cc881507fe1c72140c65d0abe209c27583ad11de14242c792da84a702fc129865d0792209c5df4253879219a411982810cb2198425d825306650a061198a730aba0a0414ec4050e390a0633483470cc5094e562825284f7019c05f4277846a02fc130c57d188109360f3824d09462c8a127c15502ae3c3a126c019135508e61d9931b03f21afc57b891f16521214306824b010a39743c08446845f125c17b422b803a1a3210ac54f0a7104d633e8698824f035c14b8a3a8243037c8d78e7f04de10dc54040d19aae46a42388dbb25f90146302912480370cbc08086670036015c76f805080ef0f2c0324051865e0144481832f25920934033853505fe0e242604051865e193c17d83cf06a212045aa861d00a208bc0339059219e41e46358dd70e92091c84d855f0692139420690c080a326ac120401b82020cbc115823300a208e403b83cb00ca006c76f823325920cbc17f85351d52130200dc3cb00ca4b241978115079e0604210855f003618fc09a80f30a91014608092c9065e014409080d1024e019c76f824c824f0cbc1c392c908ae14d45aa821481a30cbc090822b0b5613341e78127045e019c78c9079215e00e484d80d700e21ba4377875d23ee0eec068838f0fce3dc2117d2c9065e0c1210ac32f0466093a028c233045e0404964832f024208541308067049a1b2c0284261865e0e1c964832f05fe14d448184c0842b040411583cf04c2085410b8421177d09861e781150aa208cc964832f1d5204d210ac3d500c90406013810106fa2272080c32f05c2009a028c32d0b4d009e964832f05f6014401382ff0a6a04044a180f701e203cc7e68ff5042a431474883610e3d08562aa854882030cbc96480270a6a0bfc7cc805100ee085419792c905fe14d40808e830d06238411982810ea620bc2aa833a842b0cbc0138ea925920bfc1978535042a019c8634215865e0bfc29a84c082031274862402780a201dc197802711c208cc3a982a50abe0b42013c32f00a24b2410a864f070a0da41be837f0482009c36493fd159e2d1c54091f50c1a0c74033923b223a2992013c32f00a24b2403c855f05a2044c10a8241070a0dfc0138b2f06fa0324327807719aa09bc130882d04ee0fac20681010c3a09ec2158965026a019c82c90cb21363f445ae90c1053a1aa210ac32f00a201e42af82d10cd201dc115822f09660dfc18883190192) (ReplayFast.packedGroup 6 0x36140668d8a81ef4014001809f08ee000425581171eb2009407b9055081a3c4c3ed826f208e09fc13a9023049a410a07bc057209a008c001809f08ee000425580f70a12104c664804709fe008c08940f78802100c82a80f71e25046626a82da822f000c04f847700ae41347068e0f009606945f2819f1e9209bc80286b31fde06cc82c862b208e01fc82d80db05360aec239823e822701ec17f409f80ae4134011809f008e3c4c01c9051004a044c7ac8d85019a10f46c54113813e044c82a80f102ca008c02c83b48227015c8268023013e011c789900501ef28f482b409fa0a203dc04f905481ef015c8268003004a10342008f13209e11ac6bc409f9f76414402b904d0006009404f8403209e1c2c3b78773246a452420f8fef033e40147ac803f019e4bda04fcfbb20a23c4c02b904d007200940e78f59033e40147f78e9f0025015e0018a37000640141fd904f20a21024789840720aa415c55186968007415c02b905520a6008c0018fbb008e3c4c80281b90e29000e829805720aa00940e180f71e26045c6ab812f200a000c04f40f7a0a6044c826802507fe413c07b9004822f009406c8ce28227015c82a90530046415c80281131f76011c51e8f1282270374233857102263fbc0778b0a8227067c0708f58808f03c402381610281015e829805702de05948028f131f76044c82783fd209a415c01285cb0dda1cac06e857525cd044e02b900502ca3eec0b78f13079a414a02bd0530046009480280571e2610148278059128603c47dd80f720ad026e06e802525ce03843968f590f1e026c24340f781ba15d4068872525cd015e01280f7209a01ac8028d911eb2067c7f781b300ad03de80280f71f76016408b40f788163c4c06e802511c9018e21f806280af00946b58f128047046402b9059004600944de8cc90369015e011813500ae03dc0c483cf20b241548298025022612c48028577139627342f389d28227044c011813500ae03dc0c483c100a6415482984cd07fe1ec4827814f20a210bc82c847f003a060c53b905a829f009438587730ed2053c2894189a0aa414c012904d0da6103c28290510872265c0a7c57120ad03de0a78023899a015c82984df09c6413428c80f7086e008c7898405209e08a490f878d208e037c4aa407993b2179c4f44023804a383470780d90072172c37486f10eba1e3c01183b9077a413c1c7839320a241643fd80790b5e416c8118dab0baa1f9207bc05720a603dc012852b0a5a267400e905881ef138c82680f7209e1194030843f1eb2012c802819f1fde01fc0d9818901363c4a0c4c1b3004a35aa07bc52b0a5a138c826905901ee10fc21c8f5920a214140cf857881ef009400e899c80af04640c480f720a209040f986d300ae00944ca89b2848341341c984cd004a4d2c0d28f59007e10f41dc87670ed646a4378870b1b0a08fe82784031e2507ce07b80570a5a14ac82c9051004a00744ce89e5083621144e340f781ee415401290590a56146429681b5803a26fa07bc05708ee062426685090da610b4282838f209e009407b4189946e0fec82784e320aa13348289057072e00943fc90048307416466485df0b8e007407f40578232015a07bd0050ff2415a02bc437200a060c1e480251c1a383c826855d0ca6197425c80f700ae051c7dd81891e26011c20182d120b21a642f089b906d626fa0c4d055086e133401c80130dce1ba46ab875d077200543e74183899a10342718f13209a035401c8025080201bc82786e90eba008a0adc0d120ad053e6ba80250eb61aec82b413da09e1c2c1f390510df2171a08bc0f106210096012900481cb2b34151406381a61d0c0454025829a009478980631f7605540a790551f2210142058047081a413c82690530722119402c80dd01ca3fbc07781171eb210fc07089c9018a06242ba86fd0a7a411c3c7900a822f018c7dd814d029e3e440128f13008e055482a840b209a10348298405209e0e4402c80dd01ca3fbc077807f08ca06d402e81170137000421b809b208e0904090828310bd045e03f9047048204842448299052a1e2c825904323c6079c1418d3122c503960798129033e13347ac80c5887e174a031c0c5004a3c4c03180e5081a414a031c14d018a25ac4a6868501f200947898e0d1c1e41540ad8f91008e0164094806316890396420840b209e413482b845b045215d490f878d001d03160128f13018a3e440ad90550816413482b840d080a414c827822901ca1dca062ce0f1c1a05340128f1300b203c44a1806320ae15e4062840908160dbc82990590b0a15d408b92591a0e0e1208bc147184210a4033943b191d0316078814d004a3c4c02c89431c1e42f400d814680c7157c20283ff09ca42f402b8086804b0534035815902be27747c8905501e2415c012806309ea01240a2894d054a03147f78d370ff6413482884010a760f5c829406380d6057c82a845b209e05647c889dd01e203540a680590622413401c8de91ae10096035815f20aa415c0dc81591f22277407880d500b605340008e0d1c1e198432a865f004a3d6403e8033027a0c4c16a82d7059a412c188904d00c6413c22d81f3022e3fbc59381c7129a1e5c179881703061f94829831f1b69045e06a811683e70a4c912921f1ae1060e03e8265259a09bc82d8089054e33d2031c0f11c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x89c8ce818114f204c41d287e4819f1b243d58977018a25bc2ff8be88197146c55540c58d1202fc06289710ec2164c4bc821903f22ce2062c97912ee4ea43f687d10ec2164c00e8671225207e4062860f0bf2092c48f8974818b25dc4a380bf00ce49443f687b90fa21d8491081f9065e0e0459c8963098625c205dc0bb08da11d487440bba1ca11bc87a40b9860e051a051c5b513c9027e1bd838a812f1b2442786010aa61a7435985530dc1014612f80968083241c04392f2807b00f43908281013d00f63b0803d00a2010404f403d80ae01445868ae3007a0b2c58040518ab6007401e809f0cce1a7c3658051165a19bc568805715c62c0434687ed0f261e8c51382c88143199c46e403d813e199c0518b0d014200f409b8607140102860518b0d0a9e028404f8065033207a43ee819c8147028404f80650ade084466a40a1813e028c05040b584be0de41ae40a38c0a1a743338c630b2a0062050c09f18c61c8204fcaf3162e028c58f93a9162e027c58680a100ae2b8c0518b1f0b221fb43dc85e3091e2b42051c0a1013e2c3458b851f00ae2b8c05189750a1e431c19780b4814748a41d68b2d0cde018a050cb1700ce02d204fc05715c6142c2b78b17016a019c060869115a21fb43e8809f01420eb43b08593021e3352050c05715c6142c58b80b500ce2b8204fc05715c6142c58b80b500ce1a443f687b903f21b5a02bc09f162e015c1408cd4813f2bcc05a806700ae2c3428e89750a221a443f687b9013742f41d6927f0ec1018e3b0801d23d9015e365889b15e501066318cd4804b00b4010821c80472bd45954015802a210c60040159806008c00a80bf17f50056601801514920cec00a8c631491008e600802312922dea011c36115b60ca4754401580b24d12009c96b010e1522008cd1d1679003e0b1888a800300048024003808235c43b9877722921bc405088828003415c00090530aea037405d4001a0ae06e4000905100063e440128011209a0104009800f081a1004789904f01aa01bc5ec8122801f4154000905101060044826905708da06e4009800f1e26000c7c884d30726009420187f9209d004e05180131e26000c7c88011209a0104000905120ae11b4012806f0dce1bb48d487691ae2413c20090550ae6469a009c00120a20044826839320ae000c7c88025080610348278e2d20a9004604f90570372000c7c88573025e00d40098c430e2d003e02d80d51ace008a000d0050022414c06e802520ae06e42ba81d50002413400780250e522f642e58f130196000482680630e5100468028057001d00060008f59002a101c00740018736003c0018f91004a02e4227804f01363c4c01a840720a6036403786e9235600041ee84cd0a5a043407580ed1f7625347f740018002113c36e8a670022113c0cb944c8137102c007d057001e414c82a80250ae240140dc80dd013502ee01281b901370754396878f0fc1003e0078f5920ae113423b9055200a10bc2b980031f2200941c7839b0742413482784d30f35003e802800f20ad00fe8a58762801f10640079055004a033c0dc8573002a07542048729209a487c3b1803e801f3c4c066905101363c4c82a905300063e44012803500de1bc43c7857108ce003a04dc0031f223c4c01a8025017601bc37391a9146e026a05dc0031f2200d40128437089a045c7ac409ba09a1d8c9d1904e80c7487c1144015a0a6034c0018f910076009403190550136413426989c9018a1bdc00a826c8137026c031905520a6000c7c8803b004a415c2b884671b120d4204dd05300c6034c8299055209e1194012905920ae15c4245878d0f3a007428a40638136032c82980031f2200ec23280bb00c6413205dc40b0137414c0128f131b22026c82640b981760ff405c40bb80064be4000804f089e0e6c1ee86dd0176181c0cb8209102616ea05cd04f009e113c00086dd0736000c7c880250816101c28c8f1320a641641ee803501b21194533806f00221b9c8d481970279026e20584071e26414c82b90050aea03da02bc057081a3c4a02bc09b0dda1cac012822f00ad026e0018d951f21015e82380db03a500fe201904e804700e40094003800615bc01280571eb2012c0cf90051fde01fc0d980b9209a038482980dd03aa1ca45ec85cb1e26008c82a8405007e413c7dd806108ca026a070c0b9209a015c7ac9005033e3fbc0d980030ade00940708f130072035497840e18806413c05c904d00ae3d64802819f1fde06cc001856f004a411c06d81d50e52487c1a340b980ae3d64802819f1fde06cc00180b907f60384097c4091e2503862b7802501aa0754394872b17b2038494a902281c3201414190472086116c62440b980ae3d64802819f1fde06cc001856f004a414c06e81d50e522f6405c80e10005015e001856f00ae3c4c80280f7819a00946c286ed20ae1cac4d1409f880e415202bc09f0006015c82680e18816161204fc0570812413202bc12f000615bc0119055013e3eec02b840d080a414c827846501c1015e2b780251e26401402b92e6813f008c82a80030ade009482b803f1e2640140dc834880af1ca45ec8d84807f14a40234023944e000e01280230006015c826809f01ee10dc2268f59007e045c7898403008e413c7dd81350116056c3794135800603dc04f844d1eb204be0679004822f) (ReplayFast.packedGroup 6 0x27940fc899d263626bc040c10f0a7d01fe076807f0cce2c2203fc0d3019d01f66148099149d009e013807d0456009c337807f00b2225a03fc0270cde19cc4558361004e19c435a88bd004e19bc462407d8fda1f4403e813b00fe016404081a1004e133c05f40818d9204cc04e93c280ff1fb43d1802700fe020c02c808103e2252405f811d121102063f687a30fa20164013808102b602fa040c07f010224240998925285e2324891863d2429056e3e88e331292056a0f8c7a300fe020c0f8822106c20872110c7a3115e0d840f841b586c206d203ec05904421fb43e88783004e01f414080dc80fb223499a8607010601f40408c63119a24dc22285fb075a166493186b48443199c3f687a300fe020c110805906c2199c013868902de185c3f68361027a1b2443587a300fe020c44b8ec109d221da110c8bf118a1b242ff861702623b0427488b4843b382c45a41f180fe020c4378e0b10ed06863e88e3302b5040609b810083071134491415b8ad222ea099c8b706c221f208ece0b11b5026e0658014804f009c29780591122026c01386cb06c2230c1bd8379127e0f1493e409b911e009e041807f004e026c0ad8913023a23ac70587a9101225140d088310266230c480818311522a641b482fd127d04ce013809b02b60d84099411d804e026c0ad81a1106204740f888908343026c013815b1226016444881a111d607c61b088c307a624fa0d0c1070a1a3af20adc0590a66056c0d08ff90a56148c46941a183423fe429188728343020c03f8e0b0f4a1e547fc87590a4620720adcff90a4623c204dc027124224147fc850900b2068447a851b06aa005441181071d79009e04d86c50cca009a04dc0591122026c2aa81990b7224fa099c0591121026e1b088c2804f016404e84e8803707c4099826f0032009c2e180bf065e20ec0ad87ed0f720d940338363157e026c23e801a804f02fc1b2826f026620ec00c83631576009c55f41f184de006402c81f08267016410e80bf04de00640338365026608c4060869a843b1a241b293fd02dd07c613788928037006c8c98c728283050409e40cb83e206dc09b80590196087405f826b125908760f881b7217a0f3c02c80cb04d62e841b0816e840749bc148402f805e18ec63041f18a3204dc34f8d87018e12e49e88857001104de0f88203026d07c6110821d1e9a04dc0f8921c8443146434284b90d46361c048837f06fa0fc4064421d85ae04da0f0c5c1049e078210cc5a11445007e00f8018841702fc48c42059a5634b435941f3883a31520f4c0870172198a0f0cf0902be3ec20e9c5e30c7a13620e7c361019d06ce7588416833b0164577417b80b200f209fca27024b049402c8689023204fc0fa817b00ca0d94108880282f7318c1b28802827f02fc09280590d1204641b08135066d049623e8125033a142429f80590a121a241058855027e0d9410884bc824b04945138542824b164c0ce8509003a06cc0bd855f004e0e742f8925104321fb43f587b90af6049417188548367164c344819d0a1200742ab81b30a421a3489487ed0fd61ee42bd82e3036b01640b741b391f6067602c819d142e02fc24f8361068a1a7c00d419d8d12016403b849f04220d942a0418986c22bb20bcc079020601640118107003a08142af89eb18a101e603c89de81ef1d8400e922081c30a540f091d481bb17fc3338a10819f033c05985231309033e7fc80b3930a033c4c489911326263c30b813101662632067c059132200744c980c524a21fb43dc87eb0cde03744c081791306157c4c680f7019e0b8c09885170af503764c8801d132603141b2894b24a21fb43e887b90cde0ebc4c640d980ce1a32067c98f016626443608693130902ce0ce80dd0f72007405980bf24a248843f981f9019e180c58987bd018a252459c860f01c1033e06e87b9003a02cc91081f9017e03642b7801912960d8406740b3833a036400e856f0366255c33385ff00321b242748189016506ce0d9833b00b203140d9819d0c0600744cc836113121b2414e93c3138506ce02c819d003a03141b08c630c0615bc4c49251012e1fac4e1911707a61b2448c84d6833b067402c80c513b202fc1b08135131d067606c828112b90376337801d26b903661b1826f0ade0362059c94b101a20442b780b3033a2302059c66f223250743ff915d0c26184406e836d01650676344856f0a1212f41b0832b0189036602c80d88313158c4a98363130d04fe4408064824b04fc3728ecb024a0bac11041178066045a05cc0fb0171060e198885083030c04264416f807a2caa0b2cf05077d0586262915482b7019c928414f8d7e2bdc23d8a1282830d84098413d83422c3c586813305022c1c1fb80be82670064099413789720cf209ac377096504c609a8b990262016409984c705020d0c5cf4135826a2e7c7fc8523170d04d605f813187ee2e72097c067004604bc07f810700f104be0338c1a82470d944af40ed81da257a087c52d0a56043c28c89be821f14b408785191379043e00e810e81a70d84069410f821e14642968285136d043e05f852d0a3220ec1978e8d003503de9108361131903b61b280d281c30d844c540d9818a0d9400c894a81a7016406240cf96260312059c0b30e5646fa062c97512f225a43d58977018a25bc33385ff0c2e033c284818f0972)) (q (ReplayFast.packedGroup 6 0x3c486e803905e2222c410845f0082079c17d8d232111003e137827f04ea40ec71f9088801b11c4236810f015e00347358e830c9209bc8a980a7146e343c13f800f1c7e37da006c47108da043c00693a309321872006d15304de029c23083a1001602bc2e885d5001a19840bb8049141a0d04076400d946e4e8c2e88e370baa10dc8a9870704de029c00586630a8a126c38d800d06b644b2006c26f141a282c0068013034d00360a68163001a01b408b8f50805711d4238800100d611b4058826f014e00ac03e840121263e2413a90a880fb0004035802b04de11d4238846d0162029c7be908504ea4282015c47508e2021c230847508e211b400580b100fa09bc05d90b721e603cc016802b0752099c061818481e711d423880a71efa00cc05280710dd248d4230842f086e022a05dca3704de029c00593a307461fec22584fb0636006443c40b19ac6100405d407d84de021403e80879dea100476840858ca61a04341914d02ee00b401582670186052a03ec26f22c223541379161010a002c03e8878810b0e841d485e480fb3b6c21a406b800211c423a806b1fda10047ed406b800211b46d8800108e201ac7e2826f010901ae000806b04de100408e8fc880930ab4646401391160bc469e4001801611b4238846708ea0294058846104de00047e58fe31fba3f9c7eb80491f1601f4009803907fa3f4a03ec171074235dc13787fb07fa13cc27785190a4601f407a8eed0fca0bb47db83b51e8609fc7e3407d9fa63f946bb9167251a046c9b88fc1003a03cc3f28fb717e616bc0cc82508093119c23a8fe708e23f5c23680b104de3eac7ee8fe502b201243fd85190a46149400e807c8093170c2ec8fbd1b2a46dc08040138b8617647de8cb702010006005846d08e2119c23a826f000242fc88390f721d60e8400984f909f6021c0248fa4810f3b9407887e5207a021c33183070a4e3d9a043c26f22ce046c8478279033e3e1a024c467203e00d4057815900d9004e238846721d611b487b83a11dca11d488390bf0016029405787fb021641942e185d50ba243648348013029a0bdc80f40139dca002c4a681e91ffe0bec3818225211e38fc81e400184de11c423380a508c2021c00090b310c605ac0248123029225348698ffd00260bec18682b920be1c0c8404013929a004c7fe412390c605ac23384711d86002c23081230166046c3e580fb012a050a091cec300160bec18683070572417c3e5908102464a32099c0391a45048e0358411089e00447bc404982d63b0c005806b0b860124278812320be04cc17d830726860dc41128675206d04ce7618123001602cc08d8e430f95048e03580cf08220e6c7b340499d86002c4a6811b0092417c18685d703d1012610f894d1ffa29cc009c90d1f3a333480c4001810e11b423380a5016213d41fe8013217242ac1d087fb007241942e1800100e21b9c8f482232422077c83a8e3f2065004e1fe84f5001611b423380a5016211840b580490b8617542e885d900263b5486d906103d200e417d8cba80271184233846d001601242ec84f502d6454c9d18553002601ac4254087801611b4238846708ea1184861880b21de05ac02484f5074225340bb86530cba021c18685dc823b04747e1827504e23d1401d8fb8810b02147df8e3f014e3ed413f8f40810b09bc13a82711e823ed401dc04d0305003e0428a0b04ea41f43698de10dce1bd401d8de501e2003a01dc5371c8a4a847f880ed029a00ec804411d9c7e4f1a087c26f21c6427c0878f7b04fe09d481c8e3f2105043e13780a682170c2c0e5832305e90406111921103be3f0471f8fb6809313d40b587fb07f23b540158d9f0091023e2e1808e807700ec0dc806c81db25ac4a6830713cd034e07c81c702d606144a684f51cbd033e18680b382d625aa051c0590201027601385c908ca4b52049ca17187d020e56981b5176a1b2c25284910b2e0e2a040c37908b901fe03f8059018a0d9404e895e80ff03b44f4807d00b2031403f80a3137e18d40e7407f8c06158404c8b6680fb03b44f4807f049601f44d789d313ca0164062808113b6385c1b087d30fae02cc3dd87a9047227b44ce9349012e271a040c6030d9227fc41480290d7e18bc249819b259901fe07689af00b2031403f81f90102276c389828b133a02141d9836105ce26fc05986350125020655080ec80ff03b455080ed135e27944ed8593249627a44ce860307660a3c042925e80fb01fc04080830206276c2ad807d133a27944d783b3019e02140d5817f01a6271c53a916f28fd034e03e805901064e2c4df8db727562b4a067c08300fa01649c5831513b626744d783b3020615bc049834f076a250c0948f4f1e0200c40eb4093933a271c0518a1514e9020e4f289db0ab601f44ce8dd9035202140bf8083013a26bc06789c70146024a067c9bf0a3e085204ec0cb137d024e1d9891b28fd020e6ec808513ca276c2c9807d133a0164062809306c202cc456810b0146142492f849509da0a1a03ec059018a01f41f4812280fb03b403e8103010602646ec408380b203140e7869f01061edc3d0899d00fa040c07686cb13ca156c6ec81a9115a0a240bf89c719b251fc4d7407d83f21b2c02c80c501a602cc03e80830f821d54172938512fd01f606980b30d3e03b402c85590d9601f2041c07f13b6) (q (ReplayFast.packedGroup 6 0x10c65e40559ce601cc11b86450c920fec2f0866500aa03fc30e80899c2a173202ace7300e608dc322864900aa0fec2f0811d003a18747668edd19ca39c47138efd1be611ac06b883680e7048c73986490c8a01cc33d8e73011201cc09086650cd208dc079806701fe04cc44580f101d503ce73986650112199c11b810f00e6048407981f90cd204b407f81331116004c078826f196635840868d6c821f39cc044807301e607e432486450cca04ac0878cd3046e178409d8cc08243199c332812102f1043e095810f1d5607e432486450cca08dc2f08e13027703ac09681378b9203fa087c1f90cce1994334832f024208dc0bc812d01fe04cc009826f021d04ce69a85c91a4104b6548866b0cce1994011817916c60ba2087c66501fe043472f85c91c11043606b86eb1bc103ae03386490c8a193433282370bc20c9c07f8e1508f61892039c0f3011239cc33386690802337c7358eb301ae378437791f700e634fc11b80131c3e09bc14b82b680e739ac6f086e9235600e402d86670cca19ac0bc85c307e6043c6bd815101d601fc062810d00ce09ec268807312f5043e73586af046e0fd470f82fb021d03ce0448e730a12104c09680f31d5a19a444580f11966055465c40f3825a199c3348157026608dc445801301e209bc6b08d59052e03ca099c12d02be057468d412d8cce1994334807900fe0fcc13d8a1681e703cc3a48bd900ea37840ab8d6c81e7035c15b40899ce61abc33386a70cd21ab40448b4119ca39c401c80d701e607ac11b8e27052e377437791f7068247440094123868239ca079c089080203a625a8ef0811339cc35786a70d5a33942098e711d763b3401c8391011207ac0918d8102d608dc07486e91bb903a673880d71d9a1abc32486450cd219ac2f08e27169e3bf40968e4b1a461b4417d80e901e504b623d931c811339c406b86670cd208dc0b880131c4e222c1378ddd01d21ba436892351c9602241418d1282473b340a88e7101ae463437380d11ded048632486450cf504763338669073611241ee411b88f6045e1588620821f0a5c0f18ddc8217199453b4101807200dc6f640fb83ea30fa07cc6670cca09da07ac61d14ee3a3a079c96b0bd103b61b4888e804b00940d940d9858e2f1a067c13f0196082a061cb3115722e3c5be89890ce64dea05dd21715b901f69d1820c80e74cc41ca803900e61b9c03e859d13ad02ce05980b986864382059c0ff017230e405f80b3114e30ba05cc0ff00b22bbc1b2828114b902ce62280b301720a1461c40b3833a03fc5f5850b017230e41b28a5d01660604631806503f20d841748b8b020606b441440b981fe067405f80b386c22e2c4a48c4480d3019c034813f0d2101a603380d90ce24944034813701662a3402c8a46816701a403386910a12494402c81370b46224a034c0690166019c34880d90ce2494410789ee80d302cc033869124a201a2059c067144e1a42013c027024102c60138254815f009c23940a7804e05d2052c02702cd025e013865a812b009c95d4087804e3d4a042c0271cfd01f601386cc80db009c384406b804e1de2026c0272449012601391ae8017002c74140418b0215fc6a9919480770164393402d804205f2015cafb06c22e3a010c3650e0100460088c791ff2004463c85231855004600893f9004231a46318021067631a2010c0bf026a2e5a008c0591609003e007847508ce43ba007d0ed08d243d2006c00d04f209fc717400d9bbe09d46f1400b896a34aa000c00100d600ac006847108c211b40078401004205ac0058653061e13dc05982d3028d002e238846108da003c200826f004200b4053803b02d6002c00882b1019e0c3408d81e909e21f2c07d81ef05be1cdc1ae401188c2002c238846d001e1004010826f005a029c01d816b0022178402481e90f9603ec0204049825a010604a8184802311c4230846d001e10041378021005a029c6ce8a37014a046c05982fb00920104008906c80933d7c0998f7280831184238846d001e4a3421b840104de00b451b80a5006609d483d8d8b1bc100ee6848e3b04ea397a016c40122ce0ab4896826722c200b421a8df9012e00ec98f402184de425c0108e3f014e188c818403b810a1782010d09704de41cc7268271007640c2007c00f080242c2007c401001e03e40788ffb1f36333480b400f8016100484e8ebf02d609bc39b90d1001e0084020894d0172051c7fd901705f60c34187905d195e1c0c7cd907f1116459c81a866304fe450c7bb81a50a9501060058401213a3afc13784f109ee010483f827504e23ddc81a804d0375010627b84f102d61cdc00584011d7e459c1568a6b06724c8c134838a80431004137851902d61cdc8688ebf0016253405c81471ff6405c17d830d061e417465787031f3641fc26f93f4801f05ac00584011d7e00b4010800f0842146405c8145028e0dc404a400f80161004137800f09e213dc020907f22ce101c511404180423afc137827504e23ddc81a8805043219b2007c021005a05ac39b90d1129a051c7fd901705f60c3482e8caf0e063e6c83f81292646182a006c46d08e20294087800d2176428c0078f7f01c6010438d8fa121ae36fc80d404184de003c7bf88051db2002c3bd804b034a067c49184550d6618ac61d9063008240ec1389089055a45a4896404182c6) (ReplayFast.packedGroup 6 0x4e2c0118d03006627240458e5b086e0c52011c14d0cd219ac1da80f11b72054c6b0400d8cce19a433581ed1cb6346459e8071252e378c6818035029a349c72980132716026418a4007800e005c0068e6700aa013c021827100463902021c017008626a4003800d1dd601540278d190dde47dc11b8e670d5a0234146876d048a3a743888dca801b010c003805300aa01cc0068023865e1db2006c00d0152008c1a086670cca19a4335807902f2347c02581291b5e03c40a98d548047007433586670cca008c0fd8c98815339c46ff82711c9501ce02a8053002e010c4d480070d5a0cbc3b6828d011a39c46ff80731c950236332801d152901ce68c82950dde47dc702405580a6010c00b89a91ca6379c13e8d190dde47dc1608e5280a7001c11b8e8b003a199407a4043808608dc6654043800e339400e86650cce331c00b8cdb193224ec335802301be1ab41248cbd021a15940fd8291051a2e043b68cd7048a0c342318ccf19660a640e08048800f001c672801700aa010c00385c30d5a3bac0468efd0bb23b342088e8b046e014a02ac043000e015403985d91dfa02360468dff046e3a2a046c037053609f434a4073802e01544d4822d0086001c2e186670cd63bac76693ef0822119430683ad122e37ac6ff80371bba1b9c37491a90e5e28e476e8b8122c2392c054825924ae080202ac00719c9014e1488dff170200dc6ee8edd0e8e0f8a021ce71000f010c00382371ca5010e0038cc7002e399c2e18de31f4e1bbc119879f00a9001e02185c3002e08cc029829b00e608dc02a89a90b861f143d691a90de201c468c8007009e380c12d85d91bdd01ce029829b0b86010c00b82331d0201cc74787c50f5a17648d486f11cf63e7c003825a80a7170c02180170466014a039c5c300a9014e4d4805300ab17b405f85ea80a71ed4948404f9bea08dc740404384661994335801719b605bc06f85c3043e199c021804f096e02fc2f58b5b0f6a1a3c3a487eb0eae1f7ca3b404f99be199c33286ad0cd617b464c87c52352332c11b8cbd021a15941fe829119a62e0451c8cd68087005c35786a70cca19a428484b10b06386200bc05500a6005c021810d0cce1994027404380a6005c02a86670cca010c6f18e5b0b5e013e00e8c98808701541218055002e010c06b805300e21bbc3cf804f0b8617b42f58233017d013e02a80170086035c03886ef23ee47bc029801d0cca013c079801708260154334864b00e60aa43b68bc301ca0fb417c40738cca199c64c86ad0cd60a342b28c3b1c05013e02a80170086035c02980710dde1e7c8fb80f31bee3acc2d780eb009e199c3328c990556019c3b68e44809f170c2f5401781e6005c51b8ed901e6005c66f8e6b00aa37dc01b8ddd0dce46a41fd8ec701d6014c1cb8aa5229e170c08d8ef4802f0fec00b804f011a01cc066c0d51b71023602a83fb0cce19a40468615009e005c06b80cd006e37743ea86ed0e56370c34b8ec8819b035c1fd86690cd637bc3ea80351a3e29340a68daf00ea1bb439586971bf501ce02a8072811b013c00b805500a60fec0758101086e123422980cd011a01ce72f80731bc50236066808d1bde33dc01987d4811b00dc6ee86e9246a02346848aa50b8617143108d14809f005c02a804f086e11242298df11cc60384686404f802e015402983fb01d6040433386690216038c5c0804f1d7e37c473183dd006e37741c786e70dda46a4395914f1dc211ec25580c90ade06c438b8dc68217005c02a80cd021637c47318d0d1a324984367410b8d5e199c334839b0215005e35786670cd2005c66b839b17021124085c315035d040632486450562176c0854017821e03cc1fd81010d5e1a9c00b80e30b0e12aa00bc3fb19a6015465e8cc7195a005c367410f87f6334c1cb80f30202015465e8cc701d6014c21b8453195a023437b921f229e28e467485c3022d043665e85af19a103ce075861901e500360068d0319ee09c467f40f3880203ac02980550cce192432286650cd21ab4335864b0bb606f4124810b01e60a44146876d17860914097830d1a5e3f540cf81cd0a6903ce02a8053080203ac32286490bb6199400e916101e5042e33286ad05520a3400e80f3952a042c73a8e0304e2393a075c0550485014e0298ce500aa101c0218e711bba1b9c8d484011d9a101c75d83911dee11c41f040538c92191432686650c96014c23c84770922194427e80eb027e08d477b40eb99ca014c322864d0c96192423b8651092211e427e80eb01ae01546fb8ec71db201ce01b87d480a73bc4672805500a601cc7388dff08263b3406b803700e21b9c8d48a39146e3b72039c05319ca03cc02a83fb1ce237fc02180d700e21b9c3748d5723d248d46e98e27021a392c12c8c3b00e63bf42f98edc821b0abc6ff8e71021a038c3678d12821b364c4128d8103c2107c6d440739ce227d474c8437011a344a029c05500a60fec0218ce51ce2035c03886e90e5e1b9c77985c301e637fc738824504861db44da8e4b03ba09c4039405399ca015435786a70d5a39c46ff84131d9a035c01b84b50faa07ac76e80530239040666f86490c8a1934332864b08ee12342488cd709fa1944092835281e71a9c1c540a588e20292075c6651cd639b409f823481c3068c04640cd81ae0334681407383fe0382021c10119a2)))) (q (q (ReplayFast.packedGroup 6 0x1abc35386650cd21ab420486370b1a0392001ce7300021abc35386650cd21ab40018005000e103420281730a6a4c0c11e823b008e347c6908d271a36350469d8d3503d6036c0dc809c800f19a400086af0c8a1994335864b024602dc003819f008e152428081131de23bbc03380f8801b05b469f40058d5e000c3348e7300021a9c3328005080a05cc29a930304ae0e2a002c6af020606a400186690c1a199c3358013000a00347358dcf1dde3b9406f81b908ce3e1400a813d020e0754392872d0f1e121c1d9891518fe029c19f40138206000433386450cd2192c201840909fa03a403380bf229a07d46bd8e2b1b9e3bbc759803f158d003633484d31a160052003cd3f0d5e199c35386690d5a246413d81ea800b001400384b51a65001e33480010c8a199432583ff09fa044a002c6670d4e1ab47728f850c6e3bc403380bf18f5000e00086af0d4e16242068586800339cc0098007000a1a9c33286690d5a129c0068401080e18bc0008e6d1d6e035c6f086e70dde355c8fb8003260635f451681711a822b1c6e840039cda1c6c3ef8ea280031ab4353862f080e100428484a70cca19a40018a2d260604ac38d80011cb6397c01c839108e20f843bb86f1019a01c2000c00108e200947498d710e8e3782000c0d700b63aac74b8de1038a0a645ec82bb00020132001c6ad0d4e18bc2038401029a05ac0b88017000601d437686ef23ee1e7c04780231ade370c7628e97056623fc0e481db1b35008e03a86ef23ee2f6437380d700b611c409380d11ab235440dc8ec51b0635a41848d5c80071abc35386ad1d9a3aec6c0800303d5005e72d8e5f1ac2349c001c4710005003600280070c96191400684fd0046048c00b4023804600340098eef1cd63a84763802581ae0a640e280a4804700340038005094e004c35386ad0c5e1c6c15988ff039200946bd8eef1b9e3b1c0a980232535009600684130d5a0014353800709321abc3258549127219a432284fd0946004c332866b02320c5c1b080251afa35cc6a880311a9900967a38d8f1b4a366c03a802381a21b9a006ce730026001c00286a70d5a0fec317800d00460acc0128d6d1d6e396c75981c301ae23fc0c681c901de365a012c6ad0d4e18bc15986450c96140424c84a30d5e23fc0d881c90a9214140128e6d1cd636e46c78e63006315cc30f402589321abc32585490a0a00e432285010d5a1a9c3178de10dce355c0128d7b1dde373c76c8da302a611b461280b105f60c1470f40258682005a011c6450c960034280800707f6001424c84a31ce6199c332866900463a4c75080fb002e03641d98335017e2fba011c6450c96003428080050d5a1a9c003862f07f639cc00980231ada396c75980d702ae005c9708335060a384a011c005000e004c1fd800d00460714322864b0a021264251805b0cce19943348039004a3bc46c08e7102ae03ec06c80d705320ecc0378bf1002a1b9c2b3806a804b0014003800d0c8a192c28084990946199c3328669004a39ac07d80d9076609ec5f74025802600e4002800707f6003401181c50c8a192c280849909461abc33386690cd6035c14c8de105760254377826f08da1e7c04780250ff637c42a385af04c1008e322864b0a0219a425186650cd639b47778eb71d460a6408c83650575003600286ad0d4e001c31783fb094e004c38d800d1cda3adc75180d705324abc6f0400d800a001c00984a70d5a1a9c31780231b7a00140038013094e1ab4353862f004604ac0e280310072003473580d705321a540008094801b37540098005000e12642518e731b7200e40e2812b01ae0a646f080950dde1e7c0478033096a0032019c6670cca19a4129839f0ace110c2f7403187f63702011c3fb01aa008c72d8eb302be1c6c94b8e9314621bba011ca3d1cd6378438d86ef14623a82009c0070c8a192c67080130046337c2808005002e199c3328669094603ec6658cb90ae630d419a80be804733840098cb30386001c00286650cd2008c516814d0802101c6698cd108e235c43b9914911063a9465840238026001c2009302802733846638007000a1a9c33286690d5a004c0118cdf145a13d4669806108e2129c203862f19a235c438d8777199e0a640e2806d01b632e2011ccc7000a199433486ad0cd612d465880f1076a47246568291197a09fc25188c6802f199433484a305fd004e665816b02c63ab466f400d9a36058c6a8400799ce001673986650cd605bc00b80231352003400386670d4e19a40188297065e0d041c582bf05c20da43a482c517b2375c68c8071000a00d401c8d8d270a19e43a7875706064a6c6d78d1b1b824e2c00981d91d6100c64d48e1b1b660d0401880710de21e3c3f08e228063199c334866b006200d401c8033006e34847098cfb1bb604a40cf801311321852011c00d000e330414b805f002e336c65c809719c1003600b8e67198e26a400686ed0e56001c01180430206394c02582430cd2199403f866b018a199c32481f91ce201e413d80670b36269c56c8a1705d1012e0b881631cd635844a78db88087005c7338cc7000e38244d480430682394a021cd27001a1b9c6ab8bd9008635845638db88087394c6938bbb008612d47354023801a1ba491a80231a4e05646dc40438c92191c98880d31cae11940438e6c8047053433386690cd6) (ReplayFast.packedGroup 6 0x33ac002814106c228a450e8a2f28ea286a011cc9b003f007c00480bf004616ac23e80a2804f00240db4023817e009c03487ed0f261ee4033802303a60ecc2f18383020618e4173883300c5008e01483f7004604d45b9402980460fdc01380690fda1ee40338029005607e41c18bda80572c4c2b4402987ee01a43f687b900ce48840fc8b1306c200f2013c02700460fdc5de402787ee01a43f687d1004e30542c984cf000a48541259138804f01641fb81048047007c89b801f004602fc03487ed0132019c3048103270216ca012c191032a0264304924b04060142011c059017e01a43f687b9003e0fa40fc80f6803f02fc1fb801f017e016401188bd1469008e02c80bf00d21fb4011801f0fa202ac72e824b227228d2011ca8f003f0d940bd40098d3e1a8c350869d0d4a001400f83e9051a002407e838b071a031c7038431035205b41ba4009803e1a8c0118059051a1a94350869f071a0e2c8f291f300122ecc2de86bf0052128441a4023803e1a8c146925b0d4209bc39f87390e7a017c14b81df06420e2c723800900920974212401f8d42047c350801f047a0e3200fc56d1b0e1a9434e86a10d461a7c137862d046e095c190809905061cfc21192310012391c3af801f27d20124236874a803f108c57c84610091003e0078c630ab602840a786070a5e007c97180650222361a00fc211001f1b2c520855b0d96228c02c843b23ca007c36c800f017a3b7c44783430a7e2b4c284851f094a12442cb8243055e117441a84cb0206020c002801d017e2b6434587ed01860d843c980ba803f14fc2068ad28027004c00f401b8d7a006a009c01300460062010c6c90041008e64c86c906660bf2009c0591632501c2ad801f0026326200fcba306c2007a010c6030029007e02c8b188023158404c93750d3e00441ac801f00a1004630485590021003e0078a4e8037143408383c68003000435c40178002010200ac00109d1004e000810880230004708400f8002354a006c8e91125002e8bf8ee8800f0004364860309ae13a4002c0b900b2002c006802b000e02fc1978edf000e00340058059001e0084002400f800e02fc1978059001e3aa4580400f800e02fc03487ed0f72019c006800f03f20d849108b90801f001c05f8067001a0fa41b0813116de03045bc80cb17090036003800d026a02fa006c00700220074006800b0e1e44741b482fd18c900360058007001a000400388bd017e002c34f8011001e165463281f7019e2ff2007c00b0c063192006c059117a02fc534400b800e0a0402c802d01ba3a6a003c03b00b22c0c00381f918ea180c1468361172a1b2412f809f0881001e02c8b0306c22e540068c7118ea01645818b530d3e00ec0058c67000e2f340db8bf926361f043aa9385020e07dc03f400d98ea0164581836112922e52005c03b029e31d2003c00b172a31d4003832d15ed002e0009432800f0d8c538400593ee006c57d400380b22c6a000c64b0d5a19a433286a70c8a1abc0008003000a142403d800b08064fbc003400b800a142432286690002002c023864b0a0200142848669000201ec3328e8905fd002e000800d000a142400186af0d4e1ab425a800b1a9234cc11e823b1a3e34840f281ea801b000400183ff27de001428486af0c8a1a9c33286690d5a192c03d8007801a140c25a80471a9234d40f58273000d0036000807b00061ab4353862f000a199433482f8800b000c35386ad0c5e001400180010cce192432286650cd20034778807b008e3a0c69f823b0bba05e2006c001001e08f4006400f8006000420293ef02d21abc33386a70cca19a43568e8b02f2011c102400d800210142058003001e003477e400f8006000420293ef081605a433386650cd205e411d80470112347c15a8d32801b00047668ebb1bfe08ec5648e26800f171407f4005800200142068001000a1914325850108063bc40018ef51d8e4fbc0034005800a00340018001081610147558e5f1da235bc7648ec3001e0a6c02e81c301be021421f80271a11003600280030d4e1ab4319864500021abc324864d0c963bd47358d7b0a02160c7778ee51d8e0a6c23a805d0386037c0e8865107fe021421b807c800b000c1ef930327de001477a8ef1000f171405940058002102c00283df00064fbc981800104760224059400580063a3c6b28e871d023a2c73c8e530536070c06f80ae80070004739823d0002001c35386ad081a18dc0028e7302e6000c67e4007800a12d477880031ce60004003801304760032009c4b50009001e00280030002100c1ff84b50d4e1ab431b86670cca004c6fb4005800639cc00086670d4e199435680050476001c6fb8ef1001a100c1ff863700273acc2d78c98801b387c77886490c8a199476385e1026d001e7398005000e0004202800d0cd2011c3328013260614d2009c001081a1a9c93e400d800239cc11d80030d5e192432286a70cca1ab40f58d3f081a1014205818b026603fa003c00102e60032002c0010d5e19a43358123016e1994001812300fe39cc00086670c9219a4356823b000a001c00980151a3e16bc0b28cf90126166c30e40158002011428486af0c8a1a9c33286690cd64e2c4a180290756161c17f401380021abc35386690d5a07ac0238dd502aa3602003c0010cd234cc0238dc102aa35b2002c0010a12)) (q (ReplayFast.packedGroup 5 0xe60188027007100d64478ad30d9600d404f8080806b14bc0078034807b00f4005403580b200d201dc537086500162a480048073152c0024033884e0012018c1990009009e2aa8004803f007c01c4021800205ba00fc0010069002616e81be8003002c57b80010d7e124c0c94001829e000c2c986c90c063aa401f843b0d7e2bdc6798d01090a124c306861b0192009c010800907160da41bd871b003e0fcc340872309fe141c206865d000208dc426401f800a00c401d803311fa007c06c8885002d00fe36486031a022bdc30d86bf092603241bf82fc807b164c12592148027039c01b40038006004a01dc00303e500e6001892c806f000c07f403580060c72019c003030d00c60018234805b000c53b402b80063142014c0031869008e0018bde803f000c5e9401d8006322a00dc0031955005e0018be2802b000c5b5400d8006306a005c0030016000c6528003002e01fc00a8005001a003c64380590ec232a436483d90036305a00bc11f00061b2465240158006005431a8c4c802b000c005400d80b2000c9ee400b976201642b44007832e0012001c003000e002c14081150031002e003800300161b2447d83d88017007c001800b019630f2005c00300b2015c00f8bc8800f000c0058007022a00aa005c0070016016466a400b80060a14015800780060a04065800700b2007c0c44007803e2e22001c0070502007c006801513b2002c03487eb222e005c00a87ed003a1f4400f800d123200a416a88bd000630240118ba7180d00a600f8ba08017005400f800d002e246400587ed0052276460580038f26000c0839413242e12b476d80048053005400f8ba1003b0d840014015803e0034003800300b2180c36480151d521afc1978d010926098c1b080c2802f003c003400d800e0d0400e814d04de01ec78c909b20224a6417b80d70dde02b415e40078006001c02c8365001a00a466a4007805a001c006800306c20d9430b801708a228aa00bc6cb0cde01dc0fc82170ab60e2c29f850915a60ba40818dd90352492400b402d800600b4018836508b22862018c00d003a001c001867300ee1a340fc87ed0ea20d949c2810711462582016c0591125001e001941f001a001c10d8217040e016444783690542183476f823718ae177c1f781610461001e00686170426001a006c003001a04e400f8a5a8057016400f88d0801b000c00f801905b1000e02c80030079001e07682a08007007c001861700b2156c2548aec8007016409e86c903ee063c00185ff0502037420a8015090a0034002400380b23aa4197813d003e000c00587eb222e001c1a540298d92053c2ff8019002a) (q (ReplayFast.packedGroup 3 0x2264008c001003a001c00180170002004402c80210016164c012800b0ac6005433b82c5001b008c20d8d99095e00ac065800c8023001c001801100361e9c3e6803d2271006e008817f002e006c005401185aa00040ca802306ee004200dc41b1d8251fc04d8028802f000400d4013804e0012004c56101324dd401880b50bee03240198038800f001c0098135090200bc1d6814f0b8600b4005859918c6299c0fe854d06d2002412585f90fae1f343c388070f8e47e400b402f98c60f0c01d814f0b86187430384850422024453381fd0b2e26d48458482800f009c0188039000e001432e83a70c0e00bc10483570b7d) (ReplayFast.packedGroup 2 0x172016400f80350032003c00180090002000c01c800506d2000c01880b50016005c20c93a326be508401b80130ca64dfa002c003004e00c41ad86610009000e000800b0036004400b801d00064ef400a40038046106c2b180070006164c33b800d0c820b0c926835b0f520da44048a988037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35672 : (runProg 6 (evenMask 217) (s35672,get4 s35672 0) p35672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h69 h78 h80 h84 h88 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35672 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R Z7403 u80 80),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z5205 u56 56),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1849 100),(R Z5771 u56 56),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z2812 126),(R Z6396 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4295,Z7668,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5299 u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2022 71),(R Z5844 u56 56),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),(R Z6550 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,(R Z4615 u43 43),(R (R Z7840 u111 111) u116 116),Z436⟩,⟨(R Z1363 u28 28),(R Z5394 u56 56),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u111 111),Z6056,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3384,Z6723,Z3384,Z3384⟩⟩,⟨⟨Z612,Z4815,Z612,Z612⟩,⟨(R Z1605 u127 127),Z5549,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2497,(R Z6226 u116 116),Z2497,Z2497⟩,⟨Z3671,(R Z7024 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4022,(R (R Z7484 u80 80) u116 116),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5227,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z5789 u43 43),Z1894,Z1894⟩,⟨(R Z2874 u117 117),Z6436,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4346,(R Z7717 u88 88),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5318 u43 43),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,(R Z5866 u56 56),Z2072,Z2072⟩,⟨(R u126 Z3195 126),Z6586,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4667,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1390,Z5410,Z1390,Z1390⟩,⟨Z2274,Z6118,Z2274,Z2274⟩,⟨Z3446,Z6885,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z685 78),(R Z4859 u43 43),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1698 65),(R Z5574 u56 56),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6276,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z7159,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4219 u43 43),(R Z7562 u116 116),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5266,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5806 u43 43) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R (R Z7761 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5338,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3301 126),Z6632,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z538,(R (R Z4727 u56 56) u127 127),Z538,Z538⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5471,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6158 u111 111),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z6910,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4875 u43 43) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),(R Z5716 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2612 u116 116),(R Z6318 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3783,Z7233,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4249 u127 127),Z7618,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z5282 u43 43) u56 56),Z1054,Z1054⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6508 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4573 u117 117),Z7818,(R u71 Z361 71)⟩,⟨Z1288,(R Z5378 u117 117),Z1288,Z1288⟩,⟨Z2171,(R Z6018 u111 111),Z2171,Z2171⟩,⟨Z3337,Z6670,Z3337,Z3337⟩⟩,⟨⟨Z574,(R Z4783 u127 127),Z574,Z574⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5500 u56 56),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6190 u88 88),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3610,Z6976,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z4897 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5751 u56 56) u127 127),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2663 u116 116),Z6356,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3833,(R Z7280 u111 111),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R Z7430 u80 80),(R u1 Z10 1)⟩,⟨Z897,Z5211,Z897,Z897⟩,⟨(R u100 Z1857 100),(R Z5775 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 Z2818 126),(R Z6406 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4301 u56 56),Z7674,(R Z268 u14 14)⟩,⟨Z1121,(R Z5304 u56 56),Z1121,Z1121⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5849 u117 117) u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3071,(R (R Z6560 u28 28) u111 111),Z3071,Z3071⟩⟩,⟨⟨Z460,Z4627,(R (R Z7849 u111 111) u116 116),Z460⟩,⟨Z1372,Z5398,Z1372,Z1372⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3390,(R Z6762 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z621 u14 14),Z4820,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5553 u43 43),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6240,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3689,Z7033,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4031,Z7508,(R u65 Z31 65)⟩,⟨Z943,(R Z5231 u117 117),Z943,Z943⟩,⟨Z1902,(R Z5794 u43 43),Z1902,Z1902⟩,⟨Z2907,(R Z6444 u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z310 7),Z4363,(R Z7729 u88 88),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5324 u56 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,(R (R Z5871 u117 117) u127 127),Z2076,Z2076⟩,⟨(R u126 Z3201 126),Z6600,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z490,Z4686,Z490,Z490⟩,⟨(R u96 Z1421 96),(R (R Z5414 u117 117) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u100 Z2279 100),(R Z6128 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3471,Z6889,Z3471,Z3471⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4863,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5578 u56 56),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),(R Z6286 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,(R Z7178 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4225,(R Z7581 u88 88),(R u65 Z65 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5270,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1951,(R (R Z5810 u43 43) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z6484 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4531,(R Z7765 u28 28),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u57 Z1250 57),Z5365,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R Z5988 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6642 u111 111),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z544,Z4769,Z544,Z544⟩,⟨(R u30 Z1450 30),(R (R Z5478 u43 43) u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2344 u111 111),Z6166,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3547,Z6925,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R Z4882 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),(R (R Z5724 u43 43) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2623,(R Z6328 u80 80),Z2623,Z2623⟩,⟨Z3795,(R Z7244 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4270,Z7623,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5286,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5827 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6516 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4582,Z7822,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5382 u43 43),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2186,Z6026,Z2186,Z2186⟩,⟨Z3352,(R Z6680 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z581,(R Z4790 u43 43),Z581,Z581⟩,⟨Z1553,(R (R Z5505 u117 117) u127 127),Z1553,Z1553⟩,⟨Z2411,Z6198,Z2411,Z2411⟩,⟨Z3633,(R Z6988 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z4901 u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z5755 u43 43),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2687 u36 36) u56 56),(R Z6364 u28 28),(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,⟨Z3854,(R Z7287 u111 111),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3983,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z5215,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5780 u56 56),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2839,Z6416,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z287 78),Z4307,(R Z7683 u116 116),(R u78 Z287 78)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5308 u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),(R Z5854 u56 56),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6568 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4642,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1378,(R Z5402 u127 127),Z1378,Z1378⟩,⟨Z2261,(R Z6092 u111 111),Z2261,Z2261⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z628 78),Z4824,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1663 1),(R Z5562 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6252 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R Z7097 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,Z4043,(R Z7524 u28 28),Z35⟩,⟨(R u84 Z950 84),Z5258,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5798 u43 43) u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2927 u88 88) u116 116),(R Z6452 u88 88),(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4386 u43 43),(R Z7748 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5330,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),Z5958,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3207 126),Z6612,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4703,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 Z1426 96),Z5425,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u100 Z2286 100),Z6136,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4867 u127 127),Z705,Z705⟩,⟨Z1720,(R Z5582 u117 117),Z1720,Z1720⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6296 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3760,(R (R Z7200 u80 80) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4235,(R Z7591 u28 28),(R u65 Z69 65)⟩,⟨Z1032,(R Z5274 u56 56),Z1032,Z1032⟩,⟨Z1960,(R (R Z5814 u43 43) u56 56),Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4554 u43 43),Z7776,(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5370 u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨Z3319,Z6650,Z3319,Z3319⟩⟩,⟨⟨Z548,(R Z4775 u43 43),Z548,Z548⟩,⟨Z1484,(R Z5485 u56 56),Z1484,Z1484⟩,⟨(R u126 Z2380 126),(R Z6174 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,(R Z6942 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z776,(R Z4886 u56 56),Z776,Z776⟩,⟨(R u100 Z1753 100),(R Z5735 u56 56),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2651,(R (R Z6338 u80 80) u111 111),Z2651,Z2651⟩,⟨Z3803,(R (R Z7255 u28 28) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4278 u43 43),(R (R Z7641 u88 88) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5833 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R Z6526 u88 88) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4591 u43 43),(R Z7827 u111 111),(R u65 Z415 65)⟩,⟨Z1328,(R (R Z5386 u43 43) u117 117),Z1328,Z1328⟩,⟨Z2219,Z6036,Z2219,Z2219⟩,⟨Z3359,(R Z6694 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z588,Z4794,Z588,Z588⟩,⟨Z1572,Z5535,Z1572,Z1572⟩,⟨Z2459,Z6208,Z2459,Z2459⟩,⟨Z3645,(R (R Z6999 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),Z5197,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1796 100),(R (R Z5760 u43 43) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2731,Z6378,Z2731,Z2731⟩,⟨Z3861,Z7339,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R Z7469 u80 80),(R u1 Z18 1)⟩,⟨Z909,(R Z5221 u127 127),Z909,Z909⟩,⟨Z1871,(R (R Z5785 u117 117) u127 127),Z1871,Z1871⟩,⟨Z2857,Z6428,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z293 78),Z4326,(R (R Z7693 u28 28) u88 88),(R u78 Z293 78)⟩,⟨(R u7 Z1137 7),(R Z5312 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2068 100),(R Z5860 u56 56),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z3121 u116 116),Z6576,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z479 78),Z4654,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1385,Z5406,Z1385,Z1385⟩,⟨(R u100 Z2270 100),Z6104,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3430,(R (R Z6846 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z635 78),Z4853,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6264,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R Z7133 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,Z7548,(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5262,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z5802 u43 43),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4403,(R Z7754 u28 28),(R u71 Z321 71)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5334,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2112 121),(R Z5970 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6620 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z525,(R Z4714 u117 117),Z525,Z525⟩,⟨(R u96 Z1432 96),Z5467,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2306,Z6148,Z2306,Z2306⟩,⟨Z3505,Z6897,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R Z4871 u43 43),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),(R Z5708 u43 43),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2607 u116 116),(R (R Z6306 u80 80) u88 88),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3776,Z7211,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4241 u56 56),(R (R Z7595 u28 28) u116 116),Z88⟩,⟨Z1046,(R Z5278 u43 43),Z1046,Z1046⟩,⟨Z1972,(R Z5819 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2959 121),(R Z6500 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4566,Z7787,(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5374,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6008,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,Z6658,Z3323,Z3323⟩⟩,⟨⟨Z557,Z4779,Z557,Z557⟩,⟨(R Z1495 u94 94),(R Z5493 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2388 126),Z6182,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3575,(R Z6961 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z783 u32 32),(R Z4891 u56 56),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1757,(R Z5744 u56 56),Z1757,Z1757⟩,⟨Z2658,(R Z6348 u80 80),Z2658,Z2658⟩,⟨Z3821,(R Z7275 u111 111),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4286,(R (R Z7650 u28 28) u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1082,(R Z5294 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5837 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z6538 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4603 u43 43),(R Z7834 u111 111),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),Z5390,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2230,Z6048,Z2230,Z2230⟩,⟨Z3376,(R (R Z6704 u111 111) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z596,(R Z4798 u127 127),Z596,Z596⟩,⟨(R u96 Z1581 96),Z5543,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6216,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3661,Z7017,Z3661,Z3661⟩⟩,⟨⟨Z864,Z5201,Z864,Z864⟩,⟨Z1817,Z5766,Z1817,Z1817⟩,⟨(R (R Z2741 u54 54) u61 61),Z6388,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,Z7373,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R Z7407 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1851 100),Z5772,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2813 126),Z6398,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4297 u117 117),Z7669,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5300 u56 56),Z1108,Z1108⟩,⟨(R Z2024 u111 111),(R Z5846 u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3059 121),(R Z6554 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R (R Z4618 u43 43) u127 127),(R Z7841 u111 111),Z440⟩,⟨(R Z1364 u28 28),Z5395,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2239,(R Z6058 u88 88),Z2239,Z2239⟩,⟨Z3385,(R Z6745 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z615,Z4816,Z615,Z615⟩,⟨(R u96 Z1639 96),(R Z5550 u127 127),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2501 u111 111),(R Z6228 u116 116),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3672,(R Z7025 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4023,(R Z7491 u28 28),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5228,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1895,(R Z5790 u43 43),Z1895,Z1895⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6438 u111 111),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4350,(R Z7719 u88 88),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5319,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2073 100),(R (R Z5867 u56 56) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z3197 126),(R Z6590 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4675,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1391,(R Z5411 u127 127),Z1391,Z1391⟩,⟨(R u100 Z2276 100),Z6120,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3447,(R Z6886 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z687 78),Z4860,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6278,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z7160 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4221,(R Z7568 u28 28),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5267 u127 127),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5807 u43 43) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6476,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4415,(R Z7762 u28 28),(R u71 Z330 71)⟩,⟨Z1235,(R Z5339 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3302 126),Z6634,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z540,(R Z4730 u127 127),Z540,Z540⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5472 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6160 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z6912,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4877,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),(R Z5718 u43 43),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2613,(R Z6322 u80 80),Z2613,Z2613⟩,⟨Z3789,Z7234,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4251 u127 127),Z7619,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R Z5283 u43 43),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z5824 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z6510 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4575 u117 117),Z7819,(R u71 Z364 71)⟩,⟨(R u30 Z1293 30),(R Z5379 u56 56),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2177,(R Z6020 u111 111),Z2177,Z2177⟩,⟨Z3339,Z6672,Z3339,Z3339⟩⟩,⟨⟨Z575,Z4785,Z575,Z575⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5502 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2404,(R Z6192 u88 88),Z2404,Z2404⟩,⟨Z3613,Z6978,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4898 u56 56) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),(R Z5752 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2664 u116 116),(R Z6358 u88 88),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3835,Z7283,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u43 43),(R (R Z7440 u80 80) u88 88),(R u1 Z11 1)⟩,⟨Z899,Z5212,Z899,Z899⟩,⟨(R u100 Z1859 100),(R Z5776 u56 56),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2821 u117 117),(R Z6408 u88 88),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4302 u56 56),(R Z7675 u111 111),(R Z269 u14 14)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5305,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5850 u56 56),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4631,(R Z7850 u111 111),(R Z461 u14 14)⟩,⟨Z1373,(R Z5399 u117 117),Z1373,Z1373⟩,⟨Z2254,Z6076,Z2254,Z2254⟩,⟨Z3413,(R Z6789 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z623 u14 14),Z4821,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R Z5554 u43 43),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96)⟩,⟨(R (R Z2505 u80 80) u111 111),Z6244,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3690,Z7048,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4034 u117 117),(R Z7510 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R Z5232 u56 56),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,(R (R Z5795 u43 43) u127 127),Z1908,Z1908⟩,⟨Z2912,Z6446,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z313 7),(R Z4367 u127 127),(R Z7743 u28 28),(R u7 Z313 7)⟩,⟨(R u71 Z1169 71),Z5325,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,(R (R Z5872 u56 56) u127 127),Z2080,Z2080⟩,⟨(R u126 Z3202 126),Z6602,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R Z4695 u117 117),Z493,Z493⟩,⟨(R u84 Z1422 84),(R Z5415 u56 56),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u100 Z2282 100),(R Z6130 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3472,(R Z6890 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z4864 u117 117),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨Z2560,(R Z6288 u116 116),Z2560,Z2560⟩,⟨Z3754,(R Z7197 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R Z7588 u28 28),(R u65 Z66 65)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨Z1953,(R (R (R Z5811 u43 43) u56 56) u117 117),Z1953,Z1953⟩,⟨(R u121 Z2952 121),(R Z6486 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,Z4535,(R (R (R Z7766 u28 28) u111 111) u116 116),Z334⟩,⟨(R u57 Z1251 57),Z5366,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2131,(R Z5990 u28 28),Z2131,Z2131⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6644 u111 111),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z545,Z4770,Z545,Z545⟩,⟨(R u30 Z1455 30),(R Z5479 u43 43),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2345 u111 111),Z6168,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3550,Z6926,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),Z4883,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),(R Z5729 u56 56),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2629,(R Z6330 u80 80),Z2629,Z2629⟩,⟨Z3799,(R Z7252 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4271,(R Z7627 u111 111),Z141⟩,⟨(R (R Z1074 u69 69) u117 117),Z5287,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5828 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6518 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,Z7823,(R u1 Z389 1)⟩,⟨Z1316,(R Z5383 u43 43),Z1316,Z1316⟩,⟨Z2187,Z6028,Z2187,Z2187⟩,⟨Z3353,(R Z6682 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z582,Z4791,Z582,Z582⟩,⟨Z1566,(R Z5506 u56 56),Z1566,Z1566⟩,⟨Z2415,Z6200,Z2415,Z2415⟩,⟨Z3641,(R (R Z6990 u88 88) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4902 u56 56) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1792 100),(R Z5756 u43 43),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6368,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3858,(R Z7288 u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3986,(R Z7464 u80 80),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z5218 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5782 u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2840,Z6418,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z288 78),(R Z4309 u127 127),Z7684,(R u78 Z288 78)⟩,⟨Z1129,(R (R Z5309 u117 117) u127 127),Z1129,Z1129⟩,⟨(R u100 Z2062 100),(R (R Z5857 u56 56) u117 117),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z3118 u116 116),Z6570,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z473 78),Z4643,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1379,Z5403,Z1379,Z1379⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6094 u116 116),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3425,(R Z6808 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z629 78),(R Z4825 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1666 1),(R Z5563 u56 56),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6256 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R Z7104 u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u127 127),(R Z7526 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z5259 u43 43),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5799 u43 43) u56 56),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2928 u88 88),(R Z6456 u28 28),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u7 Z317 7),Z4390,(R Z7749 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5331 u43 43),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z5962,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6614,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4707 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1427 96),(R Z5428 u56 56),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u100 Z2288 100),Z6138,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3500,Z6894,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4868 u43 43),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5583 u117 117) u127 127),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6298 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3762,Z7207,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4237 u117 117),(R Z7592 u28 28),(R u65 Z70 65)⟩,⟨Z1034,Z5275,Z1034,Z1034⟩,⟨Z1963,(R (R (R Z5815 u43 43) u56 56) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4555 u43 43),Z7777,(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨Z3320,Z6652,Z3320,Z3320⟩⟩,⟨⟨Z551,Z4776,Z551,Z551⟩,⟨Z1485,Z5486,Z1485,Z1485⟩,⟨(R u126 Z2382 126),(R Z6176 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,Z6953,Z3569,Z3569⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4887,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1754 100),Z5736,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2652,(R (R Z6340 u80 80) u111 111),Z2652,Z2652⟩,⟨Z3805,Z7267,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4279 u43 43),(R Z7645 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨(R u30 Z1078 30),(R Z5291 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1996 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z6528 u88 88) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4594 u43 43),Z7829,(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),(R (R Z5387 u43 43) u56 56),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2223,Z6040,Z2223,Z2223⟩,⟨Z3372,(R Z6696 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z592,(R Z4795 u117 117),Z592,Z592⟩,⟨(R Z1574 u32 32),(R Z5539 u56 56),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,Z6210,Z2461,Z2461⟩,⟨Z3647,Z7009,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),Z5198,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1799 100),Z5762,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2735,Z6380,Z2735,Z2735⟩,⟨Z3862,(R Z7341 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4014 u43 43),(R Z7475 u80 80),(R u65 Z19 65)⟩,⟨Z910,Z5224,Z910,Z910⟩,⟨Z1879,(R Z5786 u56 56),Z1879,Z1879⟩,⟨Z2858,Z6430,Z2858,Z2858⟩⟩,⟨⟨(R Z296 u69 69),Z4330,(R (R (R Z7695 u28 28) u88 88) u116 116),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),Z5313,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2069 100),(R (R Z5861 u56 56) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3123 u116 116),Z6580,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z480,Z4655,Z480,Z480⟩,⟨Z1387,(R Z5407 u127 127),Z1387,Z1387⟩,⟨Z2271,(R Z6110 u80 80),Z2271,Z2271⟩,⟨Z3441,(R Z6878 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z637,(R Z4856 u56 56),Z637,Z637⟩,⟨(R u65 Z1692 65),(R Z5568 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z6266,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3725,Z7152,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4213,Z7553,(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z5263,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,(R (R Z5803 u43 43) u117 117),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6466,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4407 u117 117),(R Z7755 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5335,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),(R Z5972 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6622 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z526,(R Z4721 u56 56),Z526,Z526⟩,⟨(R u96 Z1433 96),Z5468,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2310,Z6150,Z2310,Z2310⟩,⟨Z3506,(R Z6898 u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4872 u43 43) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1736 u36 36),Z5711,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2608 u116 116),(R (R Z6308 u80 80) u88 88),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3778,(R Z7217 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4242 u56 56),(R Z7596 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5279 u43 43),Z1047,Z1047⟩,⟨Z1974,(R Z5820 u56 56),Z1974,Z1974⟩,⟨(R u121 Z2960 121),(R Z6502 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4567,Z7803,(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5375,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6010,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3324,(R Z6664 u111 111),Z3324,Z3324⟩⟩,⟨⟨Z559,(R Z4780 u117 117),Z559,Z559⟩,⟨(R Z1496 u94 94),(R Z5496 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6184,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3579,Z6964,Z3579,Z3579⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4892,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1758,(R (R Z5747 u56 56) u117 117),Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6350,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,Z7277,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4290,Z7660,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u30 Z1084 30),(R Z5295 u56 56),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2013 71),(R Z5840 u56 56),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z6542 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4610 u43 43) u56 56),Z7836,(R u65 Z427 65)⟩,⟨Z1341,Z5391,Z1341,Z1341⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨Z3378,(R Z6708 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R Z597 u80 80),Z4807,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u96 Z1582 96),Z5544,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6218,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3663,Z7018,Z3663,Z3663⟩⟩,⟨⟨Z882,Z5202,Z882,Z882⟩,⟨(R u100 Z1845 100),Z5768,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6390 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,Z7377,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R (R Z7413 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z5207 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1853 100),(R Z5773 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2815 126),Z6400,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,(R Z4298 u117 117),Z7672,Z247⟩,⟨Z1109,Z5301,Z1109,Z1109⟩,⟨Z2030,(R (R Z5847 u56 56) u117 117),Z2030,Z2030⟩,⟨(R u121 Z3060 121),(R Z6556 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z450,Z4623,(R Z7842 u116 116),Z450⟩,⟨(R Z1365 u28 28),(R Z5396 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u111 111),(R Z6060 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3386,Z6760,Z3386,Z3386⟩⟩,⟨⟨Z618,(R Z4817 u43 43),Z618,Z618⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R Z5551 u43 43),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96)⟩,⟨(R (R Z2502 u80 80) u111 111),Z6232,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3675,Z7026,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4026,Z7497,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),Z5229,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,(R (R Z5792 u43 43) u117 117),Z1897,Z1897⟩,⟨(R Z2876 u127 127),(R Z6440 u111 111),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4358 u56 56),(R (R Z7720 u88 88) u111 111),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5320,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2074 100),(R (R Z5869 u56 56) u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3198 126),(R Z6592 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4679 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1392,(R (R Z5412 u56 56) u117 117),Z1392,Z1392⟩,⟨(R u100 Z2277 100),Z6124,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3469,Z6887,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z696 78),Z4861,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1701 65),(R Z5576 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6282 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7163,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4222,Z7571,(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5268 u43 43),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5808 u43 43) u56 56),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6478,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u127 127),(R (R Z7763 u28 28) u111 111),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5363,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6636,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z541,(R Z4731 u127 127),Z541,Z541⟩,⟨(R u96 Z1439 96),(R Z5474 u43 43),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2339,(R Z6162 u116 116),Z2339,Z2339⟩,⟨Z3545,Z6913,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R Z4880 u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R (R Z5722 u43 43) u56 56),Z1743,Z1743⟩,⟨Z2619,(R Z6324 u80 80),Z2619,Z2619⟩,⟨Z3793,(R Z7241 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4254,(R Z7621 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u69 69),(R (R Z5284 u43 43) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1984 7),(R Z5825 u56 56),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6512 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4578 u56 56),(R Z7820 u111 111),(R u71 Z367 71)⟩,⟨(R u30 Z1294 30),Z5380,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2183,(R Z6022 u116 116),Z2183,Z2183⟩,⟨Z3341,Z6674,Z3341,Z3341⟩⟩,⟨⟨Z576,Z4788,Z576,Z576⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5503 u56 56) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2405,(R Z6194 u28 28),Z2405,Z2405⟩,⟨Z3620,(R Z6980 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5753 u43 43),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2665,(R Z6360 u88 88),Z2665,Z2665⟩,⟨Z3837,(R Z7285 u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3981,(R (R Z7449 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z5213 u43 43),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1862 100),Z5777,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2825,(R Z6410 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4303 u56 56),(R Z7676 u116 116),Z270⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5306 u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2057 100),(R (R Z5851 u56 56) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6564 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4638 u56 56),(R Z7851 u116 116),(R Z462 u14 14)⟩,⟨Z1375,(R Z5400 u56 56),Z1375,Z1375⟩,⟨Z2255,Z6078,Z2255,Z2255⟩,⟨Z3415,(R (R Z6790 u80 80) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z625,(R Z4822 u117 117),Z625,Z625⟩,⟨(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R (R Z5556 u43 43) u56 56),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96)⟩,⟨(R Z2506 u80 80),Z6248,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3691,(R Z7050 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4038 u56 56),(R Z7518 u88 88),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z5233,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1919 u69 69),(R Z5796 u43 43),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2925 u116 116),Z6448,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4382,(R (R Z7745 u28 28) u111 111),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5326 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6606,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z514,(R Z4699 u56 56),Z514,Z514⟩,⟨Z1423,(R (R Z5416 u56 56) u127 127),Z1423,Z1423⟩,⟨(R u100 Z2283 100),(R Z6132 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3475,(R Z6891 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4865 u56 56),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1712,(R Z5580 u127 127),Z1712,Z1712⟩,⟨Z2570,Z6292,Z2570,Z2570⟩,⟨Z3756,(R Z7198 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R Z7589 u28 28),(R u65 Z67 65)⟩,⟨Z1025,Z5272,Z1025,Z1025⟩,⟨Z1954,(R (R Z5812 u43 43) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z6488 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4543 u56 56),(R (R Z7767 u28 28) u111 111),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5368,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R Z5992 u28 28),Z2136,Z2136⟩,⟨Z3317,(R Z6646 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z546,Z4773,Z546,Z546⟩,⟨Z1461,(R (R Z5480 u43 43) u127 127),Z1461,Z1461⟩,⟨Z2346,Z6170,Z2346,Z2346⟩,⟨Z3551,Z6931,Z3551,Z3551⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4884,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u100 Z1751 100),Z5730,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,(R Z6332 u80 80),Z2632,Z2632⟩,⟨Z3800,(R Z7253 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4274,(R Z7636 u88 88),(R Z162 u20 20)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5288 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5829 u56 56),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R (R Z6522 u88 88) u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z4586 u127 127),(R Z7824 u111 111),(R u1 Z392 1)⟩,⟨Z1317,(R Z5384 u43 43),Z1317,Z1317⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨Z3355,Z6688,Z3355,Z3355⟩⟩,⟨⟨Z586,Z4792,Z586,Z586⟩,⟨Z1569,(R (R Z5507 u56 56) u127 127),Z1569,Z1569⟩,⟨(R Z2427 u43 43),Z6202,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3642,(R Z6994 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),(R Z4903 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1793 100),(R (R Z5758 u43 43) u56 56),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6370,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨Z3859,Z7289,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R (R Z7465 u80 80) u111 111),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R Z5219 u56 56),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5783 u56 56) u117 117),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2842,Z6422,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z290 78),(R Z4310 u127 127),(R Z7687 u116 116),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),(R Z5310 u56 56),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R Z5858 u117 117),Z2064,Z2064⟩,⟨(R Z3119 u116 116),Z6572,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z476,Z4649,Z476,Z476⟩,⟨Z1381,(R Z5404 u117 117),Z1381,Z1381⟩,⟨(R (R Z2267 u36 36) u43 43),Z6098,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3427,(R Z6844 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z631 78),(R Z4850 u43 43),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1669 1),Z5564,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2515 57),Z6260,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3710,Z7114,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4194,Z7546,(R u1 Z37 1)⟩,⟨Z969,Z5260,Z969,Z969⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5800 u43 43),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2929 u88 88) u116 116),Z6460,(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4391,(R (R Z7751 u28 28) u111 111),(R u71 Z319 71)⟩,⟨(R Z1177 u88 88),Z5332,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u57 Z2100 57),Z5964,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3230,Z6616,Z3230,Z3230⟩⟩,⟨⟨Z522,(R (R Z4709 u56 56) u117 117),Z522,Z522⟩,⟨(R u84 Z1428 84),(R Z5461 u56 56),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2291,Z6142,Z2291,Z2291⟩,⟨Z3501,Z6895,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4869 u43 43),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,(R Z5584 u56 56),Z1730,Z1730⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6300 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,Z7208,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4238 u117 117),(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨Z1038,(R Z5276 u127 127),Z1038,Z1038⟩,⟨Z1966,(R (R Z5816 u43 43) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4558,(R Z7780 u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5372 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6004,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩,⟨⟨Z553,Z4777,Z553,Z553⟩,⟨Z1487,(R Z5487 u127 127),Z1487,Z1487⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6178,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3570,Z6955,Z3570,Z3570⟩⟩,⟨⟨(R Z780 u14 14),(R Z4888 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1755,(R Z5737 u127 127),Z1755,Z1755⟩,⟨Z2656,(R (R Z6342 u80 80) u116 116),Z2656,Z2656⟩,⟨Z3806,Z7272,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4282,(R Z7647 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5835 u56 56),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z6530 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4595 u43 43),(R Z7831 u111 111),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),(R Z5388 u43 43),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2224,(R Z6044 u80 80),Z2224,Z2224⟩,⟨Z3373,Z6698,Z3373,Z3373⟩⟩,⟨⟨(R Z593 u80 80),(R Z4796 u56 56),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1577 u32 32),(R Z5541 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2463,Z6212,Z2463,Z2463⟩,⟨Z3649,Z7012,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),(R Z5199 u43 43),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5764 u117 117),Z1805,Z1805⟩,⟨Z2738,Z6382,Z2738,Z2738⟩,⟨Z3863,(R Z7358 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4015 u43 43),(R (R Z7476 u80 80) u111 111),(R u65 Z21 65)⟩,⟨Z915,Z5225,Z915,Z915⟩,⟨Z1885,(R (R Z5787 u56 56) u127 127),Z1885,Z1885⟩,⟨(R (R Z2872 u117 117) u127 127),Z6432,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4334 u43 43),(R Z7712 u88 88),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5316,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,(R Z5862 u127 127),Z2070,Z2070⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6582,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z481,(R Z4663 u56 56),Z481,Z481⟩,⟨Z1388,(R Z5408 u117 117),Z1388,Z1388⟩,⟨Z2272,(R Z6112 u80 80),Z2272,Z2272⟩,⟨Z3443,(R Z6879 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u69 69),Z4857,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1694 65),(R Z5569 u56 56),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),Z6268,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3727,Z7153,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4214,Z7557,(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R Z5264 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,(R (R Z5804 u43 43) u56 56),Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6468,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4410 u56 56),(R (R Z7756 u28 28) u111 111),(R u71 Z327 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5336 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6628,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z529,(R Z4722 u56 56),Z529,Z529⟩,⟨(R u84 Z1434 84),(R Z5469 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6152,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,(R Z6899 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4873 u43 43) u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1738 u36 36),(R Z5714 u56 56),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2610 u116 116),(R Z6314 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3780,Z7222,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4243 u56 56),Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5280 u43 43),Z1049,Z1049⟩,⟨Z1975,Z5821,Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z6504 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4570,Z7804,(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5376,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6012,Z2164,Z2164⟩,⟨Z3326,(R Z6666 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z561,(R Z4781 u56 56),Z561,Z561⟩,⟨(R Z1497 u94 94),Z5497,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2391 126),Z6186,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3603,Z6965,Z3603,Z3603⟩⟩,⟨⟨Z811,(R Z4893 u127 127),Z811,Z811⟩,⟨Z1763,(R (R Z5749 u117 117) u127 127),Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z6352,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3825,Z7278,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4291,Z7663,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),Z5296,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R Z6544 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4611 u43 43) u56 56),(R Z7837 u111 111),(R u65 Z428 65)⟩,⟨Z1352,Z5392,Z1352,Z1352⟩,⟨(R Z2236 u111 111),Z6052,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3380,(R Z6710 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z598 u80 80),(R Z4810 u56 56),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u96 Z1584 96),Z5545,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6222 u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3666,Z7021,Z3666,Z3666⟩⟩,⟨⟨Z884,Z5203,Z884,Z884⟩,⟨(R u100 Z1846 100),Z5769,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2745 u61 61),(R Z6392 u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3875,Z7378,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R Z7428 u80 80),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5208,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1855 100),Z5774,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2816 126),Z6404,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z266,(R Z4299 u117 117),Z7673,Z266⟩,⟨Z1112,(R Z5302 u127 127),Z1112,Z1112⟩,⟨(R Z2052 u36 36),(R Z5848 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3069 u127 127),(R (R Z6558 u28 28) u111 111),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z456,Z4626,Z7845,Z456⟩,⟨Z1370,Z5397,Z1370,Z1370⟩,⟨(R Z2241 u111 111),Z6068,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3388,(R Z6761 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R Z620 u14 14),Z4818,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5552 u43 43),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z6236 u80 80),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3677,Z7027,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,Z7506,(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z5230,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R (R Z5793 u43 43) u56 56),Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6442 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4362,(R Z7723 u88 88),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5323 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2075 100),(R (R (R Z5870 u56 56) u117 117) u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3200 126),(R Z6596 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z486,(R Z4683 u56 56),Z486,Z486⟩,⟨Z1393,(R Z5413 u117 117),Z1393,Z1393⟩,⟨Z2278,(R Z6126 u88 88),Z2278,Z2278⟩,⟨Z3470,Z6888,Z3470,Z3470⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4862,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5577 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z6284 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R Z7167 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4223,(R (R Z7578 u28 28) u88 88),(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5269,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5809 u43 43),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6480,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4522,(R (R Z7764 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5364 u43 43),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5986 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3304 126),Z6638,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z543,Z4768,Z543,Z543⟩,⟨Z1447,(R Z5476 u43 43),Z1447,Z1447⟩,⟨(R Z2342 u111 111),(R Z6164 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3546,Z6919,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),Z4881,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5723 u43 43),Z1746,Z1746⟩,⟨Z2620,(R Z6326 u80 80),Z2620,Z2620⟩,⟨Z3794,(R Z7243 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4258,Z7622,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5285,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1986 7),Z5826,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6514 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4579 u56 56),(R Z7821 u116 116),(R (R Z386 u80 80) u88 88)⟩,⟨(R u30 Z1305 30),(R Z5381 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2185,(R Z6024 u116 116),Z2185,Z2185⟩,⟨Z3351,(R Z6678 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z580,Z4789,Z580,Z580⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),(R Z5504 u117 117),(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨Z2409,(R Z6196 u28 28),Z2409,Z2409⟩,⟨Z3632,(R Z6986 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4900 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5754 u43 43),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2668,(R Z6362 u28 28),Z2668,Z2668⟩,⟨Z3840,Z7286,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3982,(R (R (R Z7450 u28 28) u80 80) u111 111),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5214,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5778 u127 127),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2836,(R Z6412 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z271 u14 14),Z4306,Z7678,(R Z271 u14 14)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5307 u56 56) u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2058,(R Z5852 u127 127),Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6566 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z469,(R Z4639 u56 56),Z469,Z469⟩,⟨Z1377,Z5401,Z1377,Z1377⟩,⟨Z2258,Z6086,Z2258,Z2258⟩,⟨Z3417,(R (R Z6791 u80 80) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z626 78),(R Z4823 u56 56),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨Z2507,(R Z6250 u88 88),Z2507,Z2507⟩,⟨Z3696,(R (R Z7079 u80 80) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R Z7520 u88 88) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z948 84),(R Z5234 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5797 u43 43),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6450 u88 88),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4383,(R (R Z7746 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5329,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z6608,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4702,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5417 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u100 Z2285 100),Z6134,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3489,Z6892,Z3489,Z3489⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4866,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1717,(R (R Z5581 u56 56) u117 117),Z1717,Z1717⟩,⟨Z2576,(R Z6294 u80 80),Z2576,Z2576⟩,⟨Z3759,(R (R Z7199 u80 80) u111 111),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R Z7590 u28 28),(R u65 Z68 65)⟩,⟨Z1027,(R Z5273 u117 117),Z1027,Z1027⟩,⟨Z1957,(R (R (R Z5813 u43 43) u117 117) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6490,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4549 u127 127),(R (R Z7768 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R Z5369 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨Z3318,(R Z6648 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z547,Z4774,Z547,Z547⟩,⟨Z1464,Z5482,Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z6172,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3563,(R Z6938 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z765,(R Z4885 u117 117),Z765,Z765⟩,⟨(R u100 Z1752 100),(R Z5731 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2634,(R Z6334 u80 80),Z2634,Z2634⟩,⟨Z3801,(R (R Z7254 u28 28) u111 111),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4275,(R Z7639 u88 88),(R Z163 u36 36)⟩,⟨Z1076,(R Z5289 u56 56),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5832 u56 56) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R (R Z6524 u88 88) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4590 u43 43),Z7826,(R u1 Z398 1)⟩,⟨Z1322,(R Z5385 u43 43),Z1322,Z1322⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨Z3357,(R Z6690 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z587,Z4793,Z587,Z587⟩,⟨Z1571,Z5534,Z1571,Z1571⟩,⟨Z2454,Z6206,Z2454,Z2454⟩,⟨Z3644,(R Z6997 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),Z5193,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1794 100),(R Z5759 u43 43),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6374,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z3860,(R Z7322 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3994,(R Z7468 u80 80),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z5220,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5784 u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2848 u56 56),Z6424,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4311 u127 127),(R (R Z7690 u28 28) u88 88),(R u78 Z291 78)⟩,⟨(R u7 Z1135 7),(R (R Z5311 u56 56) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),(R (R Z5859 u117 117) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3120,Z6574,Z3120,Z3120⟩⟩,⟨⟨(R u78 Z478 78),Z4650,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1384,(R Z5405 u56 56),Z1384,Z1384⟩,⟨Z2269,Z6100,Z2269,Z2269⟩,⟨Z3428,(R (R Z6845 u28 28) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z632 78),Z4852,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1672 1),(R Z5565 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),Z6262,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3712,(R Z7124 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4199,Z7547,(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5261,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R (R Z5801 u43 43) u127 127),Z1924,Z1924⟩,⟨(R (R Z2930 u88 88) u116 116),Z6462,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4399,(R Z7753 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5333,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2102 57),Z5968,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,(R Z6618 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z523,(R (R Z4711 u56 56) u117 117),Z523,Z523⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5463 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2295,Z6144,Z2295,Z2295⟩,⟨Z3503,Z6896,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4870 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R (R Z5585 u56 56) u127 127),Z1732,Z1732⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6304 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3775,Z7210,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z87,(R Z4239 u117 117),(R (R Z7594 u28 28) u111 111),Z87⟩,⟨Z1044,(R Z5277 u43 43),Z1044,Z1044⟩,⟨Z1971,Z5817,Z1971,Z1971⟩,⟨(R u121 Z2958 121),(R Z6498 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4562,Z7783,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5373 u43 43),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6006,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,Z6656,Z3322,Z3322⟩⟩,⟨⟨Z555,Z4778,Z555,Z555⟩,⟨Z1490,(R Z5491 u56 56),Z1490,Z1490⟩,⟨(R u126 Z2386 126),Z6180,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,(R Z6957 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4890 u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1756,(R Z5740 u56 56),Z1756,Z1756⟩,⟨Z2657,(R (R Z6344 u80 80) u116 116),Z2657,Z2657⟩,⟨Z3808,Z7273,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4283,(R Z7648 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u30 Z1081 30),Z5293,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2007 71),(R (R Z5836 u56 56) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R Z6532 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4602 u43 43),Z7833,(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R (R Z5389 u43 43) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨Z3375,(R (R Z6702 u111 111) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z594 u80 80),Z4797,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u96 Z1580 96),(R Z5542 u43 43),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2472,Z6214,Z2472,Z2472⟩,⟨Z3651,Z7016,Z3651,Z3651⟩⟩,⟨⟨Z859,Z5200,Z859,Z859⟩,⟨Z1808,(R Z5765 u56 56),Z1808,Z1808⟩,⟨(R (R Z2740 u54 54) u61 61),Z6386,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R (R Z7359 u28 28) u111 111),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R Z7479 u80 80),(R u65 Z22 65)⟩,⟨Z917,(R Z5226 u43 43),Z917,Z917⟩,⟨Z1893,(R Z5788 u127 127),Z1893,Z1893⟩,⟨(R (R Z2873 u117 117) u127 127),Z6434,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4342,(R Z7714 u88 88),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),Z5317,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R (R Z5863 u56 56) u117 117),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6584,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z482,Z4666,Z482,Z482⟩,⟨Z1389,(R Z5409 u56 56),Z1389,Z1389⟩,⟨(R u100 Z2273 100),Z6114,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3445,Z6884,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z683 78),(R Z4858 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,(R Z7155 u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R Z7561 u111 111),(R u1 Z42 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5265 u56 56),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1937,(R Z5805 u43 43),Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z6472,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4411 u56 56),(R Z7759 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5337 u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z5976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6630,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R Z4723 u56 56),Z535,Z535⟩,⟨(R u84 Z1435 84),(R Z5470 u56 56),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6154,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4874 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1739 100),Z5715,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2611,(R Z6316 u80 80),Z2611,Z2611⟩,⟨Z3782,Z7231,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4246,Z7613,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5281 u43 43) u117 117),Z1051,Z1051⟩,⟨Z1976,(R Z5822 u127 127),Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R Z6506 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4571,(R Z7812 u111 111),(R u7 Z344 7)⟩,⟨Z1282,Z5377,Z1282,Z1282⟩,⟨Z2166,Z6014,Z2166,Z2166⟩,⟨Z3328,(R Z6668 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z564,Z4782,Z564,Z564⟩,⟨(R Z1498 u94 94),(R Z5498 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6188,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3609,Z6975,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R Z4895 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5750 u56 56),Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6354,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3830,Z7279,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4294,Z7667,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5297 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5842 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6548 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4614 u43 43),Z7839,(R u65 Z431 65)⟩,⟨Z1358,(R Z5393 u117 117),Z1358,Z1358⟩,⟨(R Z2237 u111 111),Z6054,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3382,Z6713,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4811,Z599,Z599⟩,⟨(R u96 Z1585 96),(R Z5548 u56 56),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2491,(R Z6224 u111 111),Z2491,Z2491⟩,⟨Z3670,Z7023,Z3670,Z3670⟩⟩,⟨⟨(R Z885 u20 20),(R Z5204 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1848 100),(R Z5770 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2809 126),(R Z6394 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3880,Z7388,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35672 ok35672)
