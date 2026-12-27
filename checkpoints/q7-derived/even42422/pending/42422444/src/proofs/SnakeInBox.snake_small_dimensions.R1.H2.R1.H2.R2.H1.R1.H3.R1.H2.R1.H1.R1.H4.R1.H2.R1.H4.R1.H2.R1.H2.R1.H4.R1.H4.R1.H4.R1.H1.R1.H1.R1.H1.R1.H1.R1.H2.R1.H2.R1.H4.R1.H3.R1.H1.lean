import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s34794 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 6125057710773940551712) (lf 90117)) (node (lf 10625612834976808796176) (lf 100067101294636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288670369) (lf 1026920777310191670) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 7453205256490795139080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 106507) (lf 9060401163) (lf 7969885243834116915238) (lf 106507)) (node (lf 32438747504683) (lf 13690912844) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 8486511185782886891584) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 7010429357724455305228) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456905) (lf 105562176651328) (lf 8560262138778398425162) (lf 11879456905)) (node (lf 16040452263) (lf 8412616112101741101100) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1035951066443415636) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 855760901323079692) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878684649324680) (lf 8043555121041219354652) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136352328261814) (lf 1026932871938015284) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905995) (lf 1103490773510832196) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3178845) (lf 891813892027105312) (lf 1597573)) (node (lf 123708011454609) (lf 13690830900) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 8265006138411358617658) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 747672311242735624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 101166881685552) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 123159932829786) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 1026930672914825288) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 7969669056758351577100) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 1026932874287022156) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 1008900880974135340) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159128408264) (lf 1117015860944044118) (lf 123159128408264) (lf 123159128408264)) (node (lf 17181819070) (lf 7305586274501646270484) (lf 17181819070) (lf 17181819070))) (node (node (lf 6862900449933387776138) (lf 7379517370382741323804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1008926169741606964) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 696349) (lf 7231754255613330292744) (lf 696349) (lf 696349)) (node (lf 3227941) (lf 747680007824130070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 7010528450110397169700) (lf 1409392645)) (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1116994970223018042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258185) (lf 855785093397463048) (lf 7047258185) (lf 7047258185))) (node (node (lf 385031) (lf 15033491552) (lf 107764488323140) (lf 385031)) (node (lf 103915728511141) (lf 918828887084269612) (lf 103915728511141) (lf 103915728511141)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7010483400919983849484) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 126453166162006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 1008906378532012084) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704933445) (lf 1103473177297993736) (lf 5704933445) (lf 5704933445)) (node (lf 3293443) (lf 6493992585651732906004) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638235) (lf 7527172387765978988572) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893935505438) (lf 8043618185729653817398) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140752589619360) (lf 666607517949919240) (lf 140752589619360) (lf 140752589619360)) (node (lf 3522861) (lf 882787996645490710) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3391859) (lf 7231916401692590342182) (lf 73735)) (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 8265060184905422045248) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545429098538) (lf 7453376393276635529224) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 102263909990452) (lf 7969885257028256448574) (lf 1433759)) (node (lf 4228259887) (lf 837764094328520748) (lf 4228259887) (lf 4228259887)) (node (lf 5167996997) (lf 9150566957436944203852) (lf 5167996997) (lf 5167996997)) (node (lf 7986667575) (lf 7010528436916257636364) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376969) (lf 105563585773596) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841239) (lf 1026926274868150324) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 1103490770289606676) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 8560172037099036901396) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 85767679016988) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 6125012661583527231496) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 6272631660065350516762) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548871) (lf 3457353) (lf 7305649331493499338784) (lf 548871)) (node (lf 10805829789) (lf 112161729380396) (lf 10805829789) (lf 10805829789)) (node (lf 7121298999747529801888) (lf 8634058111277509328950) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214755541699262988326) (lf 6272631650169745866760) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 10470121500) (lf 8560262118987189125158) (lf 1155211)) (node (lf 58827831861283) (lf 126457528238156) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745223) (lf 8634112159970596012096) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906480301) (lf 7969660049559096819724) (lf 15906480301) (lf 15906480301))) (node (node (lf 1450129) (lf 109960223162440) (lf 1450129) (lf 1450129)) (node (lf 4362477615) (lf 8265060173910305767468) (lf 4362477615) (lf 4362477615)) (node (lf 1695943) (lf 1053967664244621396) (lf 1695943) (lf 1695943)) (node (lf 2105581) (lf 7969885229540465754124) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 8633850931400998748188) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 5772050484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698561690) (lf 1103509465343000646) (lf 14698561690) (lf 14698561690)) (node (lf 3195163) (lf 7969714098252183502870) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3277151) (lf 8560145022098342395936) (lf 1597575)) (node (lf 2885984291) (lf 15033172020) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8265042167208377647162) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 7010528434717234380808) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479093893) (lf 12214951990) (lf 7305793455477668479024) (lf 112710479093893)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 981894675970048072) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944113) (lf 6125012663782550487052) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 9328836692) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 8486484153190006341676) (lf 3557187619) (lf 3557187619)) (node (lf 123159128375440) (lf 9150593986731289870426) (lf 123159128375440) (lf 123159128375440)) (node (lf 2105537) (lf 6272586620770541846548) (lf 2105537) (lf 2105537))) (node (node (lf 8043618172539877081226) (lf 8043600157037493141532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 1117012562409111604) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 630578720930889736) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7305703369191469744150) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 7010555471708161441828) (lf 4630683653)) (node (lf 29140078338053) (lf 112162668904506) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571876035) (lf 8486529196882861523002) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835916005) (lf 101164197330952) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 108863999950918) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 1008900880973856812) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 112155958083660) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 6125057699778824273932) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1117012563415990362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 864793387331960884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972254741) (lf 1103490769484300296) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7305658332095684329492) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 8265042150715703230492) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 864791189650931766) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 6051207670890045292552) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 891795195900248086) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122439) (lf 3375481) (lf 855785095410728998) (lf 1122439)) (node (lf 10847144912192639614982) (lf 128655746220096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 105558888316992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 7969903241739952013320) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187857) (lf 9328836660) (lf 8560181070686570725444) (lf 1187857)) (node (lf 7449468971) (lf 7527136367765052981292) (lf 7449468971) (lf 7449468971)) (node (lf 15906480331) (lf 119852807929940) (lf 15906480331) (lf 15906480331)) (node (lf 2023655) (lf 7231916387398939181068) (lf 2023655) (lf 2023655))) (node (node (lf 12416458901) (lf 119857237147676) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322647) (lf 918844280247222324) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 1103469879971020826) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 8560181044298291658772) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1035913683047972892) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 8265060179407863906358) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 828753601236353050) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 7305658338692754096160) (lf 286739)) (node (lf 10805813393) (lf 123156845821996) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933327044768) (lf 8634085132875273601078) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777063) (lf 7453223270889304653832) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 918820095219302428) (lf 8560081977201117233194) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 15301640276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 8043699260418551283784) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 5682272791614206427148) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 1026930675263766600) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 94563772039212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1008926169741606998) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 8560262104693537964044) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897410068490) (lf 918820090991247388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 126450682986548) (lf 103916399583387) (lf 103916399583387)) (node (lf 794715) (lf 5682227753418909384712) (lf 794715) (lf 794715)) (node (lf 3326235) (lf 6493992586751244533782) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7453376406470775062560) (lf 1335443)) (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8412634134196832010298) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 7010555456314998652936) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 13422911560) (lf 891809489551409200) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 1117002666804428872) (lf 13490495625) (lf 13490495625)) (node (lf 24696913968) (lf 7010456379322219577356) (lf 24696913968) (lf 24696913968))) (node (node (lf 46732801122309) (lf 126450682986507) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 8634085127377715462188) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8634103170363527299168) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 7305604288900155785236) (lf 3162371) (lf 3162371))) (node (node (lf 2214830107) (lf 837755298235498524) (lf 2214830107) (lf 2214830107)) (node (lf 864795044787617948) (lf 1117015860944044084) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393488019486) (lf 5903624711100845686792) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162411) (lf 882806692101259286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 882806693040783396) (lf 13221568645)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 900825484362317888) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 7305766411889671651336) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433745) (lf 94567060373548) (lf 1044946176573243466) (lf 1433745)) (node (lf 8707709976289488486564) (lf 7084369473998944649260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314784459) (lf 1035940071327039564) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040053) (lf 8560027917512914272268) (lf 2040053) (lf 2040053))) (node (node (lf 819742003734659206) (lf 1035953265466703883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1035930175722176564) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1103509461182251016) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 8560081965106489327636) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228692) (lf 9150485866255372320796) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953575599) (lf 8412580088802280210486) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 7010438362724686807048) (lf 15772459235) (lf 15772459235)) (node (lf 3522869) (lf 6051252716781923729434) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3473785) (lf 972878685722574886) (lf 1122313)) (node (lf 127005875298467) (lf 13422477384) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 1053947873035190336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 5534689831825006821388) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 100064618512438) (lf 7969903275824812474438) (lf 2214731785)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 15906480325) (lf 128649974693972) (lf 15906480325) (lf 15906480325)) (node (lf 1693419988264484952) (lf 855785093665898508) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14564139157) (lf 128653330300956) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925142) (lf 1008916274136809524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 1103500666699710496) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 5903651740395191353366) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1008892084881113116) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 981884780365381686) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474179749) (lf 6051252706886319079432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 7305676349792728727578) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 828759099197227040) (lf 1106053)) (node (lf 123705863938193) (lf 136350985551916) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7010510420318724866056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 981870490002604060) (lf 882806693846089776) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 14630469718) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098123534344) (lf 9150503904843137646664) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943847) (lf 6493929530858903093260) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013707411) (lf 112159246417996) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 1035922479140995116) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101173961) (lf 1117012562409111638) (lf 15101173961) (lf 15101173961)) (node (lf 16577847487) (lf 6051207677487115059220) (lf 16577847487) (lf 16577847487))) (node (node (lf 120407060603027) (lf 1008892084880834588) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 123151745466420) (lf 102816351084699) (lf 102816351084699)) (node (lf 794709) (lf 6272523563778688778248) (lf 794709) (lf 794709)) (node (lf 3277089) (lf 6494001593950499291158) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3408231) (lf 6272640672762163413028) (lf 872488965)) (node (lf 11476983971) (lf 12214517814) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 981886979388637242) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 7969786148149640167432) (lf 8121032807) (lf 8121032807))) (node (node (lf 253969) (lf 1138772) (lf 972881985465417790) (lf 253969)) (node (lf 130304007577771) (lf 128658296356966) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012041) (lf 9150566955237920948296) (lf 15638012041) (lf 15638012041)) (node (lf 1666396739890462770) (lf 6125039685380314759180) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312389) (lf 123154362794070) (lf 10537312389) (lf 10537312389)) (node (lf 837769598262853778) (lf 9150638997438796218412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7010483405318030360596) (lf 3227907) (lf 3227907))) (node (node (lf 2214830101) (lf 7527136358968959959068) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 1053968763756265524) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288929) (lf 7010429355525432049672) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 1044936278686892054) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 8560172045895129923620) (lf 11074183301)) (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080077512) (lf 7453367386077380771848) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695883) (lf 981879285827190828) (lf 127555697705054) (lf 1695883)) (node (lf 8707709976289488437388) (lf 8043600165833586163756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478226456714) (lf 8265123241897275113548) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147479) (lf 7305658327697637818380) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 1117021359777448042) (lf 14563860629) (lf 14563860629)) (node (lf 101717107859607) (lf 105558753935412) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1103500665357533196) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 7305766418486741418004) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 8265060165114212745244) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 900819986804178998) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989884648439812) (lf 3416479) (lf 7305793449980110340134) (lf 1188989884648439812)) (node (lf 1035927981061849222) (lf 126457259802696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 8265123235300205346880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458493610) (lf 6124985642184786214924) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715085) (lf 918836587893719098) (lf 1044943972181196870) (lf 10805715085)) (node (lf 11745452199) (lf 900814489111822380) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 1035947767908483156) (lf 1695823) (lf 1695823)) (node (lf 141303956300009) (lf 101164465766412) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139145) (lf 6862963500321660567580) (lf 14564139145) (lf 14564139145)) (node (lf 12953526455) (lf 112155823800372) (lf 12953526455) (lf 12953526455)) (node (lf 136354476007624) (lf 1103489672657010736) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277077) (lf 7305604289999667413014) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 8486511165991677591580) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744801) (lf 1053942375477051446) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003074083391570215076) (lf 828750301493461000) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 1044936278955327514) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 6272631663363885400096) (lf 155653)) (node (lf 10625756950164884652048) (lf 102266124582956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197695665) (lf 1116992771199778870) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 720650713478463496) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 221195) (lf 126452897726475) (lf 891803991993270310) (lf 221195)) (node (lf 58826892337187) (lf 119860458373196) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166964805) (lf 8634085138372831739968) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 7231790286609372577804) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187977) (lf 105562176667712) (lf 1044953867785846872) (lf 1187977)) (node (lf 16040583343) (lf 9150485875051465343020) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1053965465221333076) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 7305793435686459179020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320429704) (lf 8264916049926136627228) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1531963) (lf 1035940071326974004) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1103500669115629636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3162463) (lf 101165807943712) (lf 1138823)) (node (lf 8265006124671624773776) (lf 688180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 8486367067296275890234) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 8560036922513145774088) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 11543863340) (lf 1044936280431722544) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 125358956118106) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270279) (lf 1035937872303784008) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 675616916227932172) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1035940071326973963) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1026915279752052780) (lf 1466419) (lf 1466419)) (node (lf 1008919579920498832) (lf 1117021358502264918) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16510730430) (lf 7969669061156398088212) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043492070650799079562) (lf 7527091322972686172188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 1026940568519524404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 630813) (lf 7305541231908302716936) (lf 630813) (lf 630813)) (node (lf 3260709) (lf 8560036930209727168534) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 7305676355290286866468) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 128655075131446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 8412697184591615311930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 882806691161735176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 15301959780) (lf 1044942878038360132) (lf 385055)) (node (lf 97318390243469) (lf 94563637559340) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 9150611991234194735176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 7231844329804901122060) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 136348502523990) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 1103478674856214536) (lf 5704933397) (lf 5704933397)) (node (lf 3318163) (lf 738671709057744916) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 900805693018800156) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 8264979114614571089974) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 8559955857719852957704) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 8560172038198548529174) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3424627) (lf 7305703377987562766374) (lf 188423)) (node (lf 30239724199971) (lf 123158187999296) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 8412634137495366893632) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545428901930) (lf 7969885227341442498568) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 9060384820) (lf 8560262132181328658494) (lf 1695903)) (node (lf 7449485359) (lf 8043618180232095678508) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 8412724216084984234060) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 7453250294686092181516) (lf 2040055) (lf 2040055))) (node (node (lf 14563860617) (lf 109961632350236) (lf 14563860617) (lf 14563860617)) (node (lf 100617327796375) (lf 1035933474257109044) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 1103489670912180246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 7453376399873705295892) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 981870486714220572) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 918834385179476022) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731139018789) (lf 828747002958528520) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 6493992588950267789338) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 6494001599448057430048) (lf 155659)) (node (lf 106113677910173) (lf 11543412780) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545776) (lf 9150566945342316298294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608643271) (lf 6493992579054663139336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 774704907143184412) (lf 1044926379995152422) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 704596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 9150639008433912496192) (lf 48933166964745) (lf 48933166964745)) (node (lf 1067481769849749676) (lf 666609716973174796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 109960223178824) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 8412634126500250615852) (lf 4362477613) (lf 4362477613)) (node (lf 1958095) (lf 1117018059967332436) (lf 1958095) (lf 1958095)) (node (lf 2105533) (lf 891789698342109196) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 119852807913524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698496154) (lf 1103509466550960216) (lf 14698496154) (lf 14698496154)) (node (lf 3244315) (lf 720658410059857942) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7305793446681575456800) (lf 1204363)) (node (lf 3422855203) (lf 15301640244) (lf 3422855203) (lf 3422855203)) (node (lf 15235342531) (lf 9150485882748046737466) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 7305676339897124077576) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552835717) (lf 12483387450) (lf 7969876242132420296752) (lf 112711552835717)) (node (lf 26941055131685) (lf 125359358771296) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1008916274136924232) (lf 128106595147913) (lf 128106595147913)) (node (lf 24696963176) (lf 6272586616372495335436) (lf 24696963176) (lf 24696963176))) (node (node (lf 29139004465171) (lf 119856096297044) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 8634058105779951190060) (lf 3557187603) (lf 3557187603)) (node (lf 123158994157712) (lf 9150612001129799385178) (lf 123158994157712) (lf 123158994157712)) (node (lf 17249018081) (lf 828747003763834900) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1026943867054456884) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 8559919828922833928200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 7969786155846221561878) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3260783) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 55528894341157) (lf 12482936890) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 9150639005135377612858) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 1044936277747367944) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187979) (lf 16644137080) (lf 1044943977549987910) (lf 1187979)) (node (lf 103915460010125) (lf 1026915279751774252) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509478091) (lf 981896874993287244) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 6272631652368769122316) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 1117012563684425818) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 918836583665713204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704818709) (lf 1103492968507588616) (lf 5704818709) (lf 5704818709)) (node (lf 3547567) (lf 7969741118750436147220) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 8412616103305648078876) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405471) (lf 864791189785149494) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181459523) (lf 6124994647185017716744) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 8560181045397803286550) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3408249) (lf 882806693175001126) (lf 1237127)) (node (lf 10847144912193109417990) (lf 136352327729216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 981890277923520576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 972852292611670024) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1140957193) (lf 128651921014836) (lf 972885277960503364) (lf 1140957193)) (node (lf 4228243495) (lf 864785692092792876) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 123151745466452) (lf 13758980237) (lf 13758980237)) (node (lf 2023607) (lf 7305703363693911605260) (lf 2023607) (lf 2023607))) (node (node (lf 14563942549) (lf 123155772080156) (lf 14563942549) (lf 14563942549)) (node (lf 135801968320663) (lf 109956800512052) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 1103490770692259866) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 909808494898135060) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1053928081825890332) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 8412634131997808754742) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603338648727093284) (lf 7453178234893030866952) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408193) (lf 7305658335394219212826) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3293515) (lf 8560036935707285307424) (lf 548883)) (node (lf 12953329821) (lf 125355869110316) (lf 12953329821) (lf 12953329821)) (node (lf 9445602263833815416992) (lf 9150593966940080570422) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805324288199) (lf 6272640657369000624136) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42333143932933) (lf 85770967351324) (lf 891813892698193962) (lf 42333143932933)) (node (lf 102816082665643) (lf 15435874388) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 5903633720499123699724) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 1026930675532202056) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 981879282807242796) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893214409) (lf 1026940568519524438) (lf 13893214409) (lf 13893214409)) (node (lf 140753864851644) (lf 8781695091172493295628) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 102815008792731) (lf 85767544537116) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 128649974677556) (lf 105015911276715) (lf 105015911276715)) (node (lf 745557) (lf 5903588682303826657288) (lf 745557) (lf 745557)) (node (lf 3178785) (lf 7305649325995941199894) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3424613) (lf 8560181050895361425440) (lf 1597587)) (node (lf 11476967587) (lf 109963377180726) (lf 11476967587) (lf 11476967587)) (node (lf 42336097181763) (lf 8633995063081749282874) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908841) (lf 7231916385199915925512) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 13691314252) (lf 8781541988576371720240) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 126459138850916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128106595131529) (lf 8265123239698251857992) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 7231817308207136849932) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 136348502523988) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 9150612004428334268512) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 693635712783958036) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 8043618171436002656284) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1035953265466703924) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 6124985639985762959368) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 891813891356016662) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 891813892295540772) (lf 10000375941)) (node (lf 125905692565637) (lf 125356808634426) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649893058) (lf 8265042170506912530496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136355080093924) (lf 7453340364479616499720) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 94567328809004) (lf 118759604600920) (lf 1695889)) (node (lf 8707655931444491223180) (lf 7527091331768779194412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 1053954470104957004) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 6272640659568023879692) (lf 2007269) (lf 2007269))) (node (node (lf 10805764245) (lf 1053968763756265483) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957911) (lf 1116994970222805044) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1103463281961631756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 891813891221798932) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413228684) (lf 918820091528314908) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 8486367065097252634678) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 6125039693076896153626) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 101166210596902) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 119860189937736) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520195) (lf 1116998268757901376) (lf 127007083520195) (lf 127007083520195)) (node (lf 129207851638955) (lf 5682263784414951669772) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 100064886947894) (lf 8560199086184591867974) (lf 3288473609)) (node (lf 11879702695) (lf 8486367059599694495788) (lf 11879702695) (lf 11879702695)) (node (lf 13758931085) (lf 136347495612500) (lf 13758931085) (lf 13758931085)) (node (lf 206716307161192) (lf 882806691430170636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416458889) (lf 136349911810076) (lf 12416458889) (lf 12416458889)) (node (lf 9076626847213796245654) (lf 1026930672914726964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1103500666968145956) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 6272586621870053474326) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 8265123215508996046876) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1008906378532257846) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229124) (lf 6125039683181291503624) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 828759098794573850) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 7231916398394055458848) (lf 1138821)) (node (lf 123708011454621) (lf 12214255668) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570601027) (lf 7527136375461634375738) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526567) (lf 7231871349203642138632) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555403) (lf 891813893100847152) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 15033172054) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512069) (lf 109956934828104) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994831) (lf 7231799293808627335180) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 112159514853452) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1053936877918912556) (lf 97318457409680) (lf 97318457409680)) (node (lf 13758963857) (lf 1026943867054456918) (lf 13758963857) (lf 13758963857)) (node (lf 17181884654) (lf 6124994653782087483412) (lf 17181884654) (lf 17181884654))) (node (node (lf 120409073885339) (lf 1026906483658752028) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221098) (lf 125351037157428) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 794701) (lf 6493884492663606050824) (lf 794701) (lf 794701)) (node (lf 3326241) (lf 828753600967917590) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 6494001601647080685604) (lf 1409359877)) (node (lf 12013854883) (lf 119858981978166) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1008908577555513402) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 792708307516522504) (lf 7047274569) (lf 7047274569))) (node (node (lf 385041) (lf 1106006) (lf 1044939579503476798) (lf 385041)) (node (lf 103915460059301) (lf 136354877866086) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 8412724213885960978504) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2023669) (lf 6272613637970259607564) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 123154631229526) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347856932) (lf 900819985864507444) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7231844334202947633172) (lf 3252619) (lf 3252619))) (node (node (lf 2214830093) (lf 864776895999770652) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 1117021358502264884) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821465) (lf 7231790284410349322248) (lf 17248821465) (lf 17248821465)) (node (lf 3391789) (lf 855766398881218582) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 972867685774458916) (lf 13221666949)) (node (lf 125355399856260) (lf 109964048269376) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026932878448541828) (lf 918839882737614912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 7969876220142187741192) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 1008900883859898412) (lf 1071984267011932264) (lf 1302663)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 8412697194487219961932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 7453232280287582666764) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764233) (lf 94568469331996) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669479) (lf 105558888153140) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1103509461450686476) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 8265042165009354391606) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 675614717204676616) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7231844337501482516506) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188989885118226438) (lf 3383707) (lf 7969876236634862157862) (lf 1188989885118226438)) (node (lf 1035927981531652230) (lf 128656283091016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035937878814244998) (lf 8412697187890150195264) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062978719843958954) (lf 6272559594774731063308) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456909) (lf 102263910203450) (lf 1071965570348073030) (lf 11879456909)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 1053962166686400596) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185305) (lf 1044936278015803404) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 828750302433935496) (lf 7379472334386467536924) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 112155958018100) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 134703463465030) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 693636812295585814) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 1116992771199762486) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 7010483398720960593928) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 7305793443383040573466) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 6493992592248802672672) (lf 286725)) (node (lf 10625756967207516225552) (lf 105564659515436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197695649) (lf 8265123229802647207990) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 8560009900915381501960) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 136348770959367) (lf 8560181054193896308774) (lf 352267)) (node (lf 58827831877675) (lf 123158993305676) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 9150593972437638709312) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 7305577262904345001996) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 1116998270033264704) (lf 1071984262045827166) (lf 11879587985)) (node (lf 1450033) (lf 918828887621337132) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1117015860944044116) (lf 7449862223) (lf 7449862223)) (node (lf 9187586568371679461560) (lf 8560172032700990390284) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320413320) (lf 8412490002516081475612) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638576050203) (lf 1053954470104891444) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1103509465208782916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7231844335302459260950) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3211615) (lf 1044936279357980704) (lf 1204359)) (node (lf 1335331) (lf 704564) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 7527172404258653405242) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 1138740) (lf 1071957878195994672) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 126458467762266) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15638012103) (lf 1053952271081701448) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 8559964867118130970636) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1053954472319729740) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8265123224305089069100) (lf 3691421747) (lf 3691421747)) (node (lf 113263389507728) (lf 8412724223781565628506) (lf 113263389507728) (lf 113263389507728)) (node (lf 2105593) (lf 8559964871516177481748) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539944263818) (lf 819740899725983772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 1035947767908483124) (lf 12953559227) (lf 12953559227)) (node (lf 12839366270349736509468) (lf 7453115184498247565320) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162407) (lf 828759098526138390) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 8560054952304818077732) (lf 4630618117)) (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8412724206189379584058) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121032777) (lf 891813890416492552) (lf 8121032777) (lf 8121032777))) (node (node (lf 647199) (lf 15436177510) (lf 909835988728627270) (lf 647199)) (node (lf 130304007577765) (lf 94563771777068) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291233317385855918090) (lf 9150620998433449492552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 7305631306099873546252) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 1026940571136852058) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 1053942375476805684) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385285) (lf 134702523547656) (lf 5973385285) (lf 5973385285)) (node (lf 3326211) (lf 6494001592850987663380) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 900805693153017884) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732412989545260630046) (lf 8412553067204515938358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 5682272789415183171592) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7453376400973216923670) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3473779) (lf 8560081975002093977638) (lf 319495)) (node (lf 10846928735012479320070) (lf 125357211287616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 8486421113790339317824) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630361895557480490) (lf 891787499318853640) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 9328820276) (lf 7969885260326791331908) (lf 1695919)) (node (lf 3154468903) (lf 8264979109117012951084) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 8634085144969901506636) (lf 5167996941) (lf 5167996941)) (node (lf 16712130791) (lf 8560054939110678544396) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139159) (lf 112160655638556) (lf 14564139159) (lf 14564139159)) (node (lf 105015642742935) (lf 1053947873035026484) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1103490770423824406) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 7969885233938512265236) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 1008892084881096732) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 918834385313693750) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 7010456377123196321800) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 7305649328194964455450) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 828753601639006240) (lf 286731)) (node (lf 123705863954589) (lf 11543429164) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545760) (lf 8412724203990356328502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608643239) (lf 828752500516749320) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 819740903416971292) (lf 1071947978162028582) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 14630469716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 918844280784126024) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 981894678989979720) (lf 1543675923) (lf 1543675923)) (node (lf 3288702993) (lf 8486421102795223040044) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 1117019159478976596) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 8560181039900245147660) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 837755296490618908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 123151745450036) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410617757850) (lf 5460866824533992112136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 8560009908611962896406) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3342687) (lf 882793494203629600) (lf 1335435)) (node (lf 6644080675) (lf 15435874356) (lf 6644080675) (lf 6644080675)) (node (lf 14161633475) (lf 918836584202731578) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 7453250292487068925960) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552966797) (lf 12886040640) (lf 882802290296651824) (lf 112711552966797)) (node (lf 26941055131661) (lf 126458870415456) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 1026930672914841672) (lf 14564270277) (lf 14564270277)) (node (lf 202317522337840) (lf 6493947545257412608012) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 46732801122323) (lf 123154631229524) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 9150639022727563657306) (lf 5839167571) (lf 5839167571)) (node (lf 17249018049) (lf 7010456383720266088468) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236565) (lf 8412535038512355262492) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1035951066443415604) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393756520478) (lf 5534689829625983565832) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3309863) (lf 8560081966206000955414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 55528894275589) (lf 12482953274) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 1071957875511640072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 94567328546860) (lf 1071965575314260038) (lf 1187975)) (node (lf 130303739076749) (lf 1035922479140732972) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410282221763) (lf 1008918473160163404) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 6493992581253686394892) (lf 1728691) (lf 1728691))) (node (node (lf 12282224791) (lf 1035951066443415563) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 102260219002932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 1103500665089097736) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 828759098391920660) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 8486403079600620503068) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 8043645207327418089526) (lf 12953575611) (lf 12953575611)) (node (lf 7181459491) (lf 6493929528659879837704) (lf 7181459491) (lf 7181459491)) (node (lf 3424565) (lf 8560262110191096102934) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3424633) (lf 891813892429758502) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 112163608428616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1008911876090396736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411962059) (lf 8560262102494514708488) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 128652189450292) (lf 8560262135479863541828) (lf 2214731789)) (node (lf 7449468967) (lf 864785692227010604) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 125351037157460) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 792710506539778060) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 125354795368476) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 109956934729780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 1103489671583268896) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 972858889681436692) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1116978477548601372) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 8486421108292781178934) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307766132933) (lf 7969687068957837836296) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 6494019610548032061466) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 7305676353091263610912) (lf 548899)) (node (lf 15100813469) (lf 126455380754476) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 6494001586253917896712) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 85771235786780) (lf 1044936280029069354) (lf 42334217805837)) (node (lf 129204361732267) (lf 15704342612) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745161) (lf 8412634141893413404744) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076833839) (lf 6124994649384040972300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 1035937872303685639) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1008900880974118956) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101190349) (lf 1035947767908483158) (lf 15101190349) (lf 15101190349)) (node (lf 17249001711) (lf 5682272796012252938260) (lf 17249001711) (lf 17249001711))) (node (node (lf 120407194837147) (lf 85767678754844) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 136347495596084) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 6051162634893771505672) (lf 745549) (lf 745549)) (node (lf 3211553) (lf 7969732112650693017622) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3457381) (lf 8560262115688654241824) (lf 1597603)) (node (lf 12013838499) (lf 112162400469046) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 9150503897146556252218) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047274597) (lf 7305703361494888349704) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980976582794) (lf 13691347020) (lf 972874282844225584) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 128658162139236) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 8412697192288196706376) (lf 15638143177) (lf 15638143177)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899))) (node (node (lf 10182981059645083369476) (lf 136348770959444) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 8486529189186280128556) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 9150639026026098540640) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 6272613642368306118676) (lf 3195139) (lf 3195139))) (node (node (lf 1946378261) (lf 8264979100320919928860) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244535) (lf 1053967664244621364) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 909828289865531414) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 1044936279626416164) (lf 11074117765)) (node (lf 94569074278532) (lf 126456320278586) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 8412616123096857378880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108541542600) (lf 855758702299824136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302667) (lf 94567060389932) (lf 1044953873154637912) (lf 1302667)) (node (lf 8707709976289488486540) (lf 819749695819005996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 1117004865827668044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 1117019159478976523) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 900825483422728244) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 1103466580496564236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 972878684514615316) (lf 3260681) (lf 3260681))) (node (node (lf 846763051944411276) (lf 918820091662532636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911309487) (lf 7527172402059630149686) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 6272613645666841002010) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 1044936279760633894) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 123158724870216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007486189767) (lf 1008911876090413120) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458690250) (lf 5903624713299868942348) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288604689) (lf 1008906381418037302) (lf 972886377472131142) (lf 3288604689)) (node (lf 12819243183) (lf 8633941012189639344172) (lf 12819243183) (lf 12819243183)) (node (lf 15906480269) (lf 1008926169741606996) (lf 15906480269) (lf 15906480269)) (node (lf 206716307161176) (lf 891813890684928012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563942537) (lf 774704901304713244) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651826838) (lf 1053952271081603124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 134702523793446) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 8412697168098940895260) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 1026920777310175286) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074085041039229092) (lf 6272613635771236352008) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 891813891624452122) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 7305703374689027883040) (lf 1204357)) (node (lf 15100813457) (lf 12885426228) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 864793388674187322) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 7305658325498614562824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136398098442) (lf 1053928084040663068) (lf 909828291610361904) (lf 81000834017453136398098442)) (node (lf 129205167022243) (lf 15301640278) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 981894675970031688) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411994799) (lf 7305586270103599759372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 112159246434380) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1116987273641623596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101173905) (lf 1035951066443415638) (lf 15101173905) (lf 15101173905)) (node (lf 140753999085758) (lf 6493929535256949604372) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 120409073901723) (lf 1035913683047710748) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 126450683002932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 794653) (lf 828739306377019400) (lf 794653) (lf 794653)) (node (lf 3178789) (lf 7231871356900223533078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 828753601907441700) (lf 2483101701)) (node (lf 15235080355) (lf 123157516910646) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 1026922976333430842) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 8560081958509419560968) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 14630838362) (lf 891820490707484740) (lf 647185)) (node (lf 95119232770189) (lf 136355146301546) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 8634085142770878251080) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 125353386082390) (lf 1237015) (lf 1237015)) (node (lf 169328347856916) (lf 100061195714612) (lf 169328347856916) (lf 169328347856916)) (node (lf 119860928987282) (lf 1103464381204840456) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260675) (lf 7305631310497920057364) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 8043645193033766928412) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148511) (lf 7084387493895012302902) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272225) (lf 7305577260705321746440) (lf 15101272225) (lf 15101272225)) (node (lf 3440941) (lf 7305793441184017317910) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 828755801064947750) (lf 13221798021)) (node (lf 1026915284114751620) (lf 12885590080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878649892996) (lf 918839882871832640) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61030076604459) (lf 882780300064096264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 1026915282100977708) (lf 7305793463174249873470) (lf 1433735)) (node (lf 3288719403) (lf 8412535047308448284716) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 8486484170782192386124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 747674510265991180) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458903) (lf 10469408796) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669463) (lf 981890277923356724) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 1103466581033435156) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7969876226739257507860) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 8486421093999130017820) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 8412616117599299239990) (lf 12819325087) (lf 12819325087)) (node (lf 15772442819) (lf 8559964864919107715080) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 7305631313796454940698) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900799099506311300) (lf 112159246352395) (lf 882796792738512934) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177416278150) (lf 8634058116775067467840) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071985919098699946) (lf 6493920523659648335884) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187981) (lf 1035930175722176523) (lf 8781695123058330501190) (lf 1187981)) (node (lf 16040452267) (lf 8043681230626878980140) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 1117012562409111636) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 1071957875780075532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972865490509791368) (lf 7527046286976412385308) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711622839) (lf 981896874993221684) (lf 16711622839) (lf 16711622839)) (node (lf 6107586635) (lf 134704671424600) (lf 6107586635) (lf 6107586635)) (node (lf 3211543) (lf 6051252714582900473878) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 8634103132980131954716) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557171361) (lf 981884780365398070) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7453376403172240179226) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 7010501426313609642016) (lf 548869)) (node (lf 10625756967207516209168) (lf 109962706092076) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197630113) (lf 8412697182392592056374) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798918) (lf 6125057697579801018376) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 10469212171) (lf 972868785286086694) (lf 614411)) (node (lf 58827831894059) (lf 125358016593996) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 8634103152771341254720) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 7453151215494289850380) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319057) (lf 918844284206678088) (lf 1319057) (lf 1319057)) (node (lf 3288719405) (lf 8043699245025388494892) (lf 3288719405) (lf 3288719405)) (node (lf 1695947) (lf 1035953265466703956) (lf 1695947) (lf 1695947)) (node (lf 2105589) (lf 7453376395475658784780) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1117004865827602484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698561738) (lf 1103500669249847366) (lf 14698561738) (lf 14698561738)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3244383) (lf 7305766425083811184672) (lf 1335431)) (node (lf 2617548835) (lf 14630469684) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 900822185693216826) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 828755799051681800) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293049477) (lf 12214255627) (lf 8560145030894435418160) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 128657491050586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 1117002666804412488) (lf 13490512009) (lf 13490512009)) (node (lf 1076488969238724782) (lf 6051225687487578062860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 9060401236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8412697176895033917484) (lf 3959857203) (lf 3959857203)) (node (lf 123159128408208) (lf 8634085152666482901082) (lf 123159128408208) (lf 123159128408208)) (node (lf 2105569) (lf 6125012668180596998164) (lf 2105569) (lf 2105569))) (node (node (lf 8043618171440365453450) (lf 819740899860201500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 1053962166686400564) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 7969624018563054534664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7231916392896497319958) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 828759099465662500) (lf 2483200005)) (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943860034904068) (lf 9150593969139103825978) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282196222757368004680) (lf 972878683709308936) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 647215) (lf 15704612970) (lf 972886383511928902) (lf 647215)) (node (lf 103915728511117) (lf 981879282806980652) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385788735498) (lf 9150639012831959007304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 720652912501719052) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965446) (lf 1035947767908483083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385237) (lf 1103489669972656136) (lf 5973385237) (lf 5973385237)) (node (lf 3449251) (lf 828753600833699860) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 8043681221830785957916) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405495) (lf 7527136373262611120182) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 5903633718300100444168) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7969885235038023893014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3252619) (lf 8781442903887011250214) (lf 581639)) (node (lf 10847144907794593103878) (lf 126456722931776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8633995066380284166208) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245323) (lf 8560181037701221892104) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7600842271574581133446) (lf 9060401204) (lf 891820484667686980) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8633913990591875072044) (lf 4228243499) (lf 4228243499)) (node (lf 13758980293) (lf 9150593979034708475980) (lf 13758980293) (lf 13758980293)) (node (lf 16712130743) (lf 828759097855049740) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747849) (lf 10469670940) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 1116998268757737524) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 1103500666028621846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 891794096388620308) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1026906483659014172) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 8043699250522946633782) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 7231817306008113594376) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 7231871362397781671968) (lf 548875)) (node (lf 15100813471) (lf 119858310889516) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933595480224) (lf 8486511180285328752694) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777095) (lf 7305649318299359805448) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 918820094950866972) (lf 828759099868315690) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 15033172052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745221) (lf 918844280918343752) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960551) (lf 8781316788803793485836) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812111379) (lf 1008916276754251848) (lf 1812111379) (lf 1812111379)) (node (lf 4362477585) (lf 9150503889449974857772) (lf 4362477585) (lf 4362477585)) (node (lf 16040714443) (lf 1117021358502264916) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 972854491634925580) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 900805692213329948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 125351037141044) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410617757850) (lf 5534653800828964536328) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 6272631657866327261206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3375461) (lf 8560172043696106668064) (lf 1597579)) (node (lf 2886000675) (lf 16643981364) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 8043699252721969889338) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 828759097586614280) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 13422878792) (lf 7969885249331675054128) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 128657893703776) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 1053952271081717832) (lf 15638012101) (lf 15638012101)) (node (lf 24696963120) (lf 828747003226963980) (lf 24696963120) (lf 24696963120))) (node (node (lf 46732801187861) (lf 125353386082388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 8412724198492798189612) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 7231817312605183361044) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236557) (lf 7527109337371195686940) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 1053965465221333044) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 5682263782215928414216) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 8781442895090918227990) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 8560081973902582349860) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 119859250413626) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 900825484228100160) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 7231979435594699227144) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302673) (lf 819749699509993516) (lf 972888582535184458) (lf 1302673)) (node (lf 6936768500368374268044) (lf 1116987273641361452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206375243971) (lf 1026932871938080844) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108019663920054450) (lf 7010501415318493364236) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985488019) (lf 1117015862219309152) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 1008908577555300404) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 134699301978120) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 7305703368091958116372) (lf 3178761) (lf 3178761))) (node (node (lf 720662262378037388) (lf 8633977032190565351452) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 15504023779) (lf 828744803935240200) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 1044917583902130198) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3449251) (lf 909828290939273254) (lf 1630343)) (node (lf 127005338427555) (lf 13422461000) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1026926274868314176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 1044909887320735752) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 136348770959412) (lf 1044942872669569092) (lf 3288473613)) (node (lf 7449600047) (lf 8043645201829859950636) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 126450683002964) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 14563844233) (lf 126454307012636) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925158) (lf 981894675969933364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987481672) (lf 1103490771094913056) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293455) (lf 1044916484390502420) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 981870486714236956) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421881) (lf 100061330178102) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307766132901) (lf 8559982879317617229832) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 7010528444612839030810) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 8560054950105794822176) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 128654404042796) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 8634103147273783115830) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 828753600028393480) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 85770967367708) (lf 7969885246033140170794) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 16643981396) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532535098123534404) (lf 8486421118188385828936) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13503516619794991923246) (lf 6272568601973985820684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1026915279752036396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101190345) (lf 1053962166686400598) (lf 15101190345) (lf 15101190345)) (node (lf 17249001663) (lf 5903633724897170210836) (lf 17249001663) (lf 17249001663))) (node (node (lf 102814874558611) (lf 981870486713958428) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 119852807929908) (lf 105015911211163) (lf 105015911211163)) (node (lf 745501) (lf 6124949611188743929864) (lf 745501) (lf 745501)) (node (lf 3244321) (lf 738672808569372694) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 8781695102167609573408) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 12214501430) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 102260353433658) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 7453277314084833198088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 1106004) (lf 8560262124484747264048) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270217) (lf 8634058121173113978952) (lf 14564270217) (lf 14564270217)) (node (lf 811059) (lf 8559982881516640485388) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 119855827861590) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 8634112148975479734316) (lf 12550824083) (lf 12550824083)) (node (lf 102157552558725185994768402) (lf 9150621013826612281444) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3219847) (lf 828750302298767380) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 1117018059967332404) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018337) (lf 828743704423596040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 972878684648833046) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 7305766427282834440228) (lf 13221601413)) (node (lf 125355869642914) (lf 128655343566906) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412634141899923931268) (lf 8486403099391829803072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 7305793433487435923464) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 94567328825388) (lf 1071975470918910040) (lf 1433739)) (node (lf 8707709974640019669132) (lf 819749695953223724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 1008918473160179788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 7231871351402665394188) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 1117019160754192486) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091735) (lf 918839882200645684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1044936278552674324) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413179532) (lf 8043699236229295472668) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911309471) (lf 900819986669961270) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 7453160220494521352200) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 828750302701420570) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 125357748158536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927851487757353094) (lf 1026926274868330560) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458690218) (lf 6051198665889813790732) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 8560262136579375169606) (lf 9731940489)) (node (lf 16040468655) (lf 7527172396562072010796) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 1026940568519524436) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307046488) (lf 972878683977744396) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14564139169) (lf 6715389547731715719196) (lf 14564139169) (lf 14564139169)) (node (lf 9076653868811560468630) (lf 1117002666804314164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1103489671985922086) (lf 16711885001) (lf 16711885001)) (node (lf 3227925) (lf 7231817313704694988822) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 1035927976699134006) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003056068993060733092) (lf 6493974564656153624584) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 101165405290522) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 8560081971703559094304) (lf 1335429)) (node (lf 15101075617) (lf 13422362676) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 8043645209526441345082) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 7453232278088559411208) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017453136196747268) (lf 1116978478555529244) (lf 972878686393663536) (lf 81000834017453136196747268)) (node (lf 6862972516324592599178) (lf 16643981398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595147973) (lf 1008916274136907848) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 7453160222693544607756) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 981896878281670732) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 981879282807259180) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101141137) (lf 1053965465221333078) (lf 15101141137) (lf 15101141137)) (node (lf 17181884606) (lf 7231799298206673846292) (lf 17181884606) (lf 17181884606))) (node (node (lf 120409073868947) (lf 1116978477548339228) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 128649974693940) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 696397) (lf 7010393326728413020168) (lf 696397) (lf 696397)) (node (lf 3195173) (lf 7969741119849947774998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1053944574500307002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032805) (lf 8781442887394336833544) (lf 8121032805) (lf 8121032805))) (node (node (lf 253963) (lf 14630871130) (lf 972885284000301124) (lf 253963)) (node (lf 103915460059277) (lf 900814488306352172) (lf 103915460059277) (lf 103915460059277)) (node (lf 58829979623499) (lf 9150593976835685220424) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 828750301761896460) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 126450683002891) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 981884780365135924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385299) (lf 1103469878763061256) (lf 5973385299) (lf 5973385299)) (node (lf 3285391) (lf 720657310548230164) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 8265006121918684200988) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 837769591886659638) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821409) (lf 7969660047360073564168) (lf 17248821409) (lf 17248821409)) (node (lf 3457325) (lf 7969876227838769135638) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3359091) (lf 828759099599880230) (lf 1105927)) (node (lf 125355869642884) (lf 12885606464) (lf 125355869642884) (lf 125355869642884)) (node (lf 47833655337027) (lf 8043699256020504772672) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098570) (lf 8560172030501967134728) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 882809986878046270) (lf 1695879)) (node (lf 3288719399) (lf 8486322023603420708908) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 8634058123372137234508) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 8560036924712169029644) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942551) (lf 100066027552796) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 1008911876090232884) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 1103489670777962516) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 882786897133862932) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 8486403093894271664182) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 5903651732698609958920) (lf 15772442787) (lf 15772442787)) (node (lf 3162431) (lf 8560009910810986151962) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1138699) (lf 9060384779) (lf 8560172046994641551398) (lf 1138699)) (node (lf 1400875) (lf 13690896460) (lf 1400875) (lf 1400875)) (node (lf 1035941177349128326) (lf 8412724209487914467392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726117) (lf 828743704692031500) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715081) (lf 1116994971498381370) (lf 972888576495386698) (lf 10805715081)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1026943867054456916) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 7305766414088694906892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320429716) (lf 774704903452196892) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 1008918473160097844) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 134705745166440) (lf 6107586587) (lf 6107586587)) (node (lf 3227927) (lf 6125039690877872898070) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293649) (lf 11543150636) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 1008906378532274230) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 7969885237237047148570) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p34794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496e0868140a4b300cc22d525786f20c7a92ac2f30635494e0f880e68f671ecc1485125811a44923b6c069009e01f2064c76d019149460b08376a49f12ac03e5225821214240734987930e026a3bfc2f7063d1de642687788ed7018406480610ed6219c3bf9225028149361f38200a49703f40eb5249868e1cfa923c7fd0e9d217642e87f30fe20fb2922c7890ffd490e03684a50c2e11f2920c4df0a49489e20e9226a36f46dc064519585ca465291fc1090ecd48f63ff880d90ee20323b3c08d05e2039a26cc08f09b101de03080c90ece21d43a78077000a0a8a8dcc0c92372050a400c0c90ece1dac43a88670e9e200403a800708d1137604784dca47701b417980e6a4730d1c8d152378072026a91ac0d3063d488e07984fb244548c691880c8a467261c04b52318ed6477c03b522f8b7a14a23b8c771019148b6154831aa45701840a15229819e038418d52278cba131a912c34304e9488e246873b80c21cea910c76701910a8e151826690c321e443086b8a43f018401e8072a43b477c3e2521b81e20b7c8d1521980c200fc2498074a42f076406780e107860f9418f51a380c2471441587ad04ca004400291a2a38b01843ab8783238946de8db826a8fc721343f1521585520c5a909d1bb0f151cde00b80c90e6e1cd23dcc82b0f711fe643387f8900f1f9c403521187e60c7a3c7c82b0f1d261e4c380c8a41f015415e920d846609523b4c7690191482e8fa83eca4134784100478d84621e32903c06101d6025c03a9205a3be1d7a901c11302810a2e1c2828aa31b01b48c651fd81c247f2900c08505151f2e43c87ca8fb321e43ec51ff80c203c40ee8201028246ec3cb51fd819e0c7a8fdc327230d47e6082831e88ef01bc284841f08ed1d8e3dc882b0ec547de179831ea3eb21b43f651f385e609d28c6c2f3231947c6252852490db21bc436476f8ede03223ebc37908191f0e193833c8f631ec43e183108e9b0fa43a687d6a3df086c20751ed864e0cea8f5c6372241464607c9190a3d31dd443b8750a3cf0c9c1c487d710f621a437951e58a16039a3d2c0f70f49476e19391da8f67032439b87b2a3c721d43d847a990ce1ea28f0c79723bf219c3a9519980ca46628eec063019246e40a451db867645e41c451d990f61f5a8ebd1850de5466601d80728f971f2c19d475d90ee1d72417c6b9233220ba8e4c08500ca08bc8e4828d23ab1e9c8e9c8770f6546de8db87a8a3a3086c20951b580ca47224fdc0c90132261e3b388750eb51e96044804d015d1d0e4c3899d049627ea399c7a50f5a1ccc3a1874f100a46d28e7c76b01911cee06487670ed61ccc39d874f100246d68da8076a39b219c40051cb8f5a20ac40251c9845e099a8e3c41d0aa611c28e2c073000605028e1c04f2289470604791bf8a0e039a8ded1b901911cfe39f80c8a377219c3bf51b98efe46de433876a8e7f1cfc3b647c78e861f1a8dac00708d5464604481c923211dee43a877aa367018c01e80f1236301cc8c9c0c923261d3a3c6c2ff00da0d5413a4781909a1e3239fc73f0f0205028cfd19f0f4946be0f18140a35b21d43d2478990ee1e223fec8750ff91cde43b87688013063c3c4878d0e6e1cfc3b488110192002426051ab8f1a213440851a98f26080a0d2c08b0349469e0678316a34b1e0442687aaa347050403991a18ef6467e43a874ea33b1e548cdc8770ee9466643d885e84bf023412f51978e861eb2422c87910890a8e3d680c90e861dba12fc2fb0545095e12b801f04bd06a604581a8a32b08bc13241a9823a06a28c9c8750ecd464602980aea31f01b417f918d846209d242cc06d05fe08c413b47498e9221628c5c021006a095289ac05122691f5604581a88e971d2c3ea5179a2f21f5a8c4c23b047a1b3a8bad1750fad461e19e918590d6460e43c87ca8e8f21b43a387ed07d1460637386d10e5a0dec381517f846e00da3a6c74d0fd145f61f5834b22f71fa43e9c87b0fa545e643d87c890c7218c35c51778dc61c728bac87b10d1206643d8818a2e70e741cf833505411f3643787cca2e3028c10c81d2a2df090417e82a0a2db0bec14f516b85f20a82295c43f002e1fd443a87308a431484069852aa2d31c943805167803a00cc22a5165873a0e84046823305f60a828b1c23305760a7a89cc42722714586047850d084e13723e1c8750f85457e1d383a08fbf21d43ef515d8e52456e1d58712a2b301bc23b5157900645564268780a2a711e430586130d9d454606c80df006d08de11a82370d9d453e037850d08ed453608d853ca2971b943825149806604ea411c8751045451e06680db0445451603484b900f9450e36886e30e054506034810100f944fe03484b300f944f60828401063d44ee37186e90ca144e6047850d09a916fe2df8712a263023c2109130a26f1424037849b083e11e289ac069020612c403e513380d214242538478a263139c28384d4a25f14242538476a25b1a2435f912b875e1c4a894c6bf224f0eb4389512585fa0a8a891c239053d448637985e7223f21ac418c8791061447635f911b8d121c4a88cc6232211445e08d812503a1445628b851f01cd444e09281a2a2231b6c37a510f8dea1ad419d510d86161ac2885c32d076a0e1a884c23905f209f2629d1090ac2158c629510998a215ac63a510786160aca24bc467092d) (ReplayFast.packedGroup 6 0x4c6e02b80b0a6330e141e2531780b2096a98ac41d091a4c02989c0630aa6219c8ab8148a6231dec3ad530f836e025a1dfc2e107ce0efa986c6d304b54c2e01f80f3092601d2984c5d70ce94c1e17083e70ede1e3c1df530581de138c022809aa60700fc243930188d64bfe9238074a15742ac8578491215142ae243848b21554bf602680b0a5f70bdc97cc50b0d4d4bde0fa811d03414bd634484f6a5e70bd418d52f1812e4ab410152ef820244fe028913ea5db07a41a38140a55719fc95552eb834206940928586a5d30c6c0728524a38f12d48e352e782120c6a972c03d00e9186630c861f0d9d4b8e375871a885710ac21486ce8f67021417383850f654b868cf8266a4070d1c90191a504c94b7e2de8520a5bb0bd496dc3f3259d101e21284548397072c1ffc40707fe1c4a0e5c1cb0b7e0c7c19080e5015a149a937c2c924dd4b662519158a5af153c0a152d58b6a14a2969c227243e4b468cf8264a59f042418f52cd893e11e2965c06b03f2039a964c3f3062d4b1e1fd8712a58b481404c52c38d0219ea8bdd17b07d14b0634f871aa3531dec8d452bf8ba217ca95ec3af03a94aee17b8316a5730bdc18d525380d6494a95bc57b03214ad616387e08f4308a414687a1049d4ace20b8468a5631a0c16b47b183f201ac3d852af84060264956c75d0f294aae2e8867aa5531ddc3af52a7a3c2080a952c787031d4a8e2cd8202a5430c9c1c3529fa3da45e41c3529d86860f8a94dc10322891d8e1568762a53300e403952978a5a49d294ac50922b14a4e19d91830fd60fa2948c143234a09b2947c14322aa1cf2946c5090a451f8607c87e0859b0b341658712a5171bf4944c5fd0cad4a1e2a98148a50b202c8d452838a9204ca940c1432426063a939d27307c549fe099927d8ef21cf293dc02704a949e611791ad23c60994148834324ef0e0c1f152758e8a1f22939c3030e3549c6284847ea4df13d405952638d060b42169c51101cd0b3e1698711059d496e3408712a49f17c422c52378b6a15e2915c097244f472c3af522581fa13cc0595223883e1162910c7b90519486e34182d48ec7025c3b1828c8eeb021415582290ee9109621284230d9d481e03991a124d9450e3929142a3cf1f4c3e451cba3be01ca3d0c7a10f6947260838522a38f1bf432b47e18a52498c2924375a3a61f821b6c36d0d8e0dd28dbd1cb08d51dae036876a8013021c004477585ba1dd28a4c0212291261e04089868547019415151b380ca46da8a9c6db23cd21ee037915290f3021c911473380ce1cca43bc1dd23650a2e042828a90eb021c913486f8a0a16ca433c4fd238d2196040920690c7077492d485f80de493a42dc06f244921460ee922a909f077490d484d810248da424c2e5239101ce030807280f3018403c407580c201d203dc06100f50636041818c84cb0194132409b8102026a04fc081013d0a36042828c831f020c0c7419181060642236c06708d911ae033846a812f020404b44c3810e130a234c06708d111c6033847088df019c237426980ca09a2136c06504d9099e032826684d70194135414980c605220a1c063028505160318144828f018c0a3414180c60502260c0870981131604384c48133020404c409d81020272148c0850521131e04384c6851f0214147484390de218a419c86f10651eee43c87ba8e73219c39c483d90ce20f240ec86710391e8643387a08eef219c3bb480b90ea4882398c8750e611fce43a880a8fe31fcc3f847d18fe61f423e0c7f30f81210642d88489077216c41d480990b6202241ac85b10691d1643d8744907f21ec42147e78fce2142416c7e7108120ae3f3882c8ff71f9c3fd48299056213a410c82b107d14de4268536903f21344144817909a207a3ccc84d0f311cd643b87348fef21dc3fb479f90ee1e7a35cc8650d711d1642f86b88b4b20842d24537902e14da00bc745002d1d063a080168e7b1cf400b47398e72005a39ac735002d1cc63988016a41303c40309208a32b01948ca526d822646be03191aea4d3076c93452438a12490a8f9c06d23e545be046916ea2d702348b5516d811a45b28b4c6d122d1452e368914aa2c702348b1512f80de44ba26ac08f09a902de04480b68167022405945f58da617d288cc06d223109d6036827489af023c26b44db811e136a13ec06d04f909e6036827884ef01b413b427b80da09ea153c08d054d0a7e046829e854302341505123811a448a152c08d05491bfe36886fe88f301bc23c415180d60542058c089016102be04480ae816b022405a45f38da617ca2fdc6d30bf517de36985f68bf31b4c2fc407d80d201f2380c6d10e011c1636887048e071b4438151138116444a0d1c08b0345068604581a0834f022c0d3447b80de11ea23ec06f08f9453e213914ea283013c8a051c38206470a884c06d2211466639387128f630c0c8f247758f620a323a9c0f503b6043c0d6803b23321d443a9887710ce1dd43cb81330b32080a935c6850e2548269048072a4d3020c08781ad0319499e3e787bf90b61efa932c0f32331498e27a85bea4c31014389868504b1497e17080f507ce0c4288dc72f0756446a901c1e500ca0d1c901447f80de11fa3f2c1070a491eb68e2878f90561f92208c78f0f591026208870b081120563f388148f0f21d43c3525d810203bc1588043012d)) (q (ReplayFast.packedGroup 6 0x146422c488b865a1b6c469888b119a157446b48cd919a04bc47ac33d11b71f4443986f4913b22d446d859911a522361d58e97080622746b4888d005a23d244ece9701ae00b413a840107e63a9c44e88f59e4e4c5c47a489d91124f3c44e4ea79d2e100c1d58d698da61a1c389489d9ad23ac41c2889c9d2f0eac748c089011a0b5416786871d8135762f38d55906a1f3a492c325067923d61d588c78112022c0ea4891912222aa45ac3ad0112022c81c48a98c7e230a44ec08901163a447584891a7a64f54154808f00360234016889108020fd445a88a9050a3ab47538259261a2272454c0d7005a09d4046808b1ee63f9c7f78347115122d69ea821f11692276955889d07fa023c00d808d005a096493092ab0b46249245ac3fd080a0fd420080d7005a09d4154808f0112006c0468255111223d445a8385118e4aac7948ece91eb167447a48b58552006c0168255011202347c78f290da61c4c34288b5012a3b4c74b83471dc122469ea8d5d1d56224444493cf1ad1224644888c7850a231a448cebb27b2224434087291aa922464488189123d3aae154801b005a3aac8208ead04aa3a9a755c0d70552032c044808d01163aac78a8fe105620c6c7f64d5d8112023404583fb1aba3cd47f18ead8112022c15782ab1d593cd61f78889279e3cd46b44d5d87de0fec44482a9003600b412a8ea71aba4f3c79ac3851d613b3e76782ad20913ca6452824b11853b2e2e385e69d77023c045858a9ad302347948d69035e06cc79a4d699e5202240468e7b035a3aea6aec089011a3b2c0d790029aab023c04587130d7e4f3c2c68889117e022404581891aaa35740db8d68a7b3165445f504185523cb281cc21b03a53e3e8208f8f068e40e2479c2850cc1223644685a111e54f5e9ea88a10b4224d27f1ceab05623fb2753c089011a022c7538fe1055a3f8a9eac3ad0112022c10981d29e4f0eb4044808d01160b3c20081d29e2b006c01682549d233c9c1a38f151ee206dc74853d381aa00ac0a84fd38e521c7a793c08901163f4c79381b71d514f461d5808900360234016915d278b4c3416b4fd5850a0e2c33088410fb93ca6044808d01163aac7ea81b71e514c5606b80cb063d3f6627d93149d83006c016825a8e970d2c3a586f29d6302240458ec11d613ce636d93d09d834f1479c81b31d813ac67588fd8a7a30d2c37a874b8e9621ca9e7c02b003604ea9e6c03900ea481442651e7a3ce0d2a9e5c21308194f26044808b278f08540e948e1825e2382796c0d701960c6a758cf2d036e3ac29e2c1ad035e3a029e1c2f9047209da9e0d1a102814efe17993b8a77b2a4453f843914dd08fe11f82410d9d4eee04282dd0edd4ee61188276a76f4d041d780b0a76b042429353b380ca089c39852cd883e4b329d8c4ff083a181423853af822646e29d6c08709fa202a9d5c2eb03da473a9d4c0ef01ea364a9d3c0fb056e02ca9d2c1f727470e5c0d053a183e6039a9cfc40106314e76288847ca7370bc418d53998a1214929cbc2f1056a4e56119829ea72707cc17a83f707c54e4677d80411ead443e1f587eb0fda460c436910ea71f18fc2f58921a23e1bca2f4c5c70bd124469be80e701160e82483c911120e10ec4904911887a10dc488538d908e19829c5c6ad27131d244384c178b8a172460b5387a5fe11a29c2c67d0d0213529c1c58309814e063c08761013106360f1811303194dfe17a83e2a5070124941537d811a0bec073537ba2c244e43408676a6f315242b651e9892215248f48074a6ef04340898e72a3d347a4099537589ea4d029b9c1230fa94dc639a8750a373018c8dc5213821a06cc0f1818d2426050a9b7c2ad045e48029b6c05d0be2096a9b5c05d006d4da611482af24014d9e393871aa6cb17649b1c6ed0d9d4d8616e822905560a329afc5030bfe11aa9aec0e501a609dc00f807ca6b707d408e815088bb143422e51bd83ba46f40a3535983ee0e5c17d83e2a6af0e5c8b6432181f602ca18cc32101a20c629aac7cd0fd94d4e1e3832f07354d4605681d6a69f17042b98524a69b17142f3534b8aea17029a4c72d0e254d1e08b81a0a68b0bf48b1534386fe1c0a22ec42708f1114e229802108b94d0607e80b2a67f108422a533d815a066c0ea53378d9217d42f9805d08461152995c29922bd25562e8867492a7086c206495189a2161a4a6c19b0b11251e2ea8036926321ac37a48fd8da649aa441c5d50ba600da331c6630e4e4cdc4a646638cc64cdc4a68931128e220c03f88fc927f1b142c34923874e1c4a10cd1f507d5083610c820d01cd23f647e8951124523f6268858b11fa161a331c663127e1b142c389471263164c498493f8e3e1c6c18192f88cc7254c331871f0e36143c18186a68cc7254449186c50d761b54371893f12aa24c42c9855d128e1bd42c4886b0fb2211433149518b3e24c247ec6c50e3e07dc38d83030d3e14740734663810e02143318665265a1a3435b89510e421a14389932b071e23f299dc3b307d54ce614c8676a66f1664498533582e20742999c29907354cc6193838aa65f08cc150532d810e0214994484790da211a995c083010a0e2a994c5c70cc94c9e0328805239a465c992d1cf001a099a991c08709fe202a990c01d04a900260ed81130b06002298fc41f093a456235cc83b0d714c7610092ad012d) (ReplayFast.packedGroup 6 0x13d42e0902311aa0a848468da6a8a701a46a69198a89b51346e054518912123c72b544d80de01ac03492611baa22ee2a788baa4c3153445d508da4c24232864ce491ed6466285fc70b1edd3d766e0806f00d601a46de8dad1b7f154c45d4d7b8e5e1c4c1fe85c09abf120406f80dd019a01bc0348d7b1abe36f469d8dbf090636ec9678f6b1c7742fc2944d5f9af6120406e80cd1c76121c2458d5f1eba501c9678f6b217f40e418d4e3b81ba01bc03580691ea644f40be4d7b9af61c3c38587110902037c06e80cd0a5217041ff92ce9af7120406f80cd00de01ac0348e3b1af639147238d450906390c86485289af7120406f80cd00de01ac0348529217e431c6bd8491219242f285fc48100d601a4243848b1b0642fc864cf6b0b7e060a71dce3b080650426c3cd8721ca12548744d878922124c87b4d819b0e12446c04ef9890e123424590ec9c7705a42e0942c9b833704a168ef91c7643242458727289a1702a27c22f05454da61729368a89b05a4869544b890251026c1ce491b0543266e0942d1df24322a24c2e52369511e27584d492030c2c480503f804a006409d4ed981e601bc036903f1db200f4913c2b1244e2132864c72700de3dbc8644e3b9b8250b477c8e3aa88b37a4a21c3a7034150fe73384831cbd50862418e3488cb0b7c11382b1130e026c232875f0f52099aa06c3e31ca1437e1fd92cea1831b8c37f50ada3ae2492846c2ad05623822811c903061623527fbc6990e39392601480190da6116271dc48101be0374066806f00d2009c7358e491cca423424484831cde39743178f6f0e121c2c39792cf1206149471d84f306160b6446a4f6f82d2170277ccdc100d23be40b88e48925f0374066831a9233066c197839c920f241c48c8439125d3d9e375940c9df337047b38ef89edb037c06684e90a493d9e243806f1ecd3be6a168ef91b81236e46d87c29ed700a400c84590d0a115277ccef902e205ac8114f6782e2432277cc4810b763be27afd0df25ba42b277ccef902e243027a1c5250d0a196277cc0f10052006422c84550da61a1426f84f30e2605c4a158ff725523be279fc86b23062492799c029003211526e0c06f1ece37042468f6f0902501c2408dc1090e122c6af8f6d1ebe16f42dd8f3f01e2510426f84f109ce50fc7b58f3309f61074a10857b0982203c92791df243e3d0aa20c0df019a1492a1fc0f109be13cc74592a9835e4aa26dcc06900da36cc06e80cd05d60b7c6dc92111b6950f63a288689b8301a46e0543b8dd218c296ac0df019a4b52a1cc803239a45548e7800b028550de2e785f4a86b196432b85cf0bf150ce06e80cd0cb21a1c18d54318b8a1792a17c2eb247118be2f893168c5718bc361862a9abf00a400c86d308b2357aa16c481280d493e0148019249d50ae0128019038a04eaa04c5f128114aa601c922701313f760db92a89d6b3ad47ee81b31d893ad60db81ad1d6950a62688674a84f0b1c18b5425868e0bac8de5423883a13029d7c1e3275d508606d802503464f943ea541f8f9621aa8fdd1fb0ded36bea0e8db11b1a06bc6d7541da83a364c0d98ddea83b06dc0d68d90a837092c2f552a981324aa40995301802a001498051698dc645a2a0ac3a92829506601f807526071104949c7f70ea13a9e373837b1d4d24e61929292921f105c981490b9216243c2ad8938921715642b2890aa82f49d419d5105a69a43ee6aa833aa16b4b3c85a508d80de01ac0348e6b1bb615447324e5580d601a46ed83471ca9420e87d908b210617fc84650fba20a43e430090faa20b180c3029104a6a30ebc9a8541583360742a09c4671175504606e80cd063d503e1e683a5081d5036036806b07b20cbc1bb540b8b9e18b2a04c019004e096aa03c0df019a14a29e2c70f27890efe0ef83bea80b0b7c15147338e66099a8bec1e303ca45f2a01c2a705420cbca00c3a707394ffe20b848308d14ff611393fb85da099a9fcd15108f14fde2888478a7eb175c33e53f38c2e4ee29f8c69b0bae189a9f7c4ed084213529f6c6eb0e394fae17180ef239d4fa68c48274a7cf02bc9f2c3a90e254f8e2c18190a7c3078c0898148a7bf10bc36753dd85ca09b29edc0f700f94f6610c86f6a7af039c10680fd27ab0ebc9e7c1d303ae045c3ea53538a1e19b421784d6a68b0e949a9530d80d601a410f817ca5c301b413b802d01cd496643588310bc947be1d28712a2b71ba438d50418dae1bc281cc72f22b53fbe93884ba9fdb10ec7f3c5c70bc93f8e37583cf1fa53f8621c86430bc90cfe31f8fe1106a179c35986b70de6461419f4fe18f9e21c419f86b50de53e3e388870923dd3dce0f9937c9e6f174495593450ce93cd626884f691a7173c4694f2b8bea17cc02e933e9e53174414a86769e4f1a3c2e4865e9dc30ebc34480ad05a93b4e224844f006d3b3e00e92589d63385c835848720d93ab682e906f0cba41da419c83310ad3aae31c88c49d4f1cb43804e97a5c201d24a7d0951df60ab485148d7929e166449a48d38c9617ca467c3b30e39233606c80cb0a5122ae19c86ce8e0715d43814895a7aa22542d085971d7624aa44ec08f011a4aac044802f003622aa44ac89d112922ae34088cc913b164c44ccebb113122463468720911b3cdc79581af1cfd222e9e9837f27ae2244455888d119e227444548cd89ee))) (q (q (ReplayFast.packedGroup 6 0xe0c15483b092171204493806f00d2152472b85651b62242c034806f1b4604a46ff81d701da3582485c215121536c62408dad8052006427984548eef1ddc3c54d6581b600946b24d9d80d201bc0358dd501b600940f481e31ca237a46b2c1c1071e06826b0c06900de01ac6ea81dd021a01b470e80dd01b6017c6b082030f2e1e548dd878910c64bb41a18e5107de0f8c1c1838f24d237a26b0c06f00d206dc6d180db019a01bc0348025003206ac0d69445015d23260db92ae8ecb006401382cd04a91196a16830f02521d94232857500de01a47338645119111962328d4580d22476035817c8ecb0c3c034806b285a1194094876502f9213e02080ed1fb91d96319806900de39142ab86fd0932202443886f711911196034806f00d637542de8e650a9e398a187c48101be0334294884f061e11943b280690b7a05c46d8476588ca213c18780690b7a37e2232cd610b6a213c232830f1b821204037806903c224746a28db71c8a390c2808d650eca36746af81cd207d1d963b280df019a01a402f8025010203b4022877105d60b942928e411c4e137c04c81ab035e4e946f14d6580d201bc722806b1b9e154c2808d82923b213c187806f00d224740b88dbc9abf16ec3898d3b81be033427a8524923b37041878465109e34ec6b2848100d601a46af8dbb1b5a12142a98dc3123a3c8a6d9c1fb00d2017c6d98771275203b46cd4db385be36ca790c50103c216d46c149078902241a69dc465109e0c3c69d8dc11aca3c6e2dd87129a7701a40b88d3a9b731bdc49ed3890d55247603486d10dfa1cac72f8927087610dc49e926b123936ce1728e24930f120403580691a7a374c2428ddd0b761bf44c34d6580d601a46d98d6502e236b26d9c069090a05c46dd4d658aa614040f080691b663c6c6b2870f0e2201a402f8019004e1bf40b88d8d1b72095404080ed207203241c091550686051a78dc019004e0b2c12a4db38e2212047a180691acb05c46e14d61909e0c3c03680691c2e05c46d9488180d201b46a08986909f0c3c037806d1102213c83681711e91261e7918712909f3c6c01f8881061e37040378987285a16d42de8f6f03c2213c7a9903f01e206ac7ad484f81e216ec2da806f00d605c46b08f210e26213c7a78f5b035635927a7cd6108060fbc7a78f631eb1359603780cd003202bc742806b1e42359407883b11eb648e40d78f59071e3cc2427c06f00d63c846b28d6101e2037406d9039074e4b3c7a7884f24720d0c1f18f589edf01bc79e817120413d8e1a3884e9eb74a9c0394f438dfa50d24c3cf1b092622041878481130e357c0378f691e4b1bf479149879e3600fc440830f1b82120406f80dd019a01bc035805f004e3ecc7b68f1d03d61494862902109be1a2434084f509fa03c41508ef521260b944c382ad0636426a791c0df019a3d0a78fc2b101353c762de94069e3701bc2328881217a0c3c0b88f5a9e33173c2f94f1790e21bda440cdc1061e11942438dbf00d63ec40b88f1e88cb1204014801908aa2204187817108c922f6035806903c207ac6e345b19006207c2d84465861e22046e088bd285a36fc26f85010902392406e806b1ed613cc2de85bb1ce23c5c38981e108ca437c78e446580d601a46d680eb00721234792806d1e36017c00c802705be11944c38f231e313d2ea08840388064b1a791c2a91d4317c412c4d83905616c26b2c06d00de3d2416f82eb1e9e3d641f994109abf05c41874937850a442a45ec881061e3704240942d02e201bc7248f6b0b761c4c2de802900323cf445e84549207036c01287d50752068a45ec06900de36f40358f2101e207ac2da80db09be139c2798f631d0a021c27e8039117a3cc448192eb03564aba481c06900de36f4078806b1e4201b47a480dd019a017c1c183a5074e0e3c18e8f591e9e0d1c98348bd81e24aa2440c4811c920c3c06f80cd00de00a400c8f6b08aa137c27988811ea63bd4294806900de391407585bd0b764084389942b25523fd2440c881090200a400c845509ce3dac724830f1b8201aca0385bb12061c4c2a9942b1f6a3dd42c585831179240e014801908aa139c7b58e490b761c4ca15858b124e164c49b4881890201a418780df019a01ac29485bd02f518be36c86f4861f357c6e0848101be0334035805f004e0c3c440942d1206121c246848b1b0635947a58f231f563efc7e690bf01e63dac31785bf1f2a14947c4803d09be13cc0f084651d413d2e6e08dbf120535960368f4b1ede41ea481c30f110250b4240806f00da240c8408f49092242fc8649078920737046af830f110250b424080df019a01bc035805f004e240c6b28fc71e423ea42488495217e03cc16f8fbd1f963dac31785bf0a4a3e4c7c384e7007a07847e28073275a1d3a7b7d0bf21913d96156909692073704440942d1176240a7aed1870de5240e0378f650e4e3dba46ac0f305be202c8dc874f000601ca440c30f00de37040358881218e36fc7db488180de3704035848b11763eca187cd5f1b82120406f80cd00de01b4035806911aa38bc7228e171b9e391c280854d09060b7c0f58e43285a14942798d9d0306137c440805f043e240c185830f130e000c8dc48d5a85a3d746af8dc10902037c06e80cd00de01ac0348019004e42fca268d4d1c72398c6ec85530a4a514c38486890d02) (ReplayFast.packedGroup 6 0x155c187810d078a1204036805f0052006422a84df09ce35ac6b7924f11923b6c76e8ec909f610742a9843312861df43c286f7101a1cd4403886b098208b411588670b021b5c4304d6f821a3b7c8458405262210ca6b5c081010e3b6a6a2c1dd01e2043493282df0e9e477c3bd91ad10a2119c231932488c302041138461243e117c9b84461844e0204075921f0e9e1dec8d693b3028611840618266924f14f436748e7924e239c1e28487091636fc8754927861e04a4a16930d0b6a12041e288e7021a36046d68927078a1234187803b091603740369103210e3c3c87f90b501021074932874f2766502482d492783d614042a984331b061e12473c30f1ad60f142a88d45285a085444b855111ce04bc4934d45825235126b5c30f025201ac034817d078a0c3c24080df019a14a408680db019a01a401280190b6a39ac0f585010aa610cc3c282151056225c2d5857b034637b40d985831b4e39a46b2c4eb0161098e0208081021a077420280ed0ebe1d6c8dd87391016098c0a04d578b7a060246ecf6b1c92037c06e80cd1c764b3a45dc4e70a491f866ab848101be03349178069061e04a421ac06b030110ce0f583fd8aa6050a1e2c3c507fa120478e43c5861e01ac1e28069025206021e2c3fd00de01ac2198d65078a42bc7d488bb21610f166b28481086a0ff418783c50fc235ac079848100de01b402f88dd1b02367424a908521e60b7c932874f1ade43e26cec0f300de01b402f908121e20b7c932874f1ade43d26c0c029003235ee273845491bb35ac24080df019a149427384df01e600ec039874f0ea21dec3ae94091db20b7c6bd806f004e026404d81b31e3e0aa415688dd1fca4d5c8214d7b80de017c7858f071adf07ac9d64d6b81e600ec037848100d600640138fc7092a01cc7e587510eba1f8474e944109be026c15482b11d423e4a3f0ce4901be033400c87e109e64eda6b2c17707f934ee158809691bb01bc0358f9320ae04349764435878a0c3c21a83fc8b530c2c1f64435886601bc24080df01ba03340138f1d215650b421a8d3b0a4a1a1434486810542087c81185a911ba234421d855b21c916a603789010ab63d947844435a85a120403785a91e3a35ec21a45a982ee360221ac43300de120406e80db00da01ac02f8177215603cc6c084351f8e4204086926505be1d3c3bd878725da4384a0385bf1aca43d47ff81e7010649b44058143068616a41f18383032110d6037848101be0334036806b09223ef483c810d24ca1d3c3bd852900de01ac7de806d20f24bb486e85bf1aca439c7fd81e725ad10ce200941087fb0f14187806f07fa408421a901d086624bc164806f1ade3d2a219c06f00d63e1c086806d202200ec240805f00520064762808101d635ac6ce875f012e026415484df08ca402490f82270ea21cd4219845520553676037806b1f0e0434036901123764bb496e90269ad701bc76280eb00d63e1c0369011007606ac75a8d6b204e07a4a174d6b804a036c0d0838301ba033403783f3274a405490a806d00de404411782e501d648048e587b4886b0c3c037806b07fa3e1c086806d20220f1406d802524ca0b7c3a791e30ef64bb48138435035635ac7628eb5274a068480a838326dd35ae18783c507fa01bc8108435035601ac7c3810d025201b480892650e9e1dec97690270eae1f1c3a8879f235a0b7c079803b0902033400c80af01620aa4344831107ca35ac819849309e640aa6b5c06d00de40446b7806900d635ac80482bd202a05f494591b49ad70aa406e80db044e4b4c1278267068617842fe83e30ca20e9c3928712886b01bc0358f87021a01b480892650e9e1d448cd875d01e600ec240805f026635ac8158437086a02644858ec5202a483c80493b3010e21f427590309ad701bc014801908aa137c27980991d89358693282df2325355e187812900d601a40bd4d4981b603340128019038e510c05743fd87fa0774035806f03c23f221fec48101be033429483c5061e03c401d83fd23961e5a232c01924f50c5e201831687fb16d41e2830f01e2037406d80cd00de00941018205035606dc1f283fd1d6a068423283a7071e3bfc1f383171dd51196037830f078a0ff40db8ef5025212042328f6b1e0612442498f091e4a3c32232c06b00de355c03487130b7605f21fec1ad0356036c0668025003202c427984eb07fa11940d180cd003202c42758d490d7e161a6a4c129090201ac0348d5f02f9119603784811ad63fec6af84911ffd0ff606681ab003202bc0d680f10076036c037806d00d6017c01282bf05960e9c0d08ffd1fca3fc47fd8feb1ef2106490f810d12161d421e2c06f00d20c3c24080dd019a01ac6a48e451baa043423283c51cc60ff46ff81dd028646ec3cb942d1ac203b407a8da31c6a357c69d8403284d35862da806900de01ac6ea81dd1a92080c6b081b71abe368a202c1b70809242e042822f0e691016076809887fb01bc03483c502ee398a1e2c06900de120449385490ad2395c48583c500d201ac2ab812902f90f167b5806900de35241e28713080a451c3958942878b01a4037806b1baa04340368e1d01b600941fe8d9d02861e0c3c78db11bd206846b283831ca20bac1a383c49b6301a4037806b1baa04340a1877d0eba00a400c845509be36c42798da29b63010490981b3013e)) (q (ReplayFast.packedGroup 6 0x12043888f6b130d117e8d6941304cd098e0df80b084570104464418d844e5012004c30f078a239c3f0822b031a098c004431d8e8e1bda131c45f090239240bb8f3309be0c74020810d00da01a41318df303ba03b446485991fb9098e048806900be098c6fb8e0127520b7c27d841d1a82017c1318041012202040868069004a1cfc44b83470eba242c6fd80991bea06ac9d2941c84c70104040810d03ba03b4131840488bf05dc086848100da01a46d68da51b26365c04384fb08be21fc6cd445f8902392418e42638ebe1d748dd88970286031c22f8262831b00242408d80801308ac47387e1061e0f142308009285a05dc43e818d021a16d444084170092512c0ee806909be13ac44780bd0a0223246d4488f80da01a402f888f1c2a098c6cd488f83ba0434036806901ea23246cb887f90fe36a2440c1dd00da01a470d8e331cba0b7c07a85530a0246e20c6c10d090203340368069003234fc6f98df705be063470181eb0a02154c8dc93a909d64eda0c6cf6d01be03344a14009878a239c115887d08c21f840bb830f021a01b4034805f0012063427d841d1102386c6fe8e331c9e0b7c0ee80f524912206086806d00d2017c02488811be637dc6fd82df03d24bb41a3873f0efa4ea439a890b044e37d49078df091030124086806d00d2017c0ee88811c623854976834705d61df439f8735121603b41138e251b36483c705488183ba1214086848100da01a402f80f51102388c70c86fd07ce0b8444f92370409220607a81dd021a017c16f873f1206154c72a418d890201b4034805f1c02387c71b8e5303ba03d416f83e7113e4b541024009878a239c115887d08c21f840bb830f021a0374036806900be009c0048e011c3e396471b81dd082e012407a82df112e1e243ae87351216089c7168e1111024d5c14f8deb070606b40c6488185520af49878da48ecb0e348b140098fc20f14473822b10fa11840bb830f021a037406d80cd00d2017c00c84fb083a2204385870f07de223c6a493b709be0024024890707c60d0c3b28d390efa218c9368dde9a7301b4034805f101a1cd4261865b1a72350c11782291c0d350e03680691c26089c7044d3981ba009c15f82a0920f1c3c3858711019a00641d393e6801313ec03680691c3637f47198de701ea0b7c0d680091cb9223e43e8177021a01b4034888f1c3638cc72e82df0aa637f4481c1dd01ea46e2447c71109ee036c0128019004e241c4478903071e161c0d086c9075e224e12a85f8911f04a4034941d039e224c21b888e91030f143f088e7045621f42308177061e120469c940710fa05dc03485bb0aea22040ee8d4183d6380a440cd410e26107427d848101ba01a4013944b09be4bd434082a11a8612144408f231c09220603680691a8a22047114d45883a13ec034805f04c636cc6d485531e41350e036806900be386c6fe82631b413506034870d0da6351c27b89069a7313ec086848100da01a4a168d5f1a9e34fc6a08d4310ff07ac2a980f505be46e243ecd390722021c24080df019a01a443e84eb1a96357c294487d8722120406f80cd00d2148c43e8d5f10fe10dc6a34d398722021c040848101be03340348d391b4a3db44a1cf1b0a510e460418081010a037406d8069004a009c4a18d911b320e4414f83af0341250e0418087019a01a400c8d49276e13ac6f548978efa225c3b4492f86864d6244fc7970f2646ec405889788c6050a230c22b11ce1f841e28461061d1606076931c88c31204034822d08c20c76240822d02ee037c06685250a5224bc2dd85750d120c72230cd51090a351a18ec0dd01b60334034802508061c4c18e83af058e0e9c0d0941d113e225c2a986451cdd08b606f80dd019a1bf496794330a52196418d86d3207108ae47387e102ee0f141878481019a0064243822b08c236b46b6822d203649bc7a5422d80da36b4807810d0459118611583c5091a121c187803b11ce1f840bb848100da1184809900f1d72502479980eb2002137c46e92272015118611583c5091a121c47387e102ee120406e84610b0235b481786fd259e50cc2014581890239247b58f4a88c308ac47387e102ee0f14187858108c203ac0798ebc88c3120479984df02ee043423092650e9e1dec2198ec724ca1d443ae803b1286026a230c48d0076043402f8ebd203e1184a04900492870aa408692650e9e1dec97687510eba123401d805f004a009c2308099055a06ac0d9894328123f7c8149357202d250e8039003274a3f422c0c22b078a121c18788e70fc205dc086901b045b49943a7877b086640b2115c3c5091a121c18788e70fc2120406f80cd00be08ac6a2852903ba03c401d810d01ba00a400c85b50b761604116845509be23244a1843325da3c0496e8eec928703c406e80cd237645543cb8755040a487c1f2831f1dde493c766422d83ba043411691bb0f2e080c10281b707ca4b3c77445818b6a077407880dd019a00646d6822d237645543cb87550406081490f81ab07ca02bc18f8d79059a412a116c43325da3d7a115c1dd01e20f142468487061e00ec473810d090201b4a0385bb0aea08ac11684331b5a41f2116c5b501e20334036801923761e5c10181ab016202bc27a84f320fe35dc1669434845716d40ee830f021a0f14036822b1dae41f40db91a9086508ae47385b503ba) (q (ReplayFast.packedGroup 6 0x3dfe1258f199e3244427bec6f510d620c48c185e90a960d027b5c3a903363daa76bc0a31dad3dee0fd83ec9ef3190c7f64f778dc61c6a7bac24b1ee30c9419d4f6f875236827b6c42d27bd346e2ae85671a353dae2c486bf0e253d9628780e69ebf1b142c449d993b23d7c4e9859b13c93d7e2ce85a3199927662cf85990b4227627adc05501613d6662d85a313753d4e2b089e09e9f15846644f4b8aba2e627a4c925230a1bc27a1c3b307d13cfe29d819f0b113cde28384d69e670f64794c6eb0e3d3c9619793649e47109c28684d69b23364438f49f18aba27c2790d15f073607dc0d14f1f870205ea78cc325283d3c3e2838528978b1f0c19e832517893c2e28384dc9e130eac72a4f078e4a37e2781c2f1054d3b1e07080e31d8d3c06081807c9dff1f640c393309df316446364eed8a36039a775c6d10e561c4a774c30507d93b7690586f49db71584676483f907e214a76cc20901cd3b5e08381d29d9b1c9c8ad4ec98e521c6a061c5c90dae030a120c241046617d2763c2a7006a1372657c55d0ad232ba65ec5670ad232f2762c63920813af632286f09d7311344694ea583ea04740d14ea3820e14a2750d41f0ded37ee1e68dfa9d3f18fc3564e9d90d61bca74dc6491e313a6642288550d553a562b0856b19353a4e9aa83ec9cd747d43794e698042096a72ec6bb0e25396601380dd054d395e18a82d89bf71ca46fd4e558da24d22727d33122f247b2724c4670c0d390e11985f89c7711342fc4e378fa20cf2716cf3f2221389e10c91109c47114412985f89c2307bc0734e0380c646f2700c2f1063d242600489089bff19047f64dfd84720be41534dfb8e421c7c3748d449bf31b8c38f4df7822e04ea6fac5650ace1564658422383de088a6bec3811af937ce31a91049be303c47ad47b381da4bc23b1c0ef0ec518de0f287b281bf18dc06f405f81ea017a115c0ed045537b638693c49bd702049f54de780ca4eaa6f1c0f10405377e0f593129bb70b9c98c4dd985d6480a6bbc6cb1aed155636c85549baf010c78f490b80ca242a6c3cef91b0d37563888f369ba7079c9f14dcf82124e626e4c041261d371e1d4933c85170b9c145487589f621d2437c1ed10dd219e033886690cb00e44324405808210126e2c2f72279370e3418f289b83040492a4dbf81fa4eda6dec0fd24dd218e031886290bf040442f484d81d621326c0c7291b01255633f89548ecb0bec3b24dbb8e4a43026dbc04d27b519be337916e9b671c948bb4db185f2448a26cc4d909ae00d4216894d054936b6384871b0e421b141cb85889b5318143994da78336162a6d2c7111b43066c6cec5890d9a0e826c9c083010a4cc26c8c6c70735363e11882749b070cbc1b74d81879e4fb26bcc2f304f520064008001001e4e1a6bbc39d07460e9c8b74d6f846209e26b6c5d10cfe17d26b5c0c708dd358e9c286769ac31ac49c486f69abf03cc3994d4f8d9a0dca6a5d1a100e9352620b846c816b03f405a4d478556497a6a2c50f05fa19c43534733a6021cca6a1c22f27b93506393871e9a7f016409d49d78b26275a624c63f0c72312269ed0d121b6197484a45558aba14b42aa49d78b42167c4eb49078c82241a69dc6410c76191469b4d398dda173c3134cc18c7229e2536c101063d261e53b89078c8a2ada481c43d087629b2473c6350c8218fc66248dd998618e466047e180721f82464c04d09724f6a45ec22705d6099244fc0f725f909661198258912f1b3c212888f8bb600da440c3a5074121fe30793f690fb08e48b547e181d648aa232d2e307c5118634085dd099e19d222fc95b12da092c4ae43ef807603cc039436b8c56189c1b58150878b0f14636855d19090f162ac856118e50c5e10983ad0e521032187c2f304ed08b63cf87a681bf1b5c2e292590de5030ea1e86f2803318149fd4009803200241e2830f00d601b4061848b1f3e12347e684871f7e50247ca8227090223747d582df24ca117c3a740c380d601a46ec92611bb5006600c942c80bf06dc69d401980121f841e2830f09020064243805f018600ec2dd85bd0b6a01ac06f80cd0e26357c7b58f851f823a6c07881e124822322061c06b1c92358a02fc48d090e16f406e80db00da01ac02f80c301720c5c0ed81df03c23f3c7e08f7b1f763e84a04838f07de0f8c1168f96862f02e4061806b01ba036c0368f851efe3e347c5940903ce07b47be8f711f060e3c1f783e3045b0d0c969405f891a121c01d85bd00d61204036805f062e3e147bf8f8d1f1636b411685011d263e0404080eb05be46c21c8c74f00e50c5e2468487090201b4035805f01e20c5ca2083911f823e747e18e9b0a0208b46a48fa71eee0b7c932808323250e46035806d00be36b42738ea51d2a3a8c74f822d0a02021c6b08e98862f03c401d85b51192137ca2540198b7a01ac03480090fc20f1418784811a7a371c6ed88bd08c23c6c00c8391062e363a00cc50100d601a406680191b5a4edc6a48dd309be13ac6e284171bae043c0d68583098246ac0c7431780d601a400483c50fc211842de8ddb117a14046e385b5061e120402080ed036e21f46ee831705524bc218bc069001201ac0368dcb078a180c2808d3d0fc2037406684651b92063418b8dcc90fb01a4035806d1b96017c1168dcd05be1da43ae8d3b012e3724154846488c3) (ReplayFast.packedGroup 6 0x37e287bc6a71eed43d60ab815d03a13b5e87983a91c863fc41d0839d004e0bec1ee8ed6a1e713242c54eed8a263bb2169c06f05a542d685a85990536166c66750b58b32166c669859b0b32171c8188cd903363ff41d48be3160a0c9412590b51abb0cec3198d5c9f13092c7c450f19eea2c12875c3251be5439e3458712a1c33fc41d0803121c14396215847ea1c300d429e823ea1bb15dc86bc64f1b75434e3a487eea19f119c87b50c98e521c82863c6e90e39431634683b31b6543061858a60a17f466c3ff4ba1974242f62cc859117152e865c68593174142e60cd8ce6a16b45a483c8dbaa1633edc84bc05703a9424e76985f2a0ff0c2c356507b806200d429e5021889e17da14dc29b204236ec8b4872520360ea466c819b20f305dc99a50218e4a193c8104ffd87b23ff2810d01b0a413ffe01a9020918f0c2c531429b9ffe0a6c46390318b32166c5bc4fff8536231c5c6859f16fd335e7ff8cd6918f41e41d4819b118e339e1e69030918f231c673829b1fff16642cd8cd499cf231c14d8cd79a0a167c67348c7a0f2066c14d83a9202a231c2cc8b09961215842cd8cc89613066c1d4859b160a316c5f1830b064a1b6c7bd48c785360ea483c819b202a231c2cf902b1612318466b8be9061615741928f7a918f0ea483c819b202a40ac14d8b1518da0c2c0cd83a90b12162c36684d9118e0e743198ffe9ef71bd447a887302521fc47bd81d0a0f30a6c66c50178d1a1c6a7e5c23320713d562e785f699b333647aa4fb783a2075407c80b29f07007c01a84549ee74d1443e86eb1f953d5680b859b0b22332a463c8c722ca17d274ac6d30b9e4d8a64fcc8d0b36327a486c009121937d69c686f29a531b5c2e4943d1d8932ae609856517c131e619286db0691231e36585d51fe10cd62cc8d2880470ea41ce839f00460cd47c1489797e615a45ed48938b32164c63c44359b6e05ea14dc29b0d0a3dcc6d3429ba0361a14369889308961134228829b229a2334a03905720f210d40188241112e195a14dc893089a501c14d83a9118e406c394889308a2112c83c90210dd60e0221ac3a920ae41e41cd871720410a6e449844d0af20a6c034843485370ea42258451118e32ac80d844d0abe15e482b90790062408437487170e2a11ec84b907f0736424c0c9829b09e6075c1d4821101ce141c7aa8fb7219e42e486990c721ae41c4086907b0c0a377a655c3d90dd6425c6c140238116008c83f455f995637d474a855e9a53164c6945021806214f4810509780da21f47b3d057073532ae7b38cab2169421e2c88cfc9f07421c83c4f6799d634142b18c9e9c87022c0168ff09127406c34287292162224c7218f670d0a01ac034802711263c2c1c083a9212e46440df81811fe212d47c150b18d0a501c85850b5997e156c69050b19126390a849d35b02a203848b94e43a0361a141d48f0b2126022405486c70e2e390c1cd50978752060c0bd84b5038617cc3658ff0a1271a147859093011202a481090788abf33cc2af8ca69c87390c06e829b20f1424e1d486c90d9a14f42fc819722c9224e01a80210ba6224a846c6e3204d422e2e4868f0cc1421e06e82a0a10b191450f50818c8a2dd25b8c64516e141fe1ce839f011a415a83ec08b011a0e7a83dc3b3068e0e6c43e9070a0f30ea482b803720b7065c7f85057866a0cdc01b50438baa090a820c2eb25a540c61cf839d011a1b1c8184f0b9e1613da81fc4f701fa14a281cc2f1054140c639483cd22e60e7c816c2fd0e3940ae36c86db17fd19be1cd866f0d9d40a6099919d0405409e39483cd0e3d408e21084d6a0431b4c19a85d50d9d3f2e1e38fcaa03b18b4314851122b13ae63428eb8a0371b4c34293e4a02f33d42ca8ccc9ffb1b9c19783a91ff93b5e76b80e6a02b0cbc1ec839ca00f0cbc1ec839a867f092c803854b067d40467b88c08a01f1a34356442f885e17ca7fec39b10fa3ff2805c5990b2233ea7d0cd271a05225e37488969eef1c947bb4dfb874a37ec3948fa0a013092c49c47cba24221ac35b87caa00f092c31f938f2836400e35a90faa003014c0574fff87661d1a7fec37d1b053fee1258a10965b2cb47ba8c0a9a6f172469b4ff590fa0e6a7f8c3a1073a0bec1504feb864a23d27f2c24b141d3f7e365839a9fbb447c3784f87825224922f4cf870bd13f4619783d5073533e667c859519a1390e72182a09f9f1b1c3164fcd97e216445f94fcb86f2360a7e4cb130b222c527e3c53116213f167e285910b2e27927e2ccf50b3a278a3a3c7470de53f0619783a2924324847f34fbf860a3dea7dec53119e53eee2968d18940b092c50249f38b4227ca7dac5930b3e336a5bec5930b3e2df2721c5d51c85349e2c985991a4d27ce2c9859913e53ece13a862c9f630c9443089309f57164c2cc8ba099b3164c2cf859919b136b607c80ae9b4b154c74544d99b4a13642878dac9f430f346c84f97803e47ca31ec4670c7a158c7cb4f9f833a0f742c486c50e3d3e761929296935716644d54f978dea21c441d86069f2b07ec99d4f938496171436b91ea9f170c9436f8744928f17ec2fa8451128d3e267b88bf89db73b6c67f4f879aaa0d027b9c3a90992066c7b785890d921b348b2839d0bf20bec27682a103a63b5c0138f729f0b1bb41b94cab8aba15a46554f838d9617ca7c0c5850d9d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c1258ea10d6e2cc2417c5c7105e2c4c5618595160a2344690852f11e2347c56a482f8b8e18fc185882f1293092c598482f80461c9c5c486d90de221c443987490fe21ab4346868f17221fa63748f430e3919be1e4863f09b21fa42c98b5d18fa19bc57747e98c7e2d646388aeb0cdf092c1e245318dda18a2277c63f0ded0f2633783c909dd144e1d4819b20221632277c32f0d9a25342778513129213bc28985c70b2634642968b2c8a2733cc58e8d0f17f633f4298851289df2ea42c98b9487933fd42778023065e1b1c366894d079214643f4882f0b2631f45958cb704960c2c21d8641233a17aa417c593174d1fa66388ca516362e4c5fc830b0c82092c7c489390f9e0ecc3a4900e89df008c36383c909de008c19783230d9a253428c85930b8e20bc58f8ad90fd22bf2417c82f0b8e092c2ba8d5c905f171c5cb8b3f16de1fa629686e1105e37fa277c023065e1b1c19184ef0fd2282a429c68f1c911fa62e3872b19d615d437f863319c22e245ac8b3d061614c437087450fd2214c8c84ceb8b8e2fc45c5824b1aba35542b88641193933861258d5c89df008c1d48eeb0d9a066c2c684ef278d3356011821b07523fc40e9801f268125262c98d2c8c9b1b9432643d587aa0f5c499464d8e5615c41e5c64d0dfd0f26395857526850e761d4819b073a0f241e589338752390c011819b1fe245c401380e70992369a337c4d90cde3fd4484c9090b26165466a490999fa167c670466f8cde2422486c17103ad2426484859319ea34844998b949213136467e8d190a5a34b42e389491a42347c5968ba88cdf1364011905b0752390c36886e321c233ac3378519121a164c484466f8752008c39386d10dc619bc1ed8d108a27171c2894d2187520f740c9839c926733cc58e89331a1e347c2e3851317f5347e01187270752390c80383d927da0bf46044b2d981645e45964d1183260ea47218c09004514be2978fc699eb14bc7de466f8cde1c72675c1930e4e0ea4362853d0052339e6048c1187b640b41cd4c098a3a145407344d980461c9c1d48e4303360e747f88f9f1b4e3dac1ed802709b245c487980e6980b16646844b9998123dfc5954b7fa006179a447c5d9111d2cc648085e6965f1664546451384960c948c2429b87b21bac6c1402385360ea40118b7f19fe144c673819b1a49144e011829b16fe33fc692851300462dfc14d8cff175631fc59783a90336405468d902b166230325bfc29b00460ea45bf8ce7033643fa5bfc51300460a6c2cc83a918de2c5c87f819b202a33b45fa86d90ac22e3c598c32506163dea289c0230a260a6c590cd330b32342a3e0c7c1220d2c263f9875a920320d478b43c59ffa1bda011c9010752008c673819b078a2c242c98d109613008c7b983c50752339c0cd8901161215742968b2116622cce2c98c04966323c42e38d2696430f145144b098a260cd2480c3a90046339c0cd83c51ee6144c6818d05162a33ac67a8bf30b8e40ac298918717190f162cc83c491e31b6c7d848e384fe1a3433045e989fe13021e2c0230752339c0cd83c5217a238c2f4900a91c7164467445e98db21584873859116250f161d48ce70a2645da011c0230a260ea447188f1078a240480a819b1ff6349c2c985e90db23442480c9011662347c608824b0aba3c62480d02b0b8e17a41258b2115b615742968fb08bd33df42a285470bd10f16011851311c60ea41e2901503363eaa1e2c5130046238c5cc852d11e2157436c8baf0b8e2b245a0911110d6167c7ce8861078a2dfa478c513075234d45998d211762092c7d08c13202a066c19a48e39a06341458a8b8d11c633aa1e2c3231dad008e2cc8513078a451c0118591217a402c7e48ce911c7092c2e3863f0db24482011c513078a451c1d4819b202a2c2476b86cd0b1a023c266908d22e6008c47188f107662344480900896132c248184ed783363b5a8a3c3a9163a2e5412591770616451a8bbc19b210d451e80a8bfb12723dc41d987cf073e1efc13f82b2878b31cc6348b5915d631c41e286d921cf092c31f90b98de23ff688f8eca9abb35746dd4fa1864a171c29691848a273e84289829b19fe451c7d08513053634962c98d249feb1b447fa4fa18a2645dc7d08ffd075242e27fec51322ee320c598830b175e092c7fe8c1112720ecc7834ff587521c948734d83865e3fd46c1519d906e20c43f8885523230fa486286aca30f092c1929416a0b70ea4018905aa30b1b8493a8f70a2ef144c2e391471ffa45dc8c28b258b262c928c2c5130b8e451c7fe91771f3b3eac2c9824b1a2230147b886e11f3945de67a8b8d19d62fcc8bb853122f31b841929274815302a40eb5177962a3dd45f9517383360ea4266908d20ad451e368829b07521c9438991470d1545be12590eaa2d7171c33047c19d961f0441b51638b32282a85ac599171d423609c80a903a9404627781d28a27423414d8ffd216a144c8a390bd202243fe2cc859119ed404687f9011229b1644507501184960c2c2cc8591193a190480886b0a1ff166487f514783363b5c891c6cd129935567b88d551d95404642a883123063b2c8085105864a440e12590fba1f63b2a42ec85d0d61434e185910d21a60fa2419c8330d61403e8078db28a2742d42bb8dbb0c9a144a87fc59118d543de2cc8b928a271c9428990f707b6) (ReplayFast.packedGroup 6 0xd36031806506994b56268858ca58f0c0413d4b7f8a0e161a3e5c7cb0d662dfa3e5c7cb0de5097602e825ca55f1b242c446b98b56063c3c488248c0f1ae430352a989a6161a953c7d123d94a5e12491eca37b171c41a8841237a179a74cce990cbd4a2e39585710dfd4a1e2c18fe8a4f7181430090ca9abf0b7c6af51bf83de022c08391be831307bc0d0409d883a13ec033808703c61dc43b4881523a61d7426092010312027293cc689063149d620c804b0e7948c60309230a4df023404482cf1145499601d810f035a03c40c7901100e949860f5854f1ef9497e28093fea4b3023417c80e6a4ab13ec20e8468a49f043c0ed818ea49316dc0f08de2a3d300ec8f443f983c6050a1f8c3f907e21c4a91bc1eb250d48ae07e850709d602c401084d4a44f174433b520ba4161faa912c5d7236947d60c391f4a42f1b144a652158a06089c8bb52138ce2135a905c7d923e9480e09789249bf71b146fd8586a3eb0c9c1c448c18b3223028f5d3890de5472e836855320e5391670b86051c890d2619683b5069146f68b5824504fe0b428dbc3a7266546d63419338a357188c678405f8082017a6edc1e51bb53f1605692f493e727cc7e24e238d12388a6ebc0ef1bad3cd63408f349b9f12946e74dc981da37226fcc7251bf1402e343900a8e071b9c395837d0e0546a61779216a34f0194a12473f80c61cfa8bec1db22f946460ef9306839703f40e5518785ca49e28c2c063287145e62a48442a2ef18148db8018a2e707747be51718f561d54039800504cd3a4e74987c2a2a30c5418980e6a28f016c2034df98dc61c6c1818df8a2471ba4352871ca2431c9c2e050e7a5f61c82870c68d0d5542f602d845492631b64498508d83e60c0c82dc10723c908861108d02843308643794f8f8992161a681c3d307a2039a65ec72707a21c7417b8f8e8ad732f4652856b1a05395e0508e56a05b19dc6d88630a057022404784f69cc7022c047858c9cb7361c72d8e631cd93f1e36286c7024d03de07b80b298bf3f1c62f859f18d5247e2c9859f123d40463c48750a01f18843674c9f875a086c0eb4c93993e16642cf8c9298a71bb43164897912e314a805c5d504a217d2120c241054d40260cc813703a9400e19987d49ffb07cc0e748f38b9223ca628c285056514be297855d0ad231427fad0551df60abc84a4fe196fa2e2c2ca8b789f8f164c2ca8c5a9443167c5104fbd85560fa27ddc08b011a0e827d8c70b03ad36860478da0949329242cf8a4a95e32bac2cc8af098fb066463e4d338ba217d46998fab80ba17ca7d0c0e1234d3e7611982a49f1307dc3ea4e4f850a393a7bfc031264136862108036985336846148569187536862b38da09efb04340a14f7b85f60a9a6aecd5d159d3a7e32e828c885b10b426a4897912e15ac74f437786de05941bb4f7385fe09da78bc553275d398e2428e629db314ec2c3858909ae06648a84cf599ea3eec67e4ed7832a162274fcbd717b6159c5f04e678d8a4072724c6ed1a221b3a721c03b00e936862b58c269b0704843674d5d96a60a145dd4aff95fe159c57c4d338ba219ec90685f49a230cc46884d2780ae489268fc14b02f93446199803699e737742a98e66915f00244574cf1860209da46ac06511a933ae1c090d49957075c0ea82090fa9314e6558bfa8acb314c62c8c730aca3212670c3390849200603388008233046408d86ce99bf15dc37f4cd584223b6265bce6d10ca3c42657c37d06dd18de117863698fb14ec2c44ba7876a24e25cbca210b3e288a51aca370b3e28d2014c3af053236840148b970ba21a0c14c867b011e19dc1d780ad1c463b8426782d705ee094418f80cd020a00dc0cb81d280531a0c1d786d3233200a2596d1e30f2500a634185d1053219ec33b850f09aa00a41d78b2d01424ed416a4b998e321b3a596c5d10d060a6433b867b0a1e023c1d786a101ce0f745964b978da62cfe341915c965b064c1cf4b1f929a369c57ec53909ad2bee17b871c92930cfc01188d98e4e155c10a85c08fd31f5c2b4855d15f51f5e588856315f119be6578ca50ac633c2297cc4f0ac631a2289c5130ad21574654451399d2158c64e44ef89d21c4a26cc5c71fc10f2613f84bd0cc90e762e3865e867f0cfc29784d900460cfc397821b07920ea4337839d0d9a1b04389868b0a2613ba1cec66f073a13be2c987e889b3008c19f83a909b21b1c10d83c90e5e0f34207871d060a1a3427788710e923a7a297c0230e5e086c1d483c70fad1366011833f0e5e0f241d483cd073609fc277886b108a22448b5439d83360e7466a433f87920cfc197852f22461fa446c859309b123662c98b92905f164c2cf8be68a5f14bc19f832f06460f2441789490b2623624a4c9490b26171c56c863f0db623c42a08920929318fc88148d98b8e2cfc31f86db22222484435854110c120be891833e8a5f0f2419f86cd065e20bc2e3894d11b22c4c5618ad50a5e23c246cc63f06163582468c5930b3e337a417cb5915d63dfc5e447e997322e9a337cb9309b32c6c7bf8bf8867f13641e4866f105e1fa42c98ba7067e2caa3f4c63f1a42171c2c9859f0fd22b1c46c8b070dee21ac4188fe70a8223c468f8ad88fd3171c31f830b1292164c31f80230e4e2e5c36c86f110e221cc3a487f10d5a1a3434787e9174920be31f882f1726)) (q (ReplayFast.packedGroup 6 0x2396243902e91af048c0d048cd943a281453248c595f216844bd48a980a201f2451c5a10b463342440c49b0be501fe03f88811151222e1d98c789103222c451857b11023ae406c488b911622c2444c88911c922fe47d859f11f1228e75d88be914322842ae85671275228649485611259222e322807e9113157447448819d5601fa2bbd11122ea442a06cc91f1256165448d407f80fe220446b407f81b200bc03f91590c6615dc6dd488180fe0364017888122b2193423f48858d1244aa440cebb1296164c49a45b3811e02349fa439f8d8e1b2c3134375850a4e3203fc07f06ea232a049c63301250dd61ba85b3073e2224044808b0c661b8c6dd872519be05dc458848d01390e7e1cf85b38c6605c46dd439f8112022c31981cf02ee36ea1bac63322d10a2634288cd089a40aa143c32f1f75035e046808b065e457a03fc07f0c66232c049c37d22d101fe44a931506ea024c03f409d9d6a3cc2049c0cb003601f486e88ca80ff0dd403f88c30126022404686871189024e00d802d04aa228c044808d1116024c6ca82ab1b35024e15682af1c1501fe1ba9439011e022403f808d011618cc44a85b31b46221447b8959120a228406b93d311fe365c1da8de51c52367c7298e311ba20a1c142828901de13ec20e81e3022602740648737097e1e04049818e81af50e406b808d01160e7c44087111aed228648288f701ae0234016808b12ae09f46e588ff07460e7c36683a91cc622842cb894a9b97365c1da86031c31368e1ba80d7005a18cc3718da30b9e3eca6d1cdb32872036406b86a69b2f02340458e2b1b4637a26bbcd8f286d0dd62d98374918b0e9c16a48c381ae035446145b38b66232a461c89507c52206315808d01160e8c6bb8fce8b6718cc2d948279cee178c74145b39b7605e48b44375904e230c44088c51196180c1a180d70112006c046802d011618cc8b4827704b6381c7098de11b2e08a415785b31c32376c1ba828a8b670d5c2d98dca904f230c44088270c062312413c02b01aa035c016827d104e05446e5482781ae00b413e85b39c42022c6f081e3011e387c20e84fb005e006c2a985830b66209c41291cd101a11a42608481090a137c22b8e1a9c1306bc10148c39186232a6ccc867248a374a461c6331b761c9437480d9019618cc66f85750a51222e6cc8e0905623892440c8c31102222a6d1c3851ca1222e0458de9011e3982440c63322d2022406b80cb00360234016863311023a9c12d8e0f11160c7c167488b8112368c0468e2b055e228a440c6e50bfa035c046802d011618cc13a862d0d963874440888a9c3b035c01682751c3a006ca29808d1c564da48ea9448a6d30234715822f011637a40448da301ae0354157936905160e0ca0648c3918a18d44614e618b1639844a5545384b6383a4a3c685128d0ce601a80330671513634285f29c6f3f9c49088370d6a38da72cc2d705b239643b349b5a89a26d42cc89b0a89b16742d08c3aa89731b42ce89baa88b3f747f34f798c863de2a21c59d0b32279aa20d43d0b2e164c4d8543d9366168461c43378ba200cc14c8337236a4aac8af850f033e1352a1cc08d011e4aaaa19c2d701f602c2a16c32b02560cf2902c2b70f492136902884ca85718fc31c8bb2828b04340a24269844e09a28ebc6db23ae3dc27fdcffb1555509e2a38a8aa84b1adc19d541f8ffa206aa0ed24724a94cee27580fd2675506e10d85c0a82f491c03c531b8b6a149a686c0fd09e64c6a10cc6db0431342e68586351a19504e31c863f1a0d504619382850715502634185d70ced501e83a8fb9068e42ea6fac5c90d1e18e46fa54058bae1a6433b51bd860a46f29fdc30b23391f0614287c0919f0fa434688cea7d7092c3e553e78d3236029f1c6870be94f7e2688da6a7bb1ba434c862890a718ec4294c8995e632241428c22a7b7018407982dd01914f1e38881d2804f00d40168027003e0ea47b343118622487a814c10d03ba40a207bc04d01ed4ed602a93409faf0ae418c4f799ef215a47ee4f819f020e82757d3b51fae3aba9e2c6850bf54ede08b811b0b11416e04682fd20b54ed60db8eae9d5306dc0d68ea8a7670bac1354da98a0636a29d7c4010efd4c0e01f841909c64c0c9d5c0eb00e94ea617e82a6a71f142423e538da2160ed43a64fdb8e52340c38f4ec3820e1702759ceb3036606b47614eb39d6606dc7ed4f319e623a12470c8e111f54e2694a9387804201f2798cf3d035e3cc29b8c50326e14e167418e791d0a140c1139371882e120c8bb4eaf9d7e06b4757536f8906105c117850322ed3f5e0d98fd6956f4ab455b863515754d8e55b8a2f049628629aad1eb0d614ab631f86391565081e07681b7080a4ab4103518984f609dc1ad9188812f00e404b534981a214929a2c11302854d0e089818ea67b0eb40e94e6583ee0e5c9754e619cca160c730521d8472184413b425d8be20972188d21d06214cee2838524a673126c23b5335883a13ec2355333819e038c29253258a0e408a1c4c32d07111dd673e8e770eea39ea670c03500663382990c22704cd4c76027825b04aa4c6634385f2a627040c25c85291b6e148428384f6a623173c32485f4a61f08e417c8274a61b04048fb53078a1a109c23f530182124bf6253807ca5e34c9c23592e3801e005415152278cfe489a96bc5050d2d) (ReplayFast.packedGroup 6 0x9dc3088e8d23563a1413a83430bfa07647448489029a39c42a881470f0a4554403875508da35240038e8300f244d46c654799a923a0a958ce8d256239f22d8c54d0b62497aa3bc81f100551d628184ff1d0a3a1ca37c4a3229d46a68d48e7c9253154c2374877896a48ba254c68d0686033c0708275261e09ec1188e7b1cee02141748877125212a46c6487786864c3c73d82e9010a038413a82311cee007c13d80cf1cfe21dc03e823d02f23a147448551226a12e47418f551d1a178c54e48779b1a200443b8e8d0a06185c74252b181c6033c070861125720c7c35393c307564ac2701d1851c0602148e2c00f1cf611c42fe93c29fb320047468d8d01e2038411893f327723a142fe86111d1e140c487936d1d0520067ec91c51d1e36340788e8103b201844008343231a39dc01e92c7261e01cc3118e7b23be3a147989368900347147478d8d01e207644008e77007a01cc3a7877b1d16051c2a9854f1d0a3a2431184a3273920068e28e8f1b1a3a04a378e8510023a2aa39c77b1c513f668e28e8f1b1a3a040ec80e11cfa0b8418883430f590c466c68e8107ce0b840788d8f1cee00f418882a9055639ec11c911922120a8474285fd0ce23f6474351c5a38a5172a36d21f1ced47166c6946d1d1614148e28343231a39dc43b9471a61e021473d51c59d0203c40ec91c50f1e46a23d6c0f107ce1eb41e1546f81c2188c9dc480181e2076406780e1091a154c280880105c20b9c73e8e7b056a0c6a3b5c11301060764070876aa8db03846c680bb05d20bbc1718e7b1d0239f411c81f903ee39c473983d71cee00f49039397868609d21ebd18d07ae4e5a964c06f00fe039c17a945c9f6717fc246941708dd24a60f98e7512523a2a254c23904620bfc2ed8035005a007c755807d28da3a1430b84a908ea128474692cb0bee209c0bf8fb325923e5aa36c01f00fa120411c8e7b1d1e0ba413880310bfa140ca36846f28de5184738546f9d5639d417f813d03ba461407a8e7d096e4b3c1f9817ea8db00c4a308da51ce151ae7038d8ca8d351ac3119468a8d700d449694699b4a3a12a33c2dd28cb042473e546183f20542730c07f28be3a04a308e611cf5518e92b930ea8bf0b84177945ea8c30b74174945f9cfa3a3c084850b24754e1e9878e7aa4af040417992571cfd44ce2539387226551763548e7ca8b70d1c8ca87af100e15446a45459860621fc288802f01cd4eee2fe82f91cf60bcc73e83011d1e018c16d80e501a24eec9b48829239a1a5c354865d1d1a3a1c30b8e8508de11c424084171bcb3794292545787ce0812948c1e900c60d1c00691cf23ba1ea4008826c801b002c0069290a7c309b48d293e0940f0b3c1558a06a8ab07740ef94539ce20d94740479f8f3e040c6c6479f845209143118e850c223a342fe80e901a600f424680751fb21d3c3a88e8723c604243cf8e7d05564d84127865b104e108427384d69b070d940a8811f1b05513e11482e504cd467e8cf8074a81b3a1c9838e849f9f154c7e753ff890203a40818dca8f1b39fc3c68e76a6bb196c15344ab8956185c9ae8478a28b006c065807f228a3a329fac0690202039a9e9c383279b06ac0d0536b83be0b844055369810a0b9c8e74a5f84ca48fc52f931582ba39fa91fc1651cfd09960b1826486d30b7c1728e7d247e39ea132cd5302b60994740836106d24c54992cf311d094c56215912e94bf06141ab8e8104cb39d40a6806b1d12099406580d10212040c73e818507ce0de41be8a6b14be15842b18a63222a296a132c14d00d60d0c05e84f91d12354c6be8d8d030a0d641ae83531cf2099474290e5085617f494a849b094a3a0c74692190e9e46b49d94265817a031c27c848b09f6140c7438e8f011e039c17e8e7b045e0994980d19f00f54bf6213912ea48b39fc1ac8e78a47310949b5521d83d246ce73f917586b239c28afc3651cf1437686e8e8aa2570b6c16e82df05c639ec73c921d1d1d43762a9854d1ce2058c7444fcf82a239c27d9c01f047208c498082ce847b08c473b823d003e4bf27cbce7b1cee39f416782ab142508f611e82391cf6091406981011cfa0b3c1558f970956128474685f7104e284a7cbc03522b112a6254915901a601f2798c5011d153ad69ff91351d053abe2008e7e9d5705cc73f4ea786b239fa74bcf9700f939869878e5386aa39fa728d14f1d0938ae6fe83971c5349b47394e2580ca1dc41518815002a131a710c085289d387e0f08e8a9c3b02140438e7b1d0e141c9be439184d646cc8d680010721386e8e18e198d523a32709c6050a0647343d4846b002a0062707ce891c0f05e473f4de989ce4c926f2c4e71d05252e3008ddb129537860f68e8a9bb700040068e969ba3453c7434dcb80f636326d1d2391ce1367e73f8d9782c205946c6848b1d1136560ae8e7503b64d6c7394d7d82c239fa6bbc07f0d5239f417a885a99bf181420b850308e10e361c683af22d933461618d26995b0ebc05081d6911b3abc4464a0581e2080247fc3a711fd1e8e0ee8551028d1de63bc87a292f703ac9e6495980a604ea4abc05b0275252e176807692771b446be49358aba2a72496c51108fd24ae2ae8cac9253141443b491f89d63c8a48dc6d1070235fa482c01308d123fe8af81f7073523ee10785c091f32d0456d824b181923de2cc859d12cd))) (q (q (ReplayFast.packedGroup 6 0x36320a7c01128d5036e40380d5029e3a340088d8d029a39e424084b7094e12c47448e851d06180c6a4854d1d1503560088d8d019e01f4010801d0eda053c7469135104e3a0c07180db01aa14a4999894714ee123c48385751d11053e0088d8d1d5639d40a68e791aa6076473e82df01ea053a0ecc4b901c6033c070831b259e14a488d9332829f00446c684b9029a39e474583c3029e020c0058e7303ea07dc7388e8104760d1c8d281d8878714041fc8e8483b33a040a68e79002236348e188bd1ced053e0088d8d029a39e403281d9019245546be8e711d1600446c68eab1cea053473c823b26ee07dc740814f234d08ee0088d8d03b2050c0a7c54f1c1d00460a68e7900ca07640088e8d029e3a040f981f903ee39d47388e7326ee3a2c078808304760f0c74283f91cfe4b7423b8e7d1d060b7c01f91b087f3141427e8e8f07f63a1a1e1c14f1d0207dc739808303e639d40788e8b03f239c49bb814d1cf2076407085010aa610cc46a8f1722aa39f417287551cf6487c0ce8e768477120425784a51d063a1401f8d4b0865053e0088e8d029a39e40ec80e3019e0384175814f1ce207d40f88e731d1639d404180f1047639f41fc83fd0f260f0a1fec14d1cf201940ec93ad10163a1c28285011d1e3a1425283fb884e21fa1fcc3e5259d08ee0a78e7103e239d40788e8b00223a340ec80e3019e0f9c11d83c3840a16d42db8529096a3a2211dc14f1ce207c473a80f103ea39cc0418e8b029a39e4175806503b21e4c3cc880b22e214042fe83fb1d09053e0a68e79068e0bac0ec80e3019e03846a9823b029e051c73a80f11ec63a2c9698e7d0a9e154c73f8e7725ce437c7448e85058a128c4a1423b8f06465c11d423d87ca0f0a11dc14d1cf20d1c0ec80e1285e22f48ca80f31cee39ec73e819d856a4b9a008c14d1cf200440788e7503e207bc0f98e711ce63a041a3814f1bb21e0c8aa8005232e1d5411e85fd27650046008814d1cf207640ce8e850c06123497882eb1d020e8c8d0807a833b0ff40ce8e87010e3a2c00880e307f23a2411d9219263e3a0a11dc087029a39e403281d901c6033c3a7875523be1dec3c393ad0f32379c17282df1d0207cc0fc81f7047639d47388e730a524ddc2c185b503224e3410243f9829a39e4745849507f10ff60ce8e87010e053473c8e8b002212042518e8907f301ec3a791df0ef6379c74081f903ee39c4739854f26ee0fe20cec14d1cf200440ec914f0902126c741807b007e1d3c3a887570f0e1fdc41084ab1d1e0ff417282df1cf639f4338819d25f50ff60a68e7900ca07648d880831ce607d40fb83fc89570bb44a5419d8bfa126c74184a31d121204791916109be146475c819d0466209c3238d1b088d06762bd81d901c20a9c1508383033a39cc2c481910d9a044ca0081f91ce108fe11f82a68023038c0678e8b09fa3a1c008848109263792008c4ab1d1e02f474585011d0a0044310c74f00f512ae2828e8a87fb368c74040c7868e3a02008d1ad0f0e1dec063814d1cf20ff42fe944904ce09ac73d8225002212ac73883471d0207cc73a8e8b10a213f42a78e87229e128c74444ab83b2038c07081f51ce63a2c27e8e87084e19c4254c2a709ba0e0c95b43fd9d160fee27e93071d0d0f5e07a80f31cea3aac6c643a383b207e40fb8e7126ee0ff4745436381e6487a11ec0790926123474191371d09053e0f881ef029d08ee0fc81f7029f38a4738414d829a053c6c68ea707f5053e0a7814d03e239d407881f51ce607e474080cf01c201cc3a7875723c61f1c11d8275261e08941188e7b1cee351c145922d1cf908ee753814c829f053407080db01aa354c01e803f1cee3a0c118827704ea1bb41b1814f24710536738814d1d1e08f46c6823b09520f5a1adce531d0108ee73881d901c236341eb80f106b63a241a8814722aa1d5403d8073092a122c01e8e8d1d0a4fcc73b414d829a08ec11ece07047908ee11d8e7103f60d6c0be423b846208e473d823b019e39d40f781f31ce60e8c7408e7f070a4ebc73d8e771cfa0b3c1558a0287af39d40f98e811d1607bc73980e107ae09d40a683431d1e49b428282ef0f061dac3c780f323510f5e73a81f31d0207bc73980e301c2036c06a823b047239ec1d18385041e33544da435b9b1a03c41ad8e8f029a08c411c8e771cf600f4039874f0eae1dec3e383d71d0220046a392b087af07640fb946926ee050a1adcd8d01e20764a3a84a906b60004001803d0e7e39dc17182e91fb239f41eb8e7a86b712a407881d906b601cc00593c086b701840ec80f10952481c8d88e7305de07dc74043519d12153c745423d87f63aac6a9817f06a20d6c310823d085605342558e8f1d1a495ca2e46219d563a2473883fb068639d474285510f461e144038e8b0a023ad21fdd30f01c209d411d80cf003e08f474286211ce209ec6c7807d1cfe05e474485511d5639d474585b714722a6c254864d1d1e44d425c83fb153e3a347aa863f1f2d188673d81f903ea058c7408e7307463a2c74483850a9a2932236c785100e11ba1fdc0e104ea033c13d8621261e08c407192cf1b820fcc1fd82d70d123504293414d81c209dc30891ab1d0a51ec0708275029a39c46d280e104ea05347388e8d068609dc2fe81d9028e1e148aa88070eaa381c6c6848d00f2001c236547b81c2) (ReplayFast.packedGroup 6 0x20c1ad91cf03b2039401984a91d0a367c70944a988fe45642fe848100ed079608e8e7303ce3a2a0ecc02b004a00440ec80e703ca07f60838e7483cb163c74281e51d0e07f4747861b006612a451c890b0bae20849ee44a9823a39cc0ed860b03ca3a1c0fe8e8f0056009400881d901ce03a430d8e7900ca020c1ad810b006600c4064876f0f0220a471086971cf6196c254460b8b1e3a140f28e870bfa4c1a2c7c1fd1d1e00ac012801103b2039c074861b1cf20474739835b0c0a140c2c741e583fa3a3c01580250022076407380e90c3639e408e8e7306b613fc0f28e850c0a163e0838e7503b6163a0f2c1fd1d1e00440ec81e51d02048408f80331aa611fc37486cf0c1635dc746458f9b3e4bc20fec02b004a00440ec80e701d20794740861b1cf2019408e8e730106048408f835b021600cc0188d530e321b3c74581e703fa3a1c27e858301921dc43c088151ba60e0c2c782a71cf638842fe86a68b1f196c2eb894a83fb19b449641d983b207f473d84f901a60794740861b1cf20474739835b005614243d88e851d1e3a2c30281e71c41076630d8e79023a39cc09088111d1e14242838e851d16163c74386050b0618dc6c680f301e239f473a815f1d1215340ec8d148c6f39cc2838e871d16160c2848e8f1d5639d407a8e7d0c6e0fe431546379cf2142474286051549189696e8e7e83fb079474081fd1cfe0d5c6ca41fd8a0e0474739808306b613e430d8e7900ca03243c08771102a07f408580311d0e189415383831ba63a2a312ce8709f2020c1ad80650ee220548e791df0cb6255431285831d15189627c8033003a131c262841d0832137c7428e8308ae12042508dca83fb13e408580310a22143c7428e8b1d0e160c6e9841d0f3d079630d8e7900ca04747398083023e0d6c0858031076607940fe881110961e0431284f90a22143c3b88e851d163a1c40a85831ba610741c2881f098d1896425878103fa204408e8e7303ca0ecc30d8e790106048408f835b0062354c31b85fd0c323a1445e8e7b0c4a196c3388e8b1d0e14042c18e24917b07941ad810b006608bc1c28e212892064427d87a70af63a1c8e984dd0cb60a4231bc1fd10220474739808306b6079430d8e7900ca00cc08f8121117a1dc440a884b0f020ecc08580311d1618dc74385831ba60e1473d86250cb6252e263841d10dd18de7398637125b162426e463780ca196c33886371cf522f6745850110df24b4742484b8066047c09081fd0eaa047473981e501060d6c30d8e7900ca2044064802b004a004427c80e71d16354c2808e850c324ffc9fb4811804a00ac00880e923c907f608e8e7303ca0ecc30d8e79023e0d6c0858025005600c40088e8f117a03a407385090a0e3a147458e870c0a160c437854d1d1207f4425881125ae21d440fc65b0c4a39ea0fece8b0a0e3a1c2c180bd0f02207c0c785af03fa057c73a486fa76251dc43748bd9d1e252c08e8e7301060d6c0f2861b1cf2019451c876f105200cc74588bd0c0a18047428a4d90423a3245ec35b25ae196c45e4a398a0613fca06494b8dd2252a45ec11d1ce607941d9861b1cf2019408f835b0062189473d822f070a22f4148865d1d0e242c710494b87661c8a485c033004a00ac00884f90a06135c7428eed252922f6041835b02161edc8e987810ed2064428184ff0af63a148b08e868c4b0a9ca0082a08c373a9c30d461d8c3a1894367479f898e0e0c9ae478d82063634246807a86b71e34747835b0d3222f416d803104ed0f1e98486831fae0f1c14f478d917a0b6c018827505de3a0472988bc8c3700c413a435b917a0b6c0188275117a186c74782ef06b505263c681488c37142c30d478da2ae495230dc8bd05b6009401580310022039c30d82a71cf60b9c74082770f3e1e3230dc02b05b6009445e8033003a00c46a99057121609dc30d900e921700cc1c188bd05b6042c01881210a76049473884dd1ce63a1c48585fd0c463a146cc8e8a921709f41ec94031f8122f60128e7906d30bb474780110a160da242fc1eb03c239c4428d3151ce9208625292949003194c55b8e8c8f8f0bb42a9860527c11eb6031806522be39c2065ce7503ba0d0c0658e7d002239fc1aa8e8128be1eb23b5d3b928d91d5e74081e91ce2077c326c15d1ce90a2e3a787fd0ea2120496e84a5095e3a047428e8305d6105c0ce8e7b045e242c085828b05ee3a3c281860508d50a2e0ce8e7b25ba3a043aa87990e9e478c00892cf25ce44f41f282a91cea480414581df070639cc9e68200833b0bc40ce43fd8a22004417b93f5003601fc42f8e8c87f70404908407d9cf2089c74280190f5e1ea440390dd0a060bb4302806519be11c4741800f00a23a2c7558e7503c2473c074807c87f312e4084801100d245141d18e8f00fa00849778e83238639dc1fc8e79044e0fec94a8e8487f73a2c9b880191d121ebc0b188071ce2154c66f43f9821212e49868e9706f239fa1d1c2f723c908ee078807483b31a3473c85fd1cfe44f49cf82f10552502473d884926de19747418de91d0d001e3d791ad100e1d3c235800700f1053e32e8696829b39ec11280db85d23a7a06ace7d1d1a1aa474740c780220b6c17193f51cf900460088d8d1d5639d40a78e8901b61e140ec8e71018e3a1425380d4818f053473c87a30746031a0ecc0111afa)) (q (ReplayFast.packedGroup 6 0x4241d1400f801a00b400d802f011e01fc7438e8d09f63a1430784a527f1003603b8e851e623a2c018800d1cf200ac17f9397001a39e401582ff00fa39c40f580771d0a154c00c8e73024a048c1ad810b0062354c91b8785100e03248ee8085010e003c73d8e8708e20e5c2fe8dfd04fa19cc1b386ce819300c40a7402b801a39e40188e81005603241eb8e7d05e6053e0a785fd04ed032674080c900ee3a14085807d1ce200ac91b8785100e46ec0068e7903d6154c00c8e730246018c1ad803123ba4da40078e7b08e20be42fe827d0dd60dc2064c0771d0a042c03e8e71005648dc3c288072376003473c81eb0aa6018c1ad80c923ba4da48e240c9803239cc0928d5307ae39f417991890bfa053a015c00d1cf2079473e83d7068601f473881eb00ee3a142a9803104f24eec13a400d80fa39c4006834703223a02006c02b1cfa01dc74280c91d1e18140cf807d1ce207ac2a9835b0216053c00691dc8323064473a802b1cfa01dc74280c91d1e18140cf80191ce601f4738835b02160d0c73f83f326b239ec04281d901e229b46c641d983d6154c8dc4191805639f403b8e8501923a3c3028191033f01dc742807d1ce2042c17882f51cf63a041a3860b246d064603e8e710322053c1a386251d01064603b8e8501923a3c302802b1cfa01f4738855306b64a447408e7f07e647e2064c02b1cfa01f473881eb00ee3a142a9835b02160bdc40891b9003239cc0198031010a021c73d80c91d0d0636302802480570f5c03e8e7103d601dc7428553003239cc1ad8033006200943028e8f005602140438e7b1d0e0bf4064c50f0ce20a9c0cf84dc805701f4738835b03d601dc7428553021646e2012d32725c611c200cc0771d0a01f4738835b0106006473e83d71d16140478b401980323a3c012802b00220bdc064810901cd032600c850b1d1d00660648e7900fa39c40f180771d0a0d6c30285030032063473e83d703b20d1c30e8e80831b006403b8e85019239e403e8e7105e20bd473d8e81045e0d1c3e38e8a803301dc74280c91cf2181403e8e710216009401580110322006407483d7029e039c73e83470a0e3a0473f8e8b1d0e0fcc93b8d98803301dc7428503019239e403e8e7103c6020c031835b0ede465c1878e7d031a00646c68311800a46c2187c07d1ce2032473c81d91cfe0d1c96d8e8083b301dc0ec8e84832301dc7428503019239e4302807d1ce2078c041835b02160d0c39f814f80ee3a1403e8e7102160094015801101d2039c2838e8b1bbe3a1a064c0310192053c1eb830f1cf9053e064814f0062047c0c8414f80ee4c92064c03101920bfc7298274819301f40c38fc700620324746814f07ae39f48f982f307f24b3c19983711b1a10040788e74829f17f474080c91d1a1834308814f00ee3a1474781d98a06064603e8e710106078c085835b0e7d053e03b8e851d1e140c03e8e7103c6020c031835b021600cc018834303ca39f41eb8275261e1da43b780e51cf61e244148385032215ec6b184dd029e3a1a064c18700ee3a1403e8e71004a00ac008863306a20c0440880c909f2039c083878d0212040c73a874f1cfa1dec93683430621032603e8077030e18cc1a88301102239c40f180831d0a018c1ad810b019245540ec92371d150d467e3839f0c4e1b24093407780fa39c403b80d583d63a2a03bc07d1ce2163c06a8e79068e3a041a886190bfa0d6c01580110c3a01dc42d8e7c80ef12a46c683510c3217f41ad803307ae188c28891590902376c03b46239d1e1aa474680331041187617a82fb1cfa39ec1eb8e2081ab18642c783430062188c30b91f301a90d461a88d8d095300cc897435186a202f427c803309510d4601984f90216031403e8e710e9e1dec0a1915909460d4230cc03324e1163e284803322b218648aa8755094e36342c78e7d07ae129424d8e8d24323a0a30dc4a51d19186603e8e71006600446a9861b1d0218740ee81e31cea39cc091812508fe18640838e8f094a4b24746461d80fa39c408581408c3701f4738810b03d205022c7c07d1ce2042c019858f05ee0bcc17a82f11d1e39e47408e7b22b2129474686011a86465c3c192ec8c1746946a1458f80561046008885a83cb0bcc0ecc031272d047e1a1827880fb00cc03e8e8f023e21bc0ec807d1d1e0bdc73e811d1ce60c0c74082fd1cf60e141eb81e5021639fc0b08d8d1b2e057403d8e750e9e1d541f387870f3208142c88190823f076403e8e8f060239e417e8e7b045e0bdc73e83d706063a04072811d1ce6048408f835b1aa617f430c8e85117a1044133407d83b201f473e82f105e639ec73c858f0f4e182c2fe94488c17163c0ec807d1cfa0bcc73c8065023a39cc0f2808306b628e43b48d7d1cfe3634078864c8b1f047473981d900fa39f417a8e8105e239ec1c282f31cf208bc0f280e506b6042c01991d30f120a440c8865b0cba15ec26e8e8680fb07640728121023e00cc6a9807d1cf2163c742861d08fd163e03e8e7907ae35f46c685031cfe047473981e501060d6c018835904f217f46cb873a831b0f5c302818d1c3639da255c077246212ac2fe803f1d1a4b3474144a980f612048ac407d806601f42818e851042386203ec26107ae07640728121023e00cc6a984a91b1a1aa474691c3097239dc43d807c89530794032811d1ce6) (q (ReplayFast.packedGroup 6 0x201c3ac81d9231a39dc01e807883b301a46c6841d0192200c3f18087091a0bcc1a1827d0e7603c40a78e7506ca07648fc426b85e601fc2084265a3663f3a0cfc2ed00fe01a46c6801101ca13e4080811f10b63a1208fc48d0e6504060348d8d033e053a063c07f04ed01a6034835b1cf901a6081826b0bfa040474280c71d1e047c746807f1d5639d4034800d00220f5c285913501ce3a0c16d830105fa0c0c2428e791cf63a047038085045e077c74482a328b60994738426b82060404742811f1d1a09ac73c8603018e3a3c03f8eab1cea01a4008835b1cfa142c89a80e71d060bf418184851cf63a0470383e71d12299ca2d835108110d6e0638e8f023e3a3403f806904ef004400c426b818e3a3c08f8e8d00fe01a4008830102064792080c103018e3a3c1fe8e7d0a22047c746807f1d5639d4034801101ce0b6c18082fd060639e473d8e81045e04042fe82670f521f146a38e77094e1db2063c11f1d1a031c2fe85ff1d0a04060819132818f031c89a8e071d12040413593851ced09ae0638e850a06047c74691351d06121420b846b100a465c0808e7905da09ac70d8e7d1afa39fc73883471d020bd41fd410186b6198c0638e850a06047c74691351d06121420b846b100e040c0338eab1cea4f0c73d82e906d651543b883d71cfa0bcc9df82770202402c18d436ba78639ec6bc8d6f1cfa0b3c73b82ab14290d6e0638e850a06047c74691351d06121420b846b239a019c346807f1d5639d4034800d002218ac1ad804f046200dc2ec862706d61bb4738918d261e463c0ee8e7d1cf63a041eb936886b71a3408f80c70c563a3489a8f550202518ca2e4101823e3a3489a88271cee031c74285031d06121420b846b0ffe474c081807f002239ec7cb822924760bcc2838e8706360aa406d40c78a12047c746807f0022031c73c835b1cfa040491d435b823e3862063c11f1d1a5174745811f1d1a01fc0638069002204043b38e7b28921ebc3f392d70cba4bf4743435182c239c2065c0cb034109961328150823f047c1fc8e7c823f047c25c81032711047e89583d70c6600247478d7d1ce23aac73a8e8b0a0a0774742929b0aa6007c02891851d06337c20b8e7908e217f408f8e0284fb07ac0f69452847b004409ec1092475032e1c183be80ef39c40f48da2804b17442fc400f807a0b8c1eb8da900ea39e43a7806d23c6004417193611b5239ec92c8e788013003c0818d8d047a39f47468e7f0012009473c82df07ae032c2fe860f1d0a04f474484b50dfa196403b8733090e3a0c2f88e77044e099c8d6874f243d04f6746860f1d0a17f400781031b1a08f473e850b1cfe00240128e7906a2357c03bc0771d15032e00781031b1a08f473e8e8d0a1639fc0048e750196471c744813d094a12bc7428e831d1601dc0f085b70b6104f653c865706fe05f41be8a5b143e04f451983e7064a0cf436f91e6819712041a886570dfa3a22012c0d10c2209ec1ac80cb1ce1003e2858e8d002209f411e8e7d05be3a3473f80091cea0f5c0078e89096a1bf432b85fd0c1e3a2c742807703c200942a981651ce1003e7468e7f047a39f41ad8d8d05be01940048e7507ae142c008855706a201ec3aa879906e212bc741803f071a0e14740891d01ce003c04581db1ce5003e285801101ce387400791b0871b0f5c1818e81070b077c1f385b904090dc61eb850b002214a445888af0b6a039c1818e8103be515a1add29b02f212e489f80211d120584741887f1ce23a14241830f8aa229c213ece7906021844970400986ce3a2408383d70a1600241ad8e7b0e9e478c1878e79060209f21b3c1070a1621da1adceab1b1a142c03d83518922122c7418e850c1e4b32187c011235a51248ca85fd02ba39c41a38e8106060fd4353865b230d00267558d8d020e142c008808d05fa416c929806f001239c474283511d12154403d9247061d0d4625a8f1c861f49547438d450ce217f46f4947884fb0044036861124b24ee43538e7b1cee196c9b0423d9d1a142c6a9810905ee08f413e8525051739fc08492cf08061a2418d427d8c2239e41fc8d8d0bfa12042578e83007e39fc6e292dd1cea3a04078823b05d61d3c14591ad264239da11ec2f70212354c97d92cf167e0c6a0f2c34306ca4b3c0ecc23d1d01067e0788850829f3a2c738807f07ae39f40088071000e216c742848d017a067c0a7892900da180c73c419f891a200c40391550eb210cc001807883233abc73a40079b1a0f5c73e80bd05ee0bcc1788e8f1cf239ec300944903223a142468006832336340788e75262a39c41eb8e7d05e639e417a8e81068e0bdc747860105e239eca2491ad0e9e1eac8aa80b90282000c03c8481092611dc741414f802203a403f83d71cfa0e8c747885b01ce3a1428380c9083a3a1a016d1e300220bfc0c88e7b0cba053c742861727e639dc9b08e7d04ee00b442d419185fe1dec27f868d097a08e40c88e7d261e4f0c1a18365078e38ac738419184720bfc043800d060a0f5c0c893b922120d943d68e711016078c73993a5072e4d5c1c682a70d060b620c8c7fd0022354c2fe86170c1a18547428d831ce2219c745414f883a1fcc27f88750cba165426141238faa39ca064c48d26bd01f60f093ac80ef140474284a5078500ae74585011d0a13f4743842709f24b6409e817c8033) (ReplayFast.packedGroup 6 0x36c8e78e2123be17f498591371d05036e063802d1d0a01bc2848011001201fc0738303023d031e080802d1d0a053406d8e871d1e00b47428509002201bc08080c7023e4df473d865d001e39e41178077000e0b7c00694490f4e474c40682910706149426f84c50af6062c09140c781b63a1c04380c7005a3a14080814d8bfa4e3a063c077000e003c73c82df00d236341eb8061018d047e6f08e8082033a3c0168e85000e129470c40db805a3a14983800f005a3a140038e8f01b63a0428480771cf20b7c0348d8d07ae17f408084811bb637842554101805a394206dc02d1d0a109c28480112592293203bce8b000e003c73c82df07ae01a46c680db00ee3a040168e8500de004428284fd1d1e3a1c18191c081b700340088100805b003400880db018a00b4080ca5f02a10376283819e81b7003c73c80c900d2363400382df01b60f5c399848b1d12387c73a815f01aa39c206dc00f1cf2032400382df00d236341eb800d002200b40a8834307210326302860300123a3a016c007001e39e416f80691b1a0f5c01685fd01923a3c0048f31023d0326003800f1cf239c416f83d70a0636940c6402d800e003c73c82df00d236341eb8061005a3a3c30285030cc6031e18882a2805b001c0078e7905be01a46c683d70012180c24688791d0e351473d93012891003e0168007001e120417c8e7b010a0bfc74083011d1e0b6c1eb80691b1a1aa474684a5095e3a147418503007e3784918400f805a0c0474780071c32003c9218e84801f00b417c8e7b010a0bfc74083011d1e0b6c00383d700d236340308503018e003c7438de90842139c32d922708ae378402e876f1cee1ee49b0400f805a0be473d83011d1e197406382ff1d02039400383d7060a01a46c680c91cee1dd400783e7032239d2064c23126d9031e0348d8d1d06121c063802d05f239ec0038305019235bc5038e76819301a46c68e83090e00fc01683011d1e140c17c8e7b010a0bfc74082db000e0f5c0348d8d243a48c2063c02d06023a3c28182f901ca001c1eb80691b1a17f4306826f018e3a1c0cf890f1d05031e7478e7b060a01a46c684bd0cba19f453d84871d064db473b82cf0556285a016c06d0022470474380c7005a3a12063c06d00221424073802f00fe3a3430b84a508f500b6745800700d23634016848d091600247448e8f018e07840f58e7502be39c2063c2e3083a13ec04383d700d23634030800d0022473c8e680c710ce099423840c785c60f5c0348d8d00c24c8c3a785fd0ed500b627d808700da001c1eb80691b1a031c74680091d1e0b8c016873b246217f401e93b91ced00b60348d8d03da3a040168620818f001c0348d8d002201fc073850b1d1e17fc171885f10f1001e73e8011000e3a340648509020239e406e806f0ece39ec11784a50a5200247478dcf018e0c6493c82a9029a1e9c8e980db1ba1053618c944f1a8639dc1a182c11cfe3bac1c0410185e6185c97040dd800e3a34064850900123a3c008806f0ece39ec1748dcf09be031c06e84e909e23a1c74184ff0cba1064261881310521a5a064c0c7000e3a346a98e8501920024747814d020214940ce828b09be140c0348d8d05e239ec06e84e909e23a1c741865d090e130c91e846a833b107420b8e87033e3a0a080c4af1d06105c0348d8d095e3a0c01f84810a0611ac40387590201053e292911b0a5105360a680071d1a032474280691b1a053c743819f1d06121c74280071d1a03240a78e87033e3a0c20b8009033a3a3a0cfc4af1175053e742800700123a3c28180c9018e01a46c6841d029e03c473a819108d61ffc8e9831f06320bc41548e7b045e036a0cec50322ee48541178e77033a39ea0c8c0691b1a120424585290b7a3a220a7c087000e002474782ed1d0a140c0348d8d00c2189418f83191cfe0bc415487571cf61dbc32e822f244105368fb8e7881bb354c06e40c981923a1206ec4031cfd032600380c709f2039474680691b1a002496785071d1e0c6c7458e870756032401f803d1d0639dc25785f1058a395432c40c985524b3c0648e7901ba39dc0ce8e7b0cba212206ed3fd045a0372064c41d019211c43ff880323a645543f1814d068609f40a781471ce105368f9930f0299053e13e81e506ca0bbc74040c9801a004406440dd883a0aa49fe8227242a1e9c127848123a6178432c80db1e120ae473d40c7818e39e42fe80071d1a03743bf8e8f0c0a3a140a7845d1b9e44dc97a831881bb031c73c85fd000e3a3406e92b906363a3c17a86051d0a053c6d98656829f001c30d41018476064206ec0c71cf2001c18985fd1d1a00440048e8f0c0a3a14284885b094a00bc23c40c78bfa001c74682f3277e4f0c6bc92cf06360eac16b86870caa200425a9180800f01a46c6800d002201fc00385fd018e39e411e93bf020239dc01e85091d0a17fc2468e8f00ea143c3a78e871d161ff492a80c99cfe154c8ba8fce818f001c03f80110c02180c7478e8505ee0b4a035c269007a467a003ce7f000e01ac06e921080d701a46c6806d1cf201ac0a78e8105d601da003c0c71d1e01fc0348d8d0022032473c819f0ece039c73d800705ea0214a248e810f5246b43a7807b00d2363424a8e8928ea379c74540c9818e3a3c03f80691b1a004491d84f904d63a1424685071cc23a1c745841d0192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed410c473f81120b3a39dc245286d1cce80590928dfb129444046df8f2e46ec25446cba2ce255a354c0eb25310e261da83888d2f18fc3e5467d8b322662339c5a112dd1976a2585a10b3226fa199c6cb0666424a32ac711255e17e2173c2eb05ce4172326c2dd0f4118de9a985868c57174438885f51e56375211fc6c70d821b3411f44ab83b612aa235c3a308d5189e0ed9264852300fc148462583ba051a27fc08527b500c601884fe8c470eb472b44dd8d921372310c5e112910cfe2f0833e8c3b13eca1143f582120fd230dc72f2835186608492ba8c2b175c9ee460d80724eaa305c54d24bd16c60d6924e8b1f1c9c1ad45118cfe4afa0d4c1f5035113fe00e8ed889bb14e4733426385ba1d8a07cc0f904c5131602c917e895703b470444a983c64d1204bc2ad012d125e28388ba892b0bf4338932e890b1b146a7427b85fe09ea23cc3050d6111ae011868927c9118610b8412823f047c87b8bae85f30eb417c445784e2090a215d38b0de5047e393811e88131a24491411f8812047c2ba8bba823f10242ab811f168a1bac38d868d173e1b64215411f8812047c34686db0aae10ae2b98b75210224f475e4411876a0e240d68e26823f1bbc20485570e36456c3618b9f1772047c7628871101215cc5ba8b93092e167c218843b170a2ed4205c657289910262e08409043e2d92204c4090b823b0c47588ed0822102c7bb8bba881723b44758ec30b82104438d86d522b6102c08f8e6a8823142c015440b9f2a1702204cf070e3e1c841608bbb0daa1a3408f839088030f7c9f643fd9d8614921fdc24b1be50fe634284cd089613da1fac50b0a510f5e7ed869f1d910f1e16c82cf074e4ea21e1c5bd23910efe19c842a87471a049f240258cfe00921cfc32d10c10e468f586aa871b092c4189183070b50942f3437f80d21b2496a4371830e50421b5c1dd04050da60ee920886bb1844963435b8dd21a8c38d4335889a4f120d3c587034d0c461888335150d0d4e215915886a307746f8434796e62da421e8b6a866b4ef4188843714ed0c4648193bc85f30de49e540c58ada206c40e87fd0f2e11a406280bd04050b4e28085b70a9a11a4a0f856c85831ba438f42b1a4e61c7a155c5e300f24a4c22142a38a0e135214ec4fd0b6e16aa148c4912492478411d428b821e47a213ec4fd270509de0e9805303a109d697f925484df0a14845426b874e0a6419b80291e4109a62f992bf0ba63c2a0d1c1170345099e02980b0800f34ec00342658d0250a211ec6bb223508e601a829f054a0bf4230422d808a03b40d79381031d07f63418299074e0b5a0f4c5cf0c9640820f2c3af03a1076636c86d71a29067e36c8a98833b16844e3406d811e01b41808f64801b00347778ed105563b920c8c7090e22102a0c6c32f2005062e39783ad12a505361d683a50341048e3448524823f18e45dc407780da01da080d2670675036e347863b0d55035634385f8819b1a3491340cb951e164c55040c98cfe0a7476992be818f044c94040bf97d2167c5f9406f8d060a6433d406989a24b0a016c335210e3412015c303274100461d6840e801b003484882af209d003615882ad2089002e0fb8ffc801313ac9a080211e6d001e47388dc800b03ec15b939a80071a04984400180060d0c0058e790002001ca3393868007002c73c802d1ce201a46c680030002001c074800d00de39f417182dd05c200147478e7b1d023a140048239091a01ec00894730e9d00469d28cad26ad002e0038001019a0da2002c00105c23a0416e8e7b05c63a3c16f8e791ca64462000c007020e0004034802d005639c2000c02d1ce203540004003820e001a000c0c7000a39e4000802d1ce2001c07480691b1a01848d88003007a1cfc73b8343019500060168e71000e03a406880691b1a00340088d53010a020c05f8001001639ec739807304720e5c9d2874f26ae37f43bd8683028232b41f8929c800b031c0168e71000e03a40348d8d01920f94002875502021e6473a81dd140a16741024005800e03a40348d8d00e6036c000800482030fd473f40c9818e032400280db800e00b473881dd03f900160378e7d005a39c400380e901a601a46c680611016473c8d888d50e9e1ea4002807b04ce120423385fd08fa3a12064c02d1ce2001c07480691b1a021404180bf1cf639cc49791a2818f001c07480691b1a00b47388e8103d2031ca178e78818f031c0348d8d019200f473b80cb8462001c0688274819300b47388e8103d201a46c68061000e03a48d880c7005a39c474080c91cf20d1c45340c9a8e2031e740800728ca031c0418e7300160d0c0168e7103d2001c0348d8d001a00440838e7507ce05048ff878303561e3c06540c7868600b473881e9000e03a40348d8d00c2202c8e78793237600b473881e9000e03a40348d8d00c200340088107021239d473e926d07ce464473993d3140901de1189238805b00340088151248a00b474280c900de39f416f80691b1a00b4742800d0022054452f800701d2367c399406f8212001a016d23f001a00440a88a5f0686001c07480d300d236346a98107021239d40c28e7d06b20d5c1ae83531cf23a0487282df03be17f41c8400f8ac2159c634400780ee00b4742806f000e003c73c82df00d236341eb806100221424063800900fe039c17e8e7b010a) (ReplayFast.packedGroup 6 0x24563938885225a1aec5da491387d21d5e13f83051dc114fe29f8a6f0d23166453a453f915e002431f884303161c9c75d853f0a3a14543488fdb1a06215442b86c50daa1c84422886d12a2161c34686f1097a0e743374691915e147439385150d56340c448453f8e4e210c004863f0316291c29f8c4f12261a442ab8cf10b821bac0fd875717ad244e36c8c9a8d2322bc75d85b509be15ec378886b10e61f643f885a511ea2f5a2d2c32d07120ed479c917d07d6044c0d8818f0f0e169229fc843148e1c9c004863f0a7e155c2ae8cf10b821bac0fd852f0eae2f6229fc843148e062c004853f115e3aec36a86db0db24d9c6a083031b062f6229fc5a10c7e1bc443588710e92244c29f8b9f1ade0cb437888730fe221a43e988710e9221ac3ec87270b6a315c4e689150cc6442c1c483b51c4e0d2413f818722fa0fa407a82df0b120dfc942830b0d5644b43488b36922722bc75d88f48a7f18fc6b78bdf0b8a14fc43083271675062e6498913194e002431f818b0e52210c1fe8fe30aae2f5c36d86f110d621c441887491ade328c18886349227324c421818b0e520ff42ab8fe30012291c4a5863f0b3e2f5436d8b9f0de2325c43dc8710e9235ba0c5c0091086062c649872710f6155c1feccf107fa24363628b7e90f73234653881f0c7e2dac9f586f715f221ac43883af0e9235bc651887b194a1a0c35591990d1a1aec9b3418b9926210c0048a47129618fc2d0859f138231345b4818b17aa4fac3758af719e235041d7855707661bdc8fd93d910d604a40fd87d923ea07420c5c63f0e4e1b6c1da86f3043221c40fd87490b8235bc2ab8b9f192d00264218ca11b1a00245808ca1122630ac2d089cb075a086c0c5861b233213d44864b73915e1ba42c78fda801332840048b018b3232ea004c8af148e2dcc4218d8d1942244c2d089cb001223d63758d4107be360a004c727064e330c62a8bdd0db62c0400386e917d20b0467882b10aae07dc76b88f50b1644b4094800900152c061da86db064e3d748a98747043204a40c3830b03f607945804d8d9942167c64a4d8387c23022615c8af0d761afc7c7851d1a0635020c5c8af0a3a062c28a8d02985330a461542fb854e4ea417d871c9afb175c8164a398d021e320cec5930339210e5398a6e8fb70cb41c387db1472210a539c59314e535e634480ad05ad35de3a491bd0d5914fe31f85410a7e50c488f8ec488c322bc7e983d31fb645442304d6fa1c23b32216c6c5258210b2654c5831951358e2cf89c09abf0a647ef806e9aa74cdc2c34d4f92a24f7c3648d489a97215483f4d4989a201a4732858a9a8f195c2fa4d3b915e23ac95480368cdb1b2436185870cda4d9a682cda71ed619ac7b74cf3931e092c4e54cf1915e3aec458936699bf14e4428936696db2db42ae8b6a99331a649124c8f84fe0332634cdfb204d2fa634c915a9777134434089510b1644a429d81a0862f0f3c18b4bb98d061c4a5daced70561198637482c10e360ecc34683870d6e19825d7c5d70d3219dc384915a820b0414700453184e214c2429c5c910a50da601e8368973f1714762886b10620e7c2a0943097270c940948f5c970b18fc9f54b758e5e0eb48e84b658d0619da5a2c18707112466347907e91830ea448c48b38c7222ca45bc3b51f7a442a0e7c1d11b7e073a459c6d7168922be45788b7116623025a2c68f08551e3e192878e967f0ebc056868905b12a6e1d786871dd522ce28c859f116529ee05c807494f31c9c8634a779c66508471c4a6d8d1e1aaa52fc6992875293613286c912a118d62e286350bc9291602d909694731b846584a1f8dae1b6c5204a078cb218b211fc2fb047d281686283e8938f1134a2649bf824a3eda4ccc6910d5517562ea82310be9261e7fd8a2892e7022c708496f9df606dc8124907920e18fc4c34907920e29f24adc45908aa1a14a1b49539d920f8a4a5c59f1931239e2cf8c8e809f013c4738f00828f15440a3446d88da050a237c50308dd239e11888e71ade3dcc67889498dd61c8a49ec3a7073524be185895a91cf12e4473492d8a920b4a494c5490092110a48ec049082e45e2485c7272245240e36788eb8a7623aa476c21503c923ae29c803691cf44d4118804f04b6173c98e48e383ba050246ec55d0ace2a6a46bc06300ce3ea20a4c1e30291051e281846d028d235650c830b14d5046e08d8e9504b505262a88148917b004c22148bba06e40cc302901290174b3c072880a91631c9c6a0908d0b81229e69f89570bf12206388870907b2401c471871c90f720c44228fe709c23c9a43cc6d71be921de06780d108ca1c8243ac22f05ca0a32437c5b12022204a433ccf31cdd177e34185df052e19da42fc64b1a71214628792129097153c254439583ee0e5446b484981a203949a74847879a0e941cd48299d8a211c845482783c207ac7c6406580c601947d1481f8b46167c4e1481d8ac615a45884813807603c40394811810a0b748e7480b821214a2402ca3d148a20062b38a368fcf1ca41e680108fc70a6491347c7815a1a2478547c5875e25ca3d6c6eb1a811eae1ef91228ee3061c3b8479f9ada113432b479381de46e23c7c6db1eb91e3634c93088f0344d498940ff81fe1db23bac64b286d1dc690583ea8edf1134012476b870205fa3b3c50f09a91d8e0f982b08eaf)) (q (ReplayFast.packedGroup 6 0x2a1202ec11b07c20f7c03f805d1982210c6cc405d866a046c688863300ba173ca2685f3150a163c388805900aa0f7c03f8d831b3e379208dc6eb1a82046c6cc4355939e275a08dc07f0236360c03f833506aa017468886d30b9e046c2248a451d721bac3198df52016377a6fac07f066a0d5402e8d110da6046c2248a450c661bac7bf80772672502a6f3d0311451378602a805903ad367e59b81d682371bac6a0852100fe0cd41aa805d0c663444375836504e209542e786d308962f845228037023604946f380ad25790d5668885cf0dd618cc6f085f2866b3444319835519820cd46cf8a8500fe37ce1ef88fa9bc31c2438f4d9f86aa3ca43938d9886ab18cc6888d6d0dd61b4c03f85cf286e3d549f187110d0a0d540f4844917c229146f983d91b3e24444758119024a42c44ebc9d71bc10d5668886331eaa50dc34286eb0da601fc6f983df07c214842c780e7043a0d941af835500a2101a1b2c5cf2816107c80e435586aa0d941af914702f537ce6888633286e1c24794467d8cfa264c2ce8b8c8bf71a142fd4df18e5e449a544c59f1511379e32289629bcb191440f4a818aba167c540496592ca378653f85a312cd25962d0859f12c9296e3228a5a9bb300d46ec47338d0e1cca516c63914592a4e31c8a929bb300cc010918b0d0e3762179c2f325cd366631c8aad955a16645494cc18c8a330246ec8dd1b31377e4818cd89bb719146494dd980fe18cc48888830be52a1654285990b3629fa542ca85151d31d6250804f2815003e0078c750aba31b24f8c119030127964f889e492c7258c2d08a6e8bf701fc31985fb089624e207fc18101fe05fa6eacced0b26344a6e9c6eb07c21c7a6e8c59f13b9373e02784ba9af335e44604dcb8b46333a6e2c01d016537062cf8cfe9b53082c1d6819504ef09dc059933c9b4b00d414f4da38b26167c5414a858b32167c5424da19fca289a6cfc2710a6244941214d9da4a20dba6ccca8b0ac22a3a6cbc35506ca06026caca710aba29ba6c7c5691265363628483528cfb168433e4d118c7e34426c1c90b11f535e67ca9414862f0de418b402b843a00aa6b1c5a10b2627d2688c6ef1a222ada458c727116134463768aab0dde01fc483890b1a2134862c98c429a2335041f0884291f71c9c2b988fb10852aae5ed8aaa9a070f644604ca184e2314a646c6a50d46039a5edc59915212f5e2cd8599199d27dea2185a113ed25b62d0896c92972f6c2cc8bd6903f252c40f8c8c925724ac6504c9d815a074a4e1c72f0436004234ec5a112e506760ce869d138525ce4b989c28d3b16842cb8c9c8d371a6c34e80e686a300f41a84cf38d364fc428693089393272498448b191621c6a673c6e9111e1b3a66fc68d26cd3356393933305613316720897b1de1330e385871c997f1ba434c8722997706cc43248818dd622021fbc72907ee1c7a65ac3cf11862e7a659c6a70e4132c67c48d40994b1f5499e4c9b9ee224941228c978252324241fc2850d1e422c41f907e92170f7c4854c958dc622c47bb4a3989a228e2648d3511f7e2cfa62cc305167d315e892825f0e45274634b83c5023d27161d78d788fb70c04391400b9f620ac4005871e85fb083492580e6801300243ed83cd1e0e0bf4537497393a215744e248af915e25ca481c8af120523ae45788ea916322bc45844c5915e1312399c8af0e650cce457833298ab22bc84643d7915e0f5a064c8af0191223e457888e985722bca2c4c09915e470200cc8af003100ae457802a97c322bc7244883915e220a5efc8af1fb52f764578f66976b22bc8a84b9f915e340a110c8af04412cee45791be966f22bc66a4b03915e3682580c8af181129164578d10939f22bc9eb49cb915e3bb24a3c8af20ad24e64578946922322bc76948f5915e2442106c8af0419039e45780e6908722bc88a4037915e00da41cc84510711f6e537884318aa0bf400487db0e4a1b4457e89b69087210c17e87250da200244a584090b4223144c78cf306163c1c79983b312722682421c2fd13961b44004872508d6324a17ec2fd0d220bf46498b0100120ea42c985991966066c87988430c4202b475181d2908723d496a8a450a72116217ec00905fa272c581884316762cdc393852d0b4227444e7855d0b8e3ccc4d088f1131d2cee1d385a1118a27445c2898e966f1a0439387130d7e25440ce4b039296272e45782fd0e4e00241d489cb15fa1b0435d8fbb1a42339a57ec409074618824e5c009075224cc90b819b129a369c66f8d9c9267164c2cf8c9085fb0bf42d089ca85fb1c9c00483a90b3e32542c98cb51f3e485c0cd894d27be367438d86cd225a0bf44994a47a54e20da4e6c58915fa162a4e4d14f0c6126de2cf8c4c929716846b14917927e4d9a004c00914dd23d634084d1207d1a462d08599139100260048690908716844e247db8b4226da004c00910861716371857519e114fe975858a831722bc00c8b748013291c4218009031614fc3ed8ca70b8a23d248ac68922b917164578fe317c20cb439489170a3a30ac5b98cc50b8a14546818fdb029e1c843628b030d1a16244a881871faa331a3edcca70fb623d62cc8cbe8fb7329c3ed85a113a11f6e4578ca7122e23d462c8be1076a2454581894b198e1f6c2968cb09297134433689510b1601a436293591a811f6e2e382850fb5) (ReplayFast.packedGroup 6 0x286a667ca3d0b3228da5a8c68d199d2b363748cde903f2b3449b872716a2406c40f4a29945216645114d9994c6166452e495da6a2041659f810513890b664ae85a114450b5e16b8f0305b12f4e3628d4096972d342cf8b4a977b29944668eca96af2d5c2cf8b5888f311e459f4ad195a22f4c6cc8bbc9b3f166447c4b49865a2d226ccc2851051338688888690db60c943a24ac19eea15fa3dccce1158115fe025932d0b8e1b6c1928925048e23c41a6841b02221d0439e87b90a6e15f42bf839d26520e2417492009b2b121c7254d8f99a6165467d4af9967a2fd431ed3eb15a90d1629686db068918262e489190d1e2be431e8b108aab42e42e394450793091421883c8868b172406184670c120d142aa4abf92322afa3abc8790eae22ca6afc1b90b512b1636e8ac4996b0f3465a409781d6025a49cc1e512710e5636383948a63176c2984d33874e357a018c03300610e4e3938dd283cb174c0f2423f872608fa68dc06123610aae01e82aa9a23140c7d946b983ce1ae2134c68504d1032604680c8853b078414e4d0181ea4daa67fc08724e92f7633f8d3290a741f45ee46dd8dba214a671c5c71fce3b2c26c8f79086209141e48b7899c324dc5a54ccf876629e21e4c9c507923f12658c727119d324e36d8f4893cb27942b38f52981b43bc87c84871cdd2ffe0fb858a872b1b341ca858897f310ec21c8c2c8e8b171c49085410e892fc64f0859719d126964d285a10b2626a24d2cbf10b2e26925f9c6f3119f21cc3f888710e920c2c467907e975b2fd42cc8c0c96673f342cc8b32935b43fc67f48f597ea16844d643dd87ba0f6c47a4b9795aa16844bb47638ec63502549c21b193e045c99e49bf8d9e04644df46738a5a0e7c435437580ba18e43398a4100ba19cc1ba8a931d7228d258fcbf9167a2b54a088bbe952719cc31f805d147d19ce339863f155619cc31f8375152615cc548859313f22a8a2b2c7270b1e1ba458f8565139912fe71383b3097d2a4e33992ac9503033c6d4467386ea19cc6cf8a8095132eb42cc8b90950319cc6cc4a218dd22ffa40fcb830b3e2e42339c37515123ae42b98673150229fc2ca89f9151919ce02e867306ea18cc5448eb90b9e28841228f55286e4f8c40f81291c5a2e5a510cf191442376a544c63906ea2a4c28c8a8886430b0c190467397e62a4c31c867297e70dd45f98eb912c92ffe352862897e718fc4b6c96d152127e63748cf0900320045ff8bf293ef2d042b38b3c93d727ac2cc85a113f127ae680859d13d1228e4fb88a31ba126464f589930b3e26424f5c5a10b462de24efcc9313d6167c4ef4c938b42168c6694c7f843e0612626c5671e9530c6873840e9853147c5b94c258a16254a60ac185022a060a607c6db0dae30525ffc55d17fd2f9e7da8bd7999e165467b46c98d922fd25e3cc3d0b3e30c2519cc7f0b3231ba4adc95b14652dc668d8eda95ff2fd46848b17126e31ba57bcbd71b82338a55ccf231bd212ea519cdcb13cd27de45189e893b7303c2b38bf693732f242cf8bc6817f02fc2cd859917c526ae7ac85a10b3e26e24b5c9ab17e616744d2495b8b42167c4ed494b92962f8c2d189a4929716842cf89a29267510c4fb8cfe91ef25ac47b8a8e91b72e3c2ae8b9a86eb0dd4660473b9572290450a8a5514b6299a31bc6c30c6d12fe39382c086e3236c37a812910d607443ec8370872b0e546a04095897e0a1404a8ee28d3b168c2cb8be686eb34442e783750c66421432293e3048a01745198d951e310dd61ba864514dd1a463698685233115ae6588565832a0ac21bac73b1a221a44322869d00ba164c1ba85570dd233c428943758dde225c2b5856515fe008c18583751851207e38882151a4e075a39dd0851a221a44322869d0c66167c6f986db1e323fac37a8245025221ac4398f55286e1f643f887110d0a42c44998af7189a066c45b8c248d3b1bbc02e86330d3a1cec2d0898e8e77168440f89a10d0a1cec78c46919a221ba4394894b0d220eb42b485570da61c4c3428c9319e2363a348c5690d21252e67086451a221b4c4a58b711be21a146f2494b99c2191468886d300ba18cc4a58df10d0a256c1228f190b3e2f524adc6d31be21a14374902712b5252e6fa82451e32252a6fad4370d0a324a670c6450d2301fc348881f0a3a2dca4adc6d31eaa33844ad90bd00ae327a6f9c05d14652dc62cc8b709bcb167c5b44ddf97e216545f14ddb94463c6451b496b8b4216644b54d698ac62a2a4d5c5a1135534463778906964b158c2b48cec94b70a142bb46c98b26301a206c16b02e2103231bc6c90c6e4d9a1b2c59f0b2a2c4a1aac3af1ad10cd68a68b251f910796225944c8237489c955869f09a901760f2805d198201fc6f9811a80bb079402e811b07b20f841ef83350dd63444369807f0c66173c2c780e714b61a1c80583651d720ccc481835486cb18cc2e786870be601fc369836506be2c042034a5b8dd618cc8c582550462147c80e41e59b3234440f290851d72379a0f2cd110b9e18cc6f2900b0d0e017437586d300fe079475c83331bbd079668886331bca1a1c2e785f32016237402e811b079e0ecc19a82450dd61b4c03f8ddb06ca296c225835f00ee443c5f08903023207ec09281e513e537966cc833500ba0954118807f1a223dfc441918b0dd618cc80e8d9f9d72))) (q (q (ReplayFast.packedGroup 6 0x1b6c18383750de621c43a4834b093215fc2aa859f1ade0d1a2bfc6db0de621c43a4886b0fb215cc2aa859f16fa2bb43dc4555a21a2b0a24cc017136e0eea1a5c3bb042a005c2f086db060e0dd4379886b23060c9449284990a820d2c2a1859f0b26030c5868565160d150636d85358de621c43a4910c86971b6c379886b2306249409481ab06962c14a0a836489331bbc36d86f310d6460c4928129086b1dac10a843487df093c52543bb91ee2a1400b83070db60dd41f7849900460eea24cc1ab0de621c43a486ef055202b43ab8a891d7215e41c090d51dee11e48e187e11c8d0fbe0d58017150a178436d830706ea1bcc43987f110d6460c3778c9b00460fbc24c857907020c6484f830b0a67458c50844999d721cea1f7c6db0de621ac8c1892510e21d2443485c912323e2c2a1834a8777198c52d8ac30b322b221a5c24f15c10d1e36d86f310d22064438883b16f22dec5b483451705093e8eb86db0de621ac8c18925008e0c9443487d30fb2296c1da83890aee0d2c0898229049e1de4099401786ea0d1c00b88db0db624842a2839f1712158c5b583b90a3226421dcc8d9073f31345c485611719005e36d86f310d6460c3778017124a2dc4094839f0ed625b21cfcb2512550d1e183837507de0d1c1dc839f133616845c7439f8db61bcc43588710b8e51144c885330b4215041cf8727077612644c645339322137c2da86db0de621cc3f888710e9221ac3ec89930b2e16945a6872709322b0c48c88cf0dd22e4224cc689074e248c6bb86bb202d0ee61ba85b507721b6c379886b230624948eb832510e61fc424c85330b42150c4c280c30e4e233c37487428a67279c6af8b1689331b6c1ba85b507721bcc4359183124a475c02388690fa60c941a682a9093216840968543113623c42e585cd097f1cc43ce824e8933256c26f85b50db61bcc43987f110d61f644f38597037233dc2d293d9072a12fc61e83b3127a341c13f882887731b6c379886b230624948eb804710d21f4c192834d10e61fc442287d90b8e51149968535220a091c67088f10b4650b42cb81b90afe14cc2d293d90e720ee43da880f240245ac2f49328868f12641a383ef0db60c1c1ba86f310e21d242aa8acb12321d122aacb8f0b3e2e043ab8d6f17650d1e24c83ef060e0dd41a38555067e146436d86f310d61f645a587b914b6167c56145558db60854379886b108a1554393851f0a2e4d3a1a3c6db06ea1bcc435884510620d1c19f80091ef22b0c52d8b4c868f51142aa8ce3068d10d61d7843511d912661f786db060e0dd4379886b2306249409481ab0a6a0c9443987f110e21d2424c8c9b0e6e150c06187459ade443459a47378db61bcc4388749221a2c5a24cc2150db60c1c1ba86f310d61f645f38499282a23b45a28bc68a5b0ea40e8843583ae4d6c21a44998db60c1c1ba86f310d61f645f39415178e296c57f859f16150fbe296867d0a5a0c1c1ba893323ae1b6c379886b2306249402388690fa60c941a688730fe221c440488450fb2171ca22932d0a6a44141238ce111e2168c2ce942d0b2e06e42bf85330b4a4f6476e87310e720ee43a787f50f6a203c1f7843f2402126430e93288a5b1cdc296873da16a2eaa296c3070e6e1b6c1ba86f310e61fc4435918315ee326c011852c8e6f06ac18383750a6a1b6c1ba86f310d621144348de70aaa1884331832d14b61d145614663969a16645a745358db642e4a22804b0de621ac422932d0b8e21a43e987d923060c94492824711e233841a68ac10a6614d493f43bb8db61bcc4388749221a25d209fc3bb027e0d2a296ca5314b6284a26cc3b5071206b410c43bd8b2626f2183c30706ea1b6c379886b2306258450e920314b90c1e1ba8d9909b229745ab852f136e2d545ad8306861b164c530430786ea1b6c37888710e9221ac8c1830d1ade0c1a186c5430a5a1cf2183c6db06ea1bc443487d314ae0d34438874910d61f648c188610186172c2e6866315e6308c6448b6326aa266494b8387124a04b4183830d077a1cda21ac38108692d6e1d4869096ab366410a837514ba2d5c36d852f0de221ac5aa8c5f282a295c5ad859f18b92d6e36d85650a5a21842e4859f18c92d5636d86f110d220644388749107621ac8c18129124a2d6c5aa83451ade2d8a5abc6db0dde1dac379812910d6460c4928a1c936f1b4c29bc3af0d0e466226cc4d906ea366410a85370dde1dac36d852f0de221ac41889b726a22ef24dbcc631fda26da29bc1290db60dd4379886b23062d5c492853716c2157429685c7067e295c4304b578db6460c422892516c22d6c5ab855d0aa913661ba8d991b961b6c377876b09b214dc6e885630011374636d8dcb0dde1dac26c86f110d620c45de44d9842a4d442978fdd09b231ba3b5c2150ae61dac9ad81d10e1617026e5c6db025242b45ac4dc18d0a50d49e24da9a54a1dca631cc6f0b3e318a26ccc5b09b2313a5c9cf87023d2d265c9811e95db485c67847fb86ca2c1239ec92516b514de5ad8aed220a31da00bc6db0de621ac8c1892523ae011c43487d3064a0d3442285c7265a24841238b490b422184a1685a30b2e106c39e80170a6e1fec2b1843e9693011c379886b108a171c9968921048e2184088841b24fa4a0a52bc3251691016602c8258947f3dc450b88b714ad286e51f8a0127d6) (ReplayFast.packedGroup 6 0xf643d644bf8dd64d9a24cc9bb0b2e31aa208cd6319ee165c4f343478726242c58040bfa6ca223c5f04017802e290c00b80bf146e16844af40bf868e02fc00b8375082214b424c86910752146425f8bcb15ae2f6418585691ac112fe36c855d0de621c43a484bf1ade44345368ade897f35bc568449997922fbc56a86d9061622cc215874716a22fda208c347017e005c4dc8387136e10442cf8ad3061622cc2b28bec8823005c05f834713720e1c4db8ad5061622cc2b28bf687931a744d1859513510d1e1a38017168602fc1ba8c010db21bcc435887123061d245fa86c911ea167c10a8beb07922b748868bd0879302b49a883af03a604a40cd8bc4876f4fac4bb4387905e377a1a3c01706ea286c1c380bf002e0dd41a383b70db22fbc2d089a6876f005c1ba80bf070e0d1c4908a370b4210ec28c89a0868f08541a380ad26a20ebc36a86d903a604dc5f7824f0b26066c5fe4387817e005c4a58215146e167c5f286d91ef22f542b99120817f0f2405f80170dde0e1c4b5889708223ae44ed875711660c2c56a859915b50e1e1e480bf002e0dd437b886b230625ac25f8023070e0edc2cc8498876f2cf48f68bbe870f005c05f83c912d60dd425f8023166615ec0d586f710d61f648c183870b3228f21c3cad517922cf45df8b1f04920c9c3e18285070e043c1db44bf966625ac1d780ad05120fe425f825304a2402401b44bf92d61bdc438874908f112665a091ed178510d68f68bc08793005c1ba83c9086a2eb44fb8af91b3e1f2a21ac3c9002e0dd45d68af90b8e367c59843b782660edc6d443c9817e005c1ba86ef100a1bdc4358845106225ac5d685c716620f247f34411979e159c5e440bf817e005e2a084bf0822005c36d8375023e1bcc1928f5d10e21d2421a85a5093215ac2aa449986ea178424c86db0de621c43a48b5b221a2b9a2d2c01714d110d600b811f064a0dd436d8f5d0252150425f85e1086a12644ef82150afe5054619859f187d15fe4688d8e8ad70dd48864555931204bc58d45418a82005c208811f0db60dd4379886b230621cc3f887d9147e29a224cc6db0de621ac8c18f7110e61fc43ec88b70931150600b8411023e1b6c1ba86f310d6460c0118541002e25c22a0d203152912fe36d84bf06ea1bcc43591830822005c08f85410aaa27f49018d088aab0dd436d86f310d6460c9f5898924062c6a2a0c5410c422ad22a0c6db06ea1bcc43591830fb221cc3f88a3e897f005c643801708222bd41ba93eb023d126636d86f310e61fc443587d923ae0c947ae8047076a442c32683e88823005c08f832508221b6c1ba8f5d12e204bc54a4411802e1b6c1ba84110de621ac43991830fe2126464d811e8933005c25f849908221b6c1ba86f310d6460c5c988ed0fb2061c1c48c330336234466944bf8932005c20886db06ea1bcc4359183172623b436d83750de621ac3ec81870712005c2ca859f187e066c67d44998932005c25f859919c912fe2cf8499802e2a52208c0170db60dd42088c83042a12645a493508933005c21acc670b3e31c2208c0170b3231c21decdb71c2d0eee12291d6877316841de43478de621ac4228831068d0d2e094824512b90d1e2e3892107923b2a16cc2d918b6166c63643078072160216cc5990b3e3182127c7270ad504b64d690ff1a49005e00b812d05b20c1c1cf83b9049e0d165b685690ac62e22127ceb9049d0c1e16c812d0772264216cc12d002e1b6c18383750de621cc3f8886b0fb2460c49282d9068a237428c85470d220d1c0da81b907120d2c2d483a7103a23121a5cc270ac630da1a3c6ef13c2158c4b9434585b204b42ab8375068a1b6c1ba86f310e21d242aa89d6868b1b6c379886b230627942d192031e9e333216cc6db060e0dd4379886b23062494094812d0dde23743b584350a8e15043eb412d869604b416c424f8db60dd43798869103221c441d8a230a3216844ca898f068a2672096c34b002e0d1c34283bb0db60c1c1ba812d0a32093c2d08411125e2b3421544118db61bcc4359183124a10448eb424f86ea1b6c379824f0e4e1ba44678a0a849f1b6c379886b2306249443987f110e21d2430489e91abe2c62096c6db0de621ac8c1892523ae011c43487d3064a0d342f082a9049e1684096854311e2172c2e68887097d104612286ef0a8623c42e18d46849f178412783a70d21093e36d86f310d6460c49287d9049e1044525434b868e0eec00b86db060e0dd4379834b0a32126443d86db06ea1bcc4388749107621ac3ec881f12322b1455f452d875e1a421f7c8cf15850d2e1dd8215002e0d1c34286db060e0dd437988730fe221ac8c186ef23ae249464d824502521dac1a585430b2623c42e185f90bea0fbc2a08a0f0db61bcc4359183124a04a4a0a86e909e6002a1f7c6ef0cad0d2e37783bb0db60c1c1ba86f310d6460c49281290ed608540d580170bc214b41f74347868e26441a383bb002e1b6c18383750de621c43a489d7069615542b9857f0b42167c2a0897c8aff1bcc43887490c1235bc451455593f229b4451434b860e275c31b857b0e4e0dd48eb82450b6a1b4c2f08687124603549f184af0aaa16842cf834b0dd233522aac6db0de621cc3f8886b0fb2093c2d185a51859093e12789b086971b6c3798869103221c441d89c113ba0d144ea43478776)) (q (ReplayFast.packedGroup 6 0x10c076923287231ca48ad82d10dde03ec3298965075a090c748831307222e7c4868ec887230f341d6872901a6085c0508cad08260b3c7bd817102da04e401a847f08b62582189c6830c4645749e886bb07ad0b464b282430e520b44189839121921a2c22b8cd88d171ca416085cd8d4e1c7c287893e88af1ca41688313116a115c00c43918486259439482d106260c541c888950d3e115c66c8ed70d8a0f5a22bc8fb26650e4634187290e3a1aec893424392ca090c1c884570e520b44297cf2d245200621c8c24301f625943948a8107221a2c89386bf112a14bc1e885870a1e039c2bfc57f15090e4607d843d04861a3434c8a1f072115fe1d68ec3031605c417e452f95021ca41688f2d0031090e4b282432192115e66c83cd07a60ff407e934104ee00747c4424381f6259439482430d16449c35d93671509090e4b28a8515020eb439488b526ce2fa43908c7d0d8a1b1c35d827b07a22dfc121813905f911567af8ec8887b1bbc02e8375156e252c9878bae88471a6453c43a1916a2dfc1d04407970610f45c842d79c1a121c82942d184260042143c303081d052e19c8f6c81f7052c2e7828701aa115c343877501f61b4c377840705ae0b441d7857e85af1a1c3ba85cf01aa3e0c8b388d90f1a108458190bd00a21a6437685791392365c65f42d19f061bb416b8057084611543da82d1083e028418f877f04e618c2212cc2d0b4226ba203c14b0b9e0a1c06a86870eea459c07d86ed0da60cbc203805703fa14bc19786ed0b9e1b4c212452f9a0615fa143c98901f6052c37685cf0e8a21ec297898103d21dd43848711050e226c206897d27922282297c87b0296115c07d89790dde157c2ab86ed0e4e27e429787e90a26233c37986d90b9a26462ca8cc8850f0cbc0118287131f304447d487b829625e4542887b0ded26361d4900693131d142bf80fa8e8b052c33f87751ada03ec37687450d3235f41ec87228297052c54249858e4e4be438d414b81f61a7425f87ad07be4be2093c3a9065e065c09b814b222e049a34ec0251ada1bbc34e49418db21b5c4a0457f8afe27624bec4490da629144df89108aff14b44eb45379b8a0ff213bc21b075a09da211c6ed1f061154211841f1e4a37f49d4863088af3f8c07d440d8662115a1fec21b152632921b8c5d112fa297a07dca35150a03ec4bc83710db63f8485685470f3d0dc607d896506e2155c30d801686e303ec2ab8d6d004a1c9c25783fc81f72594369853712ca261400b840d131215fc10d83ad0db61b4c07d8a4906e20d961b28a088aff2614206857e93133f84206c965130a005c377840c930b1bbc6b6802511b21a7625786568bef0ea48cc45178d0e1b4c8ae440d875a145c20640fb81f637c2206c8b50e5e0eb454083fd0c6e1a745ba89c302e20f4464f82fd1a4e163c2fb40fb84361cbc1d683cd0fce17042068c9f000a03ec423831b0d8e32f24adcd6914dd172e2e585a112b526063258f54909b01a414b88eb12a11e8642686a885cb0b943d0497d8c1e44e44aa45f78cae17da4bcc6331ada0dd24bbc5a313610a963428424853f0a7c1524961897625824bad4390d3d25ce58083df1a811d5e00486590ead25b68ca91d510e92586004847b0e612576285872092b725fc2cf897c929718cc30a92ac9267112c6e0469f8d421a7c0734517916a086c3948c290a3e145c3018cb513861c84350831a925f292c2c98a4e86430154190479f94fe1654546474b8db60cb43a5435d8f3e009213cc67f04f20d742ea459b8b362a0a2a0c5410b2e24ae2d08a8c8ab323745588a9f0ab22a5a48cc3d3034123d6319851106e9239e39480e101c60f4c65948db9d7612fc1a386990a5923663938be8905320a430a4425884a17e2468cdf90d4d195638886550bf2022c44148c58a1e1c6a33ac67b0cea1a849ca48a382361084955489ba24a097c38e466b8d861c5433a42438d8a398c36191990b0e34ec3358242853f0a7c8b686a10e45225e33b86790bba1352212c425124d223e287853e910f33e42c9859f19b920be4bc85a115c1207e40f85a10b2e2c4a414cdb1175d0dfe1c4837f2215207e4bf85931301207633689511a922f4a40cc59918892026610859918392016340919886ff09fc0c3837e87433b5c073439b873607dc1d047e19e3613a42c347d78b2616844f747b99e1e13da11cc5dd04721e723dad43305a1126667e859713d90ee61dc8498873b0e7469b865e8f3b133c961477988e610946e7862c887310e421d8b048e63396c6c394510e61027604e8daf090e3acc0008779035e3cba3bccf3b090e3cf23b5c03308b11d5e94a8e5a8c072e7c618435da61e0d749134601850a21e22ffc5ff0c02180c86645ffa0da17fc83b4745a29e183c4aa46738ce6285c2e48a148ce728645068a031402282c50f86730de11d0e2d08a0a8e7703ac0788ebe8e73426c84c84871c5d19be3378d231a1e156c66347379e362c0434542b5856a3f2a102c0f104091cc66c3943e8d3b0424974464da73a3dda304c2f70d4d17a686690770c06436a2e6c55d0ad2239a2e5c97f0b462c122e1cc6f0aba31da2d4c5a90b4616544d945a9985e165c4d7452d87261bac29693670a7e143c26b89cd0b4b00cc0d0456b95c6164c57045658aca265c2c989928acb16842cb8b8a8a8325a42c989668a5b) (q (ReplayFast.packedGroup 6 0x3e31f80a503be074410c8307001e1bca10cc0a503be02b437781d10702005c2f0823521aa086479a84ad0af108d605682a909be196425a848109723bdc4bd8e46843302940ef81d116662e8478c834b1c59077e46e81d1002e1a040ef84d10f1a074437786f710d61f642f082570702005c052865320aa261c2cc93df043208d456143078db6200217dcef918d5003e43987f110d6460c007839f1936200211ec17702e24d4211ac8710e9244345ac4219a7d6074457880170cb602940d585e1046a166447c821915c908d60e8801715c20dfc31e41df866a4fac5d041d18c7e029411a83ad047a1ca40e886891cba409c0ef821305a31a241d687291cba409c89680ad26a24cf408b82fb12a23e220efc3ad0e521a2472e827b07ee077a13dcee102222cfa0efc3ad0e521a2472e93d1122a1bbc2f0935111ba077c1688d7f04f60d6c32942d187e60cc20e8c0a50426029411a823d060e0f441e983cd0bc2095c1a883ad0e520d3438981d11cba06ac46e935b05a2075c0518c2519690b46209817105a107461d68729082606ac0e8907921ea2374168c41302da0f94168434d8dde02941d6872906a2104c18383cd11860f4c1e8823d046a1784386868106d2075c0b6817111ba0d3437484f11396002432c8757077e1cc21b4c4f504690d46183810925e50d361a680a500461bbc339434da7d628a2183c0a5075a1ca411e840f060a237437b88710e92224435642fb9cba1c7a0efd351015a0aa41f281ab03be196425c8481096a0bec183868908060cc67708b3f04664c5a183ce4710ca3bda17dcd4d10ca35620efc2fb21aa409485d8efb02de077c2c080391c950bee0b68171206a438c7888e6d03be0c1a168cd671a9a35cc1b48d70815304e4054427789a206542c5423d846a0294126872f075a496c35d823c849b22d410d872f075a14745b985150c0508f645a851d0a2a2f7a11ac031048a08d411e87cb073d08f637b886b230600c4122823d10620e1211ecde7046b02942f080db0c36155c01883ad0436378412d82350466211c12285e10dee0f144358831230608f48f685eb17f2186c2b98008847b047c2f5934d0d06501420341fd806a39a2095c2770a6e1f52088c23305f5036e12b803081573b7c3028f0c814b18fc4b280db002e044409581fd0db61bcc8eb8871048a1d2405280ab066107f60fe812b02221b6c06d801712ca1bcc3c7886b0fb2093411e84d92881093636d86f310d61f643c7812f103a197426c859d187507f608880db002e25940fe89f30256036c9f580170cb604444b281fd047a16d4a2082198db61bcc43487d310d61f641da834922161d2c10c874710ea03d43db879906d508f606d83b883fb1b6c379886b0fb2207432e837f136904ae08886db01b61bcc4b280170aca21c43a480ab8d561a3452640a58d020e9c14c81fd015602941558089128e214c1cd83dd0d3e132c33c4111934a036c4b28017103a25aa06dc63f11ee036c4b2812b01b631a41688110825708f4813411181b631a42b240db8722036c088812b049a16741db8a8e849b0edc4b3412b81b625aa088c67d01b7259408886890722137c11e835107fa10e41db832521f6091c12686db0e5e0eac2e3878f0de62484095886b10e221a442288610e921f4c996841b069a14ac3a091971aee036c34693fd11161c7221cc5a1146d0ff64b28111047a0eac344839112be1b6c379887119be35da1dbc6db215a152c4904111872204441fe83b727d616742d08b14876f0edc1929103130616644bf43fd8cfa044644a83910b8e259426f835127d60ff437b83c510d621c4434824d048e20bc41887d910761f4c28e8b73172e38b447883271b263f9c36d841b0a860444588834d0a561b7458c43518e5e259444a83910b8e196c1a886f70aca21ac422851d16e6239c29f84bd0992197c5cf889087230e4421c8a950b4225c221cc43912ca27cc34484d1081a1e3421880df13d510e64b2881d0a81103639483ab0d12496c79a93d10d7602941eb439187224fac2f087cb0e86117a1c8c67d12ca0e449f583fd103e2074521855519250ff628c87e88723259408f881d0ac90d4628c8344866713446a78d3286630b442b242df848a1f2a03dc0f300f60b7c9684313919e2c9a17cc72705f10c4639388fb01a20be61c986eb0d3e1c6a176c8cf158d0b469f5881e8593176c20642b98e1219aa155c5dd0f3909ee1d58460848712cc63a422d8e4e21da0c5c3310665028624982aa810b076c11640658872037a021c5a51e6d00c63948031079e0be44b2403192ca0b44021803100ca0fcc1e9889503163362032c3d31d760062021c2d100620f441e9824312ca0eb43948e9100861a8c2bf8b9e80870b44018896504860f4418992f880631ca48ad80fb087a259412182d1079a00c402183f307a61bbc3298d7f19b20ff41648df0808725941d682431d220b441e6803100862e7c032858f19b1019616886ef01f6194c21e8965048600c41d68e9107a233640d585b504362dd430d88fb02ca05e4229831120b23f0c72f8351205d010e1d682170c4602849e381d7022e3e22018c2d1079a0f4c12180fb087a259439486ef062600c40a8839122b64e4c1f982a90356194c13d889500ca40946bf905520ea436c7dc8bb5224e0bb40ee84f905720b2484a8efb010a) (ReplayFast.packedGroup 6 0x23dc014821114662c8415c831d072231141b68baa872323dc0148d0302590db647b802916e20ce619386f723f63a844008872863b0ae447b8029164228cc0968017175a4f7c622826917550ae647b8029164228cc09685990572005c5d693df187a09a45c742b98b3223dc0148b21146604b410882b9167e0c1419c86f7063a21cc1d987f11182324461e812923f62e3a19ccb7116410ae647b80290b32084415c8b8e85b316e46b042b9848a23dc0148b21025a340c61e832716e23a82108c21107e507564e282b904fe04a464881d51dfe1faa15cc7c30f92476419383af138a2cfc13f830507163a4c0c381fb19390a4e120838504d30ed43b8424198821664623421191ee084416c80290c7e28ca108c05d11ee084466c8029001e04b2108ca8506ea23dc9ef802900ba28e4624942b001e1dc41da8bac83cb07942994209a7be008a0f2c8f708ee2a120efc6e7195d06661228c58832f09144bc41938d0a1b9c3688e9b1d72173c22884070d9e240c2ea84dc83032d642cc8b5e827b1b9437f41378f8a1684653410592ea1a9a014c6d3110a00a49a883af193a045c0c0808b105e02b40d584df055217840828137138a3b841298741110647f42d2841503ca112c1fc92cf027a00643ea91c31f8a4dec3188fd1002e064c40584810c9e0e0455d836d1c8a1ceca0c88651de5064e41781371dc227142d283af0052327404591fd04a64d4408b813d020a220c3a0844b1f8a02b41fc801926f618c40f285191536195a09bc10500524d441d78c9d022e060404580ad0da604dc3a0844b07f23f147b683991d8e4dca09bcb3f05e220bc967410580524d441d78c9d022e022c36986c50d8e1b0c71181051272035437c844d026d0416082802926a20ebc64e81170302022c056874108960fe47e281931d8e1f520c9c02926a20ebc64e811701161d040f286f9020a1b0c71186c70d8a1b4c1498193139604de6738656820b1b1c0149351075e327408b808b105e02b44e28ee10e8247f41fc92cf0aaa1f52014c105005204dc0c0c1810ba2388ca1c874103be00da0c0c44b072100a61d780ad03aa07bc08294390ba2388c369925b005221346559373024a1b3c38a82b91b86132c59b410588ee082410a80ad075e065c0c0816703aa0a2441780ad0d0e04143c091350e8206641344197842a0a2441780ad075e1a1c0b481d5020a1d041088199032e1f1c2268ea3101603941208ee08303082419c8215051202b41d7847b026e07540cc811d0f8e06042268578867320bc10a828904120414108c0ad075e17c43a090090f8d08261088209042a20bc05683af0356137c34382a90da600bc0f2844b0ba60fe43198fc501aa45846048507238649ac1df883b09023ae419c82931dc2263491d877f0702005c55d836d1c8a219477a86051da90db672688651df90ce625e80331956054c0b483390dd61c5c00b8cc51576133c00b8c8b18320ed462543399eda0ce41ef87db06d920ee3278ea2905f1b4c48a4801848a1fc464b47718ee204a43e187c9230647643f5891325411dc605683af26a207540fd877088af1b4c22b47e381e24a123dcc5f108a51ede39386bf0d7616249b3871f03ee0c0c58047b58832138c13e8b0901311e762c186b88d63378412a4005800a075a357c6ef126603ea066c6af0d6203341ba478d875a1b4c394926a89b71b9426d476b8da6248a3abc7eb0fde1eec3a4910720fe09143198d6c8e9717840044747871a352a2dcc5b910b91d1680383d91985136626c8a648e87163c1c9890b01cd1d061298251006d10be79b8de9085d1cfe033808709f6473a398c24311a51cbe0e8801688734f7c2688fc508711c3649f8cf08e03304c2cc8bfa86671a1471d42ab874e1b4c19985d10fc60a6471182ab10a6251c99588ff22262e62351c3ad0d171cbc47e467d84ee2eea33cc0d1019e0f8a339c60f273919ae07788108cbf1234323465d8ef61ff42a98501120a10ca31ed07b046d181e0f98f06858b0b1418c45dd831216222e3cd8d0e61169607292348b3b3db479b4581803a1daa2bfcf6d09a9155617a893c8a6f0bd46d9452ba73a1c6a16bc2d720a113e6836850120e5136e324870089b30c2c50944cf8d1e172474c44b391a23dda23dd00b006e094c49c44778da21c94442446189a22f7222dd30708f610a42c344578cfe37c221ec5c90c0d10e634285d1004a134433a441b84e223aa209c5d104c9101e22584511489100e55b8653209d0ff618c89070cb2413a1fbc4311e690fce5588599152d0f7658e812f1315032e0658591165d0f160898084876f17844c38599076e14ca1dfc7b90a410ede1258a2287373db426d4391899e3f121c2cbb10b322e521b4cc730b3232121a8c51912110d368a7847709ed0d2e19783d9236d0bee44982fa866b256c198c55d0ad229c2183c3930dd625ca14bc01b005e11648154219811a1cfa007c00f0a32178410c80090ac615a454542358c864faa10cc1d1002e1a040528219075e003c11a893b233108d60528219075e003c0e880170d021bbc2f0823d046a18fc6bf8f1a8433074410c800f0dde178428c86590c7e33aa10cc00f014a08540e883190b6a137c0d586ef0bc215cc32c863f0702095c81290a321b2415407a81e104061e5c3ca91df0eba0d8c6eb8e4b1b6e3bea0efc2971389))))) (q (q (q (ReplayFast.packedGroup 6 0x4544ac425985b6039a0a1c7fd0ef611a400981428403385c2798ed509ce41bc100848d20ea13ec20e8259251211c212cce1701d600e426f805b0ffe1d7404c81ab035e37dc7f441839152060a120c4a71c2d084624585510403507430641dfa67241b20eac167201906ee3499076832720ac3cd82028323189c7f44181822605547cd40cb8e96110204bc1531f35017e0b18f9a80b303f40818ed51c2e1aa406590770206385c083900d01fa3b54084905f01d2034c068874f0ea2477c3f9875d00b2120401681911e8e41cc02f933920d6124c83a860f10fe1174353841520de196c27184fd0985017e2408e1700c200e4040906d1d6213e4246805b1a0219ac83a906920ba017c81e8dd724ba137c0d581af22ce4e947f4405f8f7217c426f82590552026a02cc107201a00b43aa87990ea21d743a787870206385c083900d01fa3b54084905f01d2034402c8f47036e017c6e48201012e40f415483e720ba4e54119906907064d5c9348fe880b3060483887510eba1d3c3fe80cb20ee040c70b80fd1daa042482f80e900b2064c83681d509be06ec0ef84af20d60796305907283bf477c70b8061157219c482e84f9102106ee084905f01fa3b540818e17019641dc3a8875d00b207543aa8799020e403426f85210b6a06ec6f141d592f6375c15482ad207a125482e41938302453c21387510eba1d3c8f180cb20ee040c70b8107201a03f476a810920be033c252851b1572214432d905d05ba025c15681ab035e0a3c7f48383182a068202cc7510eba040c70b80fd1daa042482f906f03aa41b40c9849b20d6138c98293031bae0aa415685e1207a016482e4193a0de07540c9906c83ab0604838874f0ffa49540ccc54d20e5064e83781810eaa1e643a8875d0206385c083900d01fa3b54084905f032616d4102830b260a4ce48354193a0e2032c83b939d0ce629c430f870514ea158453e4181830241bc0c99072830303a407e8ed5020e403401681911e8e51bc0c04193820e403401680e90212417c07e8ed50206385c0c88f470eaa1e643a78061019e01f417082dd20d241740c98201035606bc7f481172745064e084830920bd06463aa87990ea21d740db92a308090606836874f20e604b632e81591f35032e8398107201a078407e8ed502061414074810920be0b8c06540df872e4172065c0811c2e00e468d402d83c241ca011c0df11ee0aa4065802303ca08446cc80df019600b4185938d050a0662065c0df05522a1447b80cb04120604016812d03c906061088d98825b0c2c1da874d06fd00b60168cce8127462c7bf853c805b00b402e809307e500b6120802d0da62a1447b83f30e4a11ac0f286d311ee2a14392846b0422037c1548289025a17446cc80cb061610e42098069080e1a3413f8db10eae0fa41d981de825b032c5428289025a084406f8d99155a20fc0cc412d8c92064a016c0df030228a4096802d164206441258a47269904b636888f7150a1c94235826503aa04b406f821114660c2c8f687cf23061d243f5907f07d21a341d9894884cb1b4447b8a850e4a11ac10880df04964d3441b87d123da4fec404418184ca2a241c2873d150a037c15488f70da21c9457e8ba103020edc3318a390f82047a132caab01be0e3442a821101be44346cc42418482237437b4241842236644388749221a037a0c0c18104230404542412d81be0aa41db8bdb130d040610888f70196037c154820902021e3410b8375062e07440ea8bad025a1b6c1428e9d0e521f644228660842323dc06580df05520824080878d0e52085c10886c5048207441e7871e8483037c0ea812d050a21e4120421182020dd406580df042207440ea8bad181e04b419686f3050a21ac3ec88450716061c2c684bd0cca1724120cd2f0b32341a108c10106ea36040f28aad0d1a084210bc7290cf9084606f86d70de621ac42288f301be04b47c9811e82030404514419181be0aa447b8cd704120902080c8f702021e34542410182022aaa096cc051a61040647b83ad020239541f9410187e62a1406f824b01960aa447b82090d0207941938199050a04041d9929e8203037c14288f701960aa41048101060a064409687cf108245ac3468db283cb29442cc8a4a82030c9c06f824b020231420ccca950b322aba096c0df04960dec8f68f75177e16645e140df83322a1429988f701be04b4108868905a224549e8821704161af434f8264825b037c5428533105e079401681d10259084654285330d12037c47b89150e524f4435f86bb1f1e3b5c8138bb504f5075640c8c3c8333037c18b88f681bf2a140f283f301be079429982b911ee02b4108819903aa09143e5839f0dee447c18e41d58422366447b8b3f060a0b620ccc8f705f62e843e5819905b1037e0f285330572037c00788f706d21c04149870106d200b415c821111ee0ebc9ef819b1b8e0e1469a8c9d025235540fd8925048a460c59f87eb1dd1037e0f28ab103ca14cc1b681d518420bec63682b911ee02b41088b5f01be320c1c8854b0a8a47ea1c8ce371fce151c48040df9e6a28e421880df19010db647b8d030195075652881e50a660ae447b80ad04220ebc1b68ba10f9609140ea436d83ca14cc15c88f704220db42ac833886db23dc056839f0dee21ac43888310e920c741228478863b17ac1fb89d08573) (ReplayFast.packedGroup 6 0x3b5483584910a9201d413d897b0ea21d540db8c7f0fee205c62784470ade0c2c31f885c812316d42839071011e012c7a38e1700760164039874f0eaa1ff43bd8823102e49847cd80dd20d612442a4860b0ade41b47919139084e2084983857b20ea175c02e935b1fd20244437869b041e403206ec5b520e2385c898857b011e012c7a3803b00b2037424b9075093641b427c854d1a2216ac83b81ed0f6241a20eac04b1e8e00ec283850920de41b4245854d04e9073e24e914e839b139c01683c3201907260258f471fd206cc70b80eb00b241ac14590710a0e06be2de852683473e6c99c91ca8303016494691ca822f012c7a391730efa1d742728404810b137c27384eb030241ac76a875f0ec21d7404080ed23761e640428fe925fa045a042c04b1e8e043c2558591010905568b98f9a822f41b4033804b1e8e016483984f903c2017c3b48f7d05b63e6c0fa8c08805b141c02c802d1c2e12dc292402d822e41b4283804b1e8e016403880f102aa1d3c3aa8799005a06ac0db8ed50162343405a80211d62135c839865d1f3607d497b935b18120a641d38fd0805b141c02c85270b6a00b20aac0f100963d1c01d850700b201d42408524822f41b40fd804b1e8e3fa408781ad03b6045c70b803b01e2068c3cb879523be1e2403a818f02aa3ac20d1c1fb20da045c70b80f100963d1c7f481db035a141c02c82030b6a148c24085910c4d045e7f485070096016425b852320e6045c76a804d039e02c20c1c05120d506060258f4709be13ac2028ed4825b0bdc181905f025a41a2028c42100a212c46bd41558af644c20a9d2fd20d904b607a924c822f012c7a380410102140403385b5021e079c0d9811320e216f480680ed09561ecc942879505520b6c3c4818f24d215ec1c182810546369482e411380963d1c08785010a9a1ae42bd913120d6025e30590bf250502462c4847f10421b14314405f8a9a154c02f907080b705d470b404b80b641b4284809122b2012c8a440918046146404b4083807e08ea02dc04b01223b5402d82651f35016e04b8023010641c402d906b0906154428c8a708123025c041907100b641ac24180230a32044c04841158dbe12aa089c08320e2016c835848302aa385c306874f0ffa079204bc04b12c902461878f9a80b74ce4836808320e244d470b848b010644d470b804b1a1a3b5499c906d00b641c4306874f0ef604ec08a81171f363fa42a884a88107024404b8083022641ac02d841f244642f4342834c8227044c011816f1c2e025c76a803901d616d42de900d20e60784096906f09fa106427181531fd2060c10281a30302203a0d1c3e520de012c260857b034607dc83483e71f42417a0c1c7970303477c3544153835e1ed2096d46f0121044e15480590046012c0b78e17012e3b5401c80910b6a35d42de85bb0a12128c8069073024607843d98923035e3fa48a79295022e10a40d3409780b2008c025816f1c2e35d480082670d12025c81e803d0b7a13ac78d900d20e641bc16382bf01e2078427e808720be417416e8d1a812f008c02c804b04ce40043448d7505963c6a048c08320da008c025816f0b7a4034839809120d605642ba8f9b0aa608043654091804616f4806907302de385c078906d090e00fc03a812d0e9d020e2b980228097025c83580911daa072480681c31fd2076c0e68023035616d402c8d750096385c01f80f104061e5c8ef80750902124475890710a12149427a8f1a8097024476a81c31fd206ac011805902de41c40258509094e05547cd8525022616d4275906f20e6160c2a784fd0d71012e0b79071012e41ac0488ed503863fa4011906d0906012c275851920de41cc2c5854d1951012e04b906b082e05bc838806701223b540e4900d03863fa40ed808300a606ac01180590166054c16193a7207a4174839804b0452182c3ff81810e69054e2da905f01ea080c3cb91cd03c9025e0488ed5039240340e18fe903b6073402981ab00464ce404b80c7a26a385a04bd06d0b6a35d407882030f2e1e648ef8097207a4b941b1848b20be41c46de8f1a812f349c66882bd20be417427c84fe812302447f481c5012e40340a98e1701d6031c8358023035616d402c8d75030641c42568f1b20e613c40f0933908a6080c83685e10bda19fc3cb852520ea0dd441e850b0bfe197a0c1c1ab267241b4245860d0eaa1e6492490728123025c80681531c2e00e407580c720d6024401181ab0b6a061c25581d30f2e1e5438591df23761d7430680990902137c2e090bd20e6056420f8f9b20da044c2194097818e41ac0d58023037a3fa404b81e30b7a41cc838884b0efa1e249a1857b0b0644c48374153818e41ac02c816f096205540b38182818f031c07580ed03aa385a063c023018e41c40a98f9b02de011421881ab0b6a016470b85bd201a0dac3cb879523be1d74306921901323ac483a84df0a1247c20a9c0c702b241c2063c0c71f360a141208fe9004616d4248860d0eaa1e64255815320190a160638f9b035606f480681551c2e0a44839424182aa385a016c02d0405031e063854f20e5031e02281ab050a200c3b081e5013241b426f84e320de44e42bd82411fd2078c06342418a1206ac02c81bd20e6403414882410a490a160d580230b6a45543cc84a906d63fa40de900c84f7183407592c484cb)) (q (ReplayFast.packedGroup 6 0x1ddc2d84003a0e6016404580031c2e00bc04b938920d9025e02f9072805f129c25b906d0a9a41c2001c08b01760b6c0258f47000a41ac024802d20de41cc27e80c50006120403a874f005e41b4487854d0cba41c47cd84b50226025c83a905f00fe00642ff402f8902012c7a3805909461424252907120ea498403f8f9b012e039a001c071000a41ac01680591aea00bc2498eb120ea142423e860f23e2184c83b800306a60bbc1749069047e4172017c00500e20b6c025906b20e607ec02c80c120da142494a802f01ce025c0bd40c180963d1c02480bb00ea1d3c16d802d20de13f402c890f0cba17f47cd80970376142c0828008812f00b483781f5250e0372045c0bb00963d1c002906b009200b483780c71f36022c70b8097018241b4758827481830b6c02c8509252a11f4538802f09264b2c83a90690c1e0bbc83b409780963d1c002906b009200b4837907309fa120403a874f0eaa1ff440b92b320da128c83885b726f1022e016906f000a41ac20c907300963d1c0458481094e12dc836892d20e1022e0638f9b0226417c16d800520d6012c7a38097021e3fa404581f510b641b453884830259025e0638f9b0226417c8a0903d018202ec002906b20e60784016906f00963d1c02c809720ba0b9c174822920d241dc67f87b107ea1e6404580890b6a3aa41014097818e3e6c089905f05b60014835907300963d1c046811720ee0bbc83481f910b641b408e8097025b058c838411d80963d1c0d581b7240a3b5208bc02d20de41cc27e804b1e8e00641fa81f50b6a3fa40d6879c8227016417082dd05c641a482e9077011a1ec2063c02d20de0014835804b1e8e41cc8b980c51c2e045c76a8db700963d1c086802d20de13f424084a7012241b2062d1550eaa012c4098f46800b41cc0258f47000a3e6c062917322aa1d5489a88131c2d03162a981de800b031c24080c5005a41bc83984fd03c2021c6ba91351c2e018407881131fd2022c0fa812d20ea04748389339000a41b42bd841d1d4a06a406f87e30e7e16d42d391cd08e217f432b86fb08d6148206fc08b00b20b6c073850b20ee0bbc17480df20d104760788061005a41bc83984fd03c2021c02c85b703aa09643f14005a67241b489a81131fd207ec002802d20de031c89a8e1701e2018424080c520e613f40f080870fc61da42da880d0c3a137c2904005823a07d4045804b00b20b6c073850b20ee0b8c17782e920be41a482e92cf274a0eb4002412d891a077a089ce1700963d1c016906f20e6160c43740c7818a031c83881131fd2022c09681f502a605fe0b18e1682a700b4837907309fa07840258f4700b2018401d80f100ea1d3c3aa87fd0fe601f43cc82db0406039c285850920ee41b420e9255266a169c34a84c6825b031c83884ad034629c2089c0c720e241cc016906f00963d1c08785830c4e16c470b878b2376058c7cd843303bd031e062907303c2012c7a385b7018e00ec11d91e11bc503160258f47035606dc6868ed4816b012c0fd817e811f138c427408380c212440789193010502160878fe880b736dc76a405181da03c41de8ed4805b0144a3780b51daa016c806804b1e8e06dc047906b0092014401684df010a385c758827a816b13ac02d900d00a251bc016405b80a2016402d8ed50a0e13ac0d7405b811e01440ba805b0902453c758405b809601440478f4700b63fa40d981751c2e41ac024827b09be072202dc08100a2012c7a3815f1f36043483981eb16760b6c05a906d09f2154c8dc80eb00b502d6a378050812310cc2a98785100e4aca047c051039e141c25681cc80a3014476a8091009a02d4047906b09da128499f408f818a06ac05a84270a1a023c7f4907303ce012c7a3810f00a23b5483892830ee61e1c0c7857b288d03160288ed50122013402c8d64816b014476a8091009a01646b2907320e241b4048804b1e8e023c7f4810f0356025c0c14091a0e6023c7f480511daa41c425e80590122141c275819120da25940d5931b0225023e0288ed5097a01646ba850709d641cc04781ab113e02c405a8e170122008407980f109ae417c806868307fe0b1c2df8222811f054c2c280511daa41cc2759071011e3b5c0f7889f1a1a403470b829120d5023e02c80511daa13ac604896502a6014476a907309d6141c838808f097a06fc63e900d03c2031426b812d1c2e03c4048412d8cb60b6c02680f7006e0aa414a82250bbe41741468b2d025903162db804b1e8e1054210842720d641b42a484830a9a03120a9c0511daa41cc275850720e2012c7a3922b27de44e426a81bf20d641b420a900d0a92120c169405180a240340a9907280a312f402881db20e5014697e907100a241ac0f681f182b63e6a0f6d06d00963d1c83981e5a4c2455c3054153897a076c0258f4720e203b40f081b70b6e080c028879720d64734305815283b7385c0758090832341c40258f4709d6247c8a7849b094a129c83590750a22385c2a480f320be0c8481e85e315210246048906e81bb012c7a381f103ea06448064091a0e2385c02c85070122149c283804b1e8e00ec02c8d7509be13ac27384e91daa41ac248807504f61d3c0d581b703661f7c3bd900d1fd2498445782231f360b6c1f283f125ee41a41c181ed07810246838804b1e8e385c01d85b50122137c28c84eb09ce) (q (ReplayFast.packedGroup 6 0x1804559404d8e52271459f86891f8a188c89682f11dae3022025c78d075a1ca412b80ad0d123f14206912d1cba132476b9027176a044416a404997c24fa2020c07f01120234796800d11bd00be7ab93911df64254851896f04c500b60178005a4f617a2001c003008241aa001c0490902012c7a3802f1c2e00ec001875100f1000e0258f47009a41c42a4802f1c2e00b48378419000a012401d8481094a41d4050903d0006403402c87f7233610fc26f84e31daa3d6c0d581bf010a4a0a026c04909460012024c04d00920104835802f1c2e000c8068059092248bc838404d800a01248ac802100963d1c0178e170006403402c8d75009a390c30680f31daa417c05881cb256a36b2026c02d20de0134020906b0832012c7a3802f1c2e00ec3a887f7019501360028059018d0126284800480834ce4002402f800640340ba9135000640340f8907120d6001425380590eda40f402d804b1e8e0434031802d20de1064024808700821cd43be802e808300b4837841909c6012c7a3854900920134222810d048e04d40208772809b012c7a387f500831dec017d26120e50016001900d000a056c001900d000a41b470b802f0916057c838402f80963d1c01d802f005a41bc836941724a900be001900d000a057c836819920e100168368003201a3e6c01780050aa205d48384005805e00140258f471f360434016906f20da107427d806700064034043805124aa01343be880d0eba1874261857b0cb641cc2c18fe900be06ac0df8ed500820264077809f0e6a417c1548225050640e482e405f800640340f781eb00963d1c086802d20de13ec04381a502ea41c40f2848920d641d49778d0d01be417c3c98ed4809b41b47cd804b1e8e0434026405180963d1c086880322aa01362199072805f3e6c836802d20de012c7a38e17007600bc028804d24a90146017804b1e8e385c01d80051f360434016906f20da107427d806700064034043848b091a41c483a836720ee41cc0f58433251e1df43c28225101a201c26184710cb63ab434a91b901e603ac82f8ed5056e40e2017d1cb1f3500160258f471f360434016906f20da13ec26f800520d6138c76a802f1d620244839404d9006201c8aa875914f63df2017c04b1e8e0434016906f09f6000c806804d113e03e40ba81ab1fd241c40f184830aa24a0c0a18772800b3e6c26f906d000a3b5483981eb000640340178e1702ea41c42a884b100963d1c016906f09f6019c02c8f7d0f0a46ec4039255091241d4977905f0a4a37ac2859076805f00b4837802f042241c2017c00300a24032002cf9b09be00b4837906d09f6000c806804b1e8e35d468681bf1fd2078c002905f226a385c01d80f3005e41c4028c4ad25bd00be245855100ea050c3a740059a1a015c6de81ca800741cc0f0802d20de012c7a3800520d60124001802f00a2120425b84a31c2e41b4078807523be1cfa028c02f00060014835907303c200b4837804b1e8e020c0288ed501da138c20280bb0ebe1d6c2d391bb00fa45cc030817f1f3501460178003000a41cc0f0802d20de012c7a3808b20da014439f808f2376017a045c08b015e00ba047c00300963d1c002906b009241cc0f0802d20de014439f91cd23be025a041c08b010600bc001802d20de0014835841900963d1c024907309fa078405a8ed5015e41b4028873f011e47348ef880d098210dc04bc07524aa025c70b40af805a01646ba80ae816b1064271840516121302057d2950852008401985090162250c38581c7034e248c05740b189ea048c9a0408f800600b4837907309fa0784043806700a21da2045c083005e00b4837800520d61064839804b1e8e3fa42c185b10f161e448dd881504fa137c27184371daa189c70b8163113e03dc7cd88ed030212a2041c04b1e8e0014835804920e600b483780831fd2043c0d68583011604ca041c02f000a41ac83981e1005a41bc0258f471aea02d42da80bb1daa023c07880f51c2e417c0268dbd1e360b1c041408f816a00bc0478f9b02c602c205dc4e3045502c62da800300963d1c002906b009200b4837907309fa07840438e1700c21f8c8e781ab23be3a9403a85871d6214e494a408f805e02d42dd85b50006012c7a3800520d60124016906f20e613f40f0808700b235d40869029011e46e40d58ed50aa641b494a8033004210a40d380b1081202ba05ac02f000600b4837800520d610640258f47009241cc27e81e1010e0164290852909be1424836806700a2473c8dd87f9087e017e758816300be0552041c1c70f4900be838800520d600b4837804b1e8e41cc05d8fe90182021c27e81e10006020c70b80b5018a00bc2bd8ea5035229c42479075075207ec46481d6818300b48378087000a41ac83984fd03c2000c0418e1700963d1c2a484190902129c169906c805f00b48378087000a41ac83984fd03c2000c83880831c2e012c7a385490b6e030440d80dd090200bc2b640dda0e2030440d804b1e8e00b48379073000a41ac05d8fe909fa15242db841900b202d4062829d0ada2094241880d20da1304063c509248103160fa802d1aea15349ad906d0a124a5423e842926ca161c0c640c1805a41bc043800520d641cc27e81e10006020c70b841900b21ff43f988230c16130414e906d09be00bc9cc40bb821e06b42c192830117) (ReplayFast.packedGroup 6 0x384350814d008637a428c86571efe4f1402d81d100a102160308ebb16e60164393934f01072074353408180f214ba02cc7270102270c6a0872105ee042402c4081875a44840308ebb07a632d41e882fd0212023201fc8e5206500e601c803f1e09018603c8fe318d21c9c07280d301c6141c28a895d0a16018429f407998d21c9c03c80810106161c283872718d201e404080830b0e3aec04383ab010a2ee435d936707ae19c418a80fd2435020603c83ab1fc631a475d861b032a02041e8808b05fa2ed4046c17116e9022e4868c24810f1edc48a40858e4e31a403c80830b0e0eac26b8033034206240678b730c05020e362853b12321c7a03cc3ab0e4e16242c584550d7e14e488e850f00f2135a040c727138625745da407d972a047c477859f170e09345b3807d176e0214567862101060c2c5a985570a8a02044fc88350c6a2aea042c1ab0e4e1f14344912d1cba3b5c0258b00810701f45db824d16ce047c567833f06162d4c04088351bfe14645bb407d849a2d9c393811f18fa0d5480d8acf16a63574185807d01031f743f78937168e3d0c3d6407d8f7e21043a4910704de091455d85fb1add01e61d58bb880eb1ca4a0740738c9204f2038c5710045010e02192ea80df3eac2fa406b885e354a033c2bb2419018e00b838126c60b5c53e406192a604ac02cc6c50741013607680ef203d00ee3948be8806f1dbc07d40158ba201bc1288253066e134c01b40138d0a1b4c01482091be2005c19783d51181003600a803b001a013400993eb00b24d5435988330bcd01661858a1c80770054009804d001a1f2c4ff4015919a0054185803b0026003401e8987119a0054185831904ae49bc183800e80a7164c505403d8b6a008a01dca090b3e282a00ac015002600340268a2527d6283200ac00d009a1b649aa4013801a013412b831909b2016403086530cb217f4009801507020d0c01e900502d205740b98f411f22382c01d86d90de621cc3f883ed0b8500ee086803b090205148aa875500ea02e405e846d094a413201ec00d009a016400984d9119a0fb43f587ed10da1bcc35a86d9007a151c548403da30600f200ac4d904ae0c648239019119a0fb43f587ed230621b437986b50db20054094803d867a2e6a00ac257208e3d3400a89870ace2a4200ac21508be2a440978b9a8027018432c84810ca617f402c84d9009a003412b831900c601c401e838100a6382c035823b0e9e1d448d687f700263e441ac815706ae40ec7a0904905d609b400a892900cd004e240823b0ea21fdc3a7877b11c61e8c3128013209a157424f8443209501ae01f8067895e412a029c8cd00a6284c1248a2a80a7120401e81fb0bfa155c029817d06b20d5c03380f1047601ac3a88f450fee12bc2529061123a418a033cdb51c2a38c411382eb04da1e9c3fb8481095e1294719891d1c69014e03380e901da03c40ff8d9b130e014c28c80b280cf120401e81570bfa019c03980791b9a38fc71a86110f46154470a87830f0a089c8cb88071ad609b203cc5fd047601ac3a7877b00f2184485987a31f5d01e67cc87a320c501ce2fe860f0c2e38fc035906680cf120401e81570bfa019c6e681dd028e129471a406782ae12042fe823b0e9e1dec2578073094a019a039c5030f46243c7d3406784761d443fb874f0ef642a47d4862511c6157445e403d8bfa095c8238e2f007a03c411d806b0e9e000c3fe86110c2e429484d806708dd01c60fd855704ae0d0c36d83810de6411c0c28871119a04a43a4878f221a2b2a031c06109721962030c05909b20134006831921460e04030806280cf157454840618686428c12b904f0aae284c515824900c238f40b681611ea23eb408688630efa466c54e855d037204ca030c1fb0686428c03880f100c201cc0be8fad0e9e04a40ee877b0c4a050436c832b1eb9018e026831909b2003412b904f119a0fb43f6886d0de61b643f78749221a2c8a030c34306b20d5c8329041214d016626c800d1ac20136006890700ba0e0418c863f09b218fc5558573213e24d4548400d8632095c46a936307fa100c01188d50632411c1c088cb1b050016006800506320164815857b09be01342c481d30d8a1c2c38f871b06061ec407383e1002e0e0446a90991dce40647d283c51fe5013663e84f7099a001402c902b001a06ac26f819b032a161407382db00c2012c0268c57077e1c1c3858fb1098a018c00b83df0e460c0464680a9006e29148218d9d06ee194c7f740638632235403183df0e460c0464680a9006e291482193630805018e1c08ee7211e411c1578a1880c30c6437486eb08fe005c1c0815111aa42647738fa52032428484d88d7010203b402281dd0a0227ea002c059205600341d78029015a3f1423b8c9d1e6a13340cd81951cb2039c6f0825b046608c477082f705ea1c8c37486eb08fe194c55b8017070241d40028aba80b340ac02c86c50046017e025820c80b3016402f8e5d0382162202fc7270045016676b902b01ce012c011404d85620f7c38f404ba6ce0c0c6a0400d84261ca402c902b009601348948f8f224e0eb472a878d09be017c3f3840f042e097c65a851b0146040c48386591aa2356c00687a080bf40ac1d687291cba0424394831b173e2bea02dca19157a29649b18e4f145d0166340824d0201014655a8a531426)))) (q (q (ReplayFast.packedGroup 6 0x163c37480250b3a1a1428e8004804b0004766805113f2007c39383550c322fa46f48ebb0ae6453c0b8816f0b9e1b4c2e282c10dd21b342c4802d038a0d1c1af87130c5a17bc07d88d50e7229f200fc025276e000476686a50e4e2fa416089f90b1e1ba40288ebb003e162c2c381f726b21afc07382b1003203f40cd838f1a7e0b3c39b401f800227e42b98ebb00a21c9c5f48025276e171476686a50b1e1ba499d8de9005a1afc366859d0a3a2c047cf84ef09d2001469f813b0762007c18f83c6805b000476686a50e4e2fa416086e900a23aec2c481f705622c044a68078804b17140008ecd0d4a1c9c5f482c113f21ba40288ebb07263ccc3a18b0101fa210c31b852d02e2056409c80210b0e453c79b8035054e281c79b803506be00346f6859c8043106c24240018002008400ec5752241000600e802100c644842b9800101c24ccc35382770105000675d801d00424484012806300a2011400086c50dd61c642c3858926b615cc32b804280033aec010802500c60144393871f0096039c081800107c63cfc0a88f1e8003008475d80630096039c07e810300b2196c58087270e3e01140198395003a0064890857308b600942da8f330a7e35142698667005a0aa490d82cf0e1e1b3c29d85850e820024003865108a621640008165005e425411790748003303404e8827000237bc6d588671bba04547024001807200fc3d980011d6e3b7c3a98eee805b1c9c7998051076200b4389404580c60112019c06300660116361866d00b100ce00e8ebb004a008463e91210ae6018c02880330f5a35040a886c50b0e195c022404d80b62c3a022c57300870e0425e868d0e4e05ec081869f00da4d3c24b8017289a00240039407008500ce00e8ebb004a0084a0a91210ae6018c0288719060601640738b0105fa32b432b862b001900763938721097e01449b386c50b124d642c38f770042018c01291210ae60074a0a822d0066489c9a7933b092e13a400240338e4e1c8402893670d8a16240fb802500420074a0a846505fe12fc9bf81ab224215cc9ac935b0b0e4c1c3618f770b6a15ec004803303ae1c4433b80171576194400390831176209c0468081009a064a019d3670d8a44842b9933b0b0d007601091210ae600943938721097e01449b386c50b124d640fb935b0b0e4c1c3618f770af6021c23281a126fe0bfc00e803301160024030808f008a13ac6df408f8d8a1aec89087270fc22122022c5b50e220ec433b82a9002e3cdc55d84df0ca2001c84188bb104e0204412875d011a01346e4809b008a3d82046c0ab1e25022e0288087045a0084890857326ce1b142c386c31eee018c393934f092e102a043cf77004a00843938721097e01449b386c50b1207dc9ad858707b63024042c1031e3d02062d785ad08c6141487e40638a0e142c48b4025804a018c40e896480c7009401091210e4e020428a80590d8a1aec2c487e100c61c840fb838f268d018e01080810a2a0164362858709d237a42c486c30d76146422d84b322423aec183802502de4edc0288727010603849a384091a7e229c0314081804a02049b3850b00b10206362858700f3452479b405980961a9c9b34025804244840288727004a1b1435d86e3242e161c2c48507038a1f8472e80590ae601e4116852480f31b142c385070e4e1c649a485cc80b30144393867f17720032012c021224205bc75d804b26ce00942c385891dae07144218b01130a1174269866723323bac36980070ca242f40048d511b12121c6c24025a6ce012c393871f00a23aec35f8025038a07dc0e1819b0e26006415889850cfe19a490d87030019009636687270d7e00849b3804b0e3e4484028858b130a3414268866723320ebc02c851f0cf2451c381817102b20dcc9dc8025001901662c593670042012c285898509a21c9c9a740219d761c9c0108059037a16242c586c5118a017a02cc021276e0144393805900f21d8c36285dc80f300842e293b702ce3aec3938f9f00f21b1436185870b124c1c0408ec316760f6c3908d450d3e36446f487112292229c3298960810305ac0104079804205ac6784021804201663d684bf0e4e3ccc1c98ebb042a223c015402d8da60032010c02100a23aec393802d1e0e350439086c50d1a161c2c484bd26b607bc10e869f00da016455b8017157601e4329940680f3290c60b8e9880b33c1c1c040439576290c60186dd10720e72016c21d1d7631540f9805126ce1b142c493590086039417f83db26ce1b142c4935b0b0e4c1c3618f770042014410a8189006601640b9800d16ca005c26b8abb0a321944016406189ce3b3a021d3670d8a30242c34021804216f4386402180a21c9c0108f7726ce1c8436286c30b124d6c9ac9227008601661c08d56808708540f98b3b1bd20f6c0c48043003a4a6ca2640218a1e0084353821d041e25d2010cd450a1e01443938df900961a8418186c50d8e1b0c2c4935b00420d5449e81890066135c1c085bd1bd2146407f80d48043143c02586c50b1237e435086c306063514393805909ae408c01980211b2208540c4405b8b3e2c72010c0210066462c32a40598a3237a42054051843e0184393805900a21c8402d8cb480a30164028805b8a3a2592028c08100b2018403c8fe318d23aec3938b73196a2f7c783840f0d8a161c2c48187010a) (ReplayFast.packedGroup 6 0x432a02cc4db0e124c42016c02d00b22a8a016c08b0e4a0094240857500e6193454c805b01462a94233802d0ab62a3202dc05b1519016602c8a8c80b7368c23b854080b302a405580250c8201641f280a3004a10ec320919d1b4217aa02ccb8b16260c2c1c687470fd62812013c3cd0e520d540134025804a016402d8097004502be7b88434812f025c39380af00160d540588519048a067c05980bb0c72236455240bb8de621ac8c191ed287902ce1ba86f310d6460c8f689b30b4630ba057c7270d0e1daa02dc02500b202bc04b8009004602cc31f82df033e016c2a040b581a2034c4e7405b875e18fc37988710e921c9c9e488fb26aa016c182868d0802005c14a9262816702d40598cdb0b3e33da059cc4318f633dc68985a10aba02cc4fa40b5928a1c9c1d38be70d12466436086bb131d02ce134833900ba301a057c0231fc602bc03881d108220eac34589d6815f145c00440718ae6186a02cc07115510096038802519720d44011404d9d722422012c0af004a283a01bd17b18f10096059807100160034012863306ea25e447a805917ba113415140258146009407d918b033e03ec12286f3085621ac34687bb056609fc08d804d002d009675c8025048a00dc05a40259d7207645308025016902ce0388097001600340598aa901f600dc0518eb9016b2a9c4598aa481672aa45078a4f048a43048f687cf0e921efc159827f019902be04b8071015e2aa47f180b50166067c379854110d61e348c18031048a02e68f691d7178102ce55480b51fc60f341d280b30d2200c4122802723ae0f22013c3a508ae270c10d82b5004e1ac2059c0b30f1a166c55040b586ea18e401d8aa4816724ac4b440b18a3203ea057caa91546368434b409796de025c7f04071944e002c39280712286435c03c837d151a2a8c51d8aa5064a0fec50780ab8b3e1684541847712d102a60458a608147430450740a1a516008a04fc68f15790276122869c80eb0ccc07d4019879a1c8400c8074812b047c5c3899f17522d4c04a8ace8137401c38582c08133173c36986eb01ca1a941398a212876192c1a940918e561702047c6ef0019023633b87670cf50046105801081171cb4011821f2695021e0118001008b008c0438375011602340cf8513011e1bcc10a886b10e2460c3a480910a32144c2ab80d917ce03ec7f086d3048a47b419d83410646151c61c8a6d0752049c4438de1017e1bb432580450a7902461ba851917ce03ec1c383bb1fc1023604580910b2a164c043802306ea02645f380fb011a1b4c12286d916f2475c3798be310d6460c42291ed067630b435b83a91102466204cc335012f146401140918b2a164c01186ef012219ba045c0230dde022c337808f0b261654048c51919a5023e68b855d19f5022e1ba808b0a8a164c0cf89208117022c3cf408d932233a2045c5e100460dd4045808d0ac61464004408d97124fac588408b8e5e1bac011855706ea022c21889210db22e24a138e3681171a2481588b0810f018404387d717e1021e03080230aba158c04385a30b2e067428c8cca810f278c2ca819d0a32274a042d4131a15020e17b85368103231c508407da15629da03cc6e5079501b61d78bb880d71ad4034c05d0de5018e3e6886d1ee2065c37940618002008a009d3df0025017e398877480b718fc355403581c600d202ccdd903f901462ed8ca0809b1bac3a2404b8da60a92022c5d90ef1010e38889be807f1b14391403986e2185201ac0e5184900ce370813e802b0cbc00a826a8017258c01e8a7514de002c539402f80520aaa016c319215d00ae31c80258de621ac43887bb0e9200868838c8f20fd007e22488d2800b1744034823308c209749078f348003002c393800117d2014400288db002d001600f80011d9a1a9439382c11d7600142c481f71601001600585c500a2007c00280011d9a1c9c160858f0dd23aec35f8021004a102488e87c50056236c15881f70b1613ac4464025803e000476686a50e4e3aec0128f9f1601009635f800b00a2007c393800105821ba41d888db056213bc5ff40218d7e007c0058395000a17140008ecd0d4a1c9c5f482c113f21ba40288ebb02ee15cc0bc8d8d16023e7c0fb858b09d637a427783b1026e02743e2401f801600142e2872700020b044fc8ecd0d4a2fa42c786e900a23aec4e6852d03ee039c1588f3f28c216f4042400b800a000476686a50e4e0b042c786e900a23aec63e805f282a002c36685891dae093c073834f06c2040c0bd400b800a00043748ebb0b1e017ca0a8051003e008418384eb0015008600f8001000a3b34352872717d20b042c786e91d7627342ce81f70e1e0bf200fc00500021ba475d858f00be171476686a50e4e0b04028858b03ee039c656800d000227e42e28ecd0d4a3aec39382c10b1607dc4218be9000a1ba42c7805f01ce32b458082fd0e2201441d985570d1a01ac319801f048a36e475d80010b1e001476686a50e4e0b042c581f70dd2017ca0a8b01030e17141d98be900fa476c61a859f1881007e07d804d21a629aa002c0010e4e0b044fc86e900a23aec9db801f000a162c2c381f7004a369c158817102b204e401040258b9e229c3428964800b000400f85cf0da64edc3938be90dd200141ca88a709d21672002c72700022fa44fc8de90ae64cec00f86d30b8a)) (q (ReplayFast.packedGroup 6 0x4e01480410046004c000881e80271bb400f86d30b9e0cbc36783a900263ffc10a91170d62012a020c029008a007c7f1803910e61fc4435918301f6091402083410252172c6bc836480832ba42cf8aea807f0cbc01f83d901324cbc04d4005a3163dfc002932e8053007c34386d300460e9c8cc401f803e1bb401c88730fe221c43a4805d0082008c3518029008601340008a60809b0c2c83f8b5107d1010e011859319622972014c041003e00a4022803910d6460c02691ed048a008c351831924de010c020404d8046000449740058b9e1b4c00289268083011401c886b230603ec12291ed1491007e022803910d6460c00f80fb048a47b4212859f12ed007e022801f009a22e434285cf048a17e420384510da601044b385970dda00e443587d923061f0c0da933104fe0b244818a8c809b16842c9889900870d1c011404180c2510200fc061008a00e4435918323da510200ac01f002a173c03a80410c963ae402286ed00860cbc74a837923163dfc29e804d009e45940cd89aa809f1b4c5ee80c91f01013602285cf00ea010475c801500860de41d489aa808700e44359183048a0de48f68c1d0b3e306a00fc045007221ac8c185cf00ea09148f68eb9003e035c45f401f8d0e173c00f807504a2013400a80411d721b4c5f088eb06f2317a00ac045007221ac8c185cf00ea09148f6864b1d721b4c376833b06820c8c09480430d0e0134128805f004615cc0279439002a1ccc48185a9042a347a027c0450086008c2b986ed0d0e017c154803910d6460c2e78075048a0d04094833b064647b4325848100ba021c027808901ae238465b404f8c961bb474a85cf00ea09440268eb90da61ccc481812511da275a021c04311b2008a021c045010e0f942e780751efe3c543258eb9008600e44359183048a0cec19483230682120436986ed00ba0d0c18c80230ae6440485b804f21da090c03b8e6d00f64222027c54b09c229fa01fc699065e0f6401f8e94808b008c01c88710e92017402290e114f101161e78727000201142b2835513fd00e602880550b1e017437b80870d3216cc1c9890b01ce147402a805d0dee021c02884230b1e0004034804f0db21b546ea86990da6255401c835f0afd0156028806900ba1bdc04386d70db2250417c80d119de15a447d8a7080a301a402e86f70dae1b640288d1d0ace33ba028c04f00ba1bdc5b8805d0dee021c34c86ef0cfe157c42f933911a5013e2f0805d0dee021c03486d70db21bbc0278b9d00a201a436c805d0dee021c36b8b9d27ce23a4377800d073e0be41c98001033e02d42cb899480a34f9c64c800c809f017437b80690db21ad4359804f284e0cf2027c7cf106a17942a28a8a809b094c71180fa807b3dc40578593177d00ee3698245009e215c3de805d0dde0aa433f85d10042014401e920d009a01bc32b803b0d32298c8cc876514f1014602e8245009e215c8709226809b091413f8fe30099013e3e6886d00d60cea026c2a90566441c04080010a32317a022c05d0dd6008c3938001008a1bdc4678b590093164c5ae404580460004022834511120c42021cf231a72143c8c584d68083173c2f085fd06861204325804100ba010c02493190be6144438484db009a3e747f1804f00062354162908f1a861ebc4168646809f173c32580490be601047f180432632144438484db00ba3ae424085e104e2013c8c588d5058a095484c8e2f00aa3b9c981909d06b6135a026c5cf0c9601242f987110a224c6414d40498c961bb40508449008201fc2278a450dda1b4c2e7864b00920144481805d0099012623a804100fe192c37686d30b9e127402182430892113c5228e9501562444298807706de0c0c7c281f901ce147c0114043808201fc32585cf0da61bb44c0877503d24f8c6b684490e2229145f08043093a1284055891104e20b241b7829b04bd010e020807f1302112436985cf03d22914325805900ba3ae4376805112062422020c64b1d72173c36986ed015202cc0288c53011a012402c89810eea07a49f184490e2221f40208911148a2f840928119008614ec7f88f57016e0e6c04a8ff507b90126046864b0b9e02cc62990cb009202a475c84810bfa013c725850b017e408c8689335100e1d6405e80890c1a3bea05ec64b0166432c24085fd0092142c0468eb9015202fc81190d1266a200c8aa844f0892173c02886d3122202f45f040bf8b9e314c98c82f322d2428c7f188d4811b02cc325808d1ad902ce2e780b30cfe1bf2059c64b1d723c8c868864b1d7212042e785e1094e126c7258f552632430c9da93031df50126054864b1d72173c37686291a7214c413980491e46128c24d914b1eaa4c6417993b510fa253c69e8b38809311cc2e7864b0c523ae4369867f28722554037804911d644e2055c12113e102a605580a90d1a02cc6dc40bd8686042c09081251f7246bc7fc408d8c96173c629804f1c9609cc0288eb909021b4c376867f28721444679806f003e062c02489111206049408c84d5011a3fe47ab8bdd241e0aa465d8efa8167192c2e78c5300ea013c13990cb00a23ae424086d30dda0d0c2ab8087097619fca1c8449089e062c02489111206042c090812505463ee47fc814921a102a632580a88157192c69c80a98946126c86a8511010d025e2dd8f1b059a4dd202dd0c31b2a) (q (ReplayFast.packedGroup 6 0x4c0128b2b162615a42a18d29000a2ca2009c01100ba00e4014802b002a00d401d83270b262c6c01e8013163100f601c886b108a0174061857d1e4d00ee39380010006233c1868a5c806b1c9c00080030ad6233c52e8593183d00560158029007221ac8c18001002a03ec122803b23da15aa00ad439002900c601c805d00220c4c63d402b8072017439380010022000c0158593005f0bb45ae402b80060fbc52e40298022023a010cfe117ce0e343fd4019800629744678b12802b147417c400d80021502001c023000200347f0800d0006008c00a80010dc6008200ac023001a000c00086eb002a003c2c98ba2802b1b5437186e90022008c393800300320034000835d002a0d542b24015809209142c98ba500562b1a006c0190006008c39380010dd61ba437186d50d76003401a8029005e0e8c0188015048a0d7200ac03f0c72005401e8930807f1bc4435803da306164c057402f806a008c0068003005e00c628c8330805f1bac0118001001a0044014802f0daa26940318f1910ae09144bc881f221a0ee2017c0230052006401a889d001a000c39380010dd21b543618355005e1a7401882450b2602ea014c023006a003400086eb001e375400686eb004600d4000800f0d920034001855d0d761bac0118019006a1b540008727001e00f431788730fe221a43e9886b0fb2196c78c8029007e0e8c69080458aee22dc1728348807f000c0068023006a1bac000800f1ac500f600880010b2631ea01ac00d0006008c00080350032008c39386bb007a01b44b2403d807a0034001802300021bac01f804197ce167c2c9824b160d00f6006802300021bac01e80fb048a00fe78c8386807b00340118003000200d62b48034801b1b8c01180011212008c28c8023001a1a4400c867f00021ba437186c306ba195c288806f00ce44c4955400d8dc6008c0008909008a1b8c3748abb0082002423380072276000c011938f007e00f4006858100461ba400c8681271e137c39385b50d760f946f891ef043e255c11c90331ed2116410380571e1900f600090e9087600f201fc0410dc6000c3748abb001244ec0038045004600649c7803f0d76201423387c5025e3da40b890ca8083000c0118001008101163718a9e8083120401a403f8ab6433a00cc6eb002e006201ec5931a5500d62c98024802f004400b4019804600043718003003200862c98ba88033008c00086e300061bac00c85931815006601180010dc6000c00c85931a31006637186e91576027c19286e30dd22aec011800119ea000c36a8593004a34b431d84670879000e3718a97004600d400086eb0d76004400b867f0042000c2fb89d6800700d401080fb048a1bac00880170cfe000c0118a5d00021b543618019003f1bcc43588710f76460c3a4801e8043000c0088023006a1bac52e80170e4e000437486d50d861aec01986f310d621c43dd91830e9200841d1809d003f007c8f6803c804f1bcc43487d310d6460c29a8ac30fd22b8449285770692011c1724021804600d400886d50d861ba4019800314ba000437988710e92443440f401f80422b0a001c023006a1c9c00086eb0dd21b8c36a82a906aa00fc00880170cb6009c13c869d0702000c122801f0de621ac8c189d70d22146415d8657212a25b47b88a22803f005c34e8a2d0c72007a01fc0230e4e00d41aa80010dc6126201ac6e3152e008c000803517ae1bac00886d500821bd44358035002e008c39380010dd21aec052803f00da00243218045071a3f82022c065163101063758011002e008c39386bb00820294036803f0fd2002411a8344807f00d401187270dd6004400b80a50d7601b400086d5090200fc01286f310d6460c2ca8fe121e20e1a020c035004600045f3403f8dd21b8c04240358dd6003c54840338c6618e432289c71945009e36186c7236e1c648da40118022145c0088061004e1e342a04027804e004436980610e5203ec0198fe3006a19fc2e88675085a052c11b829f023500d60118061006600d406980e30256275a01ac8950022008c07d80270da6018401a82210c7a275c1d686b0806b004401180331fc603ec01386d300c21ca438e803f0b9e00d201fc6091386275a01acf7f0c7a024c4554033a04e009e013803312c9009e01a8011006603ec01186e900c20eb422b80271bc2239c9a093ce806b008c019821b12c900ce008878d00c21502018c633138e330200cc63311ea01bc90688a28023008c01f8fe30082004410d88b500c21ca400c80b500621c7c01a8bde806300fc45a80410c3600440308729043600649ea80a7015a0eb435d80970061004645a8729019e038c1e9801100e200cc35d814e808300fc45a80db008a01041e88b00808300fc06d804500824322022c72907a648a400840418e52086c1d68041116a2c02021c50b0fc9010617b8286807f00fc01c88710e923604346805d0d5500fe03081d1082100ce18a8bde805304c4716401f9482299c00a8a55004609145d38f7123061fac1da83eb01ea0c943e487d30dc20d248ec910b006616d400f82030f2e1ea4a24401f9ee21f248ec81b10711005601180011a2a164c6774005803e004c1548005007e03ea002c6ed003e004c15480150da6173c19786cf07b2026404d80050d5e01847ff853d05420494014870b202900a637683d91fed) (ReplayFast.packedGroup 5 0x30002008a001c00700062a5a000c5751eee001400086e30e56142c0488607043a1f946fc88b109e2003414b4005800212bc6dd40018e061cac00580790012022c6dd864f0c660004002851900221a346d983b30026434c0074013919a28c45328a1d21d6299a008cdbb0c66022c002800f1fc200443a38a3122de299a008c595150d002e0058090801f1654504400b801600440078dbb0c66450c04580090dc6181c083939f1a823ddc64a868d1856010c03e902b0d0a136493788a50e8e22b2008cdbb2536006c64a400f80123c5464a40099eee00742ba850b00121cac30381071bf23254760800d80e60412004c00902120024041808b063d00262ba82191929001e01180010b260016011802d1552000e011800d000a0ebc9e48007000600e4438874900ba1c9c47d90e10801000e0068005075e4f24003800f010e0e4c02e872706aa00043778003001208540098659002222148cc8453002a1eac2c78743139e32b4197817102da171a00ac727001e0e4c0008f33016a048c072898480230ebc9e482150e4e0d5400480031b1608f40b8817908a632b46a88d850e86121c2958d88800f00440068005075e4f240038727002e01b446c83550dde0054328891a802b005400b40078e4e005c46c83550dde001c00ac683000223ec28c80e50d420a5444b4013875e4f24240872706aa000c0098d7f110a114c7998727042a0e4c24083af000202d49e787430a5636dc02d40138e4e0d5432c400f86960e4c00080b505f1001600680010022000c0028015033e007c379886b2306008400c80250026009c5938f71001e0102013c0110002067c3798727170a233c63d40258e4e000401740198022000400a801f033e1bcc393801880431c9c0008bcd119e2b62009c001004a15a400b80130022067c379886b230602e42f088730fe221a43e987d90cb61e3c098802115c60114577402180021c9c4678a60803f00043228024802b00840028017000200a42c980150ba2007c3198639105200cc443401f8bc200140088a5d002e196c393800100061bcc00f88cf048a2b5405880268053001436c86db0b262fba010c005002e00340098593002b001400b87270022000c52e80150db200845fa8b17171e0c2c5f986ef0c66021430a842304c20ecc01b4021800a0004007863f0de60084435401596222e245c28cec80271b4c33f85f6800b000c002872707b21c74346803910e21d2402e800100221ab400980530145004e015800d000a0ea401c805d0e4e0004008800327d6233c52e8c5f0b2623f4018400580520054015803910d6460c02e8001002200d43e183270076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34794 : (runProg 6 (evenMask 217) (s34794,get4 s34794 0) p34794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h84 h90 h104 h106 h107 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34794 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7398,(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R (R Z5058 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1649,(R Z5475 u107 107),Z1649,Z1649⟩,⟨Z2620,Z6787,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),Z7614,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1025,Z1025⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨(R u126 Z2806 126),Z6892,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4430 u106 106),Z7838,(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z5769 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,(R Z7006 u111 111),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z596 76),Z4929,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5367 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2306,Z6602,Z2306,Z2306⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3742,(R Z7446 u28 28),(R u65 Z23 65)⟩,⟨Z804,(R (R (R Z5077 u20 20) u84 84) u90 90),Z804,Z804⟩,⟨(R u65 Z1692 65),Z5514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6815 u111 111),Z2657,Z2657⟩⟩,⟨⟨Z287,Z4116,(R (R Z7694 u28 28) u111 111),Z287⟩,⟨Z1072,(R (R Z5165 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1848,(R Z5666 u106 106),Z1848,Z1848⟩,⟨(R u127 Z2866 127),Z6913,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4530,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5278 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5800 u107 107),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7046,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z646,Z4954,Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5390 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6723,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3491,(R Z7224 u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7503,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5097 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5549 u106 106),Z1735,Z1735⟩,⟨(R u56 Z2678 56),(R Z6839 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4162 u20 20) u84 84),(R (R Z7745 u28 28) u111 111),(R u7 Z312 7)⟩,⟨Z1113,(R Z5197 u90 90),Z1113,Z1113⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z6937,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4604 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5320 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),Z5978,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩,⟨⟨Z681,Z4991,Z681,Z681⟩,⟨(R Z1577 u63 63),Z5423,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6745 u111 111),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3534,(R Z7269 u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7580,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z5119 u20 20) u84 84),Z917,Z917⟩,⟨Z1768,Z5601,Z1768,Z1768⟩,⟨(R (R Z2741 u54 54) u61 61),Z6863,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u90 90),Z7778,(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5225 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1929 46),Z5730,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3034 57),Z6973,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4908 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1379,(R Z5346 u90 90),Z1379,Z1379⟩,⟨Z2248,Z6142,Z2248,Z2248⟩,⟨Z3376,Z7150,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5012 u106 106) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),Z5452,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2560,Z6766,Z2560,Z2560⟩,⟨Z3608,Z7308,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,Z7404,(R u1 Z11 1)⟩,⟨(R u76 Z785 76),(R (R Z5062 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1653,Z5484,Z1653,Z1653⟩,⟨Z2637,Z6794,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4052 u20 20) u84 84),Z7628,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R (R Z5143 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1826,Z5643,Z1826,Z1826⟩,⟨(R u126 Z2818 126),Z6897,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4474 u106 106),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u56 Z1191 56),Z5261,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5775 u106 106),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3201 126),Z7018,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,Z4933,Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6646,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3443,Z7198,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,Z7459,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5525,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6820,Z2661,Z2661⟩⟩,⟨⟨Z291,(R (R Z4132 u20 20) u84 84),Z7705,Z291⟩,⟨Z1076,(R (R Z5170 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1853,(R Z5672 u107 107),Z1853,Z1853⟩,⟨(R u56 Z2885 56),Z6919,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z440,(R (R Z4556 u106 106) u107 107),Z440,Z440⟩,⟨(R u57 Z1244 57),Z5287,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5821,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7056,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z651,Z4958,Z651,Z651⟩,⟨(R u126 Z1536 126),(R Z5395 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,(R Z6728 u111 111),Z2412,Z2412⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,Z7513,(R u1 Z44 1)⟩,⟨Z881,(R (R Z5104 u20 20) u84 84),Z881,Z881⟩,⟨Z1741,Z5572,Z1741,Z1741⟩,⟨Z2694,(R (R Z6845 u28 28) u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4182 u20 20) u84 84),(R (R Z7751 u28 28) u111 111),(R u7 Z317 7)⟩,⟨Z1118,(R Z5201 u90 90),Z1118,Z1118⟩,⟨Z1899,(R (R Z5708 u106 106) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z6946,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4642,Z519,Z519⟩,⟨(R Z1363 u28 28),(R Z5327 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨Z3335,Z7100,Z3335,Z3335⟩⟩,⟨⟨Z689,Z4995,Z689,Z689⟩,⟨Z1581,(R Z5433 u106 106),Z1581,Z1581⟩,⟨(R u57 Z2518 57),Z6750,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z7275 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5123 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R (R Z5608 u106 106) u107 107),Z1787,Z1787⟩,⟨Z2749,Z6870,Z2749,Z2749⟩⟩,⟨⟨Z334,(R (R Z4280 u90 90) u107 107),Z7801,Z334⟩,⟨(R u7 Z1145 7),Z5236,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1953 104),(R (R Z5753 u106 106) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6984,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4913 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1386,(R Z5352 u90 90),Z1386,Z1386⟩,⟨Z2256,Z6234,Z2256,Z2256⟩,⟨Z3384,Z7156,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z5016 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6772,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3614,(R Z7322 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,Z7416,(R u1 Z15 1)⟩,⟨(R u76 Z795 76),(R (R Z5066 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1657,Z5490,Z1657,Z1657⟩,⟨Z2646,Z6800,Z2646,Z2646⟩⟩,⟨⟨Z247,Z4080,Z7641,Z247⟩,⟨Z1049,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1049,Z1049⟩,⟨Z1833,Z5655,Z1833,Z1833⟩,⟨(R u56 Z2828 56),Z6901,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4490,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R (R Z5268 u106 106) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5789 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z7032,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z625,(R Z4941 u90 90),Z625,Z625⟩,⟨Z1481,(R (R Z5377 u90 90) u106 106),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6715,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3449,Z7204,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z7468,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z5089 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨Z2665,Z6830,Z2665,Z2665⟩⟩,⟨⟨Z295,(R (R Z4144 u20 20) u84 84),(R Z7715 u111 111),Z295⟩,⟨Z1088,(R (R Z5176 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u104 Z1857 104),(R Z5678 u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z6923,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4571 u106 106),Z460,Z460⟩,⟨(R u121 Z1276 121),Z5294,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z7061,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z656 46),(R Z4969 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1547 u90 90),(R Z5401 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2426 u63 63),Z6733,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3517,(R Z7249 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R Z7523 u28 28),(R u65 Z65 65)⟩,⟨Z897,(R (R Z5108 u20 20) u84 84),Z897,Z897⟩,⟨Z1757,(R Z5589 u107 107),Z1757,Z1757⟩,⟨(R Z2713 u120 120),Z6849,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4214 u106 106),(R Z7757 u28 28),(R u71 Z321 71)⟩,⟨Z1124,Z5209,Z1124,Z1124⟩,⟨Z1905,(R Z5712 u106 106),Z1905,Z1905⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6957,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4675,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5335 u90 90),Z1369,Z1369⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨Z3352,Z7126,Z3352,Z3352⟩⟩,⟨⟨(R Z701 u110 110),Z5000,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1588 127),Z5437,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2538 121),Z6755,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3570,Z7293,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7593 u28 28),Z141⟩,⟨Z958,(R (R (R Z5129 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨Z1791,(R Z5613 u106 106),Z1791,Z1791⟩,⟨Z2761,Z6884,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R Z4330 u106 106),Z7819,(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1962 104),(R (R Z5757 u106 106) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6992 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4917 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1390,(R Z5356 u90 90),Z1390,Z1390⟩,⟨Z2285,Z6334,Z2285,Z2285⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R Z5022 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,(R Z5465 u106 106),Z1635,Z1635⟩,⟨Z2602,Z6779,Z2602,Z2602⟩,⟨Z3619,Z7336,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7434 u28 28),(R u65 Z19 65)⟩,⟨Z799,(R (R Z5071 u20 20) u84 84),Z799,Z799⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6809,Z2651,Z2651⟩⟩,⟨⟨Z269,Z4092,(R Z7689 u28 28),Z269⟩,⟨Z1058,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1058,Z1058⟩,⟨(R Z1843 u40 40),Z5661,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2862 127),Z6906,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4514 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5272 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u104 Z2067 104),(R Z5794 u107 107),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3255 127),Z7039,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z632,(R Z4945 u90 90),Z632,Z632⟩,⟨Z1490,(R (R Z5383 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6719,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3472,Z7216,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,Z7489,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5543 u106 106),Z1724,Z1724⟩,⟨(R u56 Z2671 56),Z6835,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7737 u28 28),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5183 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u104 Z1863 104),Z5685,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6933,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4594 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩,⟨⟨(R u46 Z665 46),Z4980,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,(R Z5408 u90 90),Z1558,Z1558⟩,⟨(R u46 Z2467 46),Z6739,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3524,(R Z7255 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,Z7544,(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R (R Z5113 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1762 u106 106),Z5596,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6857,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4222,(R (R Z7766 u28 28) u111 111),(R u71 Z326 71)⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨Z1921,Z5725,Z1921,Z1921⟩,⟨(R u57 Z3021 57),Z6964,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4716,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1375,(R (R Z5342 u90 90) u106 106),Z1375,Z1375⟩,⟨Z2243,Z6086,Z2243,Z2243⟩,⟨Z3359,Z7138,Z3359,Z3359⟩⟩,⟨⟨Z705,Z5005,Z705,Z705⟩,⟨(R u127 Z1592 127),(R Z5445 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3875,Z7605,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z967 u84 84),(R (R Z5133 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1814,Z5625,Z1814,Z1814⟩,⟨(R Z2769 u125 125),Z6888,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4380,(R Z7830 u111 111),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5248 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,(R Z5763 u106 106),Z1977,Z1977⟩,⟨Z3102,(R (R Z6998 u28 28) u111 111),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z592 76),Z4923,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1426 76),(R (R Z5363 u90 90) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6502,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3417,Z7181,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),Z5037,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1642,(R Z5469 u106 106),Z1642,Z1642⟩,⟨Z2611,(R Z6783 u28 28),Z2611,Z2611⟩,⟨Z3635,(R Z7360 u28 28),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7399,(R u1 Z5 1)⟩,⟨(R Z780 u12 12),(R (R Z5059 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1650,(R Z5479 u107 107),Z1650,Z1650⟩,⟨Z2623,(R Z6790 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,(R Z7615 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,(R (R Z5140 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1820,Z5634,Z1820,Z1820⟩,⟨(R u126 Z2807 126),Z6893,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4434 u107 107),(R Z7849 u111 111),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),Z5256,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z5770 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,Z7009,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z597 76),Z4930,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1447,(R Z5368 u90 90),Z1447,Z1447⟩,⟨Z2310,Z6614,Z2310,Z2310⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3750,(R (R Z7450 u28 28) u111 111),(R u65 Z24 65)⟩,⟨Z808,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z808,Z808⟩,⟨(R u65 Z1694 65),Z5516,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6816,Z2658,Z2658⟩⟩,⟨⟨Z288,(R (R Z4124 u20 20) u84 84),(R Z7695 u28 28),Z288⟩,⟨Z1073,(R (R Z5166 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u104 Z1849 104),(R Z5667 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2868 127),(R Z6914 u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4535,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5279 u107 107),Z1235,Z1235⟩,⟨(R u104 Z2078 104),(R Z5812 u107 107),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7049,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z647,Z4955,Z647,Z647⟩,⟨(R Z1499 u125 125),(R Z5391 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6724,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3493,Z7225,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,Z7505,(R u1 Z41 1)⟩,⟨Z859,(R (R Z5098 u20 20) u84 84),Z859,Z859⟩,⟨Z1736,Z5560,Z1736,Z1736⟩,⟨Z2680,(R Z6840 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4168 u20 20) u84 84),(R Z7746 u28 28),(R u7 Z314 7)⟩,⟨Z1114,(R (R Z5198 u90 90) u106 106),Z1114,Z1114⟩,⟨Z1894,Z5696,Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6938,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4614 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨(R u46 Z2143 46),Z5986,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3326,(R Z7092 u111 111),Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4992 u106 106),Z683,Z683⟩,⟨(R Z1578 u63 63),Z5424,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,Z6746,Z2507,Z2507⟩,⟨Z3545,Z7270,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7581,(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R (R Z5120 u20 20) u84 84),Z928,Z928⟩,⟨Z1770,Z5602,Z1770,Z1770⟩,⟨(R (R Z2743 u54 54) u61 61),Z6865,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4274 u90 90) u106 106),Z7792,(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5227,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6976,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4909 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1381,(R Z5347 u90 90),Z1381,Z1381⟩,⟨Z2250,Z6202,Z2250,Z2250⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z5013 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,(R Z5454 u106 106),Z1600,Z1600⟩,⟨Z2576,(R Z6769 u28 28),Z2576,Z2576⟩,⟨Z3610,Z7309,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7412,(R u1 Z12 1)⟩,⟨Z787,(R (R (R Z5063 u20 20) u84 84) u106 106),Z787,Z787⟩,⟨Z1654,Z5486,Z1654,Z1654⟩,⟨Z2642,Z6795,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R Z7630 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1044,Z1044⟩,⟨Z1827,Z5648,Z1827,Z1827⟩,⟨(R Z2821 u120 120),(R Z6898 u111 111),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z387,(R Z4478 u107 107),Z387,Z387⟩,⟨(R u56 Z1197 56),Z5262,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5777 u106 106),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3203 126),(R Z7019 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5374 u90 90) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6694,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3445,(R Z7199 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7461,(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1701 65),Z5530,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z6822,Z2662,Z2662⟩⟩,⟨⟨Z292,(R (R Z4136 u20 20) u84 84),Z7708,Z292⟩,⟨Z1077,(R (R Z5172 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1854,(R Z5673 u107 107),Z1854,Z1854⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z6920,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z446,(R Z4560 u106 106),Z446,Z446⟩,⟨(R u57 Z1245 57),Z5288,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5826,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z3302 126),(R Z7058 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,Z4959,Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5397 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z6729,Z2423,Z2423⟩,⟨Z3503,Z7244,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,Z7514,(R u1 Z45 1)⟩,⟨Z882,(R (R (R Z5105 u20 20) u84 84) u106 106),Z882,Z882⟩,⟨Z1744,Z5582,Z1744,Z1744⟩,⟨Z2695,(R Z6846 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4184 u20 20) u84 84),(R Z7752 u28 28),(R u71 Z318 71)⟩,⟨Z1119,(R Z5202 u90 90),Z1119,Z1119⟩,⟨Z1900,(R Z5709 u106 106),Z1900,Z1900⟩,⟨(R u121 Z2962 121),Z6947,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4644,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),(R Z5329 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2154 46),Z6006,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3339,Z7103,Z3339,Z3339⟩⟩,⟨⟨Z692,Z4996,Z692,Z692⟩,⟨Z1582,(R Z5434 u107 107),Z1582,Z1582⟩,⟨(R u57 Z2524 57),Z6751,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,Z7276,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5125 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z5609 u106 106),Z1788,Z1788⟩,⟨Z2755,(R Z6878 u111 111),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z335 7),(R Z4298 u90 90),(R Z7812 u111 111),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5237 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1954 104),(R (R Z5754 u106 106) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6985,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4914 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1387,(R (R Z5353 u90 90) u106 106),Z1387,Z1387⟩,⟨Z2259,Z6266,Z2259,Z2259⟩,⟨Z3385,(R Z7160 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z5017 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5458,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6773,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3615,Z7325,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,Z7421,(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R (R Z5067 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1658,Z5492,Z1658,Z1658⟩,⟨Z2647,Z6806,Z2647,Z2647⟩⟩,⟨⟨Z265,(R Z4082 u106 106),(R Z7645 u28 28),Z265⟩,⟨Z1051,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R u56 Z2832 56),Z6902,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4492,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5269 u106 106),Z1210,Z1210⟩,⟨(R u104 Z2057 104),(R Z5790 u107 107),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7036,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z628,(R (R Z4942 u90 90) u106 106),Z628,Z628⟩,⟨Z1484,(R (R Z5378 u90 90) u106 106),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6716,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3469,Z7208,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7472,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z5090 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1713,Z5538,Z1713,Z1713⟩,⟨Z2666,Z6831,Z2666,Z2666⟩⟩,⟨⟨Z296,(R (R Z4146 u20 20) u84 84),Z7717,Z296⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5178 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1860,Z5680,Z1860,Z1860⟩,⟨(R u57 Z2939 57),Z6924,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4582 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5841,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,(R Z7065 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z657,Z4971,Z657,Z657⟩,⟨Z1553,(R Z5403 u90 90),Z1553,Z1553⟩,⟨(R Z2427 u63 63),Z6735,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,(R Z7250 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7524 u28 28),(R u65 Z66 65)⟩,⟨Z909,(R (R Z5109 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1759 u106 106),Z5591,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6850,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4216 u106 106),(R (R Z7763 u28 28) u111 111),(R u71 Z322 71)⟩,⟨Z1125,Z5211,Z1125,Z1125⟩,⟨Z1914,(R Z5713 u106 106),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6959,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4695,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1370,(R Z5338 u90 90),Z1370,Z1370⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨Z3353,(R Z7130 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z702 u110 110),(R Z5002 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1589 127),Z5438,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7294,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3864,(R (R Z7594 u28 28) u111 111),(R (R Z162 u12 12) u20 20)⟩,⟨Z961,(R (R Z5130 u20 20) u84 84),Z961,Z961⟩,⟨Z1794,(R Z5615 u106 106),Z1794,Z1794⟩,⟨Z2764,Z6885,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),(R Z4332 u106 106),Z7821,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5242,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1963 104),(R (R Z5759 u106 106) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6993 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4919 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1391,(R Z5357 u90 90),Z1391,Z1391⟩,⟨(R u76 Z2286 76),Z6386,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),Z5029,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z5466 u106 106),Z1637,Z1637⟩,⟨Z2607,Z6780,Z2607,Z2607⟩,⟨Z3620,(R Z7343 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,Z7436,(R u65 Z20 65)⟩,⟨Z800,(R (R (R Z5073 u20 20) u84 84) u90 90),Z800,Z800⟩,⟨(R u1 Z1668 1),Z5510,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2652,Z6810,Z2652,Z2652⟩⟩,⟨⟨Z270,Z4099,(R Z7690 u28 28),Z270⟩,⟨Z1060,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1060,Z1060⟩,⟨(R u104 Z1845 104),(R (R Z5663 u106 106) u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2863,Z6909,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),(R Z4516 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5273 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2069 104),(R Z5796 u107 107),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7040,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z635,(R Z4946 u90 90),Z635,Z635⟩,⟨(R Z1495 u125 125),(R (R Z5384 u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6720,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3475,(R Z7217 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,Z7490,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z5094 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,(R Z5544 u106 106),Z1726,Z1726⟩,⟨(R u56 Z2672 56),(R Z6836 u111 111),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7739 u28 28),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5185 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1868,Z5687,Z1868,Z1868⟩,⟨(R u121 Z2949 121),Z6934,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4596 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5315 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7074,Z3322,Z3322⟩⟩,⟨⟨(R u46 Z667 46),(R Z4981 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1559,(R Z5413 u90 90),Z1559,Z1559⟩,⟨(R u104 Z2497 104),Z6740,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3528,(R Z7262 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7561 u111 111),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5115 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1763 u106 106),(R Z5598 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2719,Z6859,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),Z4228,(R Z7768 u28 28),(R u71 Z327 71)⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨Z1922,Z5726,Z1922,Z1922⟩,⟨(R u57 Z3022 57),Z6965,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4904 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1376,(R (R Z5343 u90 90) u107 107),Z1376,Z1376⟩,⟨Z2244,Z6094,Z2244,Z2244⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),Z5447,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2548 121),(R Z6761 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z7299,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3881,Z7608,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z968 u84 84),(R (R Z5134 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1815 u107 107),Z5626,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2770 u125 125),Z6889,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4384 u106 106),(R Z7831 u111 111),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R Z5764 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3114,(R Z6999 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z593 76),Z4925,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,(R (R Z5364 u90 90) u107 107),Z1427,Z1427⟩,⟨Z2295,(R Z6542 u28 28),Z2295,Z2295⟩,⟨Z3422,(R Z7185 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨Z1643,(R Z5471 u106 106),Z1643,Z1643⟩,⟨Z2612,Z6784,Z2612,Z2612⟩,⟨Z3641,Z7370,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7400,(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R (R Z5060 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1651,Z5481,Z1651,Z1651⟩,⟨Z2632,Z6791,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3966,Z7616,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5141 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1821,Z5636,Z1821,Z1821⟩,⟨(R u126 Z2815 126),Z6894,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4464,(R Z7852 u111 111),(R u71 Z368 71)⟩,⟨Z1182,(R Z5258 u106 106),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5772 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3121,Z7014,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z598 76),Z4931,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1461,(R Z5369 u90 90),Z1461,Z1461⟩,⟨Z2339,Z6622,Z2339,Z2339⟩,⟨Z3430,Z7194,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R Z7451 u28 28),(R u65 Z25 65)⟩,⟨Z811,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5521,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6818,Z2659,Z2659⟩⟩,⟨⟨Z289,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7696 u28 28),Z289⟩,⟨Z1074,(R (R Z5167 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u104 Z1850 104),(R Z5668 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2869 127),Z6915,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4540,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5817,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7051,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z649,(R Z4956 u106 106),Z649,Z649⟩,⟨(R u126 Z1530 126),(R Z5392 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2370 46),Z6725,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3498,(R Z7238 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,Z7510,(R u1 Z42 1)⟩,⟨Z864,(R (R Z5100 u20 20) u84 84),Z864,Z864⟩,⟨Z1737,Z5566,Z1737,Z1737⟩,⟨(R u56 Z2683 56),(R Z6841 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4172 u20 20) u84 84),(R Z7748 u28 28),(R u7 Z315 7)⟩,⟨Z1115,(R (R Z5199 u90 90) u107 107),Z1115,Z1115⟩,⟨Z1895,Z5700,Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6939,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4628,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1355,(R Z5323 u90 90),Z1355,Z1355⟩,⟨(R u46 Z2147 46),(R Z5990 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩,⟨⟨Z684,(R Z4993 u107 107),Z684,Z684⟩,⟨(R Z1579 u63 63),Z5425,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z6748,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7272,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,Z7586,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5121 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,Z5603,Z1771,Z1771⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6866 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4276 u90 90) u106 106),Z7799,(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5228,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1933 46),Z5734,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3046 121),Z6980,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4910 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1384,(R Z5348 u90 90),Z1384,Z1384⟩,⟨Z2253,Z6206,Z2253,Z2253⟩,⟨Z3380,Z7154,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z5014 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5455 u107 107),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z6770,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3611,Z7313,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨Z788,(R (R (R Z5064 u20 20) u84 84) u107 107),Z788,Z788⟩,⟨Z1655,Z5488,Z1655,Z1655⟩,⟨Z2643,(R Z6796 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R Z7631 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨Z1828,(R Z5653 u106 106),Z1828,Z1828⟩,⟨Z2825,Z6899,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4482,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1198 56),Z5263,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u71 Z2016 71),(R Z5781 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z7020,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,(R Z4938 u90 90),Z620,Z620⟩,⟨Z1475,(R (R Z5375 u90 90) u106 106),Z1475,Z1475⟩,⟨(R (R Z2346 u110 110) u125 125),Z6713,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7200,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7465 u111 111),(R u65 Z29 65)⟩,⟨(R u1 Z821 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1703 65),(R Z5532 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6823,Z2663,Z2663⟩⟩,⟨⟨Z293,(R (R Z4140 u20 20) u84 84),(R Z7709 u111 111),Z293⟩,⟨Z1079,(R (R Z5173 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u104 Z1855 104),(R Z5674 u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6921,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z450,(R Z4564 u106 106),Z450,Z450⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z5833,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3303 126),Z7059,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z653,Z4960,Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5398 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2424 u63 63),Z6731,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3505,Z7246,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7515,(R u65 Z62 65)⟩,⟨Z884,(R (R (R Z5106 u20 20) u84 84) u107 107),Z884,Z884⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨Z2700,(R Z6847 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),(R Z4192 u90 90),(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨Z1121,(R Z5203 u90 90),Z1121,Z1121⟩,⟨Z1902,(R Z5710 u106 106),Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6948,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4655,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1365 u28 28),(R (R Z5330 u90 90) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,Z6014,Z2194,Z2194⟩,⟨Z3341,(R Z7118 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z695,Z4997,Z695,Z695⟩,⟨(R u127 Z1583 127),Z5435,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2525 57),Z6753,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3566,Z7288,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z5127 u20 20) u84 84),Z943,Z943⟩,⟨Z1789,(R Z5610 u106 106),Z1789,Z1789⟩,⟨Z2757,Z6879,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R Z4300 u90 90),Z7813,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5238 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R (R Z5755 u106 106) u107 107),Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z6989 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4915 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,(R (R Z5354 u90 90) u107 107),Z1388,Z1388⟩,⟨(R Z2264 u12 12),Z6318,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,(R Z7167 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z5019 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5459,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2598,Z6775,Z2598,Z2598⟩,⟨Z3616,Z7332,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,Z7427,(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R (R Z5068 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨Z2648,Z6807,Z2648,Z2648⟩⟩,⟨⟨Z267,(R Z4084 u106 106),(R Z7650 u28 28),Z267⟩,⟨Z1053,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1053,Z1053⟩,⟨Z1838,Z5657,Z1838,Z1838⟩,⟨Z2838,Z6904,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z415 65),Z4493,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5270 u106 106),Z1222,Z1222⟩,⟨(R u104 Z2058 104),(R Z5791 u107 107),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3242 127),Z7037,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z629,(R (R Z4943 u90 90) u107 107),Z629,Z629⟩,⟨Z1485,(R (R Z5380 u90 90) u106 106),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6717,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3470,Z7211,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7484,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5091 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,Z5540,Z1714,Z1714⟩,⟨(R u56 Z2667 56),Z6832,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z297,(R (R Z4148 u20 20) u84 84),(R Z7727 u111 111),Z297⟩,⟨Z1103,(R (R Z5179 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u104 Z1861 104),Z5681,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4584 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),Z5298,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z5848,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩,⟨⟨(R u46 Z659 46),Z4972,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1554,(R Z5404 u90 90),Z1554,Z1554⟩,⟨Z2454,Z6737,Z2454,Z2454⟩,⟨Z3521,(R Z7251 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R Z7529 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5110 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1760 u106 106),Z5592,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6853 u111 111),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4218 u107 107),(R Z7764 u28 28),(R u71 Z324 71)⟩,⟨Z1126,(R Z5212 u106 106),Z1126,Z1126⟩,⟨Z1919,(R Z5715 u106 106),Z1919,Z1919⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z574 76),Z4703,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,(R Z5340 u90 90),Z1372,Z1372⟩,⟨Z2213,Z6038,Z2213,Z2213⟩,⟨Z3355,(R Z7133 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z703 u110 110),(R Z5003 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1590,Z5443,Z1590,Z1590⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7295,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z7595 u28 28),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),(R (R Z5131 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1797,(R Z5618 u107 107),Z1797,Z1797⟩,⟨(R Z2766 u125 125),Z6886,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4344,(R Z7827 u111 111),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5243,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1966 104),(R Z5761 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4921 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1392,(R Z5359 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2287 76),(R Z6410 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z7178 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),Z5030,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,(R Z5467 u106 106),Z1638,Z1638⟩,⟨Z2608,Z6781,Z2608,Z2608⟩,⟨Z3632,(R Z7355 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,Z7437,(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1672 1),(R Z5511 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6811,Z2655,Z2655⟩⟩,⟨⟨Z271,Z4108,(R Z7691 u28 28),Z271⟩,⟨Z1067,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1067,Z1067⟩,⟨Z1846,(R Z5664 u106 106),Z1846,Z1846⟩,⟨Z2864,Z6910,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),(R Z4518 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R Z5275 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u104 Z2071 104),(R Z5797 u107 107),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7042,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z641,(R Z4947 u90 90),Z641,Z641⟩,⟨(R Z1496 u125 125),(R (R Z5385 u90 90) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6721 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3488,Z7219,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z7491 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5095 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z5545 u106 106),Z1729,Z1729⟩,⟨Z2674,Z6837,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4158 u20 20) u84 84),(R Z7741 u28 28),(R u7 Z306 7)⟩,⟨Z1108,(R (R Z5188 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6935,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R Z4598 u107 107),Z493,Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5317 u90 90) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5962,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3323,Z7075,Z3323,Z3323⟩⟩,⟨⟨Z679,Z4983,Z679,Z679⟩,⟨Z1565,Z5418,Z1565,Z1565⟩,⟨(R u104 Z2498 104),Z6741,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3530,Z7265,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R Z7568 u28 28),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1764 u106 106),(R Z5599 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2735,(R Z6860 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z4230,Z7769,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R Z6968 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1377,(R Z5344 u90 90),Z1377,Z1377⟩,⟨Z2245,Z6106,Z2245,Z2245⟩,⟨Z3373,Z7148,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z5007,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),Z5448,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2550 121),Z6762,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,Z7300,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3931,(R Z7609 u111 111),(R Z190 u84 84)⟩,⟨Z969,(R (R Z5136 u20 20) u84 84),Z969,Z969⟩,⟨(R Z1816 u107 107),Z5628,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2771 u125 125),Z6890,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4403,Z7832,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),Z5250,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R Z5766 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R Z7000 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z594 76),Z4926,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),(R Z5365 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u46 Z2300 46),(R Z6554 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3424,Z7188,Z3424,Z3424⟩⟩,⟨⟨Z773,Z5043,Z773,Z773⟩,⟨Z1644,(R Z5473 u107 107),Z1644,Z1644⟩,⟨Z2613,Z6785,Z2613,Z2613⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7402,(R u1 Z7 1)⟩,⟨(R Z784 u12 12),(R (R Z5061 u20 20) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1652,Z5482,Z1652,Z1652⟩,⟨Z2634,Z6793,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4051 u20 20) u84 84),(R Z7627 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R (R Z5142 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1822,Z5639,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6895,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4470,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u56 Z1186 56),Z5260,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5774 u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3200 126),Z7016,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6638,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,Z7454,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5522 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6819 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z290,(R (R Z4131 u20 20) u84 84),Z7703,Z290⟩,⟨Z1075,(R (R Z5168 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 Z1851 104),(R Z5670 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2874 u120 120),Z6918,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z436,(R (R Z4554 u106 106) u107 107),Z436,Z436⟩,⟨(R u57 Z1242 57),Z5286,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5819,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7055,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z650,(R Z4957 u107 107),Z650,Z650⟩,⟨(R u126 Z1535 126),(R Z5393 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z6727,Z2402,Z2402⟩,⟨Z3500,Z7240,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R Z7512 u28 28),(R u1 Z43 1)⟩,⟨Z873,(R (R Z5103 u20 20) u84 84),Z873,Z873⟩,⟨Z1738,Z5570,Z1738,Z1738⟩,⟨(R Z2690 u20 20),(R Z6844 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u20 20) u84 84),(R Z7750 u28 28),(R u7 Z316 7)⟩,⟨Z1116,(R Z5200 u90 90),Z1116,Z1116⟩,⟨Z1897,Z5703,Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6943 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4631,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨(R u46 Z2149 46),Z5998,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3333,(R Z7097 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z686,Z4994,Z686,Z686⟩,⟨Z1580,Z5432,Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6749,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7274,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7587,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5122 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5604,Z1773,Z1773⟩,⟨Z2748,Z6867,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4278 u90 90) u107 107),(R Z7800 u111 111),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5231,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1951 104),Z5736,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3048 121),(R Z6982 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1385,(R Z5350 u90 90),Z1385,Z1385⟩,⟨Z2254,Z6218,Z2254,Z2254⟩,⟨Z3382,(R Z7155 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z5015 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5456,Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z6771,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,Z7320,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,Z7415,(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R (R Z5065 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1656,Z5489,Z1656,Z1656⟩,⟨Z2645,Z6799,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4078,(R Z7633 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1047,Z1047⟩,⟨Z1832,(R Z5654 u107 107),Z1832,Z1832⟩,⟨(R u56 Z2826 56),Z6900,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4486,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1202 56),Z5266,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2019 71),(R Z5784 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),(R Z7031 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,(R Z4940 u90 90),Z621,Z621⟩,⟨Z1476,(R (R Z5376 u90 90) u106 106),Z1476,Z1476⟩,⟨(R (R Z2347 u111 111) u125 125),Z6714,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3447,Z7203,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z7466,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5534,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,(R Z6829 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z294,(R (R Z4142 u20 20) u84 84),Z7714,Z294⟩,⟨Z1082,(R (R Z5174 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u104 Z1856 104),(R Z5676 u107 107),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6922 u28 28),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4566 u106 106),Z459,Z459⟩,⟨(R u121 Z1274 121),Z5292,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),Z7060,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z654,Z4968,Z654,Z654⟩,⟨(R u126 Z1546 126),(R Z5399 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u63 63),Z6732,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,Z7247,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z7520,(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R (R Z5107 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1754,(R Z5588 u106 106),Z1754,Z1754⟩,⟨Z2706,Z6848,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z320 71),Z4196,(R Z7755 u28 28),(R u71 Z320 71)⟩,⟨Z1123,(R Z5206 u90 90),Z1123,Z1123⟩,⟨Z1903,(R Z5711 u106 106),Z1903,Z1903⟩,⟨(R (R u121 Z2964 121) u125 125),Z6950,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z531,Z4668,Z531,Z531⟩,⟨Z1368,(R Z5333 u90 90),Z1368,Z1368⟩,⟨Z2196,(R Z6018 u111 111),Z2196,Z2196⟩,⟨Z3351,Z7121,Z3351,Z3351⟩⟩,⟨⟨(R Z700 u110 110),Z4998,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1586 127),Z5436,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2535 121),(R Z6754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z7290 u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R (R (R Z5128 u20 20) u84 84) u106 106),Z956,Z956⟩,⟨Z1790,(R Z5611 u106 106),Z1790,Z1790⟩,⟨Z2758,(R Z6881 u111 111),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R Z4308 u90 90),(R Z7815 u111 111),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5239,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,(R (R Z5756 u106 106) u107 107),Z1960,Z1960⟩,⟨Z3071,Z6990,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4916 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1389,(R Z5355 u90 90),Z1389,Z1389⟩,⟨(R Z2268 u12 12),Z6322,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3388,(R Z7170 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z5021 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1633,(R (R Z5464 u106 106) u107 107),Z1633,Z1633⟩,⟨Z2599,Z6777,Z2599,Z2599⟩,⟨Z3617,Z7334,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7432,(R u1 Z18 1)⟩,⟨Z798,(R (R Z5069 u20 20) u84 84),Z798,Z798⟩,⟨(R u1 Z1663 1),Z5495,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z6808 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z268,(R Z4086 u107 107),Z7669,Z268⟩,⟨Z1056,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1056,Z1056⟩,⟨(R Z1839 u40 40),Z5658,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2851 u63 63),Z6905,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5271 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2061 104),(R Z5792 u107 107),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3244 127),Z7038,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z631,(R Z4944 u90 90),Z631,Z631⟩,⟨Z1487,(R (R Z5382 u90 90) u107 107),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6718,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3471,(R Z7212 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z7488,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,(R (R Z5542 u106 106) u107 107),Z1723,Z1723⟩,⟨Z2668,Z6833,Z2668,Z2668⟩⟩,⟨⟨Z298,(R (R (R Z4150 u20 20) u84 84) u106 106),Z7728,Z298⟩,⟨Z1105,(R (R Z5181 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u104 Z1862 104),Z5683,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2946 57),Z6930,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4590 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),Z5303,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2105,Z5855,Z2105,Z2105⟩,⟨Z3320,(R Z7072 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨Z1556,(R Z5406 u90 90),Z1556,Z1556⟩,⟨Z2461,(R Z6738 u28 28),Z2461,Z2461⟩,⟨Z3522,(R Z7253 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,Z7532,(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5111 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨(R (R Z2717 u84 84) u120 120),Z6856,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4220 u107 107),(R Z7765 u28 28),(R u71 Z325 71)⟩,⟨Z1127,(R Z5213 u107 107),Z1127,Z1127⟩,⟨Z1920,(R Z5718 u107 107),Z1920,Z1920⟩,⟨(R u57 Z3020 57),Z6963,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4704,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1373,(R Z5341 u90 90),Z1373,Z1373⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3357,(R Z7135 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z704 u110 110),Z5004,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1591,(R Z5444 u106 106),Z1591,Z1591⟩,⟨(R u121 Z2544 121),Z6758,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R Z7297 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z7596 u28 28),(R Z164 u20 20)⟩,⟨(R Z966 u84 84),(R (R Z5132 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1813 u107 107),(R Z5619 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2767 u125 125),Z6887,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,Z7828,(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5247,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u110 110),(R Z5762 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6997 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4922,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1393,(R Z5361 u90 90),Z1393,Z1393⟩,⟨(R u76 Z2288 76),Z6418,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3415,Z7180,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R Z5468 u106 106),Z1640,Z1640⟩,⟨Z2610,Z6782,Z2610,Z2610⟩,⟨Z3633,(R (R Z7359 u28 28) u111 111),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7442,(R u65 Z22 65)⟩,⟨(R u76 Z803 76),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1689 65),Z5513,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6812,Z2656,Z2656⟩⟩,⟨⟨Z272,Z4114,(R Z7693 u28 28),Z272⟩,⟨Z1070,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1070,Z1070⟩,⟨Z1847,(R Z5665 u106 106),Z1847,Z1847⟩,⟨(R u127 Z2865 127),Z6911,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4524,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5277 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u104 Z2074 104),(R Z5798 u107 107),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7045,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z644,(R Z4950 u90 90),Z644,Z644⟩,⟨(R Z1497 u125 125),(R (R Z5386 u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6722,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3489,Z7223,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7494,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z5096 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5547 u106 106),Z1734,Z1734⟩,⟨(R u56 Z2677 56),Z6838,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4160 u20 20) u84 84),(R Z7744 u28 28),(R u7 Z308 7)⟩,⟨Z1110,(R Z5196 u90 90),Z1110,Z1110⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R Z6936 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z512,(R Z4603 u107 107),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5319 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2137 46),Z5970,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3324,(R Z7079 u111 111),Z3324,Z3324⟩⟩,⟨⟨Z680,Z4984,Z680,Z680⟩,⟨Z1574,(R Z5421 u106 106),Z1574,Z1574⟩,⟨(R u104 Z2500 104),Z6744,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3531,Z7268,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7578 u28 28),Z88⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1767,Z5600,Z1767,Z1767⟩,⟨(R (R Z2740 u54 54) u61 61),Z6861,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,(R Z7773 u111 111),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5217,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z5728,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z6969,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4906 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,(R Z5345 u90 90),Z1378,Z1378⟩,⟨Z2247,Z6138,Z2247,Z2247⟩,⟨Z3375,(R Z7149 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),Z5449,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2551 121),Z6764,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3606,Z7305,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z194,(R Z3935 u106 106),Z7610,Z194⟩,⟨Z1023,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨(R Z1817 u107 107),Z5632,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2803 126),(R Z6891 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4416,(R Z7837 u111 111),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z5768 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3118,Z7002,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z595 76),(R Z4927 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),(R Z5366 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u46 Z2302 46),(R Z6562 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3425,Z7189,Z3425,Z3425⟩⟩,⟨⟨Z778,(R (R (R Z5057 u20 20) u84 84) u90 90),Z778,Z778⟩,⟨Z1646,(R Z5474 u107 107),Z1646,Z1646⟩,⟨Z2619,Z6786,Z2619,Z2619⟩,⟨Z3644,Z7379,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34794 ok34794)
