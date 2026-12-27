import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s35746 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94567329103916) (lf 936849887629803542) (lf 155653)) (node (lf 3422871587) (lf 119852807700508) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1053954470104891450) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 1130500274231050272) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 981890281211904064) (lf 7231979450987862016036) (lf 352267)) (node (lf 783720904639398026) (lf 8633895976193365557292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1008911877701107776) (lf 44535388921869) (lf 44535388921869)) (node (lf 3449251) (lf 1130517868430622782) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 83566776254488) (lf 14161191059) (lf 14161191059)) (node (lf 1450157) (lf 819754096281436212) (lf 1450157) (lf 1450157)) (node (lf 5704933397) (lf 117654590095446) (lf 5704933397) (lf 5704933397)) (node (lf 3359035) (lf 6494001586253917896712) (lf 3359035) (lf 3359035))) (node (node (lf 88520954912905) (lf 8043735262827291246616) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 981884780365168694) (lf 12953526425) (lf 12953526425)) (node (lf 15034138830) (lf 1103492968507588616) (lf 15034138830) (lf 15034138830)) (node (lf 3539327) (lf 7674737324360576057356) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204359) (lf 98962757812235) (lf 828753601236353050) (lf 1204359)) (node (lf 12148056227) (lf 112158642372636) (lf 12148056227) (lf 12148056227)) (node (lf 116561454579844) (lf 117656200593466) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859763) (lf 1130514568150859812) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 963886877550231636) (lf 828759099868315690) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 8633941012189639344172) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 963882478899740748) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3178773) (lf 5460866824533992112136) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 7895981166252251250712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 8265006135112823734324) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 119855223963738) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260743) (lf 7231979435594699227144) (lf 3260743) (lf 3260743))) (node (node (lf 85232590831888008332066826) (lf 8634085116382599184408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 864791192469504054) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 1130507969470382092) (lf 15772442819) (lf 15772442819)) (node (lf 1008889888475185176) (lf 7231817312605183361044) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 2483134469) (lf 100064618807350) (lf 7305793443383040573466) (lf 2483134469)) (node (lf 12416508069) (lf 119854821228572) (lf 12416508069) (lf 12416508069)) (node (lf 5436399625) (lf 128650914381882) (lf 5436399625) (lf 5436399625)) (node (lf 16577642678) (lf 134702523826218) (lf 16577642678) (lf 16577642678))) (node (node (lf 927837190414745734) (lf 117657073139798) (lf 7305793463174249873470) (lf 927837190414745734)) (node (lf 7449485359) (lf 8043744281021662281772) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 3178785) (lf 7453151213295266594824) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 810731504266543128) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 8265096207105371308084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 696345) (lf 8053899364) (lf 696345) (lf 696345)) (node (lf 3408225) (lf 7674512144379207122956) (lf 3408225) (lf 3408225))) (node (node (lf 2214846487) (lf 1008900880973791260) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 963870384271835190) (lf 106115691421881) (lf 106115691421881)) (node (lf 58830516477995) (lf 1130534358286712852) (lf 58830516477995) (lf 58830516477995)) (node (lf 3892543499) (lf 6272640663966070390804) (lf 3892543499) (lf 3892543499)))) (node (node (node (lf 73735) (lf 119856096297018) (lf 7305766425083811184672) (lf 73735)) (node (lf 1515697) (lf 6715425585324827770924) (lf 1515697) (lf 1515697)) (node (lf 113813212455107) (lf 8634031095177303195712) (lf 113813212455107) (lf 113813212455107)) (node (lf 210015244697662) (lf 1130517867491098672) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805715081) (lf 123154363039840) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 94566053871660) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1053958868151599188) (lf 1728595) (lf 1728595)) (node (lf 3309867) (lf 7305604282303086018568) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768341) (lf 83570937249816) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 8634085131775761973300) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698504347) (lf 1130488177992351752) (lf 14698504347) (lf 14698504347)) (node (lf 3473779) (lf 7674566187574735667212) (lf 3473779) (lf 3473779))) (node (node (lf 87046201075363972919820304) (lf 1053941275965161500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545760) (lf 1053942376819408950) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438324303) (lf 1130534358420930582) (lf 69826438324303) (lf 69826438324303)) (node (lf 9329115164) (lf 828747003898052630) (lf 9329115164) (lf 9329115164))))) (node (node (node (node (lf 155659) (lf 98965375107124) (lf 7674737329858134196246) (lf 155659)) (node (lf 11476983971) (lf 8456192028) (lf 11476983971) (lf 11476983971)) (node (lf 5704818755) (lf 981901273039798330) (lf 5704818755) (lf 5704818755)) (node (lf 2023669) (lf 1130512368859136032) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 1053947873035026443) (lf 7305703377987562766374) (lf 1400971)) (node (lf 1417261) (lf 918828887084318764) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 105561572802624) (lf 5436448781) (lf 5436448781)) (node (lf 3227913) (lf 1103492972534120516) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 963853888912588824) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 954862082686664756) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 1053959967663243350) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522875) (lf 7674593206973476683784) (lf 3522875) (lf 3522875))) (node (node (lf 6789122479188201341064) (lf 8634031073187070640152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371814629402) (lf 1053942375476838454) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556703776) (lf 1103512759717183496) (lf 193520556703776) (lf 193520556703776)) (node (lf 83571943637016) (lf 828744804740546580) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 1335435) (lf 98964099989515) (lf 828755800259641370) (lf 1335435)) (node (lf 12148056197) (lf 116554944118812) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 119854821228602) (lf 6912794691) (lf 6912794691)) (node (lf 2007221) (lf 1130500274633703462) (lf 2007221) (lf 2007221))) (node (node (lf 385055) (lf 1008922874092453972) (lf 7231979457584931782704) (lf 385055)) (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1008918473428697164) (lf 5436465227) (lf 5436465227)) (node (lf 3162391) (lf 7231754255613330292744) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283283) (lf 774702706844860440) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 864790092957876276) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 1053962167626055770) (lf 8120885333) (lf 8120885333)) (node (lf 3244363) (lf 7674728314962298044424) (lf 3244363) (lf 3244363))) (node (node (lf 14631002250) (lf 83570937593880) (lf 14631002250) (lf 14631002250)) (node (lf 106115691372719) (lf 918834386387435574) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806309) (lf 1130514566540247052) (lf 6778806309) (lf 6778806309)) (node (lf 83571944390680) (lf 8781343814799604269076) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 9463472261) (lf 105557411708935) (lf 7305649331493499338784) (lf 9463472261)) (node (lf 11879637129) (lf 1053965465221333020) (lf 11879637129) (lf 11879637129)) (node (lf 565257) (lf 7896125303430559924288) (lf 565257) (lf 565257)) (node (lf 2105595) (lf 1130512369530224682) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 119853613269003) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 4228243495) (lf 8265123224305089069100) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 963886876543598676) (lf 1712209) (lf 1712209)) (node (lf 3293473) (lf 5903633718300100444168) (lf 3293473) (lf 3293473))) (node (node (lf 84023517546408279848181766) (lf 819738701776470040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 8456700004) (lf 8120967193) (lf 8120967193)) (node (lf 3375461) (lf 6051225687487578062860) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 94566053412892) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 981884782781349942) (lf 106115691389089) (lf 106115691389089)) (node (lf 1126030764498763946) (lf 1130494776001740822) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 116557292929052) (lf 828755799856988180) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 1122439) (lf 6845579275) (lf 7674737335355692335136) (lf 1122439)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 8265105220901695832128) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105537) (lf 134703329247300) (lf 2105537) (lf 2105537))) (node (node (lf 14027071633) (lf 9329164388) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 94566456541228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 116556689096788) (lf 6107586627) (lf 6107586627)) (node (lf 3244337) (lf 7010483398720960593928) (lf 3244337) (lf 3244337))) (node (node (lf 2214797335) (lf 8043645190834743672856) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 1053941275965554740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3424633) (lf 7305658327697637818380) (lf 3424633) (lf 3424633))) (node (node (lf 123705863905425) (lf 864791188308672540) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 963875879145439290) (lf 1597507) (lf 1597507)) (node (lf 16040943791) (lf 1130496975293464602) (lf 16040943791) (lf 16040943791)) (node (lf 819749699509993516) (lf 828750302432985110) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 548883) (lf 954862086109429812) (lf 828750302701420570) (lf 548883)) (node (lf 15235113123) (lf 1008911876090232860) (lf 15235113123) (lf 15235113123)) (node (lf 6778691653) (lf 116556286296122) (lf 6778691653) (lf 6778691653)) (node (lf 2007219) (lf 1130494776941264932) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 105561169854475) (lf 909828290939273254) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1053936877918699564) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 105561572966464) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 1130534361507938372) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 83570937004056) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 98962757861428) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1053959969005453398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408193) (lf 7231916385199915925512) (lf 3408193) (lf 3408193))) (node (node (lf 828750302635278472) (lf 8265105198911463276568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559213) (lf 7822284278442500816950) (lf 12953559213) (lf 12953559213)) (node (lf 15101206689) (lf 1130488178260787212) (lf 15101206689) (lf 15101206689)) (node (lf 810731505138958360) (lf 7453160227091591118868) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 828759098794573850) (lf 1597603)) (node (lf 10846928735012479320070) (lf 117654455762972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263053914246) (lf 1053965465221333050) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147479) (lf 1103489671985922086) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 116557293224020) (lf 882809992917844030) (lf 1187975)) (node (lf 792728653582860428) (lf 918828890037256236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1053954470105088076) (lf 7449731147) (lf 7449731147)) (node (lf 3293463) (lf 5903624711100845686792) (lf 3293463) (lf 3293463))) (node (node (lf 117110136283269) (lf 7527082313574408159256) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 8265060178308352278580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510272537) (lf 1053965465221365856) (lf 6510272537) (lf 6510272537)) (node (lf 3391829) (lf 5534689831825006821388) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236557) (lf 1053925883742339096) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550638) (lf 7896161326730020814902) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219142) (lf 1130491477332590612) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 94567060045852) (lf 7010483405318030360596) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 10000375941) (lf 116557292929082) (lf 828759099197227040) (lf 10000375941)) (node (lf 1368201) (lf 128649974808604) (lf 1368201) (lf 1368201)) (node (lf 50032947060803) (lf 8633995066380284166208) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105565) (lf 134702523875376) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 119856096542810) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 981879284820557868) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 8634058127770183745620) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211559) (lf 7010438362724686807048) (lf 3211559) (lf 3211559))) (node (node (lf 118209782161559) (lf 864774695634288664) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578646) (lf 963869284357554228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 190221619183690) (lf 128651317149802) (lf 190221619183690) (lf 190221619183690)) (node (lf 3424615) (lf 7305604284502109274124) (lf 3424615) (lf 3424615))) (node (node (lf 53328528777241) (lf 864790088797028380) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557171377) (lf 1008906380545622070) (lf 106115557171377) (lf 106115557171377)) (node (lf 876621) (lf 138001058545686) (lf 876621) (lf 876621)) (node (lf 123154631229468) (lf 882806691967041556) (lf 123154631229468) (lf 123154631229468)))) (node (node (node (lf 1122313) (lf 128652189450298) (lf 828755800930730020) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 810742498980167724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 963875881829974080) (lf 129207314768067) (lf 129207314768067)) (node (lf 3195139) (lf 134704134553680) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 128650914381835) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 819754092120686644) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 981902373222563926) (lf 14295916739) (lf 14295916739)) (node (lf 3391797) (lf 6125057697579801018376) (lf 3391797) (lf 3391797))) (node (node (lf 1677893641) (lf 864774699795087384) (lf 1677893641) (lf 1677893641)) (node (lf 12416639157) (lf 98964503052340) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197329612) (lf 1130500272620437512) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075))) (node (node (lf 123156108083344) (lf 100062269456412) (lf 123156108083344) (lf 123156108083344)) (node (lf 6644392003) (lf 105559961894970) (lf 6644392003) (lf 6644392003)) (node (lf 1958065) (lf 1130511268944838682) (lf 1958065) (lf 1958065)) (node (lf 954857688331354156) (lf 7305649325995941199894) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1138821) (lf 981883680853491723) (lf 6272631660065350516762) (lf 1138821)) (node (lf 55528894341157) (lf 105561572507676) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 117654455763002) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023603) (lf 1130507971080994852) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 112159514984524) (lf 7305793449980110340134) (lf 112711552868493)) (node (lf 3288703013) (lf 7822284272944942678060) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301325) (lf 954875279644983372) (lf 121510062301325) (lf 121510062301325)) (node (lf 3211535) (lf 1130534361642156102) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 774702702684110872) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 7527136372163099492404) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1008926171352268890) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 855785093397463048) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 963853891194765336) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 864791190724673590) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214430625952) (lf 1130496974353940492) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 954846692946640920) (lf 6272586620770541846548) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1409359877) (lf 1008906381149601846) (lf 909828290133966874) (lf 1409359877)) (node (lf 12282290339) (lf 117656200593436) (lf 12282290339) (lf 12282290339)) (node (lf 5436399685) (lf 8053882938) (lf 5436399685) (lf 5436399685)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 981902375571374166) (lf 909834889216999492) (lf 1695883)) (node (lf 1433647) (lf 954857685714108460) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 112158642585676) (lf 1712335) (lf 1712335)) (node (lf 3391773) (lf 828743704423596040) (lf 3391773) (lf 3391773))) (node (node (lf 7822230218758660702340) (lf 8264952076524132401176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 918833288083767348) (lf 99517816152213) (lf 99517816152213)) (node (lf 794709) (lf 123153758863456) (lf 794709) (lf 794709)) (node (lf 3440987) (lf 828743704692031500) (lf 3440987) (lf 3440987))) (node (node (lf 1279039888305635340) (lf 94561892663324) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 8634031089679745056822) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960491) (lf 134702523645972) (lf 7449960491) (lf 7449960491)) (node (lf 98965375057948) (lf 6272631656766815633428) (lf 98965375057948) (lf 98965375057948)))) (node (node (node (lf 13221666949) (lf 117653516009483) (lf 891813892027105312) (lf 13221666949)) (node (lf 12416491657) (lf 8053899292) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1810621) (lf 1103489672657010736) (lf 1810621) (lf 1810621))) (node (node (lf 9731940489) (lf 123152148201483) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 8634085127377715462188) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 1008922871609426004) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162411) (lf 5903651732698609958920) (lf 3162411) (lf 3162411))) (node (node (lf 7896026202252887867526) (lf 981868287690752024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 981883682867068980) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853195) (lf 1130484879457419272) (lf 14832853195) (lf 14832853195)) (node (lf 3482023) (lf 6272613637970259607564) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 981883680853491740) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 1053942375477198902) (lf 141300197695649) (lf 141300197695649)) (node (lf 630829) (lf 1103490770423824406) (lf 630829) (lf 630829)) (node (lf 6845333515) (lf 7674737328758622568468) (lf 6845333515) (lf 6845333515)))) (node (node (node (lf 10268844169) (lf 9329164346) (lf 7010555471708161441828) (lf 10268844169)) (node (lf 96218878664867) (lf 7527091331768779194412) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058123378647646346) (lf 981890279936835648) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3260675) (lf 1130511271360757822) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 9060728952) (lf 5570256915) (lf 5570256915)) (node (lf 1450159) (lf 8043600170231632674868) (lf 1450159) (lf 1450159)) (node (lf 14430134419) (lf 1008923971121053782) (lf 14430134419) (lf 14430134419)) (node (lf 3522869) (lf 7231862342004387381256) (lf 3522869) (lf 3522869))) (node (node (lf 101715094462613) (lf 8633995044390051610648) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 864791188308705334) (lf 12416639129) (lf 12416639129)) (node (lf 14698602703) (lf 1103489669972656136) (lf 14698602703) (lf 14698602703)) (node (lf 3383707) (lf 936849886958714892) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 105557411708956) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 954875276826345530) (lf 15235326147) (lf 15235326147)) (node (lf 1712305) (lf 1130534358689366042) (lf 1712305) (lf 1712305)) (node (lf 94567328940076) (lf 828759098526138390) (lf 94567328940076) (lf 94567328940076)))))) (node (node (node (node (node (lf 286725) (lf 94567329153068) (lf 7305766419586253045782) (lf 286725)) (node (lf 11476967587) (lf 6711361564) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 112158239719482) (lf 15235375299) (lf 15235375299)) (node (lf 811059) (lf 138001058627616) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 1008911878976176192) (lf 7305766427282834440228) (lf 614411)) (node (lf 1053937981860438154) (lf 819749698234925100) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 42336231399437) (lf 1008911878103760960) (lf 42336231399437) (lf 42336231399437)) (node (lf 3383707) (lf 1130534361105285182) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 864774695634042904) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 819754096684089396) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704818709) (lf 1053959967663226966) (lf 5704818709) (lf 5704818709)) (node (lf 3391803) (lf 828753600028393480) (lf 3391803) (lf 3391803))) (node (node (lf 101715631349909) (lf 8265096191712208519192) (lf 101715631349909) (lf 101715631349909)) (node (lf 864792845495992472) (lf 1008906378532044854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14631485646) (lf 1130514566271811592) (lf 14631485646) (lf 14631485646)) (node (lf 9328361479) (lf 5682272796012252938260) (lf 9328361479) (lf 9328361479)))) (node (node (node (lf 1335431) (lf 98965375451188) (lf 7231871359099246788634) (lf 1335431)) (node (lf 99517413499043) (lf 963886874261880860) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 119853479051322) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 1130517866685792292) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401546) (lf 981901276059746388) (lf 855785095679164458) (lf 918828891648401546)) (node (lf 103915460059301) (lf 864785694508711980) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 981896875664425036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195157) (lf 5534653800828964536328) (lf 3195157) (lf 3195157))) (node (node (lf 83418980840614172431630340) (lf 8043555118842196099096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388643) (lf 864790091213045812) (lf 12282388643) (lf 12282388643)) (node (lf 1108003719927611542) (lf 1053962166686498906) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293511) (lf 7305766411889671651336) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897410068490) (lf 1008889887468552216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 7822338321638029361206) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442787) (lf 1130511268005314572) (lf 15772442787) (lf 15772442787)) (node (lf 83571944226840) (lf 7305604288900155785236) (lf 83571944226840) (lf 83571944226840)))) (node (node (node (lf 4630618117) (lf 100063611633675) (lf 7453376403172240179226) (lf 4630618117)) (node (lf 11208532105) (lf 119855223881756) (lf 11208532105) (lf 11208532105)) (node (lf 581641) (lf 128651317035066) (lf 581641) (lf 581641)) (node (lf 25233924214) (lf 138001058709546) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 117656804851798) (lf 7674728344649111994430) (lf 1187857)) (node (lf 3154468903) (lf 963864884968865836) (lf 3154468903) (lf 3154468903)) (node (lf 1695943) (lf 963886875201421396) (lf 1695943) (lf 1695943)) (node (lf 3211553) (lf 7674512142180183867400) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 819738698957897752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 954862083760619572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120868889) (lf 8456552548) (lf 8120868889) (lf 8120868889)) (node (lf 3440993) (lf 5682272791614206427148) (lf 3440993) (lf 3440993))) (node (node (lf 4228128799) (lf 94564711235612) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 981884781036519478) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407411962059) (lf 1130488178931875862) (lf 131407411962059) (lf 131407411962059)) (node (lf 9328607260) (lf 828753600833699860) (lf 9328607260) (lf 9328607260)))) (node (node (node (lf 188423) (lf 123154631229498) (lf 7305793446681575456800) (lf 188423)) (node (lf 1450121) (lf 7084360466799689891884) (lf 1450121) (lf 1450121)) (node (lf 129206509478091) (lf 954868682172563520) (lf 129206509478091) (lf 129206509478091)) (node (lf 210015244632126) (lf 1130534360165761072) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 11879456905) (lf 6845923339) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 94566456524844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 116556286427220) (lf 5839167571) (lf 5839167571)) (node (lf 3326251) (lf 7674539163777948139528) (lf 3326251) (lf 3326251))) (node (node (lf 13745439023113) (lf 83571339903000) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1008905280631341108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1103469878763061256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 828752500785184780) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919787536) (lf 98964099989532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595480224) (lf 100064014827574) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438291535) (lf 1130491477735243802) (lf 69826438291535) (lf 69826438291535)) (node (lf 9329164316) (lf 7010456384819777716246) (lf 9329164316) (lf 9329164316))))) (node (node (node (node (lf 286731) (lf 864790093561856052) (lf 6051252716781923729434) (lf 286731)) (node (lf 12013854883) (lf 918839882200645660) (lf 12013854883) (lf 12013854883)) (node (lf 6778560579) (lf 1008922871206674490) (lf 6778560579) (lf 6778560579)) (node (lf 2056437) (lf 1130514567882424352) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 1053947875249963072) (lf 855785095410728998) (lf 1663115)) (node (lf 26941055131685) (lf 981879282807029804) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 105561170165824) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293449) (lf 1103496271069052996) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1008889885857382424) (lf 14161240211) (lf 14161240211)) (node (lf 1581233) (lf 963869282075623476) (lf 1581233) (lf 1581233)) (node (lf 1098999269653364932) (lf 117655798071382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3309887) (lf 6494019600652427411464) (lf 3309887) (lf 3309887))) (node (node (lf 720660063086346376) (lf 954846691940007960) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 100063611666486) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305041) (lf 1130534357481406472) (lf 15101305041) (lf 15101305041)) (node (lf 83572212072472) (lf 7010438369321756573716) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 1597579) (lf 98965375615028) (lf 7010528444612839030810) (lf 1597579)) (node (lf 810742502000967812) (lf 1053958868151468060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6912925767) (lf 119855223881786) (lf 6912925767) (lf 6912925767)) (node (lf 2023543) (lf 134702523793446) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 116554944118795) (lf 7305793455477668479024) (lf 647199)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8634085144969901506636) (lf 5436465223) (lf 5436465223)) (node (lf 3211543) (lf 7305541231908302716936) (lf 3211543) (lf 3211543))) (node (node (lf 99516071190661) (lf 774702707247513624) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 7822338320538517733428) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167513) (lf 1053962168028708954) (lf 5839167513) (lf 5839167513)) (node (lf 3293515) (lf 8781532959386884407304) (lf 3293515) (lf 3293515))) (node (node (lf 119857170497674) (lf 83571340247064) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 8633995060882726027318) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778560549) (lf 1130517865075179532) (lf 6778560549) (lf 6778560549)) (node (lf 83570936971275) (lf 6051252713483388846100) (lf 83570936971275) (lf 83570936971275)))) (node (node (node (lf 10000343173) (lf 105557411708939) (lf 828753601639006240) (lf 10000343173)) (node (lf 1450151) (lf 123153356161052) (lf 1450151) (lf 1450151)) (node (lf 663561) (lf 8043699256020504772672) (lf 663561) (lf 663561)) (node (lf 2056413) (lf 1130514568553513002) (lf 2056413) (lf 2056413))) (node (node (lf 5435957261) (lf 1053962168901124186) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 981879283478380588) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 963886876946251860) (lf 5436465229) (lf 5436465229)) (node (lf 3195173) (lf 6051207670890045292552) (lf 3195173) (lf 3195173))) (node (node (lf 84023517546408279781031942) (lf 8633895965198249279512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680279) (lf 8265105214304626065460) (lf 34638307680279) (lf 34638307680279)) (node (lf 991257) (lf 128650914381926) (lf 991257) (lf 991257)) (node (lf 3391845) (lf 6272586616372495335436) (lf 3391845) (lf 3391845))) (node (node (lf 1318945) (lf 94566456066076) (lf 1318945) (lf 1318945)) (node (lf 141300197744825) (lf 1008906378800791606) (lf 141300197744825) (lf 141300197744825)) (node (lf 1126030764498567338) (lf 1130496975025029142) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 116557561364508) (lf 7010528441314304147476) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 1237127) (lf 128649974464519) (lf 6494001601647080685604) (lf 1237127)) (node (lf 32438747504683) (lf 8264952087519248678956) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439491) (lf 963875880085143616) (lf 120410416439491) (lf 120410416439491)) (node (lf 17248821441) (lf 134703463465030) (lf 17248821441) (lf 17248821441))) (node (node (lf 14027202705) (lf 8053899275) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430828) (lf 1053936878858616876) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6107586579) (lf 1053958869091172436) (lf 6107586579) (lf 6107586579)) (node (lf 3260721) (lf 7231844327605877866504) (lf 3260721) (lf 3260721))) (node (node (lf 1677910025) (lf 864774698050256920) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 98964100382772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 6494019602851450667020) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454617) (lf 918834384642424860) (lf 123708011454617) (lf 123708011454617)) (node (lf 4765294659) (lf 981890277923356730) (lf 4765294659) (lf 4765294659)) (node (lf 131407344681134) (lf 1130500273828397082) (lf 131407344681134) (lf 131407344681134)) (node (lf 94561892663307) (lf 7010483406417541988374) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 548899) (lf 954862082686615563) (lf 7010483408616565243930) (lf 548899)) (node (lf 8338730055520019054755) (lf 105559827677212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778560517) (lf 116556688949306) (lf 6778560517) (lf 6778560517)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 105562445381696) (lf 936849888703545382) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 94566053527596) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 954875277900152908) (lf 121509793849485) (lf 121509793849485)) (node (lf 3260685) (lf 1130514570432561222) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122323) (lf 83571339657240) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 98962892079156) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 117656200872022) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3440961) (lf 7305703361494888349704) (lf 3440961) (lf 3440961))) (node (node (lf 828750302635262088) (lf 963853889852588056) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685058221) (lf 7896071254737473241142) (lf 12685058221) (lf 12685058221)) (node (lf 17248821409) (lf 1130491476795719692) (lf 17248821409) (lf 17248821409)) (node (lf 819738704393715736) (lf 7674521155976508391444) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 7158066364012550996100) (lf 864791193341919286) (lf 7305703371390492999706) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 117654589980700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117661100425350) (lf 123153356161082) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121147447) (lf 1130511269750145062) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 116556286296075) (lf 891817192172601406) (lf 1433745)) (node (lf 846773498580123788) (lf 918828890439909420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 112158239916108) (lf 7449731143) (lf 7449731143)) (node (lf 3195163) (lf 6124985639985762959368) (lf 3195163) (lf 3195163))) (node (node (lf 810731505810817156) (lf 7822230218754297856024) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 918833286741590068) (lf 169328347742228) (lf 169328347742228)) (node (lf 991319) (lf 123153356193888) (lf 991319) (lf 991319)) (node (lf 3424597) (lf 5682263784414951669772) (lf 3424597) (lf 3424597))) (node (node (lf 15944730714125) (lf 1053925884144992280) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 8043735279319965663286) (lf 12819284142) (lf 12819284142)) (node (lf 13208400242012121219110) (lf 1130494775867523092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 94567328481308) (lf 7231844334202947633172) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 11074117765) (lf 116553870163979) (lf 7305703374689027883040) (lf 11074117765)) (node (lf 12416589989) (lf 8053882908) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 918839885153534016) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105533) (lf 138001058758704) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 119856096591962) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 981879285223211052) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 981901275053113428) (lf 14027448525) (lf 14027448525)) (node (lf 3227943) (lf 7231799291609604079624) (lf 3227943) (lf 3227943))) (node (node (lf 118209782145171) (lf 918817891968040984) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 963869284760207412) (lf 105015777091763) (lf 105015777091763)) (node (lf 190221619183642) (lf 1103458883646619656) (lf 190221619183642) (lf 190221619183642)) (node (lf 3457383) (lf 7453178237092054122508) (lf 3457383) (lf 3457383))) (node (node (lf 35736342732817) (lf 918833285130780700) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171361) (lf 1053942375477182518) (lf 106115557171361) (lf 106115557171361)) (node (lf 876589) (lf 1130507970141470742) (lf 876589) (lf 876589)) (node (lf 9060515868) (lf 936849887495585812) (lf 9060515868) (lf 9060515868)))) (node (node (node (lf 9739988966106397196292) (lf 9060679738) (lf 7010528450110397169700) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 810742499382820908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3219847) (lf 138002669437008) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 128652189565034) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 7084369478396991160372) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 981902374564741206) (lf 14295916691) (lf 14295916691)) (node (lf 3424565) (lf 6272631650169745866760) (lf 3424565) (lf 3424565))) (node (node (lf 2214797321) (lf 7822338305145354944536) (lf 2214797321) (lf 2214797321)) (node (lf 101717107974297) (lf 1053941276905127988) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101288663) (lf 134702523547656) (lf 15101288663) (lf 15101288663)) (node (lf 3219847) (lf 855785093665898508) (lf 3219847) (lf 3219847))) (node (node (lf 123158188531864) (lf 1053942375476805660) (lf 123158188531864) (lf 123158188531864)) (node (lf 13356277955) (lf 1053947873035026490) (lf 13356277955) (lf 13356277955)) (node (lf 17248936145) (lf 1130512368456482842) (lf 17248936145) (lf 17248936145)) (node (lf 963864887586111532) (lf 828753600967917590) (lf 963864887586111532) (lf 963864887586111532))))) (node (node (node (node (lf 1204357) (lf 981883684142137396) (lf 6493992588950267789338) (lf 1204357)) (node (lf 55528894275589) (lf 112156897542172) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 117654589980730) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056403) (lf 1103489671851704356) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 112157031759883) (lf 7453376409769309945894) (lf 112711552835717)) (node (lf 3288702989) (lf 8043645201829859950636) (lf 3288702989) (lf 3288702989)) (node (lf 121509793800333) (lf 963882477154910284) (lf 121509793800333) (lf 121509793800333)) (node (lf 3244303) (lf 1130517869235929162) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 7084324427007554584600) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 7822284277342989189172) (lf 3959840803) (lf 3959840803)) (node (lf 16577650887) (lf 1008926171754922074) (lf 16577650887) (lf 16577650887)) (node (lf 3293509) (lf 882806691161735176) (lf 3293509) (lf 3293509))) (node (node (lf 50031738724379) (lf 981868289704280088) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 864791190858891318) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 954846693215076376) (lf 6493947549655459119124) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 2483101701) (lf 1008906381418037302) (lf 1071957876719599642) (lf 2483101701)) (node (lf 12282355879) (lf 1008926169741606940) (lf 12282355879) (lf 12282355879)) (node (lf 581701) (lf 8456536122) (lf 581701) (lf 581701)) (node (lf 7986798679) (lf 1130517866820010022) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 1008923973335646294) (lf 936856486981271620) (lf 1433735)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1053954471044661324) (lf 16040730831) (lf 16040730831)) (node (lf 3440925) (lf 7010429355525432049672) (lf 3440925) (lf 3440925))) (node (node (lf 954862087049461892) (lf 810731502521712664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 918833288486420532) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967253) (lf 1053965466160939104) (lf 8120967253) (lf 8120967253)) (node (lf 3490139) (lf 7010429357724455305228) (lf 3490139) (lf 3490139))) (node (node (lf 1279038238836817932) (lf 864785690750451740) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 954863184614424630) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459499) (lf 1103489670777962516) (lf 7181459499) (lf 7181459499)) (node (lf 100059182235655) (lf 6493992585651732906004) (lf 100059182235655) (lf 100059182235655)))) (node (node (node (lf 13221798021) (lf 117657073008698) (lf 936849888300892192) (lf 13221798021)) (node (lf 1515685) (lf 128650914381852) (lf 1515685) (lf 1515685)) (node (lf 99740291179273090748661770) (lf 8265096213702441074752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153058959936684220) (lf 1103490772168654896) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10805715085) (lf 123154362990688) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1008900882584829996) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 8634085149367948017748) (lf 14027432081) (lf 14027432081)) (node (lf 3195179) (lf 6493947543058389352456) (lf 3195179) (lf 3195179))) (node (node (lf 963870386017198214) (lf 1008889885857628184) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107859607) (lf 981883683269722164) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853147) (lf 1103464381204840456) (lf 14832853147) (lf 14832853147)) (node (lf 3359091) (lf 828750301761896460) (lf 3359091) (lf 3359091))) (node (node (lf 53330676293649) (lf 1008905279020367900) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197630113) (lf 100063612026934) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 1130512368188047382) (lf 1957999) (lf 1957999)) (node (lf 128652189450268) (lf 7674755343157132083220) (lf 128652189450268) (lf 128652189450268)))) (node (node (node (lf 684626317392527492) (lf 918839886428602432) (lf 7305703376888051138596) (lf 684626317392527492)) (node (lf 129204361732267) (lf 7822239236948668891180) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 981890280339488832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3285391) (lf 1130512370872401982) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 9329164408) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 8264961099116549947444) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 8634085150467459645526) (lf 14698569923) (lf 14698569923)) (node (lf 3359031) (lf 7305649318299359805448) (lf 3359031) (lf 3359031))) (node (node (lf 88520954929289) (lf 918817894920978456) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 918834384642457654) (lf 12953526453) (lf 12953526453)) (node (lf 123159933796558) (lf 1130511267736879112) (lf 123159933796558) (lf 123159933796558)) (node (lf 3408255) (lf 7231979437793722482700) (lf 3408255) (lf 3408255))) (node (node (lf 2617548835) (lf 112155286781980) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 963882476215304250) (lf 13624729795) (lf 13624729795)) (node (lf 140753461969072) (lf 1130493677161185312) (lf 140753461969072) (lf 140753461969072)) (node (lf 94567328956460) (lf 7305703369191469744150) (lf 94567328956460) (lf 94567328956460)))))) (node (node (node (node (node (lf 155655) (lf 819754097556504628) (lf 7305793441184017317910) (lf 155655)) (node (lf 12013838499) (lf 128649974464540) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 112158642372666) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 679987) (lf 1130507970812559392) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 105562445217856) (lf 828755801064947750) (lf 1155211)) (node (lf 1053936882281627786) (lf 819749698637578284) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996941) (lf 1053947873035321408) (lf 5167996941) (lf 5167996941)) (node (lf 3178761) (lf 1103490773510832196) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 918817891967795224) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 864790088797077556) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 117655798054998) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440955) (lf 7231871349203642138632) (lf 3440955) (lf 3440955))) (node (node (lf 101715094446217) (lf 954846690597830680) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576050203) (lf 100062269489206) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1103496267042521096) (lf 1843297) (lf 1843297)) (node (lf 105562176487435) (lf 5903633724897170210836) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1597575) (lf 98962892029963) (lf 7305658335394219212826) (lf 1597575)) (node (lf 12148121765) (lf 981901273039798300) (lf 12148121765) (lf 12148121765)) (node (lf 116561924366468) (lf 119853613269050) (lf 116561924366468) (lf 116561924366468)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828891447050372) (lf 981901276328181844) (lf 882806693443436586) (lf 918828891447050372)) (node (lf 95119232770189) (lf 864785694911365164) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989720716) (lf 981896877006602316) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3227925) (lf 5682227753418909384712) (lf 3227925) (lf 3227925))) (node (node (lf 99516071190675) (lf 774702705502683160) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 8633941016587685855284) (lf 12282388627) (lf 12282388627)) (node (lf 6510272597) (lf 119854821326938) (lf 6510272597) (lf 6510272597)) (node (lf 3162443) (lf 7674701293364533772296) (lf 3162443) (lf 3162443))) (node (node (lf 10403070090) (lf 1008889887871205400) (lf 10403070090) (lf 10403070090)) (node (lf 69823216705583) (lf 8265060179407863906358) (lf 69823216705583) (lf 69823216705583)) (node (lf 128658095751330) (lf 1103490769752735756) (lf 128658095751330) (lf 128658095751330)) (node (lf 83572212662296) (lf 7453178241490100633620) (lf 83572212662296) (lf 83572212662296)))) (node (node (node (lf 2483200005) (lf 100064887242806) (lf 7674737332057157451802) (lf 2483200005)) (node (lf 1368229) (lf 123152013983772) (lf 1368229) (lf 1368229)) (node (lf 663621) (lf 8456699962) (lf 663621) (lf 663621)) (node (lf 2056427) (lf 1130507971483648042) (lf 2056427) (lf 2056427))) (node (node (lf 1140957193) (lf 117657073287254) (lf 8781532989073698357310) (lf 1140957193)) (node (lf 4228243499) (lf 963864885103083564) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 963886875335639124) (lf 16040714439) (lf 16040714439)) (node (lf 3244321) (lf 8781316786604770230280) (lf 3244321) (lf 3244321))) (node (node (lf 84023517438318590189256710) (lf 7084369463003828371480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 8634031088580233429044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 991329) (lf 128650914381924) (lf 991329) (lf 991329)) (node (lf 3490145) (lf 7305586270103599759372) (lf 3490145) (lf 3490145))) (node (node (lf 2080595991) (lf 94564845453340) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421857) (lf 8634058111277509328950) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407411765419) (lf 1130491477466808342) (lf 131407411765419) (lf 131407411765419)) (node (lf 105557411463175) (lf 8781397857995132813332) (lf 105557411463175) (lf 105557411463175)))) (node (node (node (lf 319495) (lf 6711361547) (lf 7674728328156437577760) (lf 319495)) (node (lf 1515657) (lf 7527082324569524437036) (lf 1515657) (lf 1515657)) (node (lf 120410282221763) (lf 954868682575216704) (lf 120410282221763) (lf 120410282221763)) (node (lf 1720444884563640382) (lf 134702926594110) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940553) (lf 8053882891) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 1053936877919060012) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 116556689080404) (lf 6107603027) (lf 6107603027)) (node (lf 3178801) (lf 6051252706886319079432) (lf 3178801) (lf 3178801))) (node (node (lf 1677910037) (lf 7527136356769936703512) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 1008905281033994292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1130491476527284232) (lf 15101305051) (lf 15101305051)) (node (lf 3375481) (lf 7010501415318493364236) (lf 3375481) (lf 3375481))) (node (node (lf 87046201075363972785569808) (lf 98964502642716) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9445602264933327044768) (lf 918839882200645690) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13503516619794991923246) (lf 1130493676758532122) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 810742494416699403) (lf 7231817313704694988822) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 548875) (lf 864790088797028363) (lf 6272613645666841002010) (lf 548875)) (node (lf 15235080355) (lf 954868679756480540) (lf 15235080355) (lf 15235080355)) (node (lf 5704884293) (lf 116554944118842) (lf 5704884293) (lf 5704884293)) (node (lf 2007267) (lf 1130517866417356832) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 105561169854471) (lf 882806693175001126) (lf 1155085)) (node (lf 26941055131661) (lf 94564711350316) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1053947873974894656) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178765) (lf 1130517868833275972) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 83569594826776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 981883680853540916) (lf 1450129) (lf 1450129)) (node (lf 1098999269653364884) (lf 117656200724566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 828755799051681800) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278484) (lf 954846692342661144) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1414162721943142426) (lf 100064014319670) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304993) (lf 1130484879725854732) (lf 15101304993) (lf 15101304993)) (node (lf 774702708119928856) (lf 7231799298206673846292) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1335443) (lf 98964502642699) (lf 7231889373497756303386) (lf 1335443)) (node (lf 1368103) (lf 116556286296092) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 123152013983802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523817079) (lf 138001058676774) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 116557561495636) (lf 7453376415266868084784) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 918828888695078956) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1008918474770874444) (lf 7449747535) (lf 7449747535)) (node (lf 3227927) (lf 5534689829625983565832) (lf 3227927) (lf 3227927))) (node (node (lf 117108257235077) (lf 810731499703140376) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328347856932) (lf 7896125296833490157620) (lf 169328347856932) (lf 169328347856932)) (node (lf 794711) (lf 119855224127578) (lf 794711) (lf 794711)) (node (lf 3342667) (lf 7453376393276635529224) (lf 3342667) (lf 3342667))) (node (node (lf 119857170497674) (lf 1053925882802782232) (lf 119857170497674) (lf 119857170497674)) (node (lf 12886466742) (lf 918834387595395126) (lf 12886466742) (lf 12886466742)) (node (lf 1603336999258325028) (lf 1130534357749841932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 83572212826136) (lf 6272613642368306118676) (lf 83572212826136) (lf 83572212826136)))) (node (node (node (lf 11074084997) (lf 105562444922938) (lf 7305658338692754096160) (lf 11074084997)) (node (lf 12416508041) (lf 123153758814236) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 2056381) (lf 1130517867088445482) (lf 2056381) (lf 2056381))) (node (node (lf 2214731785) (lf 119855828107354) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 981879283612598316) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 8265123246295321624660) (lf 6510223437) (lf 6510223437)) (node (lf 3227941) (lf 6493929528659879837704) (lf 3227941) (lf 3227941))) (node (node (lf 100615582834835) (lf 819738703118647320) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 963869283015376948) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 128651317035110) (lf 1794139) (lf 1794139)) (node (lf 3457381) (lf 828747003226963980) (lf 3457381) (lf 3457381))) (node (node (lf 53328528793629) (lf 819754091852234780) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 8634085132875273601078) (lf 106115691323553) (lf 106115691323553)) (node (lf 1126029114627145898) (lf 1130500273559961622) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 117656804573212) (lf 7010555462912068419604) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1368199) (lf 128651921014842) (lf 828753601907441700) (lf 1368199)) (node (lf 58827831877675) (lf 810742497637990444) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 8634040102376557953088) (lf 129206509461699) (lf 129206509461699)) (node (lf 3162371) (lf 138001998348358) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252833928) (lf 9329115238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227842879504) (lf 1053936879261270060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 1053958869493825620) (lf 14430150867) (lf 14430150867)) (node (lf 3309873) (lf 7305631303900850290696) (lf 3309873) (lf 3309873))) (node (node (lf 18143619751945) (lf 8633941001194523066392) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 98964503035956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3473785) (lf 828755799320117260) (lf 3473785) (lf 3473785))) (node (node (lf 123708011454609) (lf 954863182198259740) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 1008911876090232890) (lf 5033730115) (lf 5033730115)) (node (lf 2105583) (lf 138001058578458) (lf 2105583) (lf 2105583)) (node (lf 94567328596012) (lf 7305631311597431685142) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862086377865268) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1053947873035026460) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 981902372551442490) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023651) (lf 1130500274499485732) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 105562176995392) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 94566456180780) (lf 3020251149) (lf 3020251149)) (node (lf 121510062301381) (lf 8634031101774372962380) (lf 121510062301381) (lf 121510062301381)) (node (lf 3293453) (lf 1103496271203270726) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 98964100038708) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1008926170010091610) (lf 1761367) (lf 1761367)) (node (lf 3506497) (lf 7453277314084833198088) (lf 3506497) (lf 3506497))) (node (node (lf 1269787) (lf 963853889986805784) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 8043645207327418089526) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709890896033) (lf 1130493675819008012) (lf 123709890896033) (lf 123709890896033)) (node (lf 83572212318232) (lf 6051225691885624573972) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1089541) (lf 954863185889493046) (lf 855785094605422618) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1053959967663112220) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117661570228358) (lf 123153758814266) (lf 117661570228358) (lf 117661570228358)) (node (lf 8523800679) (lf 1103490771497566246) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 116557561659476) (lf 936853188446388286) (lf 1695889)) (node (lf 846771849111306380) (lf 8043735273822407524396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 112158642569292) (lf 14027448523) (lf 14027448523)) (node (lf 3244315) (lf 6272559592575707807752) (lf 3244315) (lf 3244315))) (node (node (lf 954846693886673028) (lf 7896017195049270280216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995749) (lf 918833286875807796) (lf 103915996995749) (lf 103915996995749)) (node (lf 712729) (lf 123153758847072) (lf 712729) (lf 712729)) (node (lf 3359067) (lf 6051198665889813790732) (lf 3359067) (lf 3359067))) (node (node (lf 18143888187405) (lf 83571340410904) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 1103475377126588436) (lf 1925227) (lf 1925227)) (node (lf 98965106622492) (lf 7305631310497920057364) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 13221601413) (lf 116557561364538) (lf 855785095008075808) (lf 13221601413)) (node (lf 11879620745) (lf 8456536092) (lf 11879620745) (lf 11879620745)) (node (lf 58829979639883) (lf 918839885556187200) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007261) (lf 1103486374122078256) (lf 2007261) (lf 2007261))) (node (node (lf 5436088337) (lf 123154631262304) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1008900881242652716) (lf 16040468655) (lf 16040468655)) (node (lf 15101206735) (lf 981901275455766612) (lf 15101206735) (lf 15101206735)) (node (lf 3260711) (lf 7305586267904576503816) (lf 3260711) (lf 3260711))) (node (node (lf 819738705199775878) (lf 954846689523875864) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957911) (lf 8265123228703135580212) (lf 101717107957911) (lf 101717107957911)) (node (lf 190221619118106) (lf 1130480481410842632) (lf 190221619118106) (lf 190221619118106)) (node (lf 3244399) (lf 7674539165976971395084) (lf 3244399) (lf 3244399))) (node (node (lf 53330676293661) (lf 954862082686615580) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 100063612010550) (lf 106115557105825) (lf 106115557105825)) (node (lf 827469) (lf 1103489670912180246) (lf 827469) (lf 827469)) (node (lf 6711115787) (lf 7231979442191768993812) (lf 6711115787) (lf 6711115787)))) (node (node (node (lf 9731907717) (lf 8053538827) (lf 7305676355290286866468) (lf 9731907717)) (node (lf 90068884532267570048622602) (lf 819749694074175532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 981890278594658368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3227907) (lf 134706147819630) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 128651921178730) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 7527091336166825705524) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 981902374967394390) (lf 14698602707) (lf 14698602707)) (node (lf 3473717) (lf 6493992579054663139336) (lf 3473717) (lf 3473717))) (node (node (lf 88520954929301) (lf 7896125281440327368728) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526455) (lf 1053941277307781172) (lf 12953526455) (lf 12953526455)) (node (lf 15101288655) (lf 138001058430984) (lf 15101288655) (lf 15101288655)) (node (lf 3416479) (lf 882806691430170636) (lf 3416479) (lf 3416479))) (node (node (lf 123158188531856) (lf 100063611633692) (lf 123158188531856) (lf 123158188531856)) (node (lf 13624713411) (lf 105561169854522) (lf 13624713411) (lf 13624713411)) (node (lf 16040730801) (lf 1130514567479771162) (lf 16040730801) (lf 16040730801)) (node (lf 981879286095626284) (lf 7305658333195195957270) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1335429) (lf 1008905281637974068) (lf 7305649328194964455450) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1053954470104891420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284410613892) (lf 1053959967663112250) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056371) (lf 1130511269615927332) (lf 2056371) (lf 2056371))) (node (node (lf 774698310208405636) (lf 112159246712908) (lf 7674737338654227218470) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 963882477289128012) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3260687) (lf 1130534361910591562) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 7527046284777389129752) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 7896071253637961613364) (lf 12282405043) (lf 12282405043)) (node (lf 14430036119) (lf 1053962166686482522) (lf 14430036119) (lf 14430036119)) (node (lf 3211591) (lf 891813890416492552) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 981868290106933272) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 8633941017687197483062) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 134702523580428) (lf 6913040483) (lf 6913040483)) (node (lf 963853892201398296) (lf 828747003763834900) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 4630585349) (lf 100062269456395) (lf 7231979445490303877146) (lf 4630585349)) (node (lf 819750800901554310) (lf 119853479051292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4765294601) (lf 128649974825018) (lf 4765294601) (lf 4765294601)) (node (lf 7986798647) (lf 1130534359494672422) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 117657073123414) (lf 936857586492899398) (lf 1695879)) (node (lf 3288719399) (lf 954857687056285740) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1053954471447314508) (lf 13893198023) (lf 13893198023)) (node (lf 3490077) (lf 7231790284410349322248) (lf 3490077) (lf 3490077))) (node (node (lf 954862087250813060) (lf 8633886957998994522136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 7896161325630509187124) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510256153) (lf 1053965466563592288) (lf 6510256153) (lf 6510256153)) (node (lf 3539291) (lf 7231790286609372577804) (lf 3539291) (lf 3539291))) (node (node (lf 1279039888305586188) (lf 918828887084204060) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 954863185017077814) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181262891) (lf 1103490770289606676) (lf 7181262891) (lf 7181262891)) (node (lf 100059182235659) (lf 828752501322055700) (lf 100059182235659) (lf 100059182235659)))) (node (node (node (lf 7231862348606289805445) (lf 119855827861562) (lf 1071957877122252832) (lf 7231862348606289805445)) (node (lf 1351817) (lf 128651317035036) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385855918090) (lf 954868680830386240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 210015244697710) (lf 1130512369932877872) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879456909) (lf 123153356161035) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1008900882987483180) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 1008922872817385556) (lf 15101206673) (lf 15101206673)) (node (lf 3244331) (lf 828747002958528520) (lf 3244331) (lf 3244331))) (node (node (lf 963870385950048390) (lf 83569595072536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 1008905279289163828) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569931) (lf 1130485978969063432) (lf 14698569931) (lf 14698569931)) (node (lf 3391859) (lf 7010483400919983849484) (lf 3391859) (lf 3391859))) (node (node (lf 87045020344130017658339344) (lf 98962757812252) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7121298999747529801888) (lf 100064014680118) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438324327) (lf 1130514567211335702) (lf 69826438324327) (lf 69826438324327)) (node (lf 9060679708) (lf 5903651740395191353366) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 106507) (lf 954868679756480519) (lf 891813892295540772) (lf 106507)) (node (lf 129204227498147) (lf 8264961094718503436332) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 1008911876358930496) (lf 1679437) (lf 1679437)) (node (lf 3293443) (lf 1130514569895690302) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 774702701744455704) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 819754094939258932) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1008923972329013334) (lf 14698569875) (lf 14698569875)) (node (lf 3408183) (lf 7453223270889304653832) (lf 3408183) (lf 3408183))) (node (node (lf 101715631349911) (lf 918817895323631640) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288703129) (lf 954863182198292534) (lf 106115288703129) (lf 106115288703129)) (node (lf 15034171606) (lf 1103490769484300296) (lf 15034171606) (lf 15034171606)) (node (lf 3441023) (lf 7305766414088694906892) (lf 3441023) (lf 3441023))) (node (node (lf 2885984291) (lf 116553870163996) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1008918473160097850) (lf 14161600707) (lf 14161600707)) (node (lf 974947) (lf 1130494776672829472) (lf 974947) (lf 974947)) (node (lf 1053936880133685292) (lf 855785094336987158) (lf 1053936880133685292) (lf 1053936880133685292)))))) (node (node (node (node (node (lf 286727) (lf 98959939239947) (lf 7674728322658879438870) (lf 286727)) (node (lf 15235063971) (lf 8053538844) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 963886874261880890) (lf 1613893) (lf 1613893)) (node (lf 1666396739890462770) (lf 1103489671583268896) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269899) (lf 105559961894923) (lf 828759099599880230) (lf 1269899)) (node (lf 1053937981793255562) (lf 864785690750566444) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 105561170149440) (lf 44535388872717) (lf 44535388872717)) (node (lf 3211529) (lf 1130512371275055172) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 954846689523630104) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 918833285130829876) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 117656200708182) (lf 117112149942421) (lf 117112149942421)) (node (lf 3506491) (lf 7305658325498614562824) (lf 3506491) (lf 3506491))) (node (node (lf 101715631349897) (lf 954846690732048408) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414164371814629418) (lf 100062403706934) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510223393) (lf 1130517864806744072) (lf 6510223393) (lf 6510223393)) (node (lf 112159246352395) (lf 6272568606372032331796) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1204363) (lf 98965107179572) (lf 6494019610548032061466) (lf 1204363)) (node (lf 11611185285) (lf 1008922871206674460) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1053962166686400570) (lf 1630279) (lf 1630279)) (node (lf 2007253) (lf 1130496976098770982) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 1008922873824018516) (lf 7231979454286396899370) (lf 253969)) (node (lf 103915460059277) (lf 7822338316140471222316) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 981896877409255500) (lf 1695823) (lf 1695823)) (node (lf 3293461) (lf 5903588682303826657288) (lf 3293461) (lf 3293461))) (node (node (lf 117108257235091) (lf 8633850929201975492632) (lf 117108257235091) (lf 117108257235091)) (node (lf 819754100241744018) (lf 864790092555223092) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 712789) (lf 119855223980122) (lf 712789) (lf 712789)) (node (lf 3195211) (lf 7305793433487435923464) (lf 3195211) (lf 3195211))) (node (node (lf 119857170497674) (lf 1053925882802765848) (lf 119857170497674) (lf 119857170497674)) (node (lf 96111964126363120197550110) (lf 918834386253217846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806341) (lf 1130512367516958732) (lf 6778806341) (lf 6778806341)) (node (lf 83571944243224) (lf 7674539170375017906196) (lf 83571944243224) (lf 83571944243224)))) (node (node (node (lf 4630683653) (lf 100064887291958) (lf 828752502127362080) (lf 4630683653)) (node (lf 12416589991) (lf 123152148201500) (lf 12416589991) (lf 12416589991)) (node (lf 5436383241) (lf 7822338327135587500096) (lf 5436383241) (lf 5436383241)) (node (lf 2056411) (lf 1130511270018580522) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 7674737351848366751806) (lf 2214731789)) (node (lf 7449468971) (lf 963864886311043116) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 8634040113371674230868) (lf 1958095) (lf 1958095)) (node (lf 3277089) (lf 5682272789415183171592) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546404981246148614) (lf 8264961083723387158552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 954862085102796852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794649) (lf 128651317035108) (lf 794649) (lf 794649)) (node (lf 3514795) (lf 5903651734897633214476) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1053936877918584860) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 981884782378696758) (lf 106115691389105) (lf 106115691389105)) (node (lf 1126030764498763978) (lf 1130493676490096662) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 105562444922908) (lf 6494019607249497178132) (lf 105562444922908) (lf 105562444922908)))) (node (node (node (lf 581639) (lf 9328951354) (lf 7453376406470775062560) (lf 581639)) (node (lf 828759099600830600) (lf 7822230229749414133804) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206375243971) (lf 8043744292016778559552) (lf 129206375243971) (lf 129206375243971)) (node (lf 2105569) (lf 138001461477438) (lf 2105569) (lf 2105569))) (node (node (lf 11879587985) (lf 9329115236) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 94566053888044) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 116556286443604) (lf 6107619411) (lf 6107619411)) (node (lf 3211569) (lf 828750301493461000) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768329) (lf 7822284261949826400280) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 98962892423220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3408249) (lf 828753600296828940) (lf 3408249) (lf 3408249))) (node (node (lf 106113677861009) (lf 100059450884124) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602263833815416992) (lf 954868679756480570) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943823) (lf 1130494776270176282) (lf 16040943823) (lf 16040943823)) (node (lf 810742500255236140) (lf 7305604289999667413014) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 286739) (lf 864790093830291508) (lf 6493974574551758274586) (lf 286739)) (node (lf 12013887651) (lf 981890277923356700) (lf 12013887651) (lf 12013887651)) (node (lf 6778626117) (lf 1053958868151468090) (lf 6778626117) (lf 6778626117)) (node (lf 2007251) (lf 1130534359092019232) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 105562176946240) (lf 891813892429758502) (lf 42334217805837)) (node (lf 3288703019) (lf 94564845568044) (lf 3288703019) (lf 3288703019)) (node (lf 121509793849541) (lf 1053947874377547840) (lf 121509793849541) (lf 121509793849541)) (node (lf 3195149) (lf 1103512763743715396) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 1053925882802176024) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1008905279020417076) (lf 12953460881) (lf 12953460881)) (node (lf 1098995421161226388) (lf 1053959968602800214) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375425) (lf 7305676339897124077576) (lf 3375425) (lf 3375425))) (node (node (lf 828746454143238280) (lf 8043744270026546003992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 7527136373262611120182) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 1130485979237498892) (lf 17248821457) (lf 17248821457)) (node (lf 810731504870522904) (lf 7305586274501646270484) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1597587) (lf 98965375664180) (lf 7305676349792728727578) (lf 1597587)) (node (lf 56628540203047) (lf 116556688949276) (lf 56628540203047) (lf 56628540203047)) (node (lf 963883583311200390) (lf 123152148201530) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147495) (lf 1130507971215212582) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 116555078336523) (lf 7674737344151785357360) (lf 1187979)) (node (lf 846773498580123812) (lf 8633995055385167888428) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 1008918475173527628) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 5682263782215928414216) (lf 3277079) (lf 3277079))) (node (node (lf 117110136316053) (lf 7084360455804573614104) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856916) (lf 8043699249423435006004) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120967255) (lf 123152148234336) (lf 8120967255) (lf 8120967255)) (node (lf 3178833) (lf 7674737322161552801800) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236565) (lf 83570937610264) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466734) (lf 918834387998048310) (lf 12886466734) (lf 12886466734)) (node (lf 61029808136231) (lf 1130488178797658132) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571944439832) (lf 828750302298767380) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 13221568645) (lf 112159514787898) (lf 828755800662294560) (lf 13221568645)) (node (lf 1515687) (lf 6845923356) (lf 1515687) (lf 1515687)) (node (lf 50033081294923) (lf 918839883811356736) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105589) (lf 1130534359763107882) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 119854821228555) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 8634058105779951190060) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 981901273710936148) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162407) (lf 828744803935240200) (lf 3162407) (lf 3162407))) (node (node (lf 118207768879251) (lf 819738703521300504) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 963869283149594676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 8456700006) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408231) (lf 7010456379322219577356) (lf 3408231) (lf 3408231))) (node (node (lf 35736342732825) (lf 98959939239964) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744801) (lf 1008906380142968886) (lf 141300197744801) (lf 141300197744801)) (node (lf 876645) (lf 134702523662358) (lf 876645) (lf 876645)) (node (lf 119856096296988) (lf 855785094202769428) (lf 119856096296988) (lf 119856096296988)))) (node (node (node (lf 1630343) (lf 128649974464523) (lf 7305658340891777351716) (lf 1630343)) (node (lf 58827831861283) (lf 8633886968994110799916) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 963875881427320896) (lf 129207314800843) (lf 129207314800843)) (node (lf 3187075) (lf 138002266783818) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 8456552459) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 94566456688684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 116556689244244) (lf 14698586323) (lf 14698586323)) (node (lf 3375413) (lf 7674566185375712411656) (lf 3375413) (lf 3375413))) (node (node (lf 2214797333) (lf 864774699392434200) (lf 2214797333) (lf 2214797333)) (node (lf 106115288719541) (lf 98964100399156) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1103478674856214536) (lf 14832804045) (lf 14832804045)) (node (lf 3539321) (lf 828759097855049740) (lf 3539321) (lf 3539321))) (node (node (lf 105563922038928) (lf 981884780365135900) (lf 105563922038928) (lf 105563922038928)) (node (lf 5033746499) (lf 105559827677242) (lf 5033746499) (lf 5033746499)) (node (lf 1958097) (lf 1130507970409906202) (lf 1958097) (lf 1958097)) (node (lf 918828891312324652) (lf 6493992586751244533782) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 1106053) (lf 963869282075574283) (lf 7674566195271317061658) (lf 1106053)) (node (lf 55528894275619) (lf 105561169854492) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 1008923970718318650) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023635) (lf 134702523777060) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136196747268) (lf 105562445430848) (lf 7231979452087373643814) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 7527136367765052981292) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 954875279242330188) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162383) (lf 1130517868967493702) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 6715389545532692463640) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 98964502691892) (lf 3557187603) (lf 3557187603)) (node (lf 5839052823) (lf 8634085152666482901082) (lf 5839052823) (lf 5839052823)) (node (lf 3522881) (lf 7674638242969750470664) (lf 3522881) (lf 3522881))) (node (node (lf 32437539397651) (lf 8634040080386325397528) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 1130494775330652172) (lf 141302345375905) (lf 141302345375905)) (node (lf 864774700399067160) (lf 6125012668180596998164) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 872488965) (lf 981884783653765174) (lf 891813891624452122) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 117655797940252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 128649974808634) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523800663) (lf 1130512369261789222) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 116557561708628) (lf 891820490707484740) (lf 1433739)) (node (lf 846773498580074636) (lf 8265096202707324796972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 112158239932492) (lf 14027448519) (lf 14027448519)) (node (lf 3375389) (lf 6493920521460625080328) (lf 3375389) (lf 3375389))) (node (node (lf 954862087250813074) (lf 8043591147639215128600) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995733) (lf 8633995059783214399540) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120885273) (lf 123153356210272) (lf 8120885273) (lf 8120885273)) (node (lf 3391835) (lf 6272559594774731063308) (lf 3391835) (lf 3391835))) (node (node (lf 1279039888305635348) (lf 810742494416699420) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 954863183272247350) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449960523) (lf 1130500273425743892) (lf 7449960523) (lf 7449960523)) (node (lf 98959536390155) (lf 7674566191972782178324) (lf 98959536390155) (lf 98959536390155)))) (node (node (node (lf 11074183301) (lf 117656804573242) (lf 882806692772347936) (lf 11074183301)) (node (lf 1450149) (lf 128649974824988) (lf 1450149) (lf 1450149)) (node (lf 58829979607107) (lf 7896161332227578953792) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007229) (lf 1130507971886301232) (lf 2007229) (lf 2007229))) (node (node (lf 5436219409) (lf 123154362843232) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1008900881376870444) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 1008922871475208276) (lf 15101206733) (lf 15101206733)) (node (lf 3309863) (lf 7674521149379438624776) (lf 3309863) (lf 3309863))) (node (node (lf 963853893275631750) (lf 963853888912834584) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091751) (lf 981883681524891700) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1103463281693196296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 6051252709085342334988) (lf 3285391) (lf 3285391))) (node (node (lf 35736342700049) (lf 963869282075574300) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115288670369) (lf 100064014663734) (lf 106115288670369) (lf 106115288670369)) (node (lf 827437) (lf 1130511268676403222) (lf 827437) (lf 827437)) (node (lf 9328951324) (lf 7305793440084505690132) (lf 9328951324) (lf 9328951324)))) (node (node (node (lf 10268778629) (lf 9329115194) (lf 828759099465662500) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 7084369473998944649260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 981890278728876096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3252619) (lf 138004682702958) (lf 3252619) (lf 3252619))) (node (node (lf 3422773267) (lf 128652189614186) (lf 3422773267) (lf 3422773267)) (node (lf 12953460911) (lf 7822239241346715402292) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 1008923970986836054) (lf 14430134467) (lf 14430134467)) (node (lf 3506485) (lf 828752500516749320) (lf 3506485) (lf 3506485))) (node (node (lf 84122774184073) (lf 918817893578801176) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 98964503199796) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255887) (lf 1130507969201946632) (lf 15101255887) (lf 15101255887)) (node (lf 3359103) (lf 909828289194442764) (lf 3359103) (lf 3359103))) (node (node (lf 1008911880453030032) (lf 100064014286876) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161584323) (lf 105561572507706) (lf 14161584323) (lf 14161584323)) (node (lf 2105553) (lf 1130517866014703642) (lf 2105553) (lf 2105553)) (node (lf 1008900883859898412) (lf 828755799991205910) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1597573) (lf 1008905281906409524) (lf 6272640667264605274138) (lf 1597573)) (node (lf 11611185315) (lf 112158239719452) (lf 11611185315) (lf 11611185315)) (node (lf 112163408068740) (lf 117655797940282) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859795) (lf 1130512369127571492) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 112158239719435) (lf 8781541983078813581350) (lf 918813498284261508)) (node (lf 103915728511147) (lf 864785693166534700) (lf 103915728511147) (lf 103915728511147)) (node (lf 936861435992506508) (lf 963882478497087564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3293455) (lf 1130534362313244752) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 7822194189957278826520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 8043645206227906461748) (lf 12148170915) (lf 12148170915)) (node (lf 16577650839) (lf 119854821310554) (lf 16577650839) (lf 16577650839)) (node (lf 3227975) (lf 936849886690279432) (lf 3227975) (lf 3227975))) (node (node (lf 85231410240267290920763402) (lf 1008889886126374936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 864791192066850870) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 138001058463756) (lf 7181492323) (lf 7181492323)) (node (lf 981868290979348504) (lf 7010456383720266088468) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 1409392645) (lf 100064887078966) (lf 7674701303260138422298) (lf 1409392645)) (node (lf 11879637157) (lf 1053962166686400540) (lf 11879637157) (lf 11879637157)) (node (lf 663623) (lf 8053899322) (lf 663623) (lf 663623)) (node (lf 16577650871) (lf 1130500274902138922) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695919) (lf 117654589980683) (lf 936859785516154954) (lf 1695919)) (node (lf 4228259887) (lf 954857687458938924) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 112158642733132) (lf 1695947) (lf 1695947)) (node (lf 3522845) (lf 7305577260705321746440) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 810731503863889944) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 8043735278220454035508) (lf 103915996881045) (lf 103915996881045)) (node (lf 991317) (lf 123153759010912) (lf 991317) (lf 991317)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 954857684640038940) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 963870382527004726) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 1130517865612050452) (lf 61030076604459) (lf 61030076604459)) (node (lf 100064886702108) (lf 7010501419716539875348) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 1105927) (lf 119852807700491) (lf 7231979448788838760480) (lf 1105927)) (node (lf 12416589961) (lf 8456699932) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 954868680964603968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1720444884563640382) (lf 1130514568956166192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940557) (lf 123154631426144) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 1053936877919043628) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1008922873220038740) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260715) (lf 7010456377123196321800) (lf 3260715) (lf 3260715))) (node (node (lf 1253401) (lf 1053925882802421784) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1008905279423381556) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569883) (lf 1103466580228128776) (lf 14698569883) (lf 14698569883)) (node (lf 3424627) (lf 7305631306099873546252) (lf 3424627) (lf 3424627))) (node (node (lf 87046200935750735069642768) (lf 98962892029980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595545776) (lf 1053942376416755766) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076833871) (lf 1130517865746268182) (lf 61030076833871) (lf 61030076833871)) (node (lf 8053293067) (lf 6272586621870053474326) (lf 8053293067) (lf 8053293067)))) (node (node (node (lf 221195) (lf 954868683447631936) (lf 936849888569327652) (lf 221195)) (node (lf 129204361715875) (lf 819749696892747820) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921925) (lf 8634085138372831739968) (lf 44535388921925) (lf 44535388921925)) (node (lf 3318163) (lf 1103496270666399806) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 810731499300290584) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 8633895980591412068404) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1008923972731666518) (lf 1744981) (lf 1744981)) (node (lf 3424567) (lf 8781388844198808289288) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462601) (lf 7896161310237346398232) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 963870381587251254) (lf 12416622745) (lf 12416622745)) (node (lf 15034171598) (lf 1130512367248523272) (lf 15034171598) (lf 15034171598)) (node (lf 3506559) (lf 7305793435686459179020) (lf 3506559) (lf 3506559))) (node (node (lf 2886000675) (lf 117653516009500) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 112156897542202) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 1130496975696117792) (lf 974931) (lf 974931)) (node (lf 94566053412875) (lf 891813891356016662) (lf 94566053412875) (lf 94566053412875)))))))
set_option maxRecDepth 524288 in
private def p35746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a7c3378497091a19b436c8e911d3a09c401e83ed032e00528d4c647235145d68d8815f234e46646fc91af0692475c6c5806103520aa473182a51c9e0aec8df866f0d521b3c8c88e3d06be37848ba81c5028546fe8d8815f235e469c0d482a91cc6475c6c580cf00c246fc70782a51c9e0aec144861d0c261a14372807323820ba401c83b51b820ebc0c191d585ba0da28d8d1bf1c1e0c0c0f791bf236146be8df8e0f235e0eb28e0c06102be05d403980391b8146fe8df91d71b1546fe8d381a9054a393c8ea82dd1c7a02ec1548e630576463c1d683b52381463e8d381a90552398c1528e4f03fe0aec1a491bf231d475e12c8e76a22f0ba488b8230a3ab072c8d381a90552193432483b3075e0dd41f351d38ee61aca8d3c1a9239e0b4c1d781a9234e473e3268645239b0acc15b808905b2473a181c1a90c9a191405780b3075e0c0c8e682b323a30adc8e7c203050d47360d480b3075e0c0c73183b522f602d405782890c9a192432386450132037c06d80d908ee3a7c70783e71b163a748ca835700c2020c71e82bd2309472e3b98698a3930b4c1e683ae835306a473b51798c9a19248bc51c7815a461c36051bd8c9a19241d683b305a60f9a8bec61d0c2601ac036836922f906a68ce8e4f238e45b470781a91cc60f1c1d6834906b20d5c6f08e3d00c607fc161825304be08c47128d8b0d9e00ec06681670cde1a14039516d87920eba0d4d19d1c9e45b41458e25051a36b402980850576191c707919504b2362c04e917b03520d241ac83571bf2378471e80f503fe46f28e3d16d233a393c05980b705a6398c145828d1c4a36b48e2c053013947068e0815f02da059c6e08de1238703ec0aa51c181a646540ee86c70cf61bac17851bf80ca08c4367866f0d0a033c8ca91bd02ce000403951bd80ca059c0a191bb846246e635787570da946de0a180730d521dc434251b58d861a8e3b986a2a3670c2c1f351a9a30a46a28d8ce0f235f0f2473b516da33a45b472751a7878e39da8cfc64d0c92191c1d9837521c20f9a8cec645230702248cf516da2da0ed48d3919d0c8e02048d780b3016e02fc15c82dd05a638f47318065230546be04083b500d60ecc1a4835906be38f403281ff058608c436786d30cde19dc372869b2362398c8d782e8a363467418483cd1c1e46c406084a7097202b406a8e9ea363383c04280871b5a37e40d887b2a35f030c035864d0c92398c1f380c9019e36b46c58049235b05ec03d51ab891a11da8b6d16d234f46743238de1234e0ebc05f82d90b06393c28a91a5a34a45d607780f522e9469e6f08063233a191c1da91a7016602dc05f82b905a60b647318e4f0102460e8c191851c1e46a68708e9ea203022c88051a787660dd473b51a580c60eb41d7834905720b740a58e3d0d6207fc11891a38cfe1b5a8d0c6d7015a19fc34f516da2da0eb28c5c6472315467e16c8282a33b465470791991bf207146f08e7723370d641e483aca333191c8cbc0870351465632381bf038237e46f09193810e462a8c8c1ff0461463e8b68de0a31b191c0d4518b820606b28c4c2e9015a1b948c3c7710d2d4616323864501ae0ba4372866f0d2e02b425484ab22fd460e32380d305d21bac33d86c70afe16140f09183035237e28c1c1af036237046d6918180a202728bfce99097a3a728bec0bb076545ee05983b2a2f302cc071917787ce0eba8bacdf922e7191c8b8c0870359434e31690d2a2df130c218516d86b239da8b5c62d0c8545a617083aea27b44f4380420b841608343125167871218142a95165891216228b1c15106d145860cd81b6a2bf18b43305135a26a1c028aec32f22b71d9c378c7750de1455e31491568d031da434087130771456607481f4a2af0c741a151558c0a0cba8a9d10500654546341870ea29f13942a9514d8c7219828a5c1d907754526341870f0775451e1dd83510e1e1bee3bc86faa28b07541dd514389ce154a8a0c6330c851bce37983bb0d021c4a89fc777227b1de4377513b86260cba89cc5690cb51d7e3af8606a26f136c2fd47338ed61cca39ac7790e6944d63bc8764a26713742cc51318d021bfc1a8512f8d7644b63b586f285f70c3c17d80c0a25700b401785a4a2530b6414051278ad211a424e51258c720e841a75123803600bc20e51218ad607c288fc56d03e10ce619c80ff026543a61fd90e8897b022c25e83fb08f54476314837b071e0d0288dc17501f604ca88cc2ed222f1b3c88ac7710dc9444e05a857e8af7130c28e857aa2230e4432d510f816a07c2886c06f0861442e03480e1030201ea884c7570d5d441e05c80bd0065441610282070c49440e03784bd086110be03784bd085d440625f847aa1ff03840bd81eea1fb131c06050fb8ada128287cc4b90af543de25484cea1eb03840bd81f0a1e705d4878c0fb026943be2b684a4a1db02c40fa50eb8c8a310a111c125044600ca874c08b097a11ca873c6490c9616622cbc5970b2a196a2c7c58f0b16196a86ec08b07ea4372872c4b721c701bc1f98430a1c3164425c857ea1bf01a4072807aa1bb122c25a8472a1b712dc21750d984120a023a5c7750e95435e30d860f21ab15b432d50d38c86197c3b281a78ef21dda085c10b034d434627884f30065433e18c8399070d433610482d7047931a6299854518d1432e637852d1901) (ReplayFast.packedGroup 6 0xa3c0e69223010247e48f891ff035219ec160864904de379c0ff867f0da219cc36d82730b7e37d43fdd1ab0bf509be32485fb244609bc0e691f923e206a433d91ab0c9a09a415782c10c8e191412e87fb0b7e30f4691819b14ad1fee71c8d830cfe033c88c426f839a488c8ff81a90c92191c3228acd151e2b942df85fb235637d40cd89c4839b488c04091f923e247fc0d4867b058219243238645239e47dc914922b051a03245668a8f15ca46f44e2826f017e17ec0cd87fb1bce378c56b81cd234948ae0408d971b22364c33f80d3037e46823fdc6470c8a1fec5668a8f15ca27142df84d7033611dc6fa52298c8e191425384ad0966487474b808b08ee135c2bf51bd8582191c56691bd151d489e0df81b1015a024c912c6970ee21a32911d22323f248546b684431c914856322808905b20a0c90a91cea44701ac32686490c8a488c04482d905060a1c1d783b3239e00741ac80d900f605ec1f35223a3f247c40d4867b0582193471391f501ca09741578e1303f608cc367866f0dca487c6cc922181920a5c176521f810a012404e51ab896a46aa90ec4b109663a4a90dc4b90181486633b92178d3602b290ac0850c8a0b6414183b3054a0d6413352138ec61c7a908c2d91c8546f68ff83af07660ed41a482f10dca19bc34b86cf015a08d48de520b8dae1cfc39151fd8dda0bb28f8c06500ce38da8dec19d1bcd46b625f85829cef07e4143467f83fe08ca33dd1f9035238a48fe8e77018619ec03591f10092099433f8e6101aa46b4700467f809202148de86d70cfe1c8c901c4b92412019432391ab1cbe160c9078515240339748fdc5af07de10b28dec06b0596480c1a491ad237947c63238d71019a03448ebce0121c239828d5c0850c8e19148d5467b9cee030c05391fd035247e471482cb00ca37349088e3f03fe475c6b880cd1c0246649008deb046203d436a867b0d5e050c0af8e53079207ba8ebc2651ca5462e32686490c3a184c1b483e7075939de8fe808523f238a40d4920b242238fc73b80bf2316475c8f8518b83fe0b2c032918b046616bc9078e5ca317482416580650c8e1b4c33b869b015a462c70090e123f6398273bd1f91c5206a48fe92111c7e07fc042920b24120b2c03286470c8a187430983af07660dd41a4917d1cee0da411880c123fe1b4c6f586770d3602b426184bf1cba397c2d785bf187a06746915211810a193432486450c3a184c16c8283054a0ebc1d9828706ea00740118e7706d20f9c8d68266a417191403f80811bd638fc8b982d9240b00b414351f1a4120b2c03280ad0d3619dc36992032402394c12d826523e1480e0328645046246440fc8e3f05b20a1a900c34924060eb28fec1a9241247e471482cb00ca473c6cd919d00fa38fc9009205241602b41d980b7017e462c70091d703fe0b2c0328647241e39742d7823321c247f4730518b837e07046f5918b1b99483e323920d8a3a160a905c1ff00fa0b2c03286470c8a1a6434d86730cee1b6c36982330b5e397425e8e5f0b7e09cc1488e1504b6394a902d201075a366c0638e0124070f247295201a3f206a49008e611c52473c8ce8e3f03fe0b2c032834904621b4c33b869b1b3601f49049203015a031c9028e00a413191c32284b10966481e72f84bd1cb9481632390e0a407191c8eb91ff1bd606fc8708e00a40338a48e7919d1c7e07fc1658065069208c436986770d36366c03e80cb095a02b48fe91d6a3ff021c8c551fd80fa12b436886730e4e47ec25f84c31cbe39742df848107de116a8fdc6470b06147421f8e5ca3af46648eb51f985ba0ebc1d983750c9219341f391f78c8e43848fac6490bf51fee32288030ffa17743fd51f3815a1a5c33786e505d947c67008e151ae246bc6e6400781020a340648006a3df01cc0008142a3bf477c2568d86a3db024417491eb8d1e47a63b986e6a3cf022c25a80c0a3cb478405651e38ec61ab28f0c6ad0ec61a6a8efc2c123b24622376c67f0dd9477687085fa800f0b04323864505d24624372800700c6019c3378dcb1bb61b6425e82730b7e37728edc07f010237a28ecc0d7019e361a8dfd1bf23820a2c8ebcdeb038a37328e0cde9038a372a8dfcdc7038a37928c0c085230146c63b886a8a35f018c01d80cd02ce469e0399187815a461c3425175875a0ed41784e778c9a192406d91769c3b38746b4843d1c3d0c0e32291ae8353193432281a9234e02148ba830305ba39dc15791af84120a1a73bc3031cee46561e3835707590c0e8ba8e251c7a07ec03281a90512193418180a70152465470791c91cc60abc16c83b3075e46a61a483b5222d0c0e0d483031cc60b4c17e83ae860745d47128e3d03f6469c04281a90512193432282e5055e0b64143802d22e637e403f8303234a034c707916d1ced0c0e16c8645234e021414380230606129c06051a5857a019405691890d360ed433b83ad0da60d24118519ba3220ed41a483aca2eb469c0d482a91cc60a9472782bb01020a243268649233237e48ba82dd07660ebc1ab835f076a0f9c6f08063038a46a28bad1991bf2469c0d482a51c9e191c73b91751c1e45b41e4919b017e37840e291a5231f14542c15175a34e06a41548e6323ae362c06782a51c9e38f40ff806522ea46646fc80530606021404f82bb01020a248ca918f075a0ed417491850dca)) (q (ReplayFast.packedGroup 6 0xbae70881cd035219ec16086470c8a099417584bd1bba38846c181fb019e00ec2ef82ed00ca1b94374866f0cee1b3c344823100e60d240b383ad0792382a2efc2890516467472542eb84ca384432482eb1c4217ec32390dd1c390bae70882eb1b06110c74942eb83f606a433d81cd1c2219cc8fc82eb0c92191c322808b0eaa16bc2fd84c9096a466c23d807d052e00bc2ef917324291d5633d89ad03f601940d482c104661b3c33786850eaa35fc01d816b00e526b606780c923b246ac6aa47558d9e19bc346808b0cf6191c32289ad23ea46ac25a90dd1aaa11dc6bd807d052e010c3aa49ad8d9e19bc34686850116191c322803b00e6110421e8167135a3834746916d07ea02fc23d49ad8116191c32291ab096a43746d1847700fa0a5c3aac47d012919ce3238ddd1aba376c220843d1bbe43746eb42eb9c2207340d4867b058247e432386450c3a184c4d683ad06d21d541758dc91bba12f412d8ddb1b8e16bc14591bc85d747e433d81cd1c2226b43aa80810c2618741d68369069206a4323864500c6486404586731bf645b405f847b005e0bac8b98de68ce747e430986450c8e06a433d8e11135a0eb41a4861d039a0da43aa8063243212f41348081058207fc8c886d10ce61b6c139828b04ca096c70f8d69233212cc06791bf22e9486604082c11c7207fc8c886d10ce61b6c139828b04b638823aad2190eaa4844725475580c60eb41a481a90582191c32284bd075e0b647138e49096616bc11a85e58da619dc3aa85e4a433372c908c2d9075d26b60e691f9247226b491f8dca935b48e470881cd0cf647e40d49243135a48fc71349ad8c3a184c4d6836924220eca4d6c6450c8e12f40458063058249141ba83c9076602fc16c847b1c9237fc01783e9096616bc06981c122e62f644d68141085a1c7c8ed9218a487392c91fc2d922ee462c91dc375076548e68fc81cd24720f246fd519b8c8e191404584bd08ee369c2468e969bf7020470881cd035219ec16091f90c8e19146fd8e391b9237f425e9231096638da6fdc67b04ca46bc12d80811c2207340d482c10c8e19148cd828b1b8e38846fd84bd0382387c2599174a35f034c0678d649c2319ec91d923f01a6033c70883c92485384670891af03fe06a42df8065010619ec16083ad0692464436886730db60a3c139523f835246bc2df923f2476384425880830cf60b048ba81c523360a2c12d91991bc937ee12d8dfaa33707fc03282730db21b6c33786730dca1b448cd82e8a48b0e041bc83aca2eb019416080ad0d2e1a6c33786770dca1b4c8ba9190a3d30cb48e0d15b0c8546be91f923b035212c4041867b058247048ce91e91bfe46bc1328d6ca35f07048d7825b1c2547a691d916d079202cc1d6837903dd1a3e8f4868ea38348ec7088065035212c404181cd0cf60b043268289248a0abc12c8d6d019e47cc8cc91c0a48b473c0428289247e48ec70881a90962020c0e6867b23f2191416c828722ee00b40fc91732482469406980cf248709946b25241838207146f1523fa47638440d484b10106073433d91f90c8a48fc6e5808905b20a0c1439177051200b40fc8dc522e6034c6e181bf234948fe04182c10b7e07fc132825b1aba371c067828b04e648f636d91e9a3d20bb291dd1f9039a48e68fb918aa46f0a2c6ca510b8096442a708d1f91c2238b291ac03900e5483e0e291991bcd38460d491f90cf607349078e270b7e37243268645246a37f41e483ad06f20dc4132825b1ad60abc708828b15da2bac548892714de18b40b1831522bb45743215235835247e433d81cd1b9212c40419233858248c60e0826504b635ac8d78e10a41f372403184b101060b04322808905b20a0c1438289005a45cc6f381c522ee37f406991f2a2ef1874309916d06d20eca0e6d1f922ee0732392ce390b5e3a4a0e6d1ff035219ec16091f90c92191c32291db241e1c940e68e3901162b4c2fd91ab096a43746cb84771c660a34021847d05da48be8f58094a45b1dcc34742eba3f219ec1758ad381ae032471d91ab1b2d0bae0d491f90c8a191c25e8e37096647c433d82c10c920bac17686e50cde48b456787fb239d0bae1458e1104b638b20e6c1a923f247fc0e68725242a483c8ed8a57035216bc0ff80650cf60b04749922f05d6177e0d485af0cf6191c2ef85dd23ea46ac8e78da715a62a54064819d234948be0d485af0cf6192414687fb1b4d488e1a49190a42b191c3228de71bea16bc25e8df28e4b483c8ff91db039a19ec8fc81a90c9216fc3928de70b5e37cc90a828b1bca09746b085fb21ca11246f8521583fe019490a47258352483c2df84b123fe476c33d82c123f2488c52b91f11c6e0fbc147922f05da1b943378725245a117a917c64701a6035c6fe90e11c7548b634b86d904e609d40fe819d1c2202b412e80cf1ad5488e0d4920f23fe476c33d828f24451a0e34187770cc148ae52b8e96a453295c6d3522383fe01942df921585820bae13986d90db619bc33986e50da246441a483ad076a0baa907c1cd035247e471385af14ae39228bac34922e9073652b81cca2ef191404482d9050648548e7806b0c9a192402480d904ba099403d82af02f60b648bb51bd810201940ff867f15cb09cc56bc6d1159b1dcc36d4a8f80ca19fa52bc4c3241d2716042826f81be02720e6c67b2446) (q (ReplayFast.packedGroup 6 0x48e45f942358c8a48fc548422d8356364436791a50c9a19241168235076a0f7c1f183750702178a367c64d0c8a022404282b30ff9178e6c88deb234a37bc15f81ab0c8e21b42f186cf0ee21b9417480d721c237da436c86d1b2246946f781ab0c9a19141d1834d15da23d447b486d9b2246946f781ab0c9a1914548886d17120d3447bcdc302aa00b4143825b055d08d66f38d911bd646946f782bf0356193432282351bc623dc8758a9110e221bc5f983a11712178c6f686d306f21d8c36e82751bd20a1c10182b71cef036c0f748f7846a378c8d28de71b2237ac6f781ab0c3a184c91c836506f223dc06181ee91ef48e41a482bf0c8a39dc1cf88f72232178e03286450bc539de032864511160ba437487630da6178e8c882311cee37a211ad1a51bce01946c88deb1bde0afc0d5864503860edc0698bf31112323c174918907461ba425387630da608d48ec85e31bf146966c891a4a46f0f1c6f64d91861606ac6c88db1a46e0eba6c8c3011b6237bc6c8864515da0e7c1858aa0a47f2bb41d18a80a473191491c83990746323a91cc64517c20e7c5ce4db184c236c28a8d1510e0136c68ff8d910c3a184c32283671b620bf45769239150136c630e861306ce36443228db1173a323c91cc3a31ccd36c630e861306ce36443228e67073e0e645f04d918c8a0c0454841ab83564664929472b87422e22373c23f06c906ae8cc81aa8bbf456c19641ab9bda37ac0d585df1bde191443882890c8e1cac05980bf0dce379414582971bd2364414282db003a02842bf864915ff135c2fd46e78356177c6f5864510e20a2412082591ac2033c57f8de71bde37ac15f864510de21ac87586e71bd11cae15f8645035621bc438886b21d60a241418de90516490c6f28d610482033c6f386e783fe09dc36e86db0ec61dcc36986e723220e8417845df851219148ce9237233237a46f6924522da36c4921895f1bc6370c0b38d60835746640d5431b86160eba0d5c1ab1bd909ae31b8660835706ac91b85de835709ac0d58e5704c209ac73341ab863609ac6f782890e5639140d587010ef21bbc145923f223b0c54196431ba3320c6a592ce7d09623a0a395c0870c8a1caa57fc20305090c6e1a4826b1bde48dc1d9426b851219343248645072e09ac18d834907460e6447b88f5191e46646f48285050600b410482cf1bce0f7c1a6838102aa370a395c285005a45ca18dc26b072e06ac38087790eca0a24326861d0c2619243228b25073e0c6c395808723fe0d9c5ce83df05ee0a0c721472b851219146f4872b01122bfa592c26b072e0a2432288f7249247fc6f4872b15ff07e4142431b8c8a0c6c1ba8c8f22d6323218dc64517c245ac5ef41ab8c3a184c3229247072e09ac1c6831b06320c5439591ff24920e7c59281ab048248e41b68b9c835747fc043864d0c16191c30e86130c8a0d9c57f81ab06852c9630e86130c8a2c9491c911d06ce2bfa592c64d0c1618743228b25173a0dc41a0472b8512191c32486451bd202241428283003a00c41018209016602fc15c82cf05b611ec6f28de71bd637e46fa829700ca08c404184b11b221b5c050873f08fa1cac22d83ed1be2125c2fd426b84d646649269251073e49546f692430482094c6b08de71bd6018406782eba3220bac36752559bca0a2c6f5925384c237b2928c3970c8a2f849278de5051637ac130861d0c26092c1b2524da33219141d18399191e4934927c25b1bd9493630e86451bca44745ba82191a8d492e18583dea4931874309864517c20d9c127836ca48f0e2418c8315247d490e12f82591bd60a2c6f2523fa47e49068cc8dee835703f40d5523fa46e46641d786451bda48e61ba837b15fd48de17082d3000d48d618c83a3071148ce06d91808eef1de43bb915ea4630c541c492198e021de43b28642a41f37a42df8df4a2f303848bc51d98c8a17aa8e5c2bb057a389a8dfc4c70afd46f617291a5800e462e17091778c8a131c2f54db186b20eca6d7c0d9243d36366d88daf1b1a06bc6c84daf836a06c46d74db19b62378c0d98d92a2eb01ac1ac8154935b0c544d64e1da482370c0df8dc49c2302b48e586da95a72b4c91b8d989bf7191c3228e4b097a39226ebc08905b219141418287051207e48d24da38c8e191423b919b08fa00dc0494d9f83fe16bc11b4ad3852e0a3470946898d8a19ee3b186888cef019491a46738b7e38e2337c6470c8a12c42598e39097a38da0e6c063015a47840a54007a3f206a432386450cf60b040e68e11000e38e46e48ad3011612f40318e37096619bc3398e270102367c1d683491b4637f48b680bf08f600bc8b98de7038a03d4056869b0cee1ab48c7814a9b47020425992329b3f001c8fc8e111c7206a433d81cd0cde19cc71380810c8a191c25e8e370966372416083c9246237f2337c6450c8e12f471b84b31b92018c56982c10c3a184c1b4918b075a45dc1da82d9241e389c04080ad0d2e0bae33786e505e1001e0e681a90cf647e432386450c3a184c175836923160eb48bb80b7017e0b646d184bd08f600bc1fa9173000e376c21d8dd6800f476c3228647097a0ed403282c11c8639b46f681ff096616bc0e28233000e1b4c6cf867723561a6c7398dc781ae02b26d1c2eb1c2239ba175c25b05d526b6196913d07111d563bc87008ce70b642efd23b075d) (ReplayFast.packedGroup 6 0x22c322847b07ea0fa40128031097a0e5c0308d9511124a241439265059e02b434d87630e3e4a7c71992bf1c6d38ce030842d087a16bc7194d95889a110c6fd4451838e191c941926f08a212cc90e84ad096249e40378a571d360224444927d21c219bc1a68e0b24b2397c1678e2088a349bc16681c700fe018432380ad0d361d8c3568451247e110c7248a570986498c6e54451a4de0b340e392bb08a2110c0e382cd00fe0184056869b0ec61ab46ca92c380c2191c71b8a5709863724931c58301ea14548b7c16b0289365604482cd00c202b434d87630d5a1a5c3b886e5072e191c3228d95017602fc2c18515257e295c960916f24c60a128b7c03122dd4b06030924d1b9a05ac0a452bf81121a6c3b186d30d2e1dc43728685059a01843228e5d254a0a24142802d03f2080c1188e1f06920d3492d8ddb02be0552952c2cd05d93656044864d0c96191c324864505060a1c144802304060adc6ca84c30afe030494580db0b31365634b87710dca0b341768e5c88a3022403f8061015a191416791c705420a0c1438289004607e46ca8e2108a23a4a710c64b0c8e1924261857f018203ac073859888a31a643b986710d2e1dc4346807f00c2387c6d3803b08a1365603f8061015a1a643b986710d2e1dc43468d950076388471c8d9707de4a92710c0612551365634c87730ce21a5c3b8868d00fe01847108d9507de00dc952d2a501214aee166807f038e0184056869b0ec61c7c3238e4b1c4e4afc7248a5709864aec6e552bf80c2191c1f785af085a110428a8e4d257b12e42c1526fa5060e5c323861d0c2619147278e9d0112222471e92bd243a12a422a8a571d3e0db46f090e1046a03d41a68e0f1712066c93752bd9c9e02244448e3d072e49940e3807f0c8e110c74c8a570986378495dc58301ea0d340e6c51503994a0e32284c725064ae616f85eaa507131c0e392af25664a0c9438a57250a389c6e5816b256f0d340015287a56a3a4c72484a9250e3a5a95ac4af0956392c9438e9aa5670afc1648e28a507131c322844325624a0c72452b18c8e131c2c18515038e01fc52b92851c4e4aac6e552af898e4ab632282d50bd54aae07a834d03994aa62d791a0a54f16bc61e42a1859e0a82228d29b01221144952c199002949d6146927525354a8e73d83af078e39b2947c08b0c8e191494752a187ea0374252528f896a03ac947847a9d0706a4741529f9d3210f4748529d8c92092e12585faa53700dc04a5299819e03146cd5297851e09c294ac4bb0bd54a2e3228089050e008c94552939b520acc948c28d24d14a2e326864501120a0c14380c104064a2a947c02501814a3625d91d8a517037c15b52898112191416d82870062191c260847aa50f12ec942c64525070b6c2f552819bc23a0c07a8385034549fe6e98ddd08af115c22f42758b7e115c13a527d9bc212c46ee527ba47e476493c51efa3de0b1416391d91d0547be91f8e4523b247ba93ccdfb0962393a93bd1ef24ed45fe323864522fd49de72282c71d0549d623e8476a4e701840b38144a4e306ac9078df888bf16fc22f51ef858a47ba8fcc5eb23f109d613a85d908b5115e16283850022004c0d1845704ed49be0b38b44a4db059c8d2521da43a3a642578e9ca4d71a5c0565269876e0e145435267a4ae0afc7225265a4ca0b2c1668e2ea4cb38f41648e82a4c70a2417651a1a34208ca928c6470c8a12c42599250a38b16fc7224e19851636848e28e18a4c3176c003525f8eea1d763ae8606a4ab191c92a8399074230aa92ec647172a31ec1d18beaa4b7018401d8072a4b3059c06682bd0005469e03091a6a4af0b1415d8e56a3df0b3472751b7876e0bc2001c06123de1cfc36b8231001e000c8db51ef80c21a2c35891eea4ab191c5e4839f1701494670584bd1c11493672b834d1b99492607a81c501020e141a6819f234a491e8f186b4a38f080c8e3517581f645d2150c0850c8a0a841415225a44a02b2922c6990159490e71f83851cad48fe0448888a38f1914044829d0509469607a8142a31b0e14138514985a60eba39bc737015944561cf83b8a1d70b3c14348898c8a22226c8c77b0e071dd43814b4580c203340e081dd02862b968f186c493c31b8439f86948553021406e82a9238924f68e48dea91ef07ac2cc48f58d9e1c4a444c20905ae0a1a436c86d127a2d1408b89e090db21b408a8119145521b64c4811b121d1ff639f867c8ed3471c0f047378eae1a72398c7311b8a05cc6ae473182d605a46b2472b8ef61c063ba87368db3452438046cf8ed61da22f1c69f01590c0e8ff8dec85d31dd4398422d862a0cba0d5c1ab1b2208b4367918c846b0ed43228234845b46943228def060608b41da8235a4721cac875422d835646946f78303046a36446f582bf0c9a19242f183df045a37a48ed886d055e379c12c81ff1ac209cc06786d9222a0ba2116c6490c9a36448d28def0606178c1f1822d05b647da2f1c6450bc50c0e1168d911bd646946f782bf035618743098645069208ec6f3836506da01941ba830305b637e48fb8de303860edc0698889231212cc52b8df2860701946f491db03fe2b948c8422da34a36440d58303045a379a181cdef0d9e19343248645060621b43fe8a9115da0e7c550837507bd1ff632687fc90db37bc32682350ffb0abc1208dec8bc7)))) (q (q (ReplayFast.packedGroup 6 0x376c9368e089ba301fc0308e43058e02b434d87630d5a37448d281671c054b661f7845ea5af0e146138c2b0bba309294ec4c709924a746d352d59cf6392496a8e929b4f369c18dc2d306354ab616983af078e4724701527d858646428e2c6470c8a02248e288ca9b4f112c6d385f91d01369e22581990c8e18743098645038e369c253857f255a16142218e1f097a295c1b6927d24aa4b5c337834d179217845e252d780e2191c74f922f21c21aa43988e0f0ee24b5a70fc647243a3a5c86e84491d0d369e0e3844b00fe018496c92ad24ca02b434d87630d5a110c961844b25b2071c03f806103324ab493280ad08861a5c3b886c10d0a191c2bf85850b061454038861d0c2649bc94f90e11b4e295c1b68dc50e6249540f14da79c1205cc0ef925b0362387c1548da6a5b306643238645017202fc25c84bf1c664ae471d8e9b0b5e348c6128d270b7e0e7c95d8c77060a0a0a96ac38524c316f461351f9888239ea8ebc7730e4d472e0458476a2fb191404490e78506257e18380c084ef039c0f84199833209dc06180cd019e03140688e051b46475c16991c9075e021470683c709724a8a13bc64512be09dc873917d05ba47e28bed0e704ee48fc221895f0332191c3228e7b1cae12f49529267164a4b52873c2770896191c4af857f033201c416892cb22fa46541d9835f21ce03ac398819125561e540cd878aa2fb257c13b82d123b2191c2bf844f03322c9496d427784ee472c8be9260a5af1b040f1517da396112c221864712be160c0cc861d0c264b2c96b82d301d60ebc1d983c722fa0da4060851d02a202147048da702e606c43c551cb84ee176c22181990c8e191473d92d9097a2c9213bc95f03323a0c9698276a33f3a0c170919f075d09de0cc895f0c8e160c2bf844b25ba110c2c2851500fe01c43228e2f1cf63a0472b8e05097a295c94290e123961cc40df8e7d1ba6391496a845501ea07fc93986a90d5e1dc43ab86c10dbe077c0cd8276a5bb192c32492cb0bea166296dd1ef25a94b6693292d4a5af191c2bf864b0c9247242cc52d58886191c4af85830a2a066403f80611cf6295c6e980f5038a05ac8f0c0ad23c20512969c64525a138163238e04a5a30b842f54e059d02438470252cf832a06fc70e8e05259b0d7c1d952cb8c8e43848e48e80a593191c32292c5811611ea951d17d0181257e0cc84c3098e257c73d8007017e066426192a312bf066426384b908823a0400380bf033212e42208e81075e0f1c73941998c8e18743098645072e066406180cd019e03140688da312be0e148eb808508864ae4955919b258a43847058e091bfa295c956836d1b8a383c963c34d0b7e2e22962d2b9072e187430986451d3648ac94f8e3b06da0d349568b890b7e3a7a95cc4b909863a5a955c06d05a203028ebc6471b5643846c9419f9d363a7c2df819e9b47191c8eb495f8c8e11448708dff0542364a228cdab0542393213ac6b30db61c9c13a419f8c8a4a9c71d419988a20e140cf819912be368a87bc645095a4ae48bf4da38116191c32284bf08f60fd425e8e870afe09a43268da3255a3974223919b1d2e023414690e1056638240d889b89d1b174c1384da38c8a022c32384bf08ee12f4226917f095a135c74b495f8332067c25586b58116191c32284bf08f60fd42bf847709ae10f474641998c8e067c25f857f0116191423d83f508ee11f425e8451058a071c03f8061015a1a5c34d87710ec61a3435684431d0e00f40cc92c3089e3974223919b051a0252227c08b0c8e191423d83f5004a11dc168928f018203748774199833e022c3238645097e11ec1fa84bd07d21144162807f038e018405686970ee2110c743803d0d321dcc338868d03fe00540cc844b1b45067e2288385038e01fc030864721ee129c2c1857f0a2a1614221844f1d2601bc52b8ddd01ea05ac0a286a90d5a1dc43b186c10d6a067c4af92a51d3a12b474d90e11c16078c0d883b71b52397c04282d11c41257e6ee82c5256e38e2227c45121ee110c32384a70afe0e1432284b10952113c22a8c0112be4a9426b8e9e92bf191432384a70afe0e5c30e861312be4ab490e8de11c7a295c1a6836d1711257e1cb864d0c8e187430986490c8a4aac52b836d046a2fcc1f181eb21c2257c0b5929ea5570e5c32686470c92191474b8e5d21c238241f19263876e2fca87bc451058a071c03f80610c8e02b434c869b0ee61d8c35986db0e4e1ab422190f704ea3a4c52b84c324c6377287bc44308a20b1403f81c700c202b434d87630d5a191c71b85830a2a48bc95292c321ee49bc7498a571bb94a9632292b8a45f191c71b85830a2a01846f0916f81ea45ba87bc6471c6e15fc2c285830a2a1144162807f038e0184056869b0ec61b4c35686990ee61b6c34b87710e5e0e141cb864d0c924b0c0ff827708a649bc6f0922f21ee4a7c87084d707c630145f283a123214a7e9158ddea45f0b549174de19d32295c6f0526f838e01fc955522f9c6e0e5c30e861323b23a640378a571c420db46f0834d106138de26184c71d3109d61c282c5038e01fc13a4e338972131c74f4451838e01fc323864508a2113404584bd097e11dc23d847d00620fd47198d9525120a1c14282cf051238dc8bf8e5d1d0e12b401e919b245e4a9271bc6450c8e12f4259929e9c67191c25f85830a2a) (ReplayFast.packedGroup 6 0xf8c70783b702e649744b4845786f20d92227c00f01ee191c3228e9f096612c470f84bd1d3510c69048e6286b7003c1758e4506b637ec226928286b7365495a42eb894e4a1207cce611c7e0b6c945400f8352003c07c800684df018422740f9801e03dc32282e101f24a5471d81a3898e4a9207cc0f903460aec00781cd85c20ecc1a483af076a018417541a3801e0b8407c80f70bde0ecc1a483af076a01843228e4d011222248ce82871c760a240fc82bd222d003e07c80f70352066403f80610c8e19143ae8431247e499c05686990ee61acc36d872708ae07341ad800f1d023a0c73d84bd1cfa47142df845f08ba004c23e827305120a346d080df0145003e95c92670eba01fc3238645070a309c43081a323ea003c07980f504e20a24146828b233609bc93f85bf14ae3a4a1adc1cd08ae03dc3ae807f00c203e40d48431247e499c05686990ee61c9c34b87710d1a0664323864506b63a0474192d91cfa022c8d584b524ea36821adc1cd08ae03dc3ae807f00c203e40d48431247e499c056869b0ec61c7c34c87730db61acc0cc86470c8a0e146138c2b10c2068c008800f01e609c4144828d051647d425c826f0bba463c216426f9b8236b4712805704dd0736218923f1c861704218923f01ee3934722875d01f206a493381990c9a191c32481cd24aa497487083e2839b48fc03f864706920d6c6e5858301ea07322e0c431247e03dc25c8e4c88af03dc3ae807f00c203e40d48431247e499c05686990ee61b6c359864505be115c2e092951d01170616f80f7033201fc3238645070a21840d1800f01e609c4144828d05164a546df8dab1c464a9402b80b50139115e16f923f0c8a4a54726443181ee1d7407c819900fe018432386450b82499405686970d321a6c3b887730ec61a1437286b30db61c9c36984430862115c7408e7b1d0612f473e845f07da19ce8728e7888af066407b92b924ca1d7403f86470c8a0e1461381a3001e09c4146919b08ae19cc71e445781ee1d7403f8199070a068c00080ef0c8e21746158061232219fc03983490e9e057c0aa92808863110c07b84311d0239ec87284491cf110c622180f70eba01fc03085c124ca02b434d87630d5a4b0c22180f70eba01fc03085c124ca02b407c81a90c8a47d4612808908ae02ec05f8da7257e47cc144843100620a123a7c6470c8a17743a78c269b4f3a6487284491d21309622185c11c9e37ec22692ba88af022407c864508ad2d160fc8285051247ca22bc28708ae0a0a3aec1c7037e38122e0c75d0bde06a492b80f901ee066432686470c3a184c3248e3b1d0207fc0e383850b820a2c711825b06ca0f7c92a8bea8ebb17bc07c80f70c8a38ec7268e810592022416d82870506071c22bc1f90512170207cc1a901f2001c07c80f70352398432284bb25a103e607b81a91cc2066403f80611cae071c2558e63059a02b434c869b0ee61d8c35986db0e4e1ab42218e5d0eba03e491f84571c7d03e625b8e57038e03e471444ab81ee06a473084bb0332191c32284430eba4a1471f924324c103de0cc86470c3a184c32280f7094e12ac25684a922fe43dc9698c25097a295c73e8e39168a4a0a612c4ab0952129c32386451d26022c23d83f5088e3a1a5a2c36d1bba0e141a68b808ebb191c322920681ef13240d4864901ee17ea3a7c39f05e1170603f8061015a1a6c3b186d303324624118834924a903e632385830a3a145496040f7a31611040cc86470c8a03dc91f92a50982131496a40f78882191c26380f7038e071473d920d1ba503de22080f7098e01fc030864501f238bc94282bd1c8a17ac05b80b323e60a241468e1881f3110407b819900fe018415f80ad0d321dcc35986db01f20e140d1800f252d03e622084c7250a3924037844708620fcc72340f78bb606a40cc807f00c2191c3228e571cba071c25e84c5250a397c9528e3f24864acc6138c2b015a170461286990c6a1dcc2d886b30e9e068c3ba80f901ee1d72465c4c70bf5113e05f80b90c8a0a1c14181f90512445a0d4c1990c8e19146d3806d05a206a42538b451ba249ec8ec8ddb1d0612c422780eb0182234c2f088ca9bb7066432383851c3e21847104dd1968a129c1688427095e113c94785f52439113e3238e9b089e15fa5a2c4a7095612b425492a522fd06a66d382d11ba206a40e392cb259d06a66e88da705a248fc036819900fe01843238645088645bc8e483af07660ed41a4835f1bb647640d48b45058e02b434d87630d5a377c075928f0182021446585bf0f9e382c0d88da8968b39346ff8dcb01d6059c07a80c1168a02140d88d989bb701fc030929d23f20b1c056869b0ec61ab46ef84b71bb5377e0308e0d24da377a8b7c4431ba2369c168806d033201fc03092b923b247bc056869b0ec61ab48b78e811d0603ac947922f018147e68fc8e9f096e3a6294ece4d096e39228fcc4bb098a3a5a6e8cda705a2191c94e8dd1038e071496791c91ba6160c28e91f8a32b16642bf4dd1a5b6369c16883b306be0d248ca91c9072e4a7491f8dd1254a3a0a96dd29d1b4e0b44036819900fe01843238645088247bc056869b0ec61ab4952916f1d0639ec25e8e21245f471473e516f85a248fc03681990c8e19142c1857f245e113c8b78385184e21842df8e211d2545be28a80611c9214748b78dca9bb7)) (q (ReplayFast.packedGroup 6 0x35470040d1a566071c03f800f1ad6361c6b68d7100ca035c254838503fe02b434c87730db609c4144828d051635546b4808500a6029c06d809c814f192c3238649098e465201ed253001e00f403f80f7014e191404482cf050e008c14182890542471c0e3823704be098c00780d11b05097e07584b7018103460078d8b096235ac03280d0846f029c3228089059e0a1c01191c705420a0c14480f700fe071c131921d23e2003c6c180d1035303ac90d40f7814e131c3228089059e0a1c011917c81a3003c6b58d871ad2355416480410902032c055d2250129029e32280a7255e49c40e381c51cfa38bc7228e831ba6295c2df8e7b015616bc0ce8c3c814f003c06892af24e203dc12f803d0c3a184c1b680a70c8e19141c281a91c72377474e806503fe03d41a68b8d1712177411b84c30b061b5c28a873f0d62052a0d4c61d0c2606a212fc00f007a184c95780f724e21874068836d070a097c71c8ddd1d3a1c941a68b8684bf03dc95792710c3a184c06881a986da06a20e6c9e7074227e20d4c38504c6003c3228d6b1aba4b1c6c540f7a55e49c430e861301a20db4053800f0c8e35b47228e4b1c4e372c03280f5069a03dc26185830a2a052c35787570daa095470981fb046103de72786451c9203dc2db8bd881a30344957927104c6003c3228d6b1aee360c6c583850b7e295c9538d7e8333003c6b280d51b0d03460078d6d04be390a053c0a7058a0b0c71740a781a2391201ec2631aed003e01e8357001e0b741d9835f014e47248cc8e1c814f06a48cc800f247e068c0cc400fa3320d6c045830306ae029c054803d001e191c3228de71bd607346f482d9075e0ecc14383b5069200c4137847a839b0c0c0078deb1bce00f40038357014e02a40e6803c86b746641818357014e02a401e800f00c219146f38deb06b602248ce82d9050e0a241d783b303f246a21adc00f06ae029c054803d033207346f44357a33200f41ab835b060606a601e81a9000d0d6e8cc803d06b60d5e16e83b306ae003c6f6435b86b6466406780cd007a003c49e8de286b70d6c8cc803d05720ebc0078de7057a48dc6f5435ba3320c0c01e8397001e37ac6fa8de706b612c4254919f1bed0d6e0078df5010600f403080ad1bae1a6c0cc8de90ec60b84369922307650c0e01e800f0c3a184c16983af07660f1c1818368807b003c92086450c8e00f425e800f097e03e48ff84431be506a63228647097a003c26092c9005e0fd48b98df1087a37ca01ec1a9089e06a4932803d06b646640078df9033237ac6fa8df31bce020c25884510392295c6e14451819e022400780610c8a02b434d87630da6295c6e1834d168a08c21adc1a906b6113e91f919903310fa672f8e3f0b7e398a1adc1a9007a49948cc8427243a003c32386491bf237d46f3835b038647746f1435b8b5e020c0078deb019e01848d081fb249e37920d4c4c7233206a20d6c34d029506a60078df5001e4a146f485bd035503e632386130c36148c2c1403d8be2192c3238645007a06a491f82d1233203e40cc84c9011611dc23d92a1255506a601e800f0c8e19140d4835b011612f423d8df3005e06b21adc1a90be200f48cc800f0c8a37cc0cc806f01120b3c87341a98be2499401e800f00c2191c32285830a2a06a4226808b08f600c401783e922e637e46f39215096610b4391873f0dae43ac00780610cfe37a20d4c03d0c8e160c28a84270be24994309861b035247fc29141a9884e487400780611bf2379c6fa81990b5e0fbc8e3842d1bca1c8c0fd873f0dae08ca0ccc00f24e103e600781ab1bee37e4947920e807b00f405f80b9001e06ac3238645097238cc25f8df71d3606b42df802d050e393201ec441017e02f405c800f035638dc71084bf007a16fc74940f79c9e16bc71340d18592389a01ec00f0c8e19146f98e49240a06b2007c00f0186033406780d1007a03dc94c8e011cc2021400382e1097645b495140f7807a003c06692ac815738bc74186470c8a39ec2d78d22807b003c06780d1019a00f46d1407185f2030201ec199001e033c06280d1007a17e432386451cc23a0474f92d708a100f600780d1019e030c0cc864d0c8e192401e84bb0bea03e494c8e57010a0e1442e80c105be38a4038845d17020f7c926838112b2055407d81711b6d01c601e84bb0bea003c06880cf01f2395c1c281990c8e030c94c808510ba030416f80cd1c021874309836d06ca0dd40be81ee807b003c06880cf0be23982007c1a9007a001c01e800f094e4b4a01ec00f0352066432686470c9219141ad803d0862113c0388385184e30ac2f090e107c6383c1db8bea80e3003c01e80f70c8e19145928e83097a12cc70f403d88be00f416f928c807b117c00780ab094e03dc03080710c8e110c2558e7b0b063814870851d0a2a374c39880f524e61aa43b8868500e600f433944ab8886117c255835b0352066432686470c3a184c324838521c20f8c22e8beb06da0edc52b8e0888bf0d6c00784a701ee0664323861d0c263a0495283851c76117c94f922b069a0db45c0445f801e03dc25786b51d35117692a925c86b7003c07b81a903321934323861d0c261924322835b0862113c22e84b3096249e4044888921c2387c1f19251097a295c1b68e7d076e497222ec64d0c8e187430986491d06393c044888921c2) (q (ReplayFast.packedGroup 6 0x29c95981c700fe003c32380d11b0638e472f8e9d1c1601941db80d301ee052c0cf857f04de1b1c3ab86eb236d067e25382708297397c70580d300fe191c3228da9046a06c405f8a19142a15fc2f085850ed103de705800f1b0601a4324864d07c60b8c0cf81d681a31924326803d07c6029c00780d1029607e407b8d6504ca380a07bd2b3038e01fc0078647076e034c0d68e3d1ad619bc07b857f04de1b1c3ab869d015a018c8f88a571b9103de32480f6835b034c1db81c700fe191c03281ad096202b434b87710d8208dc138826f0afd09c603280890c8a02fc1418289231108de0e3807f01a6019425880ad0d361d8c38f83b7001e191c11b85830a2a49bc6ae8a5723f635fa11bc089001e191405f84b905060a248ef41ad80ca034c1db81c700fe003c3238d8b046e15fc2c1851504de1b1436387630eae1ab434e80ad095e378407a81ac84df161406c804900d2078c0af807a846f01940448645017e38cc1418289230907e695981c700fe191c11a80bf0afe160c2c2851503f237f470792511b26019406480ad24de1a6c6e2876314ae1c7c8fd8e0883f3071c03f83b701a608dc6cb81b10f8a07e211bc1c700fe01940fc81b11b5a12c493780ad1b1e1a6c914876307de16bc38f842c83f3191c322826e8297192495981c700fe192c3238e291c0210c47318065046e09c42bf85830a2a16640fc82a114ae373492680f52376052a150c6130c36397429185af2406482c11941f9811219140fc81fb050a0a9470a423380ca08ca138c0651c02022432280bf0972130c1438e611cba07e406a92a8846f01940e3807f0c8e366c06380ad0d361d8c38f8235017e160c28a926f1b9a295c90042358112193432291d105050346324864d007a0f8c05382e3046a097c03480d1033f021406c80c101ef12e42fd40d1807a029c324864d07c608d415982a1046e1924326803d07c64acc32380f7097215fc2c1858501a103de01e80a70c9219341f182350c960a84323919503fe01941c292b3038e01fc25384c304e21dcc34c80f7033e3a5a138c38500fe1b6c13a8271051a36b2150c64d056619146ff8d99076e06c44dd85d31429097e00786451b1635b46b285bf070a498a11ad2b30c3a184c32283e91c5238fc92184311cc621ac6218bf3074209d411a877306da1b4452b8d9f1cb9029e326803d0c8a029c04482db05060a1c10182b704be036c01190fc84bf00f4053864d0c8a022416d8283050e080c15b802305124acc0e3807f001e0bac26380c101b235c40078d6b1aca46bc03283b7231108de6fe92911b2d029e01e92b3038e01fc007864d014e360c71c8e4b00ca07fc1c2823704be0d5c15782591cdd097e7258e5f0c9a192c32382b31b520a3406482710db61dcc34c80ad21c23a6c25084cb151108de72583851c7207fc0078d8300d2397c95981c700fe193432386490c8a0f8c70583b701a62fcc0eb80d90092131c2bf858500f6057c0f186c70eae1b7c74641d79c96397c3269292814f191c05390e1014e12ec01e92b3038e01fc007864d0c8e192432283e303ae35ac7138e291bfa01a40728385076e034c4248bf317d6115405686970afe1dc42c286c103c2078c0d781b102be36cc6cb805100f5075e324864d007a0f8c05384bb256601fc32380650afe160c2c2851501a2037c150838503fe075c12f830306b60f1c11b845d05ce380c13886dd0ec61b4c11883a1152a096415743c78c3a184c32284af08aa0f1c704435b8c8a0edc228425f801e191c3228d65235e0edc5f98beb08a611545f2926f092e35746bd8a57087635fa0ebc03d014e019495986490c9a0f8c25d86470b0615fc2c280d105420e1406f800f1ae2380403480490606113c1ad845d03ae074c729924904be373222ec64508a32fcc22984d717c9113e30e86130c8a12bc22a8e5d078f2fcc52b836d04690d6e0078d71046f07fc1c28065038e01fc11b42a18c8e12ec2bf85850b06192432683e32566003c3228d6d1c7e37fc1db80d306060a845f9845308aa2f9495884971c9210ec723430380921874309845d06da054486f42a1838e01fc30e86130336078436387570d3a02b422a92872472295c1b640d18a2a01940e3807f0c9a19141598303070a07fc15080d106b6364c14680c9152209c422a8e1086b70d6c1c280d10c8a0edc069926917e627e41468ad308aa3634026926f1b1e05dc86f435b801e35949488d5485430e140078d711c02366c0d889b905220a8470a4303838e01fc32386451c7e36646ff81b101920edc137c1e1142a283c36384550e6d097e0bf807a81a3191c5f58a8b076e0a346c940a7807a1934068825f1c4e0e14053826f06ae0abc12c8e2c84df38a47138e3b0c9a192c15984a11b2e12041468a8884bf00f406892b3038e01fc3268065014e09bc12f838503fe0d5c14482af060609c412c86e10e7e1a7c73984a91b8d0d5e070921e8607193415782a184b2394a12fd2b31c7e393406b825e84df131c32385830a2a4acc326864b0c8a0acc250826f070a0a847308dab051a2a44545845315110a8625482a11b36035c9378d8f087e48a2150c4a9070a038403480cb090249bc544828d0522373470a817b009a01ea137d2b31c7e366472680c904bf12a4958843f1c9108de05686990ee61b6c1388289243d03de25480ad01ae) (ReplayFast.packedGroup 6 0x18b403f80810ae622fc6c9877b0cc221a41cf88870cd6365432d838f1b1e20946bd86b69b2b189c29488ae9b2719f46c7c07f00fa1f660dd87d89b1b19a48d9495f85ea257a6c5c27b053e35b42fd4d8791ea0eea6c1c11b037535fe3aa86b69af70c543aa838c9aef0c541c64d7585fa0f7a6b8c07f00fa07540dc4d6d897213740604d6b89ca155a391c2d90765002e03287232426468c90b800b046535a604184b10ce9359604280db0181358632c849c9abb15a423d4d598b66171e2ee85c69aab015404f4d23a3964b141fa90ee8e1b03a43864c69836a024261ec443089242aa613c049013d309601091708207040c0d2455fa1ea05ec2b981568217157c085476181221d840ef4109821206925f8c37902b92f660e4834d02852e1e0c98154968b03f40d2472587e61c92592d1fd0d610a962d182a495cb16943124ad382e205ac7c84a8f87fe0ff43124a57809601ea4f0c56d093926ee1a680f10a1a46e40a143d587b60f5432d49b9896e44324acc4ed08b924f604885d90125222618e834090d703748c041f78b2207da1e8c3d10cb521860bc813290bb129c3ed45e58bca2a3a424c17503dd1ff603580c08f8b03143bcc03700e51dd62b7865a8ee70b4c0d4467983fa09cc33c821c8ac7077c2e585628ee304d409e80ff06811dae2f380c08ed303ec0ae476382ae00bc11b4761a45a1b0a3afc3f708411c9626187248ebb0b8487e475b8986147421a47598122047c3abc6770d211d4e1d480c08d131a240ef46d78cee478c36b46db81a606d401f86da8ea30c541c3474f8ade12aa36dc28d0db51d3625b84de8bef17dc32d474781be1d1624c809e87970f2c32d473f8062107a39dcae502891cde0a291b10d411cbe28181208e5b034c3634727828a491c0d047258a3a08da38fd10504551c6626290e2848f19d4123471785120272386c59103e91c2e07d81548e13014c06d86ff855a0272363c2bb0d8d077607a81bf0d221a4c8f185cb028607741a486f9876a0eaa372c67b00e51b861f9841e8143037c24b80a08dbf0fcc21046db8122278413946d78242149c0a246d581d207c2365c2bb0d950fde1fc83f70c491b4e37d86ee8d9b0aec14586cb83fa1b1e91e82728cf319e436e46b98192010414b86b88d7f03a426f436b86d6055a347c0c90d1e02421b5c63f06c90d8e1b1861906d51af602480d900f5093600f824c8d7301f48f640ab80fa02aa35ac06523411ace31992308d5f031c91346ad87f6440a111c12b04451aa6040918c857f0afc8db46a5859249ba34fcc69219503de0e080f68d3b0704939469b8382496234cc07d253501ce030807284630194118409580fa025204bc07d012d09ce0408272834301fc0d0409180fa024222dc08308b510b6033842c828b018c0a2414780c6051a0a4c0630291050e031814288b3020c22c409380fa024a34bc76b0ebd1a363b587508cff1dac37f467d8eea1ae2289c7630a2519e63b186cc8cef1d8c35246758ee249aa287c7710a1d19ce38c87168ce31c64384466f8e321be2336c7190d7d184e3a387448c0f1d1c39d45e18e8e1af22eec7590ea517363ac874c8b831de42e045cb8eae1b1a288c7730a2117263b986ca8b8f1d8430345c18eb6181a00ac67d0029158e33c80148a2719d400a45118ce20052287c66d00290e9e1c281c7058a0e9a286c06524f9142e04491288673015c19c44cf80de436a239c08b08e5029604280a48143021405043458c520d1223ac08b08e911e60458478899719142e4423d80da08f2143c089050d0a0604482808507022414144bd81124362142c089050912ae313850c894f19142e6447b8c8e158a0aac06b02a9056e035815a82bb01ac0ae409f810a027a04ec0850139028e04280a282b301ac0ac415780d6055a23bc6270a25117e313850e88bb189c28544558c4e1442228c6450b95113e32285c6868718a41a143478c520d1a1a0c6290681042e043810a834b021c0d2443380de10ca21ac06f0869067e226819e886f05e48ba442f87f610ba218c06d21990fa60078d8287cb003c6bf43dd801e35ea1e3c00f1ae10d6e0078d6886af003c6b2431b801e3562181c00f1ac10bbe0078d7685d701ac0be815485cf01ac0ba91c2854b168401942a1819e19da13ac06b02f60552138c3d90cb5097e15f80d304bd09be0e3826f15ca0772137c1c700ca0d348d2425f876e0bba126c0310455091e39784ce846f01bc21b42358afe160427a856283f31cfc38541d78ca219641ef41ad87ca194c1ee41a38e1a1cb20cfc31b0079066603e80c9052e0104048403da33200f20a5c0150ffa1b5a07bc0f102c2050a056c00f1ae900f6007803d015a35841268dec815b03dc056803d034647da07bc03d0492003c1238d74815b02b401e800f1aee093473340ad8c92193405683e3007a48fc32280f71cbe382c72583b7070a2fdc5f981a31d3a17745f840f7807a02b4324864d07c6094491f800f1ae2068c12f40ad807a003c0a5803d001e03dc0cf803d247e476c12481c7247e49dc00786451b1635b425885bf070a21ac13a87730d3202b42fc8198833f00f41689176829709246bb40f78492360a01ec03d01a337b400782651ac1029e02790de807b00f40078d7704ca399a01ec0a7007a192432391dd01a101ee034807a81a31924326803d07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec46284ef116a229429587ad0a4a237c0f583b311f60e8c44048a5804e006409d837d0269225e313865a85d70bac3f0485d810a0224159483f89de11ea3e7c08501120ad2175c2eb0f9e021401380190112021c1c0837b0f5a04cc41581151e663e541488f988f9f021401380190112021c1c0825306f61eb4099882b022a3ccc7cd828d1f310bae400808501121f3c4008391010a022412982b284eb0dec415417d85d609d405b83b302f91f3e17e82b082fb009c0aa817d0fc2021404387cf206a0b9c6fa417d82fa1f823e8c19b20691f0e1c987d082fb05f40bc883a85d71f0c13a82ea8f8f0e4441f42eb908a0e8c47d4275804e09d4175839702aa1f1c18586590ca2075c0be83e2909b15143fb4833810a02240438f4b201a06d47cc47c78f860bac42e8847073e20ca175c2750f8e0bac42687b31107175c3eb484d8cb220fe0428089107d0bae3e38275016e0ecc175483f85fa0aca175c02702aa0bac32c865102f20b9c1f042eb804e20ec17587cf810a021c6f947c784ea1f0c3e387cf10651f4611282b48f9f19640428089107e1fa415982b505ca08541dc87110de2447411288048f8f09d432c87c3027e021404483190c661f3c3e383510dfa19fc3818713219e0ee4172828f05661eca3e7c0b707561f0c013815502ba02bc04287cf0fa215cc0fa883b02f237d40439034907702140438835910220d23e8c8830fa11f3e3198319027e37c213ac02702ba382c3e180b7107609d43e787d10766009c0ae8e0b106e35ec0aa8e01010a213444081eb114922066fb8fb103663d72426c085010e3e7c7a788a5036a07ac80947d18f861f3c41b8633063204fc05b8085075622041cc884d06a237dc1c487030df909d6013815d107635ec3e180b7010a021c13a83ab0fa21efc419819b108e0e7c7cf8f4f036a404c17590348fa31f4442ec3990746225a3e8c13f0fa2066c18c8085010e0e247cf8f4f0e0e06d4303884d229e21fa3e8c6330632022c04487cb0f8e13941cc83510dfa1c0c92f90cf0b3616ec42e4275804e057441d8d7b0f86055409f80b704ea07ac1d987d1115218cc18c87e30746457c6fdd1310ef922a60428087033614fc45b83a3106b37ec80947d18a7e20d213ac83b0f8637f4043802704ea05746bd82eb0fa2066c18185451152021c0449029010a3d341c783470c5208943fb828d07aa40c23e8ce050fa137f6013815d107635ec3e18dfd0cd2009c0ae8d7b02aa04fc1c08e0d072e0f841c788a91c0a066c042808720223d340da8f9c9153021c3e888a9103e066c08d8f9c9c1b18cc18c8e0d1be21f42706ce050c660c646f8c19b071244c438248ef8c5223ba41dc0b70766009c087815d1c161f0c09f883b1be220dc441838f10361b4c700c3a311a537c63e18df11c021efa41fc5d7107d37c641d802702aa05e43e1813f1be238060cd802702aa05e40bb80b90056021c76e8443221a40da6f8c10f1be21f1c1c787b90da60e8c3f14df1810a02241cc86d321463dcc3dc8393052a1eca41dc83b011600f46f8865a91070b9c013815502f220dc44187ce9be3009c00c86290c4e04ea41dce011075220e6f8888090770b9c013815502f220ec44186670fa1220e6f886690cce220a41dc6671075382e04580871c1313d423d4e058a761f2a700c585011600f405c8dff810e08d2369c63306320cbc3698350914b229429d88c69bfb20d429d883a909b18cc18c8399228d1f0e42687c29bf306d40d78f549bdb1a5c3be484d816e0ecc42648eb872223aa43cc65907cd213642688791b2e009c0ae8155109a21e443b81eb05ce218c29d885509da12ac18581d6909b21dc6fe880910620c4c0138155027e02dc04280870c660e041d5884d1bda0d4437e867f0de21c4c19783bb035e37e26fec02706fe05526fdcf9f1bf306d47a74df7835e06c479d4ded909a37b44184879909a20c405b83ab1be2213441880b70756021404382e710f20e846f9d0351ee606cc7e74df1810a37cc6f88df59ee606c482a4df3810e40d46f8c3991bdb0e8443c4deb82a213b422e8de98a46379e26190e2841f083c10886248a1f01940fd850e9bcb12c41f785af0859378e07a8db69bc303240698ea69bbf04ac1a34ddd81ce03026edc4c50869375e10182809ba7013403d4dd19a82175c57347778eee1d926e6c4f70a360ffc312472b8e56154a6e5c2bd05823f126e4c5bf0d99371e02b81389b8b16fc22d4dc38dca1a42397c0470e5d370604482d9018136fe38883ba9b6f018c8f04db380b600ca1f5c3ed07d642b26d6c2bb03fa0a2c1394dab898610d26d4c1c123ca05226d3d12d0e2523ae17e83e691c708941a048bf825e0df41a148af8ad6196a09ec56b08b904de09e801b026d1f663ec88ea884b0fec886441b8836007c212489b80aa12441fa841c8fb31f6429f88af113612ac2768533117d226e29f88af11c615bc2ea889a9b47159c27784aa9b4301fc04185549b3f13bc22a4d9b873e0e2a443c645110d366631f83669b2f0c2c0d64d9589da117a6c9c31307420d426c7c56b1af713b425548ef871e196a46cc31d068920962d180328fb3043c03f807d104a1f62464c705225a08b2434c63f02a20d9a412c6b70eaa01fc04088251192020c39a85570c0a0e3443448878cce196a412c54511b2043c2b2864711de) (ReplayFast.packedGroup 6 0x1a4420818a91af01a40368eb30bde3b142d788d69c3f01a421d8ebd1c021e842a588da9c03363c7114805900a3804034806b1d5a210475881690a2e1e72420c591104f10fc761480580d201ac75686af100a3ac421f85171d86164445d480580d201ac0e5818a80131c849099109242e00240a2474391de04ca357c585017a151429c88b10afe368c44e88050a8a14e42a3852d0f5222c4461812f1bfa209c31f88410b121d0c89d42cb89660b2c03f80410d5d23e630f86150a45201605e80b111f2201426f8e1f0042005c7268e4f0c4e15bc2fb8133071e392a727c021002e04d2726c06b00d2072c0c883811c9715143ee81d5111d201644e80bb00da01ac0348f091dae151429c852d1162230c6fe863f100a2102723c07f0d5d23e672385450a72151c29688b10f52230c0978dfd104e23e431f884122761bbc0d3914d074621ca724c6f10665391e44e80bd016201bc2218fd909be151429c852d1162230c722c56f1af5390e2a287a89c7f10f485d489d80de01a421f889d08963c723abc1b50ead38f671e901503663d7a71ec1b5035e3d4271dcda3084138e60128017083d38de05e8580913b112c44e4e3380de01ac7f681631f6938be316865c9c5311a42274da9869a0b246d4489d887e133403780690a8a14e42a385870a5a227446188b10f523bb42b781831af5389e1cf915e88b30fbc22c4e25838a378a711c025002e1082710c2610bf5387e05e86470afd3876378832c9c3338547588ea103623aba70ace151d4e06cc76c4e15836a06bc752475781261d5c0904e139c163c72708c6f30459383e2b488ee9c1b3afc21c8ebc9c17110422390b69c0b01bc0368069087e112c7834e019c0214d42a388ba9c031e84296879c9bfb01bc0358df789da148a6dacdb500d601a46fac1691d9d37c60b08ece9b6b01a477348c7918e059c0b68f88918f3ebc0b18fe8916b02c40f848ad874245341dc87b58ce61e023a1d12d0e851e3e3da878e913318fc5474883838a071c8a34233859608ca440d1072219216e262910c90ab0b74966484d816a02cc2f5483f892220de1fa84729067036c04e481b89ee2056201862482eb05d40ab48118a9a066c8cb8ee2900b0d241a683b31e491c9e0e280f5035e058439345e58b5e16fc2f247f38fe61c1a401c803100a243408c8a28900b045408d8984900724ec4ee811716851fde01280170cce1fd62cc84d7083d1e3e3c4879902361e3a3dac7f50f6a04643e447f5822e045440847f38c0e154a3f8c4ed0fdf18fc31247ed8cd644423f4c46909451f9e1d083ba8f97421484885bf21291e960a0808501120bf411282b085d708941a3414182820bac3f6414182821cee40085d711cd0a5614b8f6c84e315b441f4141828209c439d87a50f5a220c14a88c70ad6176441f87ca852b02140448087033640a414a8f4c8f7f07ac1f347a584e21e943c887b98116021401580190f711e96138873b0f4a15b43c847a58bae23523c8c5d90f951cee29d82710bae161405c88ad0f5a15fa13ac5db0cbd09c60a0881504ea1fc43d98085004e0064043853b0fee19ac129873b071e1f9c138813b023607ac3c6cfaf1f3a06c479c473b8fee15b43df42758fd205040be82750a961e3213ac7b30f5a1fd40cd82750e7a21340af87ad0fea0ed404280870b0a07ac2a9853309d63d348088fe1018e070439d81e284eb1eb43fa819b0ce248d440142538f4a1fba0a0c17d04ea094c3c887c702821fa2138c2710f1905061c0878d028209c62a187f082831eb43fa837b0fce0e043c680870f6609c408a819b1f0605043f985491b1e1fda3dfc08b010a00ac00c87a50cb61fbc31387b98842128a3d2c5d50ff11e4e1c8885c8f23094c3e387ec87af0c4c08a832e84e3009c00c838106f604ca129c27504a609c2175c5d710cd09c6013801907020dec3ca81330a92218c2a188551b1e14dc42d425386f60e0440a817d015e009c00c813304a60f5c1e483d303e21e4417587931be21e6c313856b04e11e4e0138019026602140cd83850f723cec1468fcc85d702bc0f883d307920f5c01380190266022404382eb100a1e4c08a8db51f32066c41b856504e10bae01380190266021404480870f4a066c45a87b91e6e0a5c17547b98f361eb43cf811510350bae1758fcb1f720d341208fc08f4b3d2c7ef902720560d3414b901f048240623c8c7bf0fc60e8c3dc8289010a0064044802904561f5c10c889920e5094e4418027070200641bd8133051205f40428029010e20cc4408df104a63d0c7a381610f2208ac3d282191e9122061c0837b004e00640998833016e02144404df39f5606c479a4881870a0ecc4404253851a0a440da900f04a6402a6f8c085010e3ccc14682911f36094c7ca48c58746434a45ac08501123dac0d98fc691531d9c378911c91333d941469078907f022c04284d7094120ce0448833107e06c40d98fac907f20cc04280891e6e06bc7ac4815816e022c1d9803c8f97175c44c47ad8116021c2b3883e85d70bac3d683c91f151e6e3e588150f22046c3cd4815822e045440a47cb8f161ee408c87ca8f5b3e0c79881b11f090bae7c383851f0509d643b884505d61f840cd88d10f5a159c45a82750632046c19786ef034e23ec452c3a322991eb643b82eb0fc2066c4688845016e022c04280871c16)) (q (ReplayFast.packedGroup 6 0x25c004816d00de01b41f585f901ee423c844825b076d03de2fc816d019a00e405d806f00d6017c03986850d0e1a2c8d8922d0dda0f647a28f7101ee0afc15e82f106921be47be43eb817a02c415384df012e00240b680cd0072005c24b848d00e61a1434586ed0dfe02c400b83eb0e2f0c0404e43eb819a00e4037806d00be17bc1f587172136427c1608d688e2f03340588017057a1b9638b82ec87d701bc856808300de01b403590891ff642ac83d80f107d6143a153c097001205b40668039054e1aa637286c4854f161404b800902da0334037802103be0a9c2c7c1a51c790a9e0b6806f00d20f940588017013e125c24682a70d523a142c746a98162005c04f84970ada043c0358069031611dc3cc84110f450a9e0588017013a06bc0b680cd007201bc036806b00be008415382ad034a410c80e902f208240947f383ed24b603c439b8686812f01bc03480091e3a1aa404b43d9836a0f6239bc08103fe14421ecc0c70125047e31f836c812f01a4037806b1daa009400b81650e6e13fc29c85030a7e3c9c20e811f012e15b446d411f80d201bc0358ed502ca043c010818b11421e743d08ee10ae645c204bc06900de35f41f280970cb60f642c990ec812f01a4037802107a637ac6f0806900de01ac76a80f1028a1aac351922d004a005c20e847d00da3c1c058807f012e3aac44d8497013a3cb479782a7055612a478987af01ae378a04bc0f1007e06cc04b811f05120ca41ca473780d201bc0878021112a1cdc8b88ee08e6f01a4037806b1daa059408788950e6e3aac0588017013e229c42888b90336215a428ce451146066c42848a78f9a39143e448a180d201bc0358ed502ca043c776818b035e1e2239bc06900de01ac76a80f1184a3b840e287371cb922566d188a10ae61c26453854511611aa6004806900de01ac76a8f1d021e00843c288951e5e05942998527088a3c9c6da8dc30b3236a47268f231bc201a4037806b1daa03c40368f0717b21aac3518acd059202c400b8e5d1d561c2404e82a71df60a2478781fb0d51397601f81b3024139361e980bb075d37ae034806f00d63b5401081c51bc306947704da99b6a01bc0348da89b8701ac034859303161ea26dac025002e15ac6da4da99afa0f9432d48bb807e031c3ab4895801201a4037806b1daa1e142c88eed02c2043c2c8806900d6062c29987a8903b15bc2768454900b3bac77784391dd91ebe15e87ae8fef10e476b47af85863c2a3d3c1670d131a240394797852e025233ac6751e3a112485b4675888610ec78d4001819e0af433a8db70d0a000403947858a5a14cc46d46999176151446143ab8886112c85e400f88923a12004c0090886003a19dc021002e0e4c099400f900a20740048667001e01bc1d584490896432485e8e951bc20cea1d5c81d001201bc22483ab216e135c71c43ab8012112440e85910b161a643c287f707551a6e31f8dea8757164405d806f00da01ac831900521321a6c1a68349075643023c2c00f00de01b403587f720c6401484c8e850d360d342fb83c121811a662fc806f0fee30f21dbc0cf00de01b48378f6900760a5c6e1869881f3072495b4009903a2014037806901f200243d383b71e5e1114793866700d201bc6f08d7d06750ede3d3806901f202ec036806b087e10ec7848ed71e52145c726866b0b2609847778f1702d21e5c3d78785076e223a3d7c0bb00d222541dbc3b706f20ec4792478581a6017c316916b0eca069c32e866109660edc3c28da88f2f1e5c3d787a9076e395e3bb916a9c9b37840348d850677166432d81830042005c19d81329bc3009400b85091b6b15b420e47a780de01a4357cf1d087e3c7a004c81d00de01b403580690b22002478e8f03032236d43d787a90c5a45ac3b281a70cba16bc3d34009903a20143578e4d00de01a40048e391cba3aac21d8ea8801301bc0368069004a005c0048f070876107c7824009804a005c20f800880230a5c8f940098b22162c07c806f00d2395c2fc85ef0bee002419d80111e4e16bc795401180de01a421d8e5f1e25002672b85910b1603e403780690bf217bc2fb833b00123c4421d8f128013023403e806f00d601a402f82bd1bc2397c7938ed31dd63cac28b8169038212cc6db8009002210b272fc069011a3784037806b0876010c76a8eed02d2070472f8761052e096c77d4e5f80de01a40108017036204ec770810b027939760588017013d395e03780691afa10ec6bc40f9817a01bc03580f89ca70e040994e4f82d207040f14e4d89ae2072725c6331c47470489d4e05851a0a5c77948e185223c2a1f4c025002e189c210419f833e0fa246bd05b0882416241cd0630882419240ec6af11b6207429f88a6903b1abc46d88050a9614cc3d088bb025e37f440e88e10c7e45ac41c876710831bc489d482780de01b4702909c900b201403780691d7e209c2258fd8904f01a403788051d7e01ac7c780b1002e21042c8818b02d611247eb88d70f3a149c3cc8da3184a209c70fc497013d209e0378fa3104e3ed246bc06900de3afc0358f8f02d616440c58fb5004a005c6c78573083a309424b8fa3104f209c79f48418d5e2014034806f1d7e02f405888db09be112429f85331fae229c45d84951af520162218804904f06c43c448058d5e01a44028e1f1082235c413484180d6) (q (ReplayFast.packedGroup 6 0x1692741c4751d0312d426085fa9cfb2ccc2e88b689cf7046c73cd1550a0939ce2ea8c509cdf175465d4e638baa287259bcb690baa2cda730c5cf0ba2286a72fc5d10b9e2cca72ec5cf1a65393617085fa9c8715bc24584b508ba13c427792c49c7307540e7899e91430e44450485790ae284a71bc5450a96267a71ad2c509a61292719c5ff0cc1243e0ea890e9c3f0fd422e4e0186ea0d8a67dc5450a6633ea0d5c19b035537ae0cd8d769bc70b941df4de18b9e33926ecc301056d370e31c83a10cbd233626b8667119936d608d8c689b5344f43a84da5873e45ac89a875098d308b461ed15b22d5309e26082db050e00c4962489d913a1df2612c1af07752f66379913a959b1d9c32149bb83aa06f246dc11b0232244a466c3010bf5230e27c8624917f046c08c890291730efc47a8642916b173c63e48b189a613041db46d18da20642453c057056d228e1cf8c3891430bf415b489d8d9e45aa44dc305076d2256896913a90e71c0c8674865873e26b242bc1d112d521464d485cf136121260ea81b69073082416b8286904f173c401481187321aca3f8c2ff056d1fa666b85cf19b51f76316863316051f4e5b585cf16e5179615d85e48ec3031c3b047cd839226ea36dc2bb0db5036604280d88f9303cc72e479780821e5a3d7c5690fd11ea631387f08f4f00fc63443d9807e0f623d1c66911d51e862b687b88f3b0e3c45f4799874245323c4c0df013d1d1606d87448e8f01443a344bd85ae12f23c3d1cb08ea13bc1fa84548f0b1cdc4324757883e117239bc07f010235da384c4c70dff0b6c06046f981f6006c01784211c8a107a372c62306d11b460ad876903251a7606f80a284bf0a2c12f469980ae04ea344c11b0a7e24fa343c9070a7e2442342c56b0955163e31d86310c6e353a06cc06901b21d7224ad1b9029110260fd82c904610fae06c8c2687d3012c07d817702690f961f984ce876f19a42fd42a781b62122119c5a108ce113a0eec0550139024e027807a80bf07c43f681ee804b16bc11940098012017c049844300d601a4087843f08763b5c76982a71d4600940358069021e16440c58ec902de0772012c0251c6d0afe2b7845485431b4411840bd8742395a058c1c101a636da049c09300be00240878069087e10ec28b80b11e520a8434c8025817a009400b82bf083a368c2bf42a180be10fc0588517054201a446185730fba233440888728543017c21d843f00d202c479480090a2e043c29f88951c0201a445c87cd1022215a058c00900be145c08782a10b2202f405884df0d320afe72287090a7214fc46d42a182ca145c087806b00d2062c3ce83b70ae60a841538c25057d0ede72187a0857f01a470a878885431e740878d950f3214fc3d441dd836a1e2207bc3d30cb5025e8f18144812b08ac13340938886017e04b800900d601bc049805f00d2043c1d5818f0b2222d2049c097001201bc012801704c203dc04a8171089642bc20f806f054e3dc4062803908fa024c3438072812703140378039004248b404981b3034a40ca04ac0f700be002404b80cf057e058c04a82a7104e0af4150868b0dda077207cc48b21ba368c20e4095857e058c067803900de03e441382a10d0a1a1c8d8922d04b602542258f80812b009400b809508fa107a07cc025002e107c23e80f102c6033c01c806f00e61a1434391b1245a096c1db8bd9012a3df41e4870c812b01bc01180950f2e0a2414680f90a1641d215fc0cf007201bc035844b02e240240398687245a0a9c7a28e3908fa025414b825b1fe10a9e05880171c3d03e6037806b1fe2420c0788bd881ef017c04b806f01ee01bc0078261054e0f241e9806f00d20f94058806d00d6165c0f8815f187a033c22490052132430415e80f8854f164487640f788961124864405f80de017c82c80f704c2414a07bc00900de017c82c8097004203dc2c78009012e017c037810f1c6601b482682a10d161bb415e80cf03bb02c400b86e481ef01bc0358fed01e2043c719806d209a0a8434286870d4648b40678039024213fc07b906903ba418c206840901263d7c12d90490a1e020c3c3848d20cd07760378025002e107423e849701263d7a07bc06f004a005c2648447084220e202fc09700de01ac07b805f03ba0a9c0e0844b20110a9e04b800902da033401c806f00da01ac153909d201242bc07882a10d0a1e9c8d885850f0a1a72153c097001205b40668039113a1a220eec05f012e0334004803900de01ac153889d04c207747ff42a781ee01bc13090bc80bf03dc004806f004206bc02f81a52089017e0108009012e111c0d281af02da033403780b100da01ac02f80171c7a409481b8fe72082027c0e084912086098404184a920660a8415e918683bb07043d340f780de01ac01080f7038206fc0d28fe681ef025c004816d019a00e405e80b100de008415384df08fa03dc15f86f907d20fac2b78569092a45c471e87c90dfe02ec037806b1efe401482083d901e2077434890c123c62f621f4c06f00d60fa46ec8e851b4a03c40da87570dff10443e946f9817a02c426f806f092e126400783eb80de01a41f285f6857f02f405884df012e01bc03483e5001201b471a82bf1ed212642fb42bf80d601bc0368ff501e202f405884df08fa05b401c81b507b21b5c34840f7817a02c415384df08fa) (ReplayFast.packedGroup 6 0x489604f82b6a4470e4c18e840986e60d0a0a5c1fb0296102290ec161243941961c79064984f1714613479781921e5a3d3c0c70f4d05d607d81748daf059436b4883837e220a344c1170d11487e151822aa43b07048d14e2580fe389290ac56b0b31238e1c988e2a41f139c906c19b0aa5482e08d822ca4130e4c32d520785f617ea20ec059083948161908342a40701e40605201a2c244be897822ca3ff16442fd51fb9b0e190a8fcc25b056d47de1698e4c9b4f369c8c751f582a2063a8f9c0850116128a8f8c087011611ea8f7c6ad137212728f6c15311f147960a991950a4547860a98368918745cc46151df829a0da28eec6170c3204328edc6210c2a0d9a8ecc239042547461b48367238f08ec1d7458f8c5a163a4a1c39f1285471631f81510a453dc61f99172976b2ed47b85191a32232428e1c3a115e13ec631f8fb0a37b21342fd51bb856a0adc17a8286a37317a416785faa13b17a42654df18a7e4272463c8c71dce37c475c51b5a36a04821e3d1bd078d41c62158d128c0318043304295a1420a5483851a9811646a253ac3a1073e29d28dbc39f071146ce25c85808fdf0e6458142d589ea1fba167c2cf05aa132a8d7c2cf050146ae0c88151076546a61fa8032a34b151429f8c0aa34703c40a251a18a7625528cfc2d9050d46768c08a70a3374b2401e4401880211ca5dac54517691bce379832ca20719848a69102a1070e5c6cc458f8b1e420a7aacf5508f54656261910ca2ff45fc5774d938c72364a8c8cc4507322f8a8c7c39f07750dae1b5836291af235c7735041817e15fa783d0411e0e334a8a5ce81239543ae875914aa31b32642e88ceca31703c40e08db6932315144c8518986d2461e0838624a30b02cc1d75181962a09b45b9517f9aa209b462248c38c7e230a8bec4a70bd20a028bbc31f064200ca8b9c32322e542de03680bb216d028602a80a0a2eb2b6c29c8abca2e70c94019516f8972137a8b6d1690079456e32e86630c6a30fc1cf8c8a80030194000514b97ea0e8c5cf5147a16a161c82a4f7fa4220d927accf7f1eb2151c66e51318c7e13e41928624a20f30cc29c8c109efb441c29f8f7ca25318fc8b15117982644745a4511182a20d8a5bfc39f07422dfa7b8cf7117753da67b48c630a7232027b4c53f1ed1441e67785391a7d440e31a8bdaa1cf370c873865ea1fb0e7c1c350f78732258a876cbe707462e42875c3a121cf0e7c5c550db977a304c8678c64a1b30e7c1c38d910cc503fe07f81010c49433688e839f1b51432e18a8313170522a6454916aa16f01ac1d7836296e3190c8b58b70a00f22747174cc7998e14a42a18996a00b401c2a09004a15f43ec6918461220142b62a58932a15714fc2a5891ea14714fc2a5897e924314cc2a58920998f331c29b8988a13f14fc2998cc6a13b14cc62b509b8656141284cc5411369401e66485351315401629389989da7401c7698441200942260aa8522a10718d4685507381660ec2837c23906d1419e1f98432a0cb0dec6c65063a0320d02829c3a1077141361228368a08b0c2c2fd5043816a160a820c4e509ce3322819c5d715a1134626c84d1018140c62978cc2a05f1754554502b8baa2cba813c5d5156540962948cfea03f105c22a501d8cd2492a4c7c52f0a92263a80cc221045200ca80ac3811b19403e2e98c84a01b2b842e98d449fff1cd48a74aeb8bae173c5754acf8bae173c5674ff58b9e34ea7f8c3bb18c53eb67d686ee8e5718dc273872b0cc13f7e2ce925e9fb317fc2a94fd79b4e0eea7e7d14b1b4f369c1974fcb8a46130c2bf413980a204e27e2c0b50b013f0608381589f6313dc3124fad8e6a154a7c8c4bf08e93e1e3b685dd0b653e061bb8868823f054408f4f7f8a823d627bec54519bd3dc629c8bce9ed70c4c319834e9ed3151462d4b718c5e2dc2787cf0f19d53d9668c84e519b93d7e7af8b630a722d1a7afc5451ebb14fc5a04bb58a7e2ed27acc9a30a72262a7aac4bf0b01330666085390a8a3d52660ccc10a7e3d62660ccc10a6633727acc52719f93d562968cc89ea318b4319862f17b926462a58533132138d671a84a29e9f0fd423a4f47898a08da23cc3f508f13d16316863317c13d0e0e881b69543175c55048b983aa22e279dc53319ed3cde2b384ef08ba368c79ac3f51e67016420f4f3189de159c22e4cb98c5a18bc65c4f2d80a21292795c5cf190d3c760878da2974f17445d34f1783aa1f9a788c56709de016c02b84548d031a043214f0f8ba62af2785c5db05ca17ea784c5d516553c1e2718cf29e0b2b3c2eb8d1c9dc712d47714ef38b9e294a775c5cf0ba62b2a771c4d723952f660ea8bd89d7b045c4a04a9998ba175c54c4abb95763af42eb8ce09d7b174c55dcab90b9e2aea6f0cde119d9271e75e85cf138d3af675e8a50938f175c4e34ed78b9e3af62e989c29d570c2c1db4ea98b9e174c5704b699d4e29be53785d716d101c618680709d4f173c2e98a6c9d4b18bc3214ea38bb617ea74fc3130659205620088149d3b14ec56e4cb18a5214ec67b4aaf8a7634d2556caad1962175c2ea8aae99632b7c2ec8cb0955b17442e785d31559014e029809e9d3732542ea8ce09d3317442e78c929d2f0b941574bd987422f62749c5d10b9e32a2731ce6314a139ce7398c849d2317442e78cb29d1b18c46384e878806)))) (q (q (ReplayFast.packedGroup 6 0xa440e5873102be016432d83d1071e04cc01691af02e63c32048c0c70f621ecc04887730d26172c0f081c3038205cc76840a980e605240f180c700260ed42c281990152072c16b807302be19ac02c81a907ce0e3c0cf41a985ae01cc0af8059067a067e099802d24a906660b981691d9902a6054814382e6050a054c0c703321ae434980a90b9607820a1c1691d9501ce063801302860c2c03983c7007901ce0e580c70026078c16b8149076a16140f286c50d8648b40a181a90c4e15ac33586c10cf62d14039830b00b223bc3f6819f246204cc47e802d24aa0f0c77a844320f50f0e1468e05088641d20cfc56b0c4e1fb433588ef0cb6072c063801303c60b5c0a483b50b0a079436286c3245a050c0d486c10cf62d14039830b00b20f0c1e08381097a031c09988fd005a487c14d819e878706440d68133005a142a167c02d026501ce185804101220a240cc807d059e01cc4708edb1e2a3c4c25e80f507de143c78042cf9d9a110c7fd426f8056107a0d4c56b0cd6072c8728598834303d40a241438ad619ac0e582d70b3243742b981e30ac206a448489130c6e191c2a683b50b0a031c0f286c323a61b148f1814900b2043c00983e511de240409988ff01de08b437781a70cc2070c1d181a102863f9a0d4c1cb018e05240099230833f3fbc83c901b04de41aa039c04100e505262b5866b03960b5c2cc850700b2078c0638013076a1614313806b01f61aa40f286c50d86484c33d922d033e0f0c0a4808b091643741fa91a91e9e15cc2d1876922e618941b081ad059e06a21e1c0fb00b205e40aa836f026505262b5850702920bde5a2847a829319ac2b5859901f601640a483e1071e04cc0d6806b0972160c0a8817d05ee06a20a4c66b0ad616640cf80fb0e4a01ac25c850700b2189c3a1838f07220f0c099851f0da21b243e483a905c20b743b481490a2a00cc882877911c2225c77e48e1808206644708090912f3bc477f8de51df51f26335806b0b3212e406091ab20851b26057814102a21b223a1c66b086f15ac44b419f8c8e193486e803d086e067c1f346a98cd6072c07d859902be055c2b990dd0d5202b421b803c8d5303ec02c87428607083c14042d7927a05bc063801303c624f427f8585076a0b5c35481cb1fee079436286770f920c0c76e8ec68d5316141da80c7127a00fc0f1816d0d52079249ec1cb0cd615ac49e8598906f12fc41b493d8606363c1f280c70026078c1da85851b2e06fc0f086c3245a393c49e8ebe9c9f031c0f180131b1e072c7fb8e4f1dba3b82727c3b5018e078c2c280131b1e393c6cb4ee19d5a05a428b89089dbb363c2b584ab09e6055a727c1bf03c21b0c916893d806e24f26cbc3e51dc1078e0d881b51fc2078c6c783e51b2e0c0c2218fa29b2f078c0638013036206d475783038ad6365a0f1cfe1018e004c0d881e3076a16145a28303071e0f0472787251fc63b72368c20f0a15147e1b0851f0da13f8e0d88443206d393e5a284b900b206c40e5819102663b740178ff91c9e44347f34e4f806e031c3548e4e860715ac3358627018e004c0d883030cb5365e08584aa83c7072c6cb8fe1036a06c406380130ad6078c6c784ab07ca042c770cfa308863aba0f1cb4503c5394e0e18fe283c7016433581cb0c4e15ac7f080c7002606c418183d107c60e3c1da8e530b0a03bc07d90e51fce05a40638fe70382078c362867b23c6051428b87791dc13f9e76384431fcd0c0e8cc83028d930ea436487fc90c303ec4304ff982e605a47634ff79b1e15ac0c9818b09560ddc083815c9e9f12d47a74fe1839619ac90a42f180360bc26b4c31907111b2605c87ad0b05004e0e5866b0ad6004c072859885af03c416b42f1805e107a0a4c031005e052216bc1c102c206d401f91b503c5052619383f68027072c335856b0d6a05240818b45002505262b5866b03961ad40af83b50b0a35a40df81e30d921bb42cc82d71af605dc0a48381097201a41da830b035a37047fc8ff705760bc26b4c1cb0cd615ac35a82d71af605dc0af814907023f8216bc56b0cd6072c2cc84b91ad213bc2c141498ad619ac0e586b5027e166400981c1076a16140f186c50d82478c16b81490a2a141c5a28d69897240e42458d68a07312e481c8d6988f6160a16bc56b0cd61ad409f85990026141c1c084b900d20d2418583e7035a0e440a08b4505ae1d7415c8d69091640e679b90dc9ad3018c23d85830a2a051407a90391ad240ea934d08f069a42ca35ac0a70b31004e1c0818c801b003400986b4a4cf0e4417e82aea4cb1af413346798b7619e2931c39107024072930c4691ab9497607d8158a4b705440c85259825e0d1a92bd11d1511495602d822a9f2345dc01981250685100e30f847b08063e426f6cded0cc1494e25f8472a4a330b41d18bca8b8f171c2d8524f8cb212aa925c38f249549361b79156a4970dbc444524987220c1433483e29c1f191c707521b80b646a26fdc6391bf645321eac1f103de15b41ea42d781ca01a490d428381120b5c060421185060a04108844e879f0f3c1e2865aa483490438846798b5219e2420c8410ef544fe89f822ca48f1ed48c7524386f20d8a920c703247948fe08d913aa47b0c541c452398ade117291bc5db200d48c61c08190a45f0c542e0522b8ace196a914c31907320d3a913c269055d) (ReplayFast.packedGroup 6 0x285c08d8b269dc72b84770c5d515613b7646d898c937f45cc6cc491f923e3b744df8119136d3b7608a811714cd247e48f88fd0236245276dcd3b0a7a33aa366c0d70d993b4606986cc9d9b014409d4ecb9c0a0ad275ec3f5084125162ca86be8ab7156c8cb49439286251246dc8db1d7a2792763c39f07422e0a751c57f1be60302745c0e514ad38560b88e149d0b2ef4609839918c9396e6108bc1073231c2477c8ef026d156680c8344891f123c2ac883697e307548b0418b83262fc40c54e4f815e1f1c0fa47c3810a02243e14e3d804e00640994e05803200a4702488b8ba2222a0ccc1990f3138763d68027003204d2702c301045537fe0458085094137d630f89869be7191c05c808b1bfd3786148828d1f75369e1d190349abb0c546d34cc99be63e524f0cf57201606cc7d541499c7a0522136c26d0529261e0458089094d260e1c88d74926b1ab44dc84a0864f00c4017832691ff00bc27d81a51ab9238615a80dd013d0c5e1c98225055d044618b8111065d225e1cf9241231d1ed63138e590dbe396a3d9c0e11ba51e3e3e381408ef31d2c70e86030b59051e0788146840307ec100832c8d1318cc8e08e9e85f317544bd400f801e0be43da854b11c10be600786270c5223fc17c868912650be600788ff0236238431382f90ea715144c142f9801e189c47f811b11c218a440189870c5e190c3b281a705f2189c3e9864f0c4e135c4c682611d46197217cc00f112e18a431388030f1e0be43d988ff023623843a986550c12184432787790baa35cc4b9825109ae0da487f85988ea70dd432b85771b1a40740f6875291ff189c34347b3801e189c3d987b511fe046c34348ff8f6a18a434488fe8f6b18a42a18119022e278a3d9c00f0c4e18a447087b50f6642b23dac8e10c4e152c48347b3801e238417c86270c521e3c40181150f660e0c12d82610c4e15144c185770f6a175c85547b58c4e195c15b82af0f6a1f4e2ea89728f6b195432784d71136166416d8d648f67003c313811511c20be431488030cae1de46b9825d04c6385c10c891f0d7a0ada3bcc627088611242a28e6b1cd2260c3b4c3f30aee443217cc6270c521da417c85431446045459e47438baa2cc238bc44908963a2a379d22d07b1182e24b8d5488af07248d142f98c52182a007c657001e0be421ac1eb20290be600786f30e861ed43bc85770182003c21a845705f21ecc38b85db199227840e587d31de6296a3e9c6291bc2456c3c086730fa6189c08d89351fe13786313862916ee046c6774cc98c4e14fc8038de093c3195432785ef0b311ece306909c85f30be43a1800f021e193c31382db0bf6135c2c8841b029e14743d947178c9e0be42fd8743001e15cc771810f0b221c5c0a747438c52182c4f086271be210d40078cc906f239941cf87429993189c6f88b7f21a639942ed82610c9e189c2fd84d703522eb620d87b293c3189c689853f1995115e30486110476115a21ac00f0c9e189c1d68379175a0ebc05f82f905c210d42fd8e6b09ae106c4f04bad8c1218448b189ff85ba0eba38bc75b001e1bcc3d986550c9e189c20d84d7094217ec02a87168f671ecc7428e69088609946bc47b38876112473582651af9182e5a886270f65003e30486270c1e33040078523232a1ab4017860a8f9318cc8fd460b8986195430581a50469053e0c582650319003e3138cc1027e0544007864f098e12e48228bac801f1d6c379862719821de43138cc10f6a030417c814f0caa195c32787c91ed20e0480a901d21ea0b840d285fb2082382426f848b13c2003c6be49e1887639a23e4c627198205445da813f076a189c7b486291ebe0c4c3e447798c12183c01580b9221a148c0a8817c8de71bcc32a864f09ba1de2379c65713fe0c3403c810f0c4e33047b489e1176a33240e580db0de6189c1cc8de5a34a441a379c6290c4e3d7c189865707761bcc38982150d9e0adc8a086290c4e3d7c8ba82191b2f338c29c8d32999318a43138f5f021e01e466089e1176a0c4c32b89ff1ed2062c09f87c8935b14fc4d64bad8c52189c7af8bb506263da43e4c7c91ef927fe0f3901493c30de48fa49ad8a8a335a4bfc04f0dbd24f631386de926b189c5dd8cef07463042484c93f043226a2470c6270c522d1c4c581151459230e516811913c5225e31386290f3521ce2ea8cb690c317545d647e78baa287a3e4c3a11bf51ed6304860f00d601bc29147b39992046c51b47b18a86264a3bcc1e90b311da63138629126a242408d897e8e87189c3148b0b13fe046c603473f86f64072398c8730e211b461cc90cf07721b261348e968d87189c1b491890f52055a360cb451ab91ae600e873e8d53066c4d6469381c207c233dc10f1af5158646180328a3f13b48e2450f8c4e191c91543e18cb20aca1e8d19b07ea00f21e1c4ed1af6117402c8860867b363c2b581e180b211720a1c3a306320e1a048c1e10122050a16bc297019244620f2c3711111078e26b89e083c306d40a141a9896e10d20cfc1a70e6a3f6432e41998f6a1f9a0a4cf3f1f6a06c47d141439eb606bc7a6409183664042039c8e7100208644154013818e004c0a4807303961cc42b586270fda031c009814900e602a404881a9028502a60b98df4812302a403981490ad619ac0e582d70b32078c06380130b0a189c1da80410122)) (q (ReplayFast.packedGroup 6 0x6c4485513f8af2196423284f523e22d9c22e85730046087c24882ff0562082413c920304cd3f3e6d18fcf0d5a4462873c6591e6e13d488c915305e211527e7cda309ea18fc28f852301f63ca2670c2c9058a421217fc2f305fe3a8a5b3c4f523e22abe6bd8a95801223fa487c90f18fe29240e789a086a70d4c1d64a77a27e389a527c1af231d1e36509811b18b918ae0ea8d5c8a37146c1c9857307221754949928f0c560544401878d1f9e35223c6c80314ee08b437781a70f1a389c5274a77a5222d72315c3911a5e18ac527caaf19c918ae1c88d2f1cae184e53b8a948a37175494985730ba233842bc84f50cb247c42b986131c124a4c2388b67072600244af85d508fa0e4432986150c56146c31f928f149e17ec265870d09be0a8c21880e504ce0e0c0a7810f1a5e190c3b386f1045a3d7a697ca531a9234cc643928d17a9293e1c983910bb61dac2f7928f08fa106c5278d2f100601e47094d2f862a08b48ae86ef1a92321c0d390e6949f2d7429c8b428c2715e42b992930baa11f427a8393072206545a28103034a00bc891928f149e184a670cd311a8a14ec6704a4f90062d9c28d814f03ea1afc0708e128c271754527861296cf44342914a4f949e27745ae8b23073e21245b386b70c6a1a0a527cd2f252e284c1cf91652532293a697cc7d073e459469792998ce218d493652978f1a4a564248d7f22c94a4e32c8da308fa3cdc88c52918a9224ea8b2c39f2479184e2ea8c891876295469a8b6d03aa08b437b85e10c2645940de4fcf9872321c69989a911462dac18a8fcea51f3034616853b1871456e30c86110c3a188c7dd5153834a11ea8a0c3a304d523fe093812d006508c6164823088cb119447f4459895e1162881c6692281407e2b7901e840f081c92a428380da0a0a19ec4ed0679182e06f860aa19338bc8ad46d781e21b5a851d15f2205179625985e485ab191c16a5005a14640121fec3f307fa115237fc42f07ca1282262c44f094e131437f50bd81b63552797c05722a50b461688ddc9e5304cc09b80591e6106860e281a09e4f01541fa8491083d004606480108dcb185c3724e139c26110c21f843b1e51384e7098449088a3cba709d0c908963c9a5b9ce132179243e48781d103b22852487c90f12d92d860978d7a94df2dcc537854516c14a360ea8198a517073c8c7507580aa20ca59bc62720e929be53784d7166d2dd60cd839f240d29be3338b750bf60c045374b758bb62dcc8038b749aeb0e443348d74a50f046c0db52859a5a066c52f528386d60552550c5cf15414a06632811b143149fe23486c109fa04d402c80510f5d428e29990a2a4fb0de41b88136864f0c9c547527b862a0cc293cc00d04cd49de0cd8d68a4eb079c918527387462a4a84dc31924bd17f6174909b24bd09d62cd85fd04ea132a7f7cfef0c3e4982937cdfb0ef61e0437887030ce649bc1165271832a225a937d18f0e4e46da936c7810cc149ae1cf826aa49b0a94253523186120f9a915c1150232283290fcb3f0b4a44ac00e8132a42713bc23486c108a90f5607383d4a41319ac1c151e98c5e47a2903d15f22cf1dec7fdc7030e02459a77cc4bf1ff537162588dc4808702341468294806f00dc02080431df147d600e802d0269474e05981eea36b01643af51ab80aa1d7a8d1c4a50ad24b1424f5191896a11ca8c4c0af03e9461e11c912884930924700455986fe15ac09784ab0c4613c42798558a2c717542e88d46a2830e442875119968a3822883c0db21ff014404f4b9396fe2e4a87bc5d90baa2b2a41fc4a7056a130441f50ad80620a0414282db046541ee2d18feea0f3199c86a50758cce22ba6ecc2271bb141ae1cc9045839e1f22820c6450cb51dae2f4876a857f106415f503b871e492c02b924ca0730c741b9812b068940de18e837310d1409e18e83732251349e317862d1a4d406e1c9822503c9404615882b70cb2309c25046e7871e0c74925836f0dce0f7a805c4a509423fee1fa92c4967f00bc00f8132944b3fec5128115167d3fee08b811913b13e2604584bf01813b3e7fd8f8902e23b3a7fdc16b02ca3ae277fc6170c460d9a054c0a91dfd3fe631492089fef17546164ff188e2113a7f7c469094d3fa624e8fe7938a128a7a0c6210c2a0d9279ec2e1018125c607e91709287250c4b883a10746254279cc38f249937161f68dc49d433cf47a08f3908963a8279ecf391e7a3a827f1c06f018200ac8864fe18cd2481a79fc37903593cf622184491e7e439479e400d85ba08f2005c00b001a10b27ecc02f232908c61a682309f77083c1434fab8ad611527c2c0e70ff9092612481ac9eb32a3c8864f5785c2216c262802b01813d3e08291869e9b2a3c2674db387ee36ca79cc2651e712326464923c9e2b3d643a9c53f0a961d4a789c34122ae015c09a4f0d8baa2cea48ec91d124a17644bb4f018bae409a48ec5d70baa2472552c5430a92335a18bc301062d1e366438c7d0a763172048c0910f19228e4518c86950f31741cf8c0c94eb29d454385d7152b2f5c644839918752a1e2eb8a7794ee2e641d18bee94ef0e841cf8b8494eb29d453b8a8707462a9253aca75150a0e6454a4971928643dc4b849439286253a77fcee702d63fa277ed0eb23213bee5cb83a317d93bd66328c830a763242779c16b02e205cc7c24ef198c6) (q (ReplayFast.packedGroup 6 0x482c49742c587220b14632853f19210b161c88023058a31e429f8c58858b0cc416281510c7e0e4428284e10c0a13942918c63141a066c90383970b3615542268391058a318c1988fcf10f61ccc1c686710f0238bc2ed85b718c2113c1ff89b88e67113443f82690b7a31844458d6c8b370e4c1c88b1b18c60cc439e86070ce21dfc6bb8e2f04d216e42ed8c610d5a1142282c33107260e442828c631636283431683150336154c39c873d0c0e1a5c338877f0b3635dc71782690b76176c2658c608a0b0cc41c9839110f6135c44a819b0aa61ce4399853f1de2314c2068504912b14fc50b42c580460e4c1c882c5112921060cd84e51f5a08b233cc19b09ca43a2162c39307220a2419882c5142e14fc50642c58cf22e541628b908cf30e8c33c8c63206a316233cc63907460b1458f866102362102198c39117ea14fc5f342c589ca066c2a987390e7a44b43368671246a34f46bb923d173e0c5408d8d83058a18b41988697008219e244acba114322fdc5948c7b18ca4a04272819b0aa6225439c487b80460e4c1c886590ca616640e58f890ca60e4443d86590b32072c01183932146439a874c7f31ad1439e5fa8a17164e31e46318b9f03364a1c6bf9234a1470e4c1c8916b1cae1d9c0e690ed0de2428c1d18db515e5428e5bc923f160921ee1bc887aa06b066c9034f8994322fdc5948c7b25024802512d10d11f1222e25384510c42047e16f811e90f7194c1c88fcf02a219642cc81e90aee28941d78d6501823e248ed84a1011221ec253888a9faf43a420085229f9f054431f806d00de02ec29183af0c46047a766c52305bb3bfc16e86e4944b0544329823b05e639341b14699816e45cc51242d18722060c85b839305a247241d7921105ba44a41928ecd0d320ac2168c18302a20e4c32b864d23b64444898828302763b3434c801905a20ac27acc11b1821279e57889e702362df2794cb171412046c6094ef5960627dc08d8bbc839b27a40e64d9387221c32584c13b031d27e610f8227006527a64fc89e91431289631f91d5137d27a61d189e8930328944c0811b126d1aee58486bb12592c2608a81171611361e276813c8157122425480aa9317066c08a912f036d0676069819c8ac7073c6c3419d87120e1c0ce81fd0ac5240e5068a170a86240a461c98b1186045c08a8b469317262c488811b127d1fbe3f78b169a7b2c1491a8af2997b44b4589420b8416047a5cdce271b2245925c1cd91236d18061cf8601236d2c4e778822d164d2bf690882b095ef0e646b449f9873e0e644fb442583aa463a19dc62123a1008e2bc833b0c7e13d432c802302a2148c4fc84251c1127e62bc863f0cae19340848f589343267c2e789a0931326142e78988804715cc0118f1493d7173c65e48b5995e14ec64c481196ba27740ea8b228f1b44bc94346cf916a31fa35dc6bb13fa046448046bb823604544aa462b87320c6493787988a37072c6ae433b804613d41c9851b0d761e3419d85730d9e173c3158bcd15f63b1c5c192612196065440891b68c570e4c01186bb0f1a0cec28d85730d9e173c3158af70a762c02315c4f50c5627cc4f39261073e06548b288118ce21e04851462b89ea07543158bb916fa49c4930462b8a7618ac5c546cf976e27c457e8b85179618ae08d862a86771e3435d83930512145436788110b9e15cc3cc877b0efa1e04378867f0ce60cec5ae928d13b9204628a83930512364c53746cf8f1a1aec28d8393051213d428a926110221e643bd877d0f021bc4367867f0ce60cec5898ea516291e3635d851b072213d44f5878d13d2284c4fc85cf1022498450a49eb8d76146c1c8839309ea2c8c5798b050b9e20449308a6e8f1b1aec28d802309ea0e444f5926117360c4c3c685cf18c23f3c5f9478d8626184c3c68f2897372e642e78b9c93d71aec1c8802313d62e445bc811b062a2e6c31a915d173d27ae01183910c720c4c4088be7023645745fa4811832a0e8c91a86710f02453235dc39100461aec2b98ef48d77008c1c983910d76173c3098ce514aa2db45eb811b22761bc438883bb03aa15cc69a46bb8a360e441c9802309ea15cc4f59261032a1aec50489f713ca204452f46bb8d762ddc5a48d398a762d9235dc6bb1d0a304c5de86b319dd1aee08d86bb219634e469f862f22b91aee08d853b10922f8c44a86ba93d729bc69e8a5d18862f84676831303aa046c1cc8fd68a370e441c9851b004627ac62a8c9914422cec6028baf02360c4c1cc832f0de21c441dd81d50ae632ba4f5c3910726146c01189eb171e311c58c8a0b17ca0c4c7e7c11b07463ca619786ef174b069c8a649eb8726146c0118f2917462bd44f58b7b023635740ea857317493ca628d83931e52274c946857316613ca628a82891b272d9c3cc877d0f0219fc339833a96cf1bbc0d387989217303491f8a0286770c4c1d08d93115a0eec892832f05ff487406982bd164909e6908883906c5008e32c802307263f3a011d0e70af2196423284f523e20e4c1c8833b070635ec5b3845d0ae644640c281830046087c248848b05fe03b4158827901810cee87384f506761b04722433ba1ce44fc23485790cb213d41c9839108ba368c2b98f291c861064248833b03e600b437c80fd05fe242c054807b01660a1c7b9c25d0561242e1d681f3128641548a390351ee6) (ReplayFast.packedGroup 6 0xde1cf80371d760d6475c403782e6240a010c6590ca6166426b839302a2054c4348d8f0835000e31f800300de37da001c653072201b412091d3075e0e4c09b8003002e18fc16280230a2a0a240c381ef004215dc38689810186036c073836d0bf60c4431086ad21c6176c2f584a704d20a8c86c833111163a8401b80bb073a0e6c0558ec31d663b0475684a90d4902ae030816b15a602ac7c940bb9d7605ac7c5406d8c7e0e4432c86530b3215dc26e80bb13fe0ebc29182790c460db4141830100d902ee01185770c7e1964329859909ae3f5c26e8393048204dc0018017058a0e4405b80bb05ea08ec169852304f2188c1b6839724221d74179835305a23bcc1328ec11d6a3afc75b8eb30bca3b121a9ce5711850bce00b82c500460e4c4b442d3817602dc2bb863f0cb2194c2cc84d71fae137409b81950cae19344dc801f07fe37343c4807b098a0b4c46d82f30663244c0cd899c85e73bcc1798ec1148628842298a5c85a704dc1cf82d11d9e3bcc1a98ee902de3aea168c68710f6066c49b8a7713350b260b48eac84830904164839107261c3439942c98cb2194c2cc81870602260416f85fa8483194c1c882410e1a047c92141878c7e0e44291870d030d09061c983910e65000e31f83930722000c6fb8523030e1644399863f0006148c311839104f209041b683af05c20b4c90880230aee061c26b8fd7021637dc1c9813705923e6c7d48f971f463e642f28fa48593000c1c8863f0a46188c13c824106da0e5c6fb83931186395c44542798c7e148c77f8279075d090600185770c7e148c0c384dd06020a0c11d806d80da35b4120824f810a0ac20c3c6230722194c08f836d049e3bfa08fd1f7075d000e001806f8986438c6c340038cb2194c5848599144a18fc1c8800300de07bc8c2836d06222bca037c00316120e4432983010bf645a42618b090ca6438c2fd86590b3207a40af81cb144a008c8cb806f002e0b141c99111030e0b241cf83310182047c35682db03c646342818fe5205a1f3481142c9a07e40f42238ede800719643298b090b32072c5128023232e130c037801706920b141c9800303d20b448718fa1059247244af8f9f073e0cc2164cfa700de194c2fd84471d5e061c7ab836280070e4c1c881ef004204dc06191851d5e3e0c7cb8f9f02d60b241ce80029613008c8cb83930722195c326859109ba43946c389b9003e37341e183110e6601ec5798afd9f4211247574af3802e0b141c988c311162e0c71348db9dba236c70a8a2e944b08ec4c0c4c30722196432983af13fe1664127898093ff13747f149818ca6005c162802307260e446cc91db062215dc38683010bf63f8c35685db109a1c640f484a71b0e09a486c8969911622524a8c19b19a6046c5ac48f5877623d48b548b799aa046c5ad47e38a7e28ba198c7e3116e234c198882e8e670de4399483b90761f82405c39122922bf2399c80b064a1cca481c39f1aba0eec388870f0cfa069c8af8b5922c2278a44ac895122628bc2a18a5e912b22544ce898d1082250244ac1cf112a150c696833116ed22565a4920119a9222e1c9887f91b63b745178115169121ee0cd898090d304dc19e813285e7073c7798eb0802f005c43385d504e2213a00bc01706f20bca244c27b08a10f0e017801f02750bce32c865305e6166400b863f072612246c383c321ca37da3b4cc390b9e3102244c489182215044b044898a7e152c4aa42f3802e008c1c9876903d2036c073886924fa0e4c17986bb1d420e4438686530bf6096c80882b110f612242428c271fb504360a9810c90f72fe4601854312a521a62bb863f0cb213b46c383c321c6148a08fc39103de054406080230c7e09ec4458fd708ce2894265811f0c461ab4291411f8eba047a3b4c39103de0de400b433b9e520cca00bc0170c7e0e4c1c890b706760cf46c78b3f026645cc07d91d08677005c1628393026e0bcc35d833b1d721da42258fd28ed30e4c17986bb026e16447d781cf12aa14fc4b0433b872604dc01191970d763e74010833b00923a840d88fae8677196432990df0b310bce48089fd0a86281a13cc63f1d99008632c86570c9a038402f40178c7e0e4c1c886590cae19340a887690676005c39986230c420c94291880b0aee1c3416880c1031e465400f83fb07e6131424e82f304f2027c7b94017802e00840348b08901705440c6925b009604ea3b4c6590ca607a42cc80e524b51cce43489ff22510cee0a8863f067a363c6c38dfd0676166a162c64d07220b143b4873310f6195c1c980231b1e043c6c3833d065e1bbc33787550ede21fc44a8a1718f2224c4054895865e19bc3b786ef0e6a45ac50c8c7b0336154c2ff915c90ff2fdc8b58bf490f70c4418983150f522de2405cc91111e066c91e90eb0b3744c43d481330b3645ca399c73305891fd6693915c8f1b465447c476987260e444e88023163e2c140cd864d0cae0b145938b291b0e363c19e87330ed204cc07e913107060eb46d38af28ed3203c4058b29067a481c1d18af30a3e3dc43d447339b0e363c19e83930cb2194c1fc873322361fd2399cd870ed223e22cdc3f30a3d14162e78a6e8663066c08d878c858b008c1c98391058a0cc44b48c590a8631e2198c33112ce152c631433192060cc44a8854317e90cc6272819b0aa61ce48968b130a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe640878e1085e735ec087929504162f8a10ec2c50296008401182410cb21a6c2a3899b0cf60872162c021058a0b4e2a38960858b19646bd810f0042052c120869b17162f64622419f822a08720a5c0230722008463c802107220b1463184ed0cb211740108391190e175462985cf191a194c50b8bf50336223c44980230482101c0a583010bf6134c26d90dd08a209ec060414b9916167418a888d1122176c64886352192067c3bd877d0e921c0c92f8ffb0d1a16b491a84eb09d216cc10d814a85a3066c9058fff0ddd0b161c8802117ea285c0cd84ff0726453c65e87388507066c57b4279963e27440cd8b04848300841c986530046000c1c88b27162a278c5b181d516b2066c120426f8cb2402a120cb5916c609047fd87110e821dec1de858905ca13242fd85db0cc62dda120c39f16ed08768978bf0841744ec89e8af683bf212468c8f650aa5061e6bd8cdc806b379c28f4021806a061c18a8021004608b4377873503be45742ff920d1a4d077e01a8021030e0c54001854522ba18bc52341878006151461685d50b9e2ff40c38c30833b1e5c8f59220830f061c27680030a8a0024431803500420e4c32c86570c9a35ec22e8419082e0674865859b023a46548f6419da2ba18bc6174187800646920a2c4ed1af6147c47f83f308b902ae80885fa80df254c2ea895c806b000c1c9806f0726000c7af80350006008c1c9854516aa066c1c88b210156196432b864d09da35ec22e81451ff61d9c7528b5e828b207c004839707322bec09684ed0c7e147c2cd83f30c42082c47f40ab80060e4c05581218a8a24e2055c0ab006a000c0118393072200842a48b2116aa073c8b085e10e2a463c5b2403580060e4c2a289da804300d4001839300423d7a08ed1730066168c3d44113803209ba010c0350722000c0108f6881eb11342aa40bb873e23d201bca4d0a7628ba010c659021e02ec6bd80370042000c0118bb502a2151429f8ccd144e066c08980f50185044e32c810f1af6000c01b839f1ef903d60e583790319030e92083ba8177043c00186591af63c52055c393000601be2a28b0e806f196401b40218cb2008401bc10f000635ec8d2402180060e44010810f0cb235ec7b440358cb219ea010c399021e000c28a83930cb20a246bd87c9063218cc1cc80210e0635a444180f3219e1bc40b781af006a0d4433f87130772034c15d82ed0dd21bac33b85cb03be14ec4ea8121008a3a7a01ac1af02de03cc04086f100c6487439386ab0d4617243978f5f1d3e01140fe821d0a2204842d484e90bf900861cc83190c661bf4388834f06a20eec17f83b88007008c28a8393058a00840018399006e02ec037803501561c0c6b480c30c560e6405587031ad203cc3788e9f008a0c6407a801702de04843508dfb2362487207ac0ab0de23a7c38190cf0c66139428185fd0b76005c76888ac806b043c6c780bb0fc601bc3198399006a2b32073c4c108e5030e0d781988177043c6c783990a2a02ec5ac89e30cf22d1a05dc0bb19de046c52f40bb9186057c0cc8399063216143cc88ad1bf61dec06981c1243a1c0c8f18d690d8a25440ef403780420b1400183990632008c1c9803701760cbc37781a70eaa35a43cc928481772ddc5ac89e3033648d433887810f3100de01082c50006008c28a8393051200dc03740ab8ef6389a037c6330732190c3b387650e06069c6b48e2713ca066c5ad40378c660e6418c86d3065e1bbc37886fb0eaa1c447b58d6907760ee415e888301ea05a40698b250289000e1c982c50006008401b80bb015601ba05dcc45162a2d9c89d406f872600dc01086331cae01ba055c6330742388c3f7406f9c462c5a01bc2c500420e4c0878d8f1e5202f458a8f59140d00860048003058a008c1c98391004200dc0878d8f13cd00de162839300060e44011800900422bc45c58b81171a2274717806f0ece1bc48aa803680df45ac5c640378bb620c432987010aa211342db8b891b161142010c037073e02ac0378a7713ea2f1c0cd802122c901be1cf80ab0b0a043c6c7806e81572be44e69035160101be055811b00de2eec0d78b9a81570c541cf89ef0f7a1eec4fa89ed0c5a389c2a184e5022604743bd877d0f021a5c37887030e0219cc1968551231e44541f8819c80df046c5d9806d8336225a01bcbc913ee2c0c423803703360c5411686ef0dee1cd43aa85e1071235dc0db81bb04d2073c4a185530aaa139422685bd090a3a145f08baf067a363c6c38127094e105c4124037821e363c77a403586321bc4381832f1ad2043c0cd8d8f116d008638386710c0e1e047198552802f0e643e440038ca6008426e83070bf6176c32c800302a216640e5839302a621a46c78017058a008c0368903200e230a010c393000605440a988691b1e196428e8103002e0b1401186570c9a017c010806f006a1af401b88c30156152c16840ab873e2e6c055816f02e23b62055d207126d00de01b82d11f423e8c21e8eae80df0e4c0a8815310d2363c00b82c5004601b644a839302a2054c4348d8f111500d6001839302a2054c4348d8f002e0b141cf8353002e0b141cf81510cae1964326805f004215dc1c9815310d2040c035802305123a84036807b009a0c0400c803510160ac47e680c1106a0a0c16d8dcb0d1d01b60a8815310d2363c01b82d115f9) (ReplayFast.packedGroup 6 0xeba6b6c22900b20d1a6b4c623203e34f26b2c8db0dfa0d1a69ec31f11b60afc3894cc986fe1c4c6644ccd89e218aa664c727005a18aa661c12f1b1d32f60ac925d09e61a1247bc66b11ed32c61c882fd111d32767fe816b1e31324e5ae853b16852bf657e853b204931667498d30985f007410f922495d70e445759266930332c44c04bf1934e174c492427984f234f2521caa514852ef6311832121112a065e8853b177929fe5f88a7f0b9e2a025f8c5d30bae2f4a29bcc170a6e256a5e3c0db05652ece4f08da2974b363c5cdcb3f12252e467fc8317251200f2557c4ed0ade172c5574b8389da159c23d810913a129de53b8ad496f30ecc1f14b6795d60aba5afc5330a7e330a5a3c0b322dd26162a5853f130903fe07f8134964b02642504b2189f22bca204c31d025e10221e5c6a116250f061e083ca96272a543424b09872a2cda582cb0f073e2c8257eccdf0a5e332a579c63f23c92bae02982b289a7136c26980c095c702d40fa4ad3a25603fa45bcae30bb232d23d8c8b70f62330a4e1ca1b0bb2270a55ccab90bb2324a271c4e3245d25de2e8897695430c747898a9fa25644c2546c5d9153d29de2ec8ca8948f3f140ee4a43933e14ec4c24a278baa3272512c5650cb527fe04682b292a312ec4a849f9897e27824fac21108a127b626f86bf01d606b24f4c1eb24292786277856705ed2746313864709de18924dfc1e100650db61b2817f06d926e68b18cb4930340c466b496980a20ada46dc13111b5257e2b7895f0956117420b8a9492bf15bc27886a1152a106423b495189ba030249cc49d2356128249bc4d5018107860f084aa92270cf420f8d868bbf0c5410a85de913b2a8444e471f89de1c7a481cdb1233523fe322811c91b704a4019430983da0dd418481ac916f14dc2948984915b0c948ef471f8c4e191c788871e913b403c54f4373845240e2111c393063a488c1b98223068122566e18f0b20a5224e0f69230911f0e043df488d874645340cd91668027363c6c3810f0025222e1cb81cb249121ee0f5884690c70e448204013836e004c0dd473f871e1cfa2fec1eb0bf921260d38e26908f199c26b88318ada1662412c26924cd207e1d18ba4901715ac32287ec8fdf046c8ae47bf8cd61efa3f1c56d1ff11f3621083f521f50c3e18791368f7b0e044c147bb8d4212aa3d2c0b303e91e7605a81ee8f131e243ce848108fe3dd23ced0b9090e3dda3c4cf79217e120c85d40e381c601ea1a9c0dd0145002600483528663002419842c380120b0a105c00904150d3e004834e869b00241a642f380120bca0a2c00902890476004811c8efb00247974775801227e234cc0090d3101c600480708ee700249264559801215623b5c0090ed51d7600491e68eb300246d947498012486a3a0c0091e791ce600489be8e670024751472f80123f82393c0091f211c5600491a88e2700248bb44d180121342384c00922e51bf600490188dd700246ee46e980123702369c0091ac91b160048d6c8d4b00243ae46a380121dca17dc00905f5088e0048222818300240604033801200ca350c00921a11a5e0e781151c211a360ee868d01391a3e2b684d70b3242bc06d883303ba1a3600f910087130e5c1c4467787220f9a201c5670f5a100c152c009054918ae00490628bfb0e040d645e5825e368a2e5c4172471172607d81568b7b3d3c0ab45bb8cd20b122d9c6230d0916be2b288868b37159c6cf45898ca217ea2b0c399077515763338ff889fb188c1a1437da4d2400a181c59d1f0d01ae1c0927480d30e3c097837d22ae01a43d2830280d301a4035818e860704bc3ce8623095615bc1be8685071e13f216dc44f094e0b6c181455b85b2456a27ed015203a079c8b7875d1d5513ee69985d5195913ae5ff85d9151913a62ea85d7151113167fb8bfc896712cc66444c1898206cc0d88fb689833a840d78f60896727840da81af1e911256327865707cd10061458f6287e337c4637852718c50ef603e80831ea50e76312855d097e10021cdc19b0e550d662b5847686a7434422a434f9f6215821a6c8ff08bd0b0e3238625041713f427d8032807f032401f820a84e7126c6aa41ff89ba17ea0e3c1ff058609ca005c5af0966002a0e2c5a304fa132a0dfc1bf038a07040e49012837f0d340df81c71fd50d367298fdc85d70e4c175423183920d3424a82308663022438441cd839a27a450442f38b42168c47f42c58c4e1dd2120c35f001908be6fa91f0843b3784750420b81e606cc3ac41df82162d142ad84aa83bb12840ee849c83b7076c65985d915c1076e2eb8ee0830f2bac806414b842a4472011c27d0b464762010c5cf14b5000e32c82890a2a000c01082410296008c5258a0714b20c540c38a2d1af6043c11686ef0de21bec3aa871103be07640ed89110d3627d431e839915ee0d4491483b9034208bc59241df821e08b43788711149619641dd839913ea1a6c2a38910830f008401180030a72292a011c0030042008c0a58241043a30cc32c81df19ba082c0878186841734640cd820b045a2f3c37b85e122c2073c34d89a283bf34640cd84ff0236482c37786f70e6a17840ef421d8a72052c0ea8021004608746698c11033600840a58c110482225c677421d8296008401182410cb20b1410e82f285ff175465242f383aa0bcc0cd8bc71af6)) (q (ReplayFast.packedGroup 6 0x49e41ef47999ba601ec09883468ea719ac44945b996e616e471f8f1e8df71bec2a3852d13311bee4d1853519f91abe69e862a87570eac35746dd91b60d0a346c5cf17a9186e2e78d408b73382c21c8f1a8ac302fc1d944e5888e415a26cc3410686015c8784479a35a078a1dfc54b0a66264a183c54b135504868b28a4f0459005e00b812117a60c1c5ce85d517562f848b5876f0ce6199c26b884703960efc7859006860f005c090854517990a6e2998bb0832f48cc04e84d90b31048600b8121104e173c42381cb002e2e645eb861311e9048600b85450ea5025e14d83be802f025c23c86330242190c3b3876f0e0619cc00b8adf032e30da00bc09708f2005c09086330c861dbc3398765034e175c556866709ae225457640178c660484321876f0ce6025c23c801714a234c40ea83bb073230da00bc5d7138e2b6454881d5002d065e1cc90cf051e0ee2090c89d012f0484272830709ca0a2423c812102be15843cc868d0c66190c3b286fb0ece1c0c2dc8cdb18620c641cc8af7219e48a41a88883032e071c36e8529012d16e60ea87c9073214ec607456188f213942b0812118fe16e429d8c608b7331fc5b0852f18d9139623c8a6f0626158431985b90c8645743b2876f034e19cc30d87e909ca046c26b8667112a33b2272c61b14a228ac31986430ece29bc34483130b52497c29484e5146a15cc51f47e994de0c4c31985b90c861dbc339915d0d1a046c66d91450732303a346ca2b0a76292230dc6330c861d9c537831322ba043c344856f1af633ec34284e124be16a42998d028b7329bc1898633142a16e43f78c608b732fcc2b783130c66190c8ae8765021e069c6bd8c6d2282323a2b0c4790ac204843cc8e9b0b7214ec1838caa8b7311e42b081210f323a6c2ea853b060e34c22b0c4790ac218cc32187670de229bc731923f1d3515862dc86330ac2190c3b386f108f229bc89d810f0d120c4c6d1868509c218cc32187670e06398c92f85a9186e0a0c68e45b988f216e423c8545195516e62ea85451a611586739847988f2186c09085610d1a16e45b085cf0ba62aec29d8ad48b7318cc32187670de216e45b48abb247e3b5a2dcc6330c861d9c37884ed0ade12ac087913b1d4d158623c8633118a190c3b786730ac2211c0e583bb0b9e184a2b0c1210c3611e446286330c861d940d387670e0615845b087e90b9e184c3e48cf703aa30b469a85b9219d33de29d8a448fd3190c3b786730b9e1fa45148c0d084a33922b0c0030c66190c3b786730ece1c0c2b085cf251e0e6436887c9042a1a2440845618c66190c3b786730ece1bc4276856f0956043c89d85cf162220442b045b98b72370a347c6670ae61a3a462c6330c861d9c38185cf19122fbc46285b902852d862b78b60998713b491c468d8ada211c26b857303d21a348574479955a14fc09084790c3633dc6618e9888f318cc32187670de211e474c85d10b9e398491f8b32924b02240428dfc88f318cc321876719ee186c6c3892508f237ea6fececb056537ee0018b3719f30eb401e4cf78b9e1744654c545195124ce85e8192924b1bc46d1810f2276397a30dc121124a24cc30d89b292db211c9198df08c3725b40978da30c36199c347461b8d0a186c314839320f124ce4998aac993733942948d06926724940908933060f0dfc183861d11c52e9e2a2853319f126ce2e78b5e924b18cc49286430ece1c0c37885330b9e28c45a68c1922760e6457b81af0f91268603885fa92db173c4a5c5330a8a33da499c5cf0ba232a42978c9a860f18a41c982eb044a0c04471907902560adc183809e924b173c486c53318d51e66097837f05d5048609087990a96252a3ccc6330242152c4b686430eca069c3cc41218242152c48648278b9e2e9a3a9c5cf17950486090854b0ba6173c49241218242152c31989b3104e190c3b2876f034e19cc2e7897709ae199c44a89aa824304843a948278a9637f23a9c54b0a8a2682090c7fb0a9604843a988270a7e24ca413c6330c861d9c378882722751d4e71986330c861d9c189915d021e363c2e7875292eb14cc4ba47538de214cc6fd41218a961d4c090856f12ef173c4bb47b18b9e1ec24d9c5cf148504864d981209c67173c49d49b38c66190c3b386f12276043c6bd89908abb191c2b2855c92cf09a40a148bf917e48ac4b3430781660c1c8ad82ae8f331e644d94ad395a604d2582cb0516c938562e88bfe97230c045c84e118862099a6fec5cf12d5246e4b585d7123537ee5a68a3107ae264a5c8c2af056e10c4932490d8b9e25223fdc22506020e4c15b86670ad62cdc1d6803d17221fea42bc90d1c72215c63e4d3d8c4634f26fac647227107fe33381fe91df193447749e98cd627a26f8c4d721dd07de07481f6877b01fc1de483f89e2407a16bc2bd05ad1b5e41f84ca807300e436b404385ca010a124c375049137862b4921291df194c4774dcd9b9a45d2487c8030b9e21b2367c90f0b9e243471c88570d9d2436509890d03b229126eec0511c69373629f8545156d372e29f854b12cd370604d8dd8932f152c29989968fe302643f84a5d803e026c02c8e34936726cc52e8be1191e41ac62149f9885e00f223ac9e113f211d26d9c411081e25ca6d3c62309e613c437e83449b3f14fc2a5898c9b1710442078bf8802301f400840b7816e) (q (ReplayFast.packedGroup 6 0x38421a0c4fd047e0eb407683470c52100c138907909ae0d046648647007a005c2308d231dfa36bc177440389fa03b420185710f23076c29f8ab8880708fc07684fd0ae2106c1d68a750bae100c85843418ae20d1c52787a10682332411087878b4211b233cc629144916ce74290ed073e0e845be4571825e16ca1a3c2291bbd0d063228347068204ac31186190c421e1a27ec79f0452088411f84fd01da15c477e88450f2219e4393cc6108ca009c39348458ae21e7c114822101da1e44527846d0c3e18842d083430e4e1b04422887711f61f8444688d08f23076c2b8c79f0452088427e823f01da18a400b86450ae2293c23686210c2a16841a191b50e4e022404284510bde127a2b8c23f002e1e7c114822109fa0eb40768a750f22106c3228229044218a423689870d5a332423885710bee09743cc47918b421c9c129c79104a520d62eb8f010baa26f45448a79111a2aa23cfc341063e188430c861d0c4603b41a3812b024a08fc27e83ad106a3bf44f082851e1e1e7c63086788f3f106c052840d21023dec3cf90a6881b10342088cb293c304ac3c381da9077103c2088c96906b37342a2853f0fa3175c66b479f852237323cac017030d1e1e3148a4f05b513f611f83ad01da04bc92c834304420c8427e8efd0f16359441f81da88d720fc2b38cf722a611ac3c3478ba31220ea27ec0ed025e4964110823f002e0d0c31086190c3a188c31484fd16e60b6a3b8c5d715dd1c4e2eb838e8dbb07440e78c808d5f26a42c5c5d71251139630f89870d410dee4d181d512dd0b9e3d689e081db0b9c1bd807501da09743b840ed85ce0dec07680e5016a08fc83986bd0fde2cda173c2e7047e02bc0f783ad106a38740be80870152250c3ca878b0fa21e7a173c6dd047e162c1a3834304521c4c11086af05ce3b3c80284e511050b9e1a1832105ce2e1a2c5c6af118a1b545de823f0d5e23141d680ed09aa466c2c586290bed2ef670986af118a4652512c64714491abe11f80ed0ff61aba5c8c01710a11abe07686af0b6716cc1a146af81da15ac0948131177a1174357841f07e62e444d890e107552e46076856b02522ef422e86af047e18a45c88cbd0152221c00b8cda977b188c6664b91825203b42b5823f0c52361c357870b0152221c00b8bf28d5f105c357443d887a4162076c23f03e603b405780b706f620d470e89e1817215fa41ac17d010a021c4638943106a1e2a076c6dd01d926c679b89e081db3c540768347068613f411486230c320c8438983f321121bea076c131025203b45c882210dfa1a844d84b9181da04c41a086230e2626c62e58aac9107005c44140ed81da1b761128b9089f7443442d86ad017e27d2076c0ed1e29139601785a1026a0d0c30c846d07f62ef2076c9b104ba03b2233c54b0a8e13ea202c5ed089d0a062728ee681db26c411082290dba168411f81f319fa11b45b98467014a08842d0846d07f6119c11f802f04521a8420280b3061a0a0407685ef147d10161d680a912861012236d17d089d10162d084050f3211b426f4cfd805e055267bc02f0ace31fe238915293633c541a08347063e236c63f86210c32188c322862905b611b42bf4883910626c266dc9b10ba225ea647c2f9135131fe23889e098c311942b48df300652fce49485d912f52ec64c3834e95a3119c2534a8f8baa32ba491c9af19ce14f469b48fd8baa32fa440cad10bae347a1c7c91711fa2464491888d12550dee6e9807b00960d1a11fc37b20ca08fc1c7910b04ba0d1a39fca8f0a4510d672e8d3a8807103c2088aa6847f1cfc201837b086a0e3c5d8924b047e1efc31490790c7e0c7444084d9209922066c383f712251b9e3148d87025237dc1fb8880847f10d45d8863f080619ac11f83cd0dcd08fe5d884030cd60dec21a838f0c5222bc92d863f063a492c1c784d9047e0da25d8c38f06f6100c18587bf0cd60f9c3148597071e100c1bd866b07be39341d949939b0e0fcc489440386f602b420147ef8c96191c322803d07a2264a39fc30b078e1cfa201c4350fde0c7481d8f392496100c1bd838f0cd2419416290f3176119e6754867917bd1fbe20186691c1e1cfc2b0857e88070c2c21a84030fde492c12290268fdf0e3c334837b07ce0f7c1d9856105c21afc2fd4403871e19a41bd83df07ce443c21a87ef24963ce481d831d0c7e2d145d890f302a60d7c36184030afd2ec631f904c8fdf0e3c334837b07be0f9c44983b285cf0b9c90281548f331fbc3cc843d088e431a3f7d0c31e421104860416782ce1fba402c6a5076d059e0b3880502c22fca0b3c16302ce2ec25f9ce0d1d852ec67d9843d1f69059e0b681671f1a10f47c74b9da1562af42a08928973300bc210443586f610d23fbc0b503b91e6679184391e4910d621a8069071e1fdc3cc80e120c92dce6b6808b07ea1b723fbcb73086a0e3c39f830b078e2cda3f7ced30fde1fdc76a4b73886a01a437d4adf80b6107a36ec7130db91bee4c886fa89fb13f422f4ad98ade128a527c08b08ce3322524c16b1fe528fe265845101160a9207fc05901fd1b5602c8420886b10d480245978b2e1b5221ac38f086a3302272c4e520b5285684f8d0f0a4e33aa33cca5b19d6310433c8d28932712948e548c5805e007c09a47718ee20d1a449c0b303e1220e2e989288fdf111c21e90088fd3) (ReplayFast.packedGroup 6 0x34bc1bf85d701920e3a18fc00b06fe0c7c190c46917663c5218fc00b06fe38dc2a5871285cf21340ff42db9d2239ba165ce911a890aee27685cb11b6391215cd0f719450a6e2ea85d7152d0a3615289d0841b162424e41bf92de1b7450b417d82fa321a0c9c0171e5632320bec5d7154505762ea897c82b316cc27e85291df9044e3568719089d0426263858281db1a345ef40c993922a0c5518aef018b073c0cc40a586f6244203cc56f2081002e076815902fa19641c98113014a36bc03b8079001600fe26b90ef1d7a0772005c0ed072608fc0898a75075a106c106811308360294131825d02b201dc07683931b5e002c320823f14ea057c1d68329032e03142f780c9068a0c840ae81a5029e072c01f840d07e214fc3e4829a819319343148337024a28fc04482a5073a113a062c3ad11c50296076811302b205f40058641047e0eb41c98a7505ce135c3ca83930c9a18a40cb8799014a0b2c1148335135902963268629066e46d2005c0ed047e0eb41c9865302b205f4062811314ea057c052807704ba094413187951b5e106c0af83ad0652065c47185ef00160d140848193007f3dec84090a9207a3f5414b803e8017106c1d688e31b5e1454092817722162d1451f81bf01121b1415c81931ef6425c85490c1218a03240054193875a2a9a062c68f04e2135c41881e90aee1dac4d040a58ca6106c0528a47032e130c00b910d081a00c40158f7b1e420a1403887c5018a429c854868b05760a348fe417d81da0e4c11f8795047e03b41c98113032629d40be8159075a19343148197059608a419a89ad04ba291a165c629068a188c30c8621063e0c843cf898705b600cc231807700e2099c218909d0479064e11f80ed07261e54089823f01da05640c9910b02ee0e4c6d7833f14ea04ac19b817d08fa0eb43268629032e26b43d7897105950d4e2eb8dcc8597238c12885ef05962ed421d837c832708fc0768393022629d40ac812b066e0eb432686290f2a065c4d68a4682fb03b41c98aad096a03b40ac817d04ba0d14190807900ee0e4c11f811314ea106c1d6835282fb03b41c984b5047e044c53a841b02b20eb4329817d0326063c5238ae30f4a45647c2819709f717ac2fd44b581da044c11f8159075a0e4c092812b08360b9c03c8a75155a0d4e0cb88e309be02e405f84b50bce08443b942e781da0e4c089823f075a106c53a8a47155a065e35684fb00621e1a089c1590226065c1388558832f044c0ac812f047e065c173825d06890b9e1d686211ad2261c00b8efd0f15065e11f80ed02b204bc32c8ab902fb05f48c481888227056409780ed0cb2044c097847682b305641a9819701da0e4c17384d70dce36bc02787cc8dcf0d4c17384d704e208fc076839302b2065c42391d30f3a41d487d83f508420074114823d0dab01c413342e79e2a05660ac835301da196417382711571119e3e189aa85cf03b40ac865905ce2ae2089c11315710d4e0cb815901da19640898ab90835065e0cb823f01da0eb41c98f1514ea0d4c26b81e30d5a238a1a9ca7506a636bc1d6825d04c6119c7bd908121521a7614b8b9c88cf10344f0879086a729d41d68a470d5a130c88680310f0e083600b88e0814b0d4c34e80a50bf61e6400f885a832f0564076865908ed05660768159046a083453c80ed0ca60564106833707261964326823f00b2119c01886b909ae065c49a83aa88cf04a402c86290e2a119c32083f7083e09c4019446794ea0eb438586e7193a18542368b90841b05641068235918a1b52106c15900b203b432c864d0ca604a410680a700f602d41868b450bf6213411a857f0e2a171483d89b0841b08fc076839302b20cfc32c84670d721fdc2f785f904ce10c410684cb0f291fde1d586ad0fee438a233c2e70252016446d8715082e1e1c233888282b303b40ac88c5047e0eb41c988451d16465453a90b5216210e48594845847e03b45bf815923ea23141d6839314ea08fc19f83930cb2194c5c38017050a1c2c422879910b647bc2fd835316e5211626b84dd193a028c4224b8789f6291a5bfcf1502b304a45bf8d8702b203b411f8131075a0e4c3298b8f002e3bf45c3896d193a336a5c7cb7f01da1964329883b01da08fc32c83ad072629d422e8a4709e213ea5c3ce8b04c646f403d4b7f81da19645bec9590df52dce64e8845925226a44bd840f10892ae66d384aa955307bc2cc4a47948e2aa24d6c75f135a106a554d0c108863c82553c43b21650b2e86090c521023dec81e909720be019c1654a798cb2194c097883ba21620ea523c44908763c8a4f0c54b1b6526f64de83a307422f924decb7b073e2e3a4d6c4210c2a1e7a495c4692366291a47dc4e508a9238e47190c3087e4302471c43b088a431a470c40d216110f6773843d20ad2116853908105223dea41dce8b0b310ec605f83b08f87175c495479fa15a2b42393c5cf1a5115c661a8c8307322f4227ece5b17260e8c5bf8be888c326b46cb44038b3a16b21a3c1db0a7e0d0655c85d50bae2a9a076c34111c6187431480ed20f2100a175c8e1055d03b61a082eb01da0894471831f0c32188c1a384030e4e0c0418b8461107215f413381771f95118618b8269044a0d1c3e18cc924b2238c188823f0466176c7b48f7d21b23792206c83b081a338a201c341044a0c0418b82b707d6)))) (q (q (ReplayFast.packedGroup 6 0x107418e823f132204bc46c831706e6185c27991890316090c05b836c883b199c26b82710ab212f21b9cda7062d0b2e314813102520b2a01fc423023a0314660856d108e10740f48373013a00fa25ec4bd1551158e2fc8266897b0c341734423823a2ab220ec7b1198d0b8e17187fc85ab08fc1d7903684170b547439118823b047406280ed04160b4e122842284170b4c105811d0452088406280ed047e1074272847902520c5a23cc33707750dfe93f857c866b135c893847885a704741108229097a031407682d30846082c322833506fe0cfc59b8990897b03b4062811d05a61074211c2290442191418e823f0c5218fc5d8836906ca16840a980b70df91076105900486ff455c32c88fa841704741148221018a03b41bf820b018a0474076839d8452088411f8245073a0cfc0928a4f077611b405b8f40873b455c32c84350776053445683630c2a4614285876b0995082e06282f7023a08a411080ed04160dfe097836b89ca0c5a19ac41f05e21c543c342f7847e40dc8e3902684170474110822905ee082c1b583348417082c092811d045208841bf8a3f1bae02fc2c1436b9e8e10bc3c3420b823a08a4110820b05ee065c19ac25d0bde384a17bd12308461d243c342d3848a0472105c0c501da04741148245041628fc26586151159082e062811d045203b48ab82450cb208840448dd70a1602fc1b1814d0416160a08ec645018a0c74076862911b2079432c82f7066a0e7431f80ff026204a4112811d011202140458a3f0bde128207fc63f063a079446c862923ea0b6c169841d0bde47d431f86590c8a0dac04585c3069e03fc796441d8476114412584db0eb90e7619a82f7018a079432c8653063a03b446c823f073a04c4094833704fe0eec15282390426107461385f10bde11c61338daf094110761a8830d0bf22aa44c8436b8cb219142508d6100a21d7a19ac0c501da236418e864508e20cd409881290f52094c1524335818a11c431f82f703ca0c7407688d9047e47d446282d305b60cd41b585ef0bce08ec46283af1b320fa488688c5083a16e21b5c4512322092a19ac573066909fe46c812902620a9418e823f09de33dc46d8239042609fc1b54471818a03b446c839d025204c411f82f7066e0a9418e81e50cb21914238803104721b0c30b875686d70ebc1b54471818a03b446c839d025204c411f82f7066e0a940f2865909ca00cc70f846c88df3c0445b424b8ca6092a1ced00505ef03140f2865901da236418e823f0c520dcc097812505860e7417b8467886a0a941dd879f0472084c23384d71981119e2338c2708423582233c6590ca619142fd886b135a129221ac02b084247ca1ddc2a50f3e00ca1cec3730c8a0c7411f8629206e409c05b8239054a0d3a17bc0ed0c5208fc062831d11b2079432c8373025e0494161839d0062168c92982f7089d0e760768629047e031418e88d903ca19641b9812f024a0b4c51f82c305ef179c2c142d3897a142c8d782d306c50b0e11782a50586185c17b847108de00cc11c821304fe0ebc1b183e90da90dfe51f8089054a3fc401943518bf63a2c1334337816e261c0ab91da862f493c8ab42db863a0d9411f88d922920b6a183c4650b4a0b5217cc10115e5082e110820b18fe1bf2161c2c304723dfc10942db86d20b4e1f482668597196432682250b4a00cc312850723e50a368218aa8844b105c40a8ad9138a35820c9c7ad051905f657b8337219d03b61b880c48193135c71040c581da08fc06280c900160dfc4a187fb0a8216ca076c23f14ea0316064823f075a002c1bf862901da05f40c9822507260c0415b87fb0d7a0bbc83c80c5213233ba0ecc2db059503160ec82f9018a15045dd40c5818a1f9a0ecc9a917aa0314529419382fa064c3b88d48832705f40c98bd50bae2a0a0c9c19301da05f406289c90bae294a0c9c00b06fe1abc0bec0c90cce002c1bf823f002e19140be87fb0fc6152c4c2853f0fa505f6076800b06fe395c0be894f17ba27dc2b18ea482fb05f4233830720d6175c4e5417d92c6411450440ed8192002c1bf823f01da25bc0be87fb0a82318a0bec0ed047e05f2076c23f0192002c1bf80ed0ff6372a076c23f00160dfc2a5891a819308fc00580c9002e3bf41bf819301da34fc2c48269062e45fa076c23f0192005c21a8193047e002c06480171dfa0dfc1698351062e09a400b857703b20eec3888703028603b21a8c23f01921e52169c23f0192005c3b44193847e064c064c00b047e0dfc0648efd128615241c740c981920c5c134823f05a60d4469f8c33179e0e74640435185a6032418b8269001608fc1bf85710c3230d44d28bd10c660d4230cc23f00160dfc064831704d20b4c2b886190a9619021a8d0cf06321c14381867f0e220d440b483ba8c8318b44a39219219d1866005837f0a96256a2b8cc8317da2e5c316921902850b4e005854501920c5c134823f06fe15c42c482d3073a151c4a6439d8c720e748674589988a26d45f181d90db2433a2bbc911129a1cc42124571973e32445fa8639073a050a25ac5d518a50e76338926c871f15c47638efa86fb17541bdc5d715550d162eb8ada866f09a40ca8fee8193002c1bf80c903b60c7e18f83359e2a0c8679b8bb2863f20d471b40c980160dfc19080c8837f1b740df81d91495032611f800b063e) (ReplayFast.packedGroup 6 0x94e0058b34831f084423082530702084466082d302a20d1c45087a307d6441c0c742d384220e043348353072201ac2cd425384a60dd410882db0681094e1298211148608441a0926704d2175445a916b0ece1bc438182d284a7002c12942db914215dc93342538422324c78684fb0c290846108924b0c320b6c18b82f904a62d7a18bc9e908e61354190858284a70c2c18b83a9072e3c0418590d30bb63aac0ff8253126d0be60f5837505f2496c2e5807702750b6e108924b0c3218ac5d282da8c5708441a0861986160dd433587c724ce0e444c18753185e1ba48cf876b09aa226a30ac5d70baa29922cdc2fd0722228461783eb0fd10f8e2b5807b0d6a012c2cd42118422499c6588391061619ac30a85db0bde18641f18599072e15ac8698d9e8c3307b419846158616226c0ff84d50dd2164492445fd8956078422e82f1026517c62778cf68b9700bc59040798c4e01e2187c669061d170e32c88ee8ac7168456844df89e2172a18fc30515d50b4e2b1854305a62e8a108c2110bb6401c237421184220e5c72b846e84230c2c3348211063e0c2c26f856b0b8619a400585fb09aa160c5cd8d7a89bf0c2c334834104230e042fe81ad03ce17ec26f80bf1d0208442288aac8b870c8418586690b8617c42e186150ae6401230ac30b0cd217f42f8d16f0bf5170e05a830b0cd217ec0ff89ed07023c522c4c95d0a9230b22bbc7a31aea443c06d86e88ae331642b8854912ed15c62a489a68ac724144a9920b12e51566883853787664922286c627101513ee933826922d61d9c38185d515ea050c58344d98bae2aca268c53f19c912ee334904086830d042a1891c85730ae42eb902e82c7058c7f6447989721662105c051041511d66288a1d19561094600434d89da0d32239c56b0d360cfa238cb4b16162c7421289d688cf315c3b786730ece1c0c3788ccb167a288c0908c06886b139c91743bb98262d2466a8deb145d0e76120818e86ff0dd46ba437186160c5a1b5cbb31b463cc41fa847485b724842ec82da85eb151417a43698b0246cc465436593d22ecc95e435189da18fc0a88fca866f13b46bd81e1066d0d0e449910f0d7e13ea19fcd8f067a13b419bcb3f15e604ca19ac3770f7d0c5e0f58f3e85f307ac0a8818c85ef0ddc0d6817b1c010bd62998cfe85b7152c4ba42d785fa001a16ac66907220c14450926704f642f45bc42d39932050c5fc42cb8a8a29aa161c66b076e166415dc1ed0ed50a962a28b30846b29bc50e8bab07ae25e2112c545044908a632c82b6844b14cc5a5422183d21daa109c4bb03b900960fd82d70049082e17590ff01660a1a0f2c66b1449071e13e86d683170fdc098403f89a200fc3698830826b143456b81c682634414572412b8a924682094c54312b5049605982f505b22d9c15984990bf503fe29b85490a5e255a076c4e71fbd03166998a5303aa321a05bc055237500fe26890fa801703b431480c520360c74005803f016e03fc1108229024a0bdc062831d06e20d0c31f8245026904963268659153e10d41b440ff818a18fc18e837101da18a446c81e505b6193432c82390476082c16a8ad3118a11ca05bc0c5007e002c1b8901b01da0bdc16980fe807f00fc0c580c4807f002c0628371203603b43148645007e02dc19f9079073a0dfa05bc03f001603b411f80c520360c741b8862903ca196405b812502560b0c23340b78016031401f901b01da49fc2be823512d900fe322800b01da031418e8371203618a48ab88d90cb208a44d68335125615f2005c0c50016084c01f812903ca091406281e5044218fc076831d06e208fc1b280b7057504a6098812901da2d84062863f20360c741b886290c9a0b2c112802905f100fe1098131025203b40058b61018a18fc80d831d06e200fc314873b062d084e1dd800b818a002c0c5d01b0315002e062901b01da15bc18e8371047e0dac0948131025e002c19b8479054a00c41108239042618ac329847106a217e4146857c88e317bc2e285f108e10dae062837111b20884114836a88e701646ee42d585aa03121ddce4501d90da632c834f00660eec74383f91fd10c1e121830700f502be057807a84ff090c1b1400b801613bc3d6812f19ee04a437e827e826b002c18e82db06d20cfc26c40ed81da002c80d8134862f0a9423942f980160be47458316851b15ac14644738c8a1b0c312823909c9108e4518d48883b2fbc61681d514050f1e30f85a1083e11521b9c27d05d50db6671853d1a65062e01f8186826b00fc0ed411d899611442d08472807f00fc80d80c4813b08747dc403f823a031418e80ed047e108c01f8135013a00a401580b90b4a240c3d4409d96c215bc31f831d0c52062c0988129013a3a2c4e283170062105c16584a303ca206c2fc8245078e0d9218bc0330dfa08e42b1409d831604a4098856f0c7e0c7411f82f90062105c16584a503ca02741228307a30a0d9217cc63f063a08fc019862b0472194c08f8364831720fc18b4135807e108c08e80c501da062c17c87b902690be6314864b0cb22a8209ac63f063a18a409a915711b20c5c1b6864d0452206c1fb8fe6826b23148fa8235060e0be471a805102690db631f831d0c52455c18b864d103624e218bc62922ae23643268a9f0df9062e01f82f7018900fe211811d018a03b411f803f0ade)) (q (ReplayFast.packedGroup 6 0xdcc0a0856f0356211c0f681dd097e0bec1618be115da0c4c10c91e91a990b2e16581ab0bae3a7455f439d8bae2a121b9c1ab0bae29ca165c2110ada135c47b82ca85f32d242938b5285970b2c2eb891f1c96245c2a18a7a8597175c48a854314cd0a961c8866b21ae04f20d5c5cf00160a941658a6f06e6084417c916b0ece1c0c0d58689042a499c13481430a8a30c20d5c66907222f3429d8bb922060b145c481ab17890dce16589f305f229bc8b587670e061a2410a926704d2050c50242f9859645ac3b282f9103e29fa17cc5d70b9e2a42165c00b05960a9417c82110cd20e4432282c5054a45ac3b38703176a1a2410a926704d2050c8d242f9842219a41c88645058a3d7a165c5d7054a08448b587670de218b416582db0d120c4c89d85a924be043c270874f1b990b6e2a28a7c854b084426b92371d55094e0ea88f48423002c10842358f8e226c6ba87a30bce07b43a042118baa084403782150d122ea4037821523d20c545bd42118baa094c57a86330c861d9c3a5806f042a2cd42ce85ad080e1d9c3818411165608d42a6821084a7175415285d500de08541298ea50b3a173c53786150a1a2cac3b3874b082216b213dc6b924a90576226855080df002c0cf806f166605740cf806f196905760ae806f033e313c50d916b05362ffa0cfc00b00de067c13d815d06e60e7416d8a55083a260417c86310c861d9c378822d021e1c049078da31a4110760378d0685b701bc16d439da2d61d940d3839d05b60a6c17c439d946249ac501437398d614bc63e427b80de09ec61d819f22c601bc1b98a5516da341c18a863122ba190c08787671b461a1438187011a42138430f819b0aae0e342268269094d0dce0378c9a84f718b43218765034e067c13d8e2700de14cc60c427b80de05745098c6b16462fbc18a863122ba190c294810f0ece09ec62e42f9985a0b962978c1885b72d342978b5c85371d9c3b786f10e0619cc090427b8e021a146d184e1241a31d20cfc00b033e0a6c13d847500de174452882db1a6226e40ea80bb186d0b6e6c78d47021e31a461b429b84f601bc73e427b833e11d414d806f0ab20dcc1ce846f05b634d461d81d504f64804690854905f226aa13dc10f022a09ec4d542db800601bc0ae862d22d61d9c3b7867d0de21c0c3398121185a107445c82e5056e02340de82db0b1111be2ec8ad508de075405d84ea873b01bc1ce437380de05741b98bd71a6a29540ea86130f910dce037815d22d61d9c3b786f10e0619cc1b98121185a184c8a243738ede19cc3b3870313e2270c0018372853701bc0ae85591022067c14d8b108ab311d40ae864504122cda27dc003166d11d6037847508c113666d286c9222911d60cf847509b201bc0cf84d100de45ac3b3876f0de21c0c33981210a7e303226cc57300de2d5c5b68b75162111d603789dd073b270c0018a0314aa0e7c3168da50d921a021bdce4b17950dce3688a02853702ec5b6419f82ba01bc0cf829a85f3000c27685671b463cc488c81e1024e0dcc38a419f82ba01bc0cf854518f9082e63a888d1911067e0cf86270ad6082c001888685371744642420b82ba01bc546419f82ba01bc0cf420980060e520cfc53f18b9063e10591ba80df002c037815d0baa0be414d818f1e1a28841048567033d0d1e89a8ea4833f31546028caf194e07540cf852f240225f465082db821e09ee28f8de71b2908260ae85d5053631546028caf03aa0824653852f240219ec65042098baa301414d8cb9062a3c748ae406f8bae173c17c829b0baa063c0ae916b04f61d9c3b786f10e0619cc104847505b601bc32c8567068e0484625819b0602489c6bb43478a8a2ff2037d16b0ede19cc3b387010e061bc41a3806f024231a4625810f241e35ec624406f909e01ba1a3c7ad00de3c74634406fa2d61d9c33e862d17ca2ff40ea88b905ca01bc1a0c52f17f501be00182af056e09f40468145037a045403742db85b62c6217cc34105f217544f5434185f20a6c2ea8b3b0ad6189c26c83410c861d9c3b286f1180a0c5e18b822c868318c4443800319410be62ea815d22d61d9c3b786f10e0619cc17c85cf14de314450e812118010be62ea829b05f245ac3b786730eca069c3b387030de215ac313815d04120d0444380031c4e14cc5fd4341a2d61d9c37887650c5a2c645f28c69062f447408785a9245e138434242f98bae16d40ae827a8537002c14d42db96621094583429b8baa0a6c2e7853f19290a6e2ea829b0a7e326214dc5b505350b5608d83330b5639e214dc5d70baa057413d829b22d61d9c17486f105a62c1c5fc8d8b1cf50b4e8b588490ec90a6e6238b191b6a2f92104c5d705360824532427ba2d61dbc33987670de2282c4fd89d3222a463c6d2911d01a61b2a108cf31165d063e0ae800b031e1754108423596322bd44e98b0705062cba108cb3b175e31545108c050c660c4c1cc87c90d6606bc8ae420982422a220c7c15d0baa26f472b415d84220574654821102ba08d40c78209070215c211ac21102ba17642a28ad482bb084411a82d304120e04547854902b908d610882d304120dd41c0916b0ece063c378800b0baa173c11a418f842208241c083751142499c0c782d504f615646ca8990841322841f5926706161e8c6ba857704ce441c104839c85a715142ea821106f5) (q (ReplayFast.packedGroup 6 0x30cc36b89671a7d15de2e584ed1a6615bc0f084df11be23fc7fa45719c8a3552164cef3059205940b78ec885933bcc1648eb08ab73c8c21f8f248ab3006c5cc44c18d42117a0a4ce19098211040a443179d9e055c00d802f020e0c5c210455181f602a2275d12106110f9e48489288613194443c41dd8612150c0ee83750cd60ea418583e70cb244cc27541dd8a860dd40f6855103ba442c03d804f0036055c3728fab200907762a18309075207b4060855109aa0774263889a83bb0f341ba8267075207b40ee856b200907760ee827b200a11dc2fe85c90dc915462a181ed0aa10c262a1830906ea156403d801b02ae09441b145598a860c2c335837513060c242a8836304ce055c2abc02d003608aa2a8c23b0182131c26a8eaa8a8719a418583688a6f0e5c6ba45299a92108c1cd8c388983130480b84c11bf23e9a251c659055a128a1a7c70900660d3c8cc810c8a4b0e441e68501978e2d9a16ec55b0565071e16e81c6889b18fc22644fd8a4e339a086c325021913ae06084d5100913662b58144896715a42349152893f29545b6811b19c9122652d811b19d511d6673811b14b111c655e811b139111be26988b1093d0876750821d052e3f1a1fecb3f07f90e160428019011200a40438073100208ac2598fb91f2a08741c283cd1f7d119e4e481151251118e185866b061206b43b591fe837b066c5ac408d88c649ec10a82b7055e023413481bd1afe1d42231c6ef0dee1d542f08751037a09a44ff444d864a4782109c0b508c6084c4fa441d8b7a44ac0ab43bb967e20fa1cecadb125207444e4439981821dac74089f4871f163c33040238646008a19fc00b067d0dce2088b2a862f1d3c20f845e8587000c1618372861b467c88842fb885e1bfc25142f98b421e3217ac66709aa232a141c5670505077626980c111620772011c21f00450b6e8388d4e850713bc7aa427980ae08aa129c323230d093e3168e8c821b13e408642118ade1a6a02ec07700b907363d181e7063d017604d812d083201720e3c3af1dfd06ae044824e82fb0abc41c82668257096c6ba4129825604a460541598ade330c6bd8aaf05e6087c0e340ed8cd20e441b94037801600da038c4070b5900de10881ab01da05640be80370ade01c40e682790506075412986331c961a2418987c90c86043c2d483990ece497c61587031af6139c186425383aa2f245c6852f0336030c1299200850708442b782f513ed09e663d8ba114322fdc725819b021e14bc3598d7b09f907365e8838f149a30d40e68d1a80e3151403842538cf613f2038c1ab00e107360cd86b282fb1f74321876f0ce61d940d387670e0609e40e6817d16b62c5c4f28283160505f60be84252386094a0e6cb55071e2bec4ed9277161d00de076803715fa06ac17d8071871e395a01bc1ab01da01c40e682db150218cc72586431e524a043b783990d6600dc3398c2485b7000c0d582db05f20bee72b853b0b650be68b5876f0ce61d9c378862d2196457419682150b52136492f850118150b6e8b587670de206ac16d853b172e48fc50842db8b66395a0e6c0ed1ebd05f60e6914d139905660d58211002e11a45d982110356005c03880ed02fa0b0c7a886430ede19cc3b3870302b10b0e23485691be615e416184a101321ccc3b58488858717cc24484d282fb06ac076801704223d44321876f0ce61d9c38180710ad237cc1b9800302b30b0c0ac801705b62a04725817d1e510b6e6418c650a4a31c20acc1ab02b2395a161c1ab05f211c429385b316822c6c12989d481db084417d80710356005c3228667058a000c7a882ab09ae190c07682110356005c7a886430eca069c3b387030c8a199c162800305560b0c46685db1c5e0b6c299830d89fa308493b8a3885b714cc5e042c39ea2190c3b786730eca069c3b387030de2084426b866703560b0c16d88950a6633d216dc31717d50b0e16d8b9481db1dbc3398765034e1d9c3818f51058609e4076830d112a0a0c58b430d9606389c57842fb9ea20bea13cc27916510bee17d81ab0c8614fc299846685f7199c10881ab002e135c0388645000641e418085fb0bb6190c3b387030de216d41d6853f0b66434c73f8e5521b61b3488b42db97922e0409089ee85871dbc3398765034e2d6c57c8895163d0aae13884d70cce15b4234837309420264155876b0bf501c61088071061a15bc16185d714e60bd454242c3861a0b0c03885d70356190c3b78673073a1d9410882db1c961a24189810f0b520bea1ceca61136e298c78b8a6a861b01c41a942c38c5a18cc1ce4071858601c217dc5c109c21d3a161c2110356005c333839500f101c610882710356005c2eb8b9d108e088413884d70cce15b42fd830d03ba118c03841ab8016173c0d5821105860bec2b783bb14de2f847a28c430c861a247118767021e16a46bd909b1a22440c2738d2a87770bec31382c3042215bc1c884ba85f70b0c17d83bb035614fc67643bb84220b2c1c886690f8e0dcc0d58a810c6606ac32187670de20eec540923f006d0eee38186f1222e0eec10a882486e715a42348df50c1a38a42f4876b09a62c9217dc2c314de08440d58b491a720b2e3e384d711360aec2f4853681db273c4e689d913be275c18c80ec85870b2c1b982c3042215bc0d5839d05eb392c0878d7b05e90b0e165821109ae) (ReplayFast.packedGroup 6 0x9741318719221641b484390952096035c25682c10b0e07040088f671aaa11f42488247010642420f7c175211e1c94798857a82eb05940b8c43f212505960b2828f22dd05960b2908f21ca38ac71692390c2e188c2768f4c82cb05940b8816f02e705dc0534171892e3d9c0b8847d051e3fcc28b817308860bb20b9cff300be049c0c8825d04c641b484387970d22478c0d084fe82e3442c0b7c4431e0505966618f3121f1017e147815f02de412c0f8816f2096017c7818a4902e23f0c0ba828f02be03ec0f7823f10d1032e00581dd02b5017e02f909302be029c0b7904b019616540b284770096002c080416580be424c0af8e8b1f86002c2a588c28197017c849815f014e05bc8258e2b1c5a032c7e1804b00160594080c1370266040422e41658cb2165a065c16f2096059487a8ff280bf032c0af86bd019605bc82582771f8648cc02891071e06017c0af828f02e60a9c87982a503e1017e065816f20960a3c7158e2d04ae057c88392330936017a0b9ca491e05032e0b980cb211a057c1478a4905db024c781417382e6057c0b7904b02ae009c0ad828f001607740f7425782e23f0a0b9c15f051e05cc0aa870b00363f0c0b8807b1e0505ce0b982ed04ad09de0b88f0284af3f0c0b7904b02be0a3c7158e2d04ee07bc6c78f391186095c1ea806e85db11340b7904b02e6032c846815f051e01640f78133079a0c749414173819642340af828f0126032c846800b02de412c781826700b629240b8911b1f85032e7b380cb02be0a3c2438439088e423c781825d00f6098c836801f210e0a5c3cb885b0d2a425437682c105d905be2e6817302de3f0a0b9c1731e06057c02580fb0ba3002c09941b183622d1481045cd82d23fca2aec00b027514ae2259092851f0a3c8498445211a10fc84780b521c513fe0d2902089fb1124221908d0e32423a23ac5ef21290a3e072828f211a0e3e2248f02851f03940f0cf0321ca0736221908e836f47341ef40ed85ae36c2047cc3f1a9e17340478c8b01da073488e90cd0de21c440f081b71a6d07360478c8b073e0a3c3a887030e22078469b8705225a08b419481cd0ad611d2147c21501da09a41458ae70652073432c8e9701db023c645839f07721c44378822d01da0ca40e6856f08e907860478c8b084a29620e6c08f19160e7c5b78a590af21e040e6822d1aba1bbc37881d50eaa1c4469b8751222a06de14781b715cd073608784751af60e3a0dbc1b7011e322c61f839f1a9d06de0db81e119cd06de0db808f22d206dc0058b6f0cce30fc18085fb09ae001c59b8a590006342c0e68d2506d630fc0db800b16de0c040038a59166e000c68581cd1a4a13bc0478c8b11da07142f88b130d2e26ba0e6c19b09ce13fa0dbc667036e29640f08ce70ad630fc27e8b6f0aba3fe40e68d2489fb30fc52c85db09fa1bbc116810f1b461a1469284e1033613fe3f9923c89fb069c3318d4e83c329640058b6f187e13fc90586ef0eaa48f40cd8d250ae613f468541cda33207820dbc3010cce17ec26b80ec811f023c61f40ed839a32da047ca5901da34940478bdb111a353a076cdd1036e350447680ed10e50e261ba88ea839b17546a0408f8ba232dc04785d915cd023e61f800b16de0c542e88391060a023c1bb8335039a35d46a78269072e0e1c3828671225a1e04116826b08ea342c8818350811f30fc0058b6f062a174465b8a59135e045411686ef0dee1d542f0808f033634948818ce70a56342c2b98922811f0e2404745d1801606dc3228a59187e2dbc6e883910ba2349433482c519ce11d442045d19ba206dc47680ec836f186c6a5408f836e06ec0e5808f24922b9a2e6c00b16dd17064018037118516f677e80370c2516ce31e863517c5156e77e82498492156a231c00b14dd0e6625c80c0870b24ec2ea8930860718bc1818ea4843b175c48a409d843a0272167c01d059d0dc61b88443087e3bba1b8d06908963bb2124c44b0886431a11ac0330e1241ba117c30b045e09241d4837506e20e4411a8753126d0dc61ba822f04920ea433583990ea613740f686590b3108be117800b00520064013802b02660c2c3c9822b04e2261c20f806f0c3e3eac3f088770f360e12117c249072e0dd40058cb103d60dc41858029003208ac1848271045e01bc43b80730fc22344354882a86e307ac6588249075219ac1ba837106160c242cc895113e90dc6124830b03d60dd4184866b0752166426e875c849309241b883750016077404480270116055c8ed84a684930dd412485b308c509261ba815103d609240c845b3801600a41ba866b130600641158027067e1e6c09987a11f7a01bc039447188e229c22d6cda9045916ae16a8dbe85d3491c93542d585d21bc416a459b822a074490040af803202ba2c4c5910d7d15e6339866f0ce204822bbd27315051276005839480a7036c02940b780b602da201c5ed0cb50df61be8a768407080c005822a87af0e044754345885e06a4833849c83c3066c6f741598432002c58040fd9a660d1407e88df1a663fd4001856f09da07840058e45026612cc0ac40fd80162d8c2769239080e39146998127134615dc5258bcf07ae1bd42e68403042a086407e8ada8807100c69b40fd9c8a049c2768003134615dc5e7800b16c6292c1eb86ef0eaa03f491c86f91a66173c69d82f924c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2144af83ea828f002c1c140ff8346258407f895d03621d940d3896312c2175c48c81471c5e176c46641a3834625720d8c96322d625820d1c00b12c625848b58767020e240401b82d512aa11cc2a281588203040423b41938a8e150401c403fa3a61e7426b856d0b061bac554803f08d20b9a0b8c12d024e17c4384819281d313bc0b8406181d201820d0c37904a5067e0268306807700ec8d3412585c204920c6c4f70e7d032633380c882eb2a941b6417396fa3c520b8c02f08d505be08a8f4282c72d8c0b6816316b905b65b18b710eca069c5b28b0522bd059653585d716b9058e3a185d70b9e29ac5378669072201e47ae4159985a1314619803702b2256c8d285330ade1a6c60b41618046257a0acc54b1865055e0ee8c86810f021c541414f88fa067a0a3c5d512a5048e0058107927e24ec024c21d1282041c49780491cad041e01b894101f30dfc1cb8e5681af035c2a5868681e303c477681611da903c60b6816281bb296c5208453143d03664cd854119a5035e4888541145903568278f6d036a3f22066c109257a17ea063c0dd2379021e0ac8bd480cf137c4df4063955e0eea02fcc911a7e075452f4049873e24b2020c42b146d00e666e80390081011e0cd9234808b20946bb403999ba00e462d8cdf05a6302a01ccc0b19b2337431786430ece00e438186f10fa22adc18a911d042a499c1348387072e0dfa020c03719ad00e60058b40802b17240ab810708bd004631785b2800b00448468005071d00460028f030a560784002c039008a0fcc002904b051e013c03d817b1fe605940088fc301e201048488015212612a4041805f0e320974131909520da421c16080d71b6e37240e490852116130c3744045a11a03e400ac03921ca00e425b8005209600447e1805f211a140c00a8ff302f643d43b186bd06b215cc7b38907232606cc8104015a11a00148258e2b1c5a097483680151ece01246d787451b2617da00ac0111f8603c4031804121220fb4023808300ce011400a4067808242441f6848300223f0c281804700ce1054078805f042e048c02286a680cf1c6c022c6ed02e900e68478039000a412c02290f502dd01168478005209616440b84039a11e3fcc28b908f008242441f784af1fe600e406a842d008a1aac8eb845b0b3e16d422c854d0d6207e414780870662421403380c7211603348cb9020819b0ed42ed80412122153c1d3863d06963562063c4c725a1021e847804121220fbc2578039008a1aac8eb845b0b6e4252033c00520961c340b84045808242448478ff300720fbc25780c700223f0c07880670106017c0a381a108ae0d24810908b04ba41b4022808708b61ca428981fd0e464212043c28f010e1a9402080cc81ab00447e1804121220fbc257805f051e1c7439091d72212116c0a381a108ae0d24810908b010e1a94066c7230f95031e0e68f02807300e4849847d000a412c14780618b2245ba01cc47d00824244002904b090211fc7b390bd211900160e580412122001425784b1211e4254008828f09fa3c0c6ed885b0a3a007c0c6807a800b06c4002909509fa3c0c01c80cd2116070c0e580412122020c008828f00c24234053818d0e4a0cc4847908519c2019c2f186ed04ba098c836825f210d0186002909509fa3c0c02090910876423c06c8ddb1ece145428e81731fe500e606a80d3210e17d4849400580223f0c0a78f67036a031c002908d019a422c16681c30082424404181a31e0601842219217211e00e43928ff28347053c7b380111f86031c002908d019a422c16681c3039601048488083051e013c03d818d0e4a423c0339245245a09740f787a6829f001484681cb03463c0c0f8814e8347112c0a7c60b21250016020909100223f0c02f850308923c0c0a7800500ce423c0d180d91ecd068e24188ba829f01048488083019a422c0e182cd08923c0c0088fc30876423c06c8f67018e120c379924481b3072c00886bd0eb6053a066c0cd211a0e3c0088fc3019a423428180412122017c14781a3212a03643528f67010e120c45d80f32041068e0088fc3019a4234023828f036212e437490850396010484882c703461a8c0438085204202447b387830906391a0d1c041212242142df908d00223f0c843825d20da07f46d686db0dc63d9c0d18dc508fa0faa066c1b1019a3c0c14784b90dd2421412e826320da421c23a80d30082372484840cd851e06c425c86e9210a0104848808300223f0c02f80cd088613f4847909507ca1c94163851523163fca0f8c011088a10fc35e908d211e1c940c640f9888a424a020c0411e061ab40e640418d5a004407c908d008206c20f7d06d052e421c2fc81b1a12607bc6f381f1212505ce0088fc3243a1aac916848507b103e621d908e80830fd402780f8802300440b98fd9211d00460b9908f0082423400884450892424c781804b001604ec2b58d8708ba13c42674173808210ec84640419bce423c12390930c163d9c008858500be110c7818173221609741318ff3209641b484381c100820a5c0d88760848f379c0f8c43f211d05d62fc85ef210e42541609220802307c4849801102ea12e4005908d0876423c1e1910c83e305d40f7c445211905d60ba8059002215720bac0110ab1059628a8432802305948498175211e07bc7f98063051e1114225908d1e06) (ReplayFast.packedGroup 6 0xd8a06ec30b00b6013c00f801b0d7a094412e86690bde468c741878925a206b41b181cb0abe02de03781ee80b702bc86f807b016a03840d692d10e5d015e79984690d8101566c380030ad6189c2b988871df205fa010c02100aa3cd40bf802100ae015402d870d221607cc0c183aa80ab008402b8055006a361c8ac81f303063cc405b803701ba1e2465440b79a5e23f443084b501d6066202bc05700aa000c18091f880af008401a80030c4e015c05b8509025e05140a4417f806a37ea0a4c88703b105160018887002d04be0108f3307f23cd428480350006189c0978017080a410205bc057004200d46c38145016e04be06280eb8baa03a650f8c5303aa32b205bc4ed08ba192c798812f006a000c313801700de02dc492825d152a064433a8521064d037625f857e80af008402b905b01ba10fc82c40dda0b6016c222905680b70fcc799405780aa0084001805b20b2264c3a680eb01ca0adc77380570dc2112482b405b8042000c02d8e0309f5016e02d80e522dd016e213862700b6142421e405b9c0617da010cd8f1b46444c8b784ed0956365424786b905e2015401a800322e207d42bf91bf0986008447c844f002e46ec12d80dc8043368c6c7857f098600d41d891bf222607d46ca82f122e245bc27684ab091e01540aa8021083e016c027806f0ab500861fc844f002e03740bf801706e2052401080c481bb024406e8a1f1496133485f405580aa43fc0748d871e62444a074c03521fe41cc05a800307a22cdc190911280ab0fac04280350316051c6ca80e901b61ae4305805520e600cc1f9824904b601bc77e418b9b1e0fac01a818b126636520c5c3eb03e6062c0a28281087a037c3a6418b87d6021417886b90c16015401983f307550516052803710ad03a62b88d9481cf0c1428087a2818f06f458a40b78062168c13e80e680a74b4416b4035818e00d405b808b0c7e13b4313805301d21ea4098818b07fe361c0a2825d03e61b3c21e414584b600d2074c63f04b6067c0564053818e08fc23980530c920dd41c486930159014e0638035016e022c31f84ed0c4e1ea40c5921f006a022c00184ed08aa2074328838906ea0bf402981b6818f02dc28f84c30c4e1a6c886864b113100d601a80e9018e054405b863f000613b43138d9508ba04b432587cf05d606341078a94806b00d406340e98422031e00180b701d2022c2768301055e0adc35e80c70c9602b422a83751e4e00f48b680ec818f18fc27686270f52083c2d2801f07ee20fc22a809f0ca2037c06340e981d202dc0a287a90f1a02dc0a280e90c7e189c0c6414581d20514276864b08b9051631f84ed1bd103a60fc808b1e6203a40fe856f14b903a60a985d0816f02dc07483230116000c0a281bf02a2330c1bc925b0362063c0ff825505b906fe0a2831d064a0c8c0458133067206fc0fec06f03b105166ca80b7864a02dc19187150c4218fc5c181fd016e0c8c1928145010a00cc20b9113013d07f605b8323064a0514042803307e6147c20b831d1749051618e84730646022c00191bb063a0c940a2861d0c7e13b431389250eea0c041f982b30a463eec1aa825d168e0eaa0a2c00309da15bc03391bb1c0a217205bc3230116000c05b40e981160c8c0748145037f000c276809b057e015c8dd4145803e006400180b7069a365419c818e81d31874001862701d222bc0df81450c3a000c07482c501161e94571915b0dd614020dfc61d000603a4162808b06ea143c1a8889322b614944c141459c9e1874001843701d3164c00180e90e1221741ed918881d319a43288323005605140f9408b801606fc191832501d207f410e808b00660fec28f8132843b002c0df862106460c9407481fd09da129c0448033043a0fcc8e28132843b06fc31084a70112113c074863f1b0e08740b891be843b002c0df832501d207f409941ff84b209fa0fec0e900a207f2074c0e903fe01546ca40e78996039c25341ff81d207f60018dd883df07bc50f40e9837e18844c381bf064613040df8323064a00cc6c7862101d21c548df844e837f06fc32287a90b42168c005863f0006189c6ca81fd02a607fc3e7803300aa37620ffc645124a1d620fec64505f21ea20dfc63f001619143d485a30b42172c180800309da189c42e8a9510ba191459f877d12d204ca052c1bf014907e600581370a120cda0fbccd3133614f468c41e18d260c220e4c46714e106ce23b804f0f75012e23b804b0201036e0d982f0807f0e4432c80030ca619347fc879d007e0ff411b403f8ca60e440f9800301b609c401f40db8722194c06d81f3000607240f041f183e234120e4c0db0bde07220f8c5291a3d0726329864d039219647fc844f0c3e17f20f7c97b167232944c58c0283c32ecc14641cda216038415f807a81b7072406d85c5053e022c1c891d30f3a07cc0ff80c081b707340f0839106020ac432980db0cb22aa40f941e1872207cc3d9825b0b220eaa0e6c39103ed0726329839103e619642c884bc838707840e681c3039227a495e83651c860daa0e4c533039231b4688916b0eca069c7138c1c8393070c0f085330b9e174c6358ac31462341c0e4916b169a0a6c60c41e1936628520e6c54519f6173c79d41c9825e01a4911801683870efc2e78996836b44740ac41afa47a06bc11641b3805a009c4af85588363)) (q (ReplayFast.packedGroup 6 0x152c6964081810234b4469853f0a8a14cc66a8d1b19ea068426c4081806e34b2021c29500860a4483b407f801e36e203ec54119c501a64288c8f135201a44b7866900fa189c2b788630b1501f678a806912de323c4d4822f0596162a034c851136a03fc32280691336002c08383b5073e24440cd8865112e232439583e7014a230c27d899880d326d407f86af0016041c1da807d11863574052806910a101f6428800b020e24442bc8781076a01a4052926b03322664045894c80d30aac6474067828e482407b401d803a019c3b3808280cf01a438183290e6e019c3f585d70151019e19487030152019c04887030e6e007401b808b0a662162033c70300fa214c39b806680d3002c034407d801601f4034c70300d201fc04088071b3620b2048c0950b9e02743b38090813b002c381809c812b02443b38703001602a2048c083003901a600e806901073a943ec406980d21d9c041800b0e06024488180a90e06007404a803681231c0c33e80a30122214c39b88128123007401b87030cfa01fc040807d100e1edc04885d707160ddc29b87e480fb1c0c33e807f00fa1cdc05340a380fe01f441088ab1b061f52041c7670016028c3b387030016020c05487030b9e0272041c7670e061c0400580b7042a1bc403f80830c8a035405480cb166e02bc2aa885e81ab007401b883d1d3e208205bc703003a028c05485cf013a00dc33480d481531e1441040a38e021c0c03f8083014602dc39b80a881ab0074065807900dd032e3818391012b175c04a40b78e021c0c4298737014502be00e87670e061cdc0b1867d00fe01f404087b703720e341c581d106220e5c0838f810a5e205a054cd6b10bd028e03f80830145029e6c187c08147204c6b58818813b29bc39b886e812b01fc04087eb0e6e1f9481d836f24963ce41018b45205101a6005801d0fb20d1c0344093a2a24452034c80d0e6e212a033c00b1025012e005816c803b1f7c00e8891009623746b886b70eaa01a443a404b91ca012c03388b30c4e007404988cf0b5e002c1ca8093119e2394155809480cf1f7c00580671051024e33387df00fe01f42a68da10e7a19b40dd81b9021e072c04e88b31b06024a04ed21506b21a1430590dd02160ef2048c07f00fa360c0dd8117020d0076472801d0097173c478401d803a012c1c8850d1166024438388750722012c335807f00fa020439b838b071a20a41cb83190c52210c0f2836f11123ce44b883df05520a747a540918fbe012c335807f010601f42f086071b0635ac4148679119d012e049808300fe0244467804b116635ac39e866d00fa360c3ef40698e6e024a025c091013a1eac0348829119e01fc04185550e7a19c4025409d8016237404888cf10521f7c2cd8874812302443ef40958baa227a048c0910127002c41440918122007600e87fe8123019c88188b280cf01fc03e8d830d6e1d54025c73710e900762eb88e4802b216c0b3400d86160054025822f003a135426b84dd001a35d4374831e803b1e3c33485fb057606b48bd86a4801b0054025822f02be0c2c33485ef09aa135c26e800d04ba018403d801d00de295c05181ad0a1604741f185c1013a3b8a006c30b002a012c0cb85ef09aa135c006826704f619d2006c22f0862132c2d1800d0b1206b2025c15f0096019c78a8075866e1bea033c30b0612443c78a85670afd012e0af830b1e2a012c0eb917b09d5012e0af80151e2a0c2c02580af0cd2218c0cb80750f1e12ac2fe8091059e1544033407582be13b47e086750a0e3b3a025c1e100ea024c025407581c245ec0d6405b9af61bea00ac15f00b601d404a80a9014e005404a830b0cd239141a1401582be0c5c00a8ece814f02a40af805b00ea0254053815f08e60c5c1ac40a982be016c03a809501523c542a5900501ae3b3c2b9810301b23e740cd87688153057c48740a782be016c03a8095014e189c2e08db8814f1e3c0af805b00ea02540538ecf015a032c0aa8d8f225613e408285590c4a148433a40a78f1e057c02d8075012a0c2c334910f11263b3c3fe83430bd60c3a04ac0ad012a029c1e280a8815f189c78a40918122029a054c30b0cd20b3c09b87e9233e0b140738278814f0c2c334901d1aea0b3c13c8267047a02fc16f889304962bfc2c440958616029c04a901d03ae170c71e833703b9029e3138136812b0f14056830b079e19a42cb81370bf621342754091815a0f3a03ac05b061619a40af849511d606b403a82cf04f2099c12080a880eb02b40af88c700ea0d7c1ae836104ce10741268519026101d60aa802d0036215404a405b8616057c12e86bd1142016c03a80dd1b1a0c240d683972306029c03780af01d6035404880b7233a065454984671191029e05380eba2f6295a053c6bd01d6029c02784a104de0fd471d40eb8d7a03aa06ec15f0d7a038404980dd223e03ae6f8817281bb09740af86bd1142038403d801d050a024c885830b00de02bc05b8a7115622b84233840f1fa102de14a809d022a4602057ca5b139209b4503407582be016c12e80b5012601d40e580bf0d7a02bc185846f0cd21a4c26a8e810aea02da03ac30b0ac206b202dc30b00b601d406e84c701d502de3c480b681d70c2c33480bf015e0e642fd40dd84ba1af4450830b00b600741428075015e094406e80eb01830ea406040eb85c6) (q (ReplayFast.packedGroup 6 0x302454580350a5e3052041c00b010627645ac81d501760202041c0831482075468f808105d235742ea8cf3021e046c6528e4519a5020e169808080ff012400e803717850126024807f01062b242eb8d1480ff020c775808300fe08bc7824083811a020407c807e8093020c024807f011a020472b83971aea0ddc4c7408380920234041852f1581020e024808d0bae14bc678404981060ae4048808300920234040856f0146175c04e8c22814702340408a8b013b19ec63440918106023429d809c81070004024807f01220234040862d072200d43e38083042a19a4182904100de1fc4450849b0926126410685e706ea030480e4049801601fc0468b570bae29a406a8765034e02043168375001a051402440918016024453785cf16ad024603f8091006a028a048c585011a02442e7808d18460c54053408d80fe002c4408391011a0c1419a80b700d1023668f8881072219a404685cf0baa34a4652807903ed0236440807f00162d645208c29060a0e441bb8d750f460e5c0e5808d19a602c61a8857c811b046c0464095a1ae1a1203fc0b100fe347c04a80e11a31025681985d5194a0b2c393407f816201fc01b8bc3147a333c1898094816301fc058803717860204344916b019e08543b392670e0609a405e40cf95960204344916b0ece0a4c38180bd8286308a058cd1f20661c9c1c8866900f20bfa03fc00b16b200dc5ab4059a2c627ac65a401d869200dc02c806f042a00740058689164501860e2839480b30d2400e8037121a000400e8349006e002c50980170c8a08245f7907918fa14ec02c80d9005a13b4259820a80b3221429d854901b22abc4b5401d8c66002c56680bd069200dc5b68a550c661bc43818613187606bc8fd400f83e2294a000c059001e00040b986271cea394416080b11ce20074735843b1cd2097420d8e1708fa06740c5401d800202c473880e500c2007425b8e6904ba06a40b98e511c2e0004128800503f6057c007860d0c22195c3138515225205fc03f8dcf030208c424a8e650dd2132c1578e41002e0a2c5708411157902c621f84451cd6007473440618002195432786271e2a401428a883b00fd003e007805984ca0002028c2bd03390076000862712fd003e2f78e71001e10fc735400f8e3211147344001801e1d6c000400f80a2003c221844b0332135c74a40019b56003c224862700a2016426b841b1baa164470381c1031a17bc74782c102d6033c26186090a2a15cc7eb8e890962000400e8e31048a386a02cc1730c9e0182028c00f088605cc304864f0c4e183c66080590a460144030c5fb0e321c5a028c6090c4e3304307800f0886016429184611e2a0144030874d0322037c2eb81ad1b99014600786090c4e3304307844300b2148c25c8197089201448718dba80a3003c2218059089217bc30486271982183c291851508c218a40c98f1502e6175c6e680510f6a24f46ea8e8f1cd20b040c181ad1c0e123409d8e8880b3065c3138f15198214746de81791cd5003e0cf800f1ab604e402c84d7032e355c0bc8d7280b3003c6ad8627083635e421d875b1af9003e09f80591af210ec6be8dab02e635bc0cf813f0bde362416084b90c12145400785910ae6135c6b18fd701a605a46c084b10162389407791711abd003e0078d5702e635bc0cf813f00b235e42f78d89058235cc31386291e2a064c2308039030610346b185d71b9a01440d6848d1b0204ee09d84b101de02c20d6c1730cae47e2028c1730cae01444534059833e1824313860f0836135c66081970a4601646ab419f82e6193c2fd8d85087e11146be87191af106663138bac827305cc6b786570c4e18a40cc8515001e355c07d81391b8e354c15b869d1acd06663139004832f189c00785151981063e160819c831b05cc6b784491cb1062e73484971b3905ce131817282ff145431383e900fd05ce1308d730bf2112c738405980b21b7a0b3c0350385052690a8221119905161bb8d75072e198209ec573058504c648589e6825f058c3a88158807314fc01c412b996201a208ecc3904322c52021c295008610047b74117906e04f2088c9851c6e363c1df410b806e01bc10a8689104e2f4a082d10f0da604ac45040f78c76138a075c1b502c5039e06a87670de2445c073853b02c5039e88e833a81c3151429c8cd281bb340407080dd132a023c06a87670de2002c5a78c1b045a045451940dd81c2023c06a876700162d3c51982d5198a289c0478ba701ba230433384d70b9e233490a82211a11038601b808e81bb2b142eb8d0081b33da462f8c6300162c6c06c91e9062a2f9a06ccc6318ba00dc62e800b1636085c10d8a9918be318c317859d10fa0d2406a87670eda1bc42ee85d5188e23342ed8a0d17ce319486983030b6204441d28429007500e62a2803881ab190c317863122d63434321862f22d603546a140d79b0e09ec03740d58c8618bc8b5853f0bae33a401a8ae8819707ac1bb887b24b601bc121804d204e44a4102822a8077032c150401d803a00ea058c01d0161000600e80008197007428840b786ea003205ac0b522f21fba057cd4914a6223461c40a9881e0dca053cccf012a28f2051cacf1596174c68e409d956a175c667409582361fd2048cd170a763342041c6430ece1bc488e8a011812046c1998d27238102066908081133a) (ReplayFast.packedGroup 6 0x1d940d3882f1012389c40740cf806e033c05740e58eee0352067c39105fa21741ba800b0cd2407400683a90246134c0358eab0ed61412057c0af006e173c00585d7019e03942a2816481cb02bc01b85cf0bae033c6e6803701aa1d9c37880e500de052c27440e581ca15bc05780370b9e175c067800b00e9039605780370cd2173c2eb80cf0616035e1088368819f002c1ba800d01aa1d9c378822f14de2a44493911d042a21ec03740c58c6210d2057c545006e03543b780af00160e54062856d019e028c5b440cf8b9e175c051889d138e2bb42bc8a90818b002c2ea803700de085406a87670de2175c92b8614815f175c4e08a9d02b200dc06a876f0ce61d9c38186f1001605940908adc80db12946d785b88027005c00981eb06f207a40a8863f038e148c261806d222208ec7f1406d83d616342c9800b041236c404640138072005c0a8863f006a13b47e585e50e3e0844037400f815e003c64380cf002607ac658806c815f30e4067800f190e34cc0578069018a294c2cd80ef0091031606780af00d230e452980e503b502be057800f0a86321a057c0c517aa02bc0248a53187235241d18639019e035c6d1810f01c1035e0678c391a92338c08d80e0818b0314230863f11ce368c108817106d503161a88049019e30e467182d114a5024e1c8807c801f003c067406d908e076a007cc39001e01241da8d490126294c062806c812730e40078049076a352452980d703362b84049829910c9042e12d800c801f0ed46a48c390846003c682863714a6002c5b580d18af249b2007cc391a92003c57080d10ae634ca068ca53084a1c4438785d90e06174c0d38cb301a23512007cd491872033c1da800f1aba15cc062407d8cd20232007c3b514a6043c08d8ce300fa34cc02a8da3001d03e6722802080fb294c08d8ce3021e368c52981d5009230e40cd88971a91004e4d48a5300fa03e461c8049022a08b40cd92010dde1bdc0e787350bc2321c00991431a0903e64d48a53022a0ca44738d49187208b437786f1103e1c445ea928b0ae6055a03ec07d1351039618a8115065e1bdc2f08d330b3607440b78049032a039427a92611a92061c6ae8c8701df440c0ba40e59a6614c468240e1845a1a0c37740dd8176061a06bc04914a607c4643839f00aa338c0cd80cf01a7046c46440d189ea49840ca86008127024c8b240cf80162daa066c56d0139030673b859880cf002c58e8c6f18e2019c6348be880cf31ac033859d01b9019e1f8810f18de093c0058b1d002e03543b380670656497c27086850d3d019e637800b163a005c06a87670de244745f440018002019a05fc001080502f6000834e8177000425d40b780020f02053c00120f1028e0008886813b00043f6409580024352048c0010bed0236000865a81071aec4fe8119139d02065a2828280ff2d4408a8a3680af2d245178deb1825011e2b48048802f00dc023801d008e002c02b8001002e15142998bcb177e15ac104888680af011c00e853f176d011e023807f006e152c0888949021e392a029c0bf0425011e029808109de00dc023807f0a8a137c7988da3021e015c0e1857306f5014e0298081807221ec0234053808e21ec023856f00fe014c6bd810f009200dc2a281591a6a2914928819b1191014e01b894a808f08fc023807f006e01bc10a827b00a614cc29f808101062efc6c38bb6810730f474f4081847e011c037824d006e13444898d0680a7011c2a2837c808f01fc01b804700a601bc10a85450d122f2a029c037008e38dc0238039070200042b783910cd235d482082c50ac2014a023c66b072201fc01b823f008e2f5c18986330d12457410a810f093e0254037404780020204335839100fe00dc11f80830216435c0f28049011a45ac72587670de21c0c023810f0d0a04c2046c00100fe0204041839102160794024856d0fda466401b8b8503360342041c03713e245ac3b281a7114a280a040c3910a1a00dc182888f130901fe01b823f00fe152c2a285330a7e041c0b18b4d168621ec06b407f847e0c2c1c8854b0a8a041c4478162809301fc024888080ff020c333800100fe0124041800b16b2234461483151a3e173c2ea8d29194a191483c800319e60004047863b0c8a41e400184d70b3a233421585db0442171c90a8f0680ff012404680688093027403f80a30092035404080a70536308c06a80910ecd029e03f804901020b4c500404981aa1d9c051809d0092283c06c82d518e9028e0058b570016012458f8081006e03543b281a71c4e2c3204ec00b0106027401b80d50ece028c0378215205601c6378874b1c920cb4087860300e20d62051c0a3013a00dc02480d50bae1dbc339808315162fac33384d700aa48540e58de30199028e04180a3013a00dc06a87670de208b4087911d062a1d9469386850b9e1384917859d0092020463b876f0ce61d9c381918f222a3b4487e40a38106002c0248b1f108e072c04080bb161902760058b57147a01fc06a876f009231d4611857901010186423822100c1023604680490a9631e40e7809d022a30a46ae8080813b002c2a58b5881230b54604408d8a962902041c049010631cc63c853b01b231d403f85d7153600d42968c66810702040418d191476002c0b1807f01aa0a6c0ac4083811a020c614408d810601fc611853b0bae)))) (q (q (ReplayFast.packedGroup 6 0x10e00483be8047007400b80350046087c017c01d001214cc45e895e8047007400b803500120efc017801d09be005c01a80090a66070c4a588bd00460f2a019c01d09be005c2b7800b23e648e423b81010c2e13cc1bc823502ee19d2017c01d002e00d4004805d077d00a62778048803300a4024801d09de0064019801701aa1d9c3818375001619a4185800d008611940178de124c210640ca810306d21ce410881a3072e48f4083402f802e00bc021800b06ea003418586690066007400480d717e1010e0058017003200cc017801d00de2ab412685571e22368c47f80808053005c2a68033003a02c40048e368033005c1ba802f0016002401480890032021411587f90616010a019c017045e0074005803313d200e4022836b0b0602e40ee4045802e007401989e90072002c13881dc80730cfc00e403389ae005c06a87670de2002c03782150072152c0194039802e08bc00e836b0ad619ac01781eb08f2032c2c1402f802e0e4417e800b01aa0dd43b38703005e32c40228215009a013c157817d04d220e417b83970ea200e4097404f8c8a011410a8391003a16ec037404d805e32c400e803500160892022c02f196203543b386f1003a00d4005800901d600e488e852f169900e600e803500120b92017c01d006a002c004802f042a00e44338823115223a201cc01d006a002c0ee402f85fa002c0d581dc803b00740048984803b14fc0048ce5003a2a1c72b401d803a32c401c401d801214fc022802f003a2eda017c53f01aa002c01780458a7e00e400b822f157500ee06a87670e0200248a1819b162100be0048ce501b22d0c0178a28806f0a8c037403381fe44741c2402f85363032013c0091cfa01644548e15186d00262ea80370012173c01380af006a00bc0199103001600ec5fd8c010a1a14bc0ac403b809200dc06a87670e02009c0578035001200ec596920f13a500ce0378215006a31545f28c4918a222a43228b190726102459b89650a623132017c033005e00246024033806600ee004803700de177c06a4033805e002c0048b3a805f45ac3b281a71c4e00bc322916b0ece009c00480af00662cdc1c9806f160e0854038403382b20ed40048027015e00841a0402fa2d61d940d380090b9e389c6004027806e03543b386f10012002c0378215005e14fc013402f815244746c540278ef23c22004c0270b9e14cc004807501160ca401b80d50ece1bc40578465140a1f6c51a822d000600d4087886d034237042d280bc804f173c00485690c8e01d4045803701aa1d9c3b780af005e00d416a802719d900be03a81c2804f303c2bc809301b10026045803701aa1d9c37887650092009c88e80090b520312004c037004e02bc004853f00ea00ec0198037015e00d404580d50ece1bc488e821500ea1dbc02285790b9e00bc636404580ea00dc05780350b9e344201dc03701aa1d9c378808b004e08b408780090a7e01d401d8115008a2634665837902a2004c0c44045806e03543b387030116009c024819b247a0e5c378822d022a02bc29f80750ede15e406c9263131100ee05780338b9e28ac01a8a34805f0dd40774027815e00dc03a8026801301d401b80af01aa1d9c378808b0012043c116802782ce14fc03a85cf181d002603a80af001200b400d802f004e108401986bd01c601ec71a80b3050e0f82019c03700120de40a68251115a465c8ee40278012009c016856f0365002603a8037015e0024203804f006600c40b38420806700dc06a876701161de410a85cf009214fc03a87030ede02bc019816719da28ac2bc819b008a0362019c871181e20fc0194009806e03543b3853f00ea022c37880af00760854026821f0b9e44740048c0e8077015c8b8803700ea1af4131803b038620e41bc81a1061900ee01b86bd06f202bc06a876701161bc41a4828904a200140328201010642947e490a12052102c20982bd01e600ea041c5cf0269015e0578057060208a202bc0af01160ca403a88a1006e03543b380490a7e1c0c71a883f01b2039415882690b9e015c6d28c0e80eb02bc01b80d50ece022c03a82151c92043c3bc84070046089c00486450106085425182ad054611a46f880e68107029c01c40098ade47cc004407d84e2135c333814880eb01f4322808b065202bc03a80a705562334104810880eb00dc057807500720c040d5816080eb01f4057830100ea15b426b8667055603040554075806e01f40458329010615bc03a40ab856e194c055407d8c8a02bc1c887c7060a228403e87f109320432073c049065203543b281a70ece1c0437880e71c5e0cb42ed860502ba1142086c76b076d03be17e839102f9039618080ae819f099418d408381160ca401b80cf117e21fc072839f010603fa067c08b006e03543b386f1045a04a204dc5691be604f2045c00b0a0a033c0058037015e03bc04582ab027a0892045d197015e00dc00580cf01de04440018dc10c8a029c0458023013609a408c900701ca176c1cb82330c7e00cc384810d02a649f41b3411982da03543b380490e0614ec02b409b8ac600dc00580cf01de02bc18086450222022c00182b3014e0abc04d82150eea1c24073810d02a6039493e90828223033c0058049006e03543b281a70ece1c0408889e5162e483c5a941118222389c2998b0a822314cc03340ef81aa) (q (ReplayFast.packedGroup 6 0xba404d80c080d70124063806b010b0054041c017004d01ae04a809700d6009404a8097073e020c134808f0c6a02142ed865f0ef61c0c8db86050101021607a8450810702541cf838b0ce21e04041866080ab015400740838bfe02062a9806b8e7a181c338877f0c01018e755849c809703dc059403d8baa02ba00fc3150626012a00dc0af01d216ac05540158cd20c143e380150036033457f801f239e0264352401f802a006c0668007047e49246ba81eb01aa04dc067401b802a001c06d841b003649246ba858d013a09941ee401b802a0c14334801f003607b433b83050cd217ec170923a80370c14334801f003617ea00fc01507220c1426a84dd0dd22d9a00ac015000e3c5200ac669072201ac3de87c70d4a226c0768399024a0232003d103000e00d42be8007220608fc1c883050cd215ac59b80a3066a007c8e686bd06ea02b2003d103047e0e443e383050cd200542b58b37014632c400f917b0d4a001a00fc03d22963a041dd919a802b018c1c88669002a0f5c00f889b01da02341628561128901ee2ea8064803f005433483d703ce006e3e3876b00490056031823f07221f1c182866900d200341e4807b05b2020445086bd003617ec01280bb00f2179c8bd87fd04e6027c87f801f0029006e031823f00d2003404088a10d7a0f241c886690bde037c076808d058a1d1c04f801b02aa0b22040c23f021601a2031d2491aea0e04449806280f7096c93340639aea49241c0810480ab175405a40318062018a028c5cf0025009600985cf001d004e04480b10142020c02480250026022c028839f001202041cd807b00aa00d406c4083804a004c0458051010202840058a6f0af21e0404184d70cce368c90a810f0a35020e00480810026022c012808324d6021401a807a81b3020c04240898baa003a041c0830026022c946802481030024009808b01c6020c05080e101ba012404480250102003c00e805108ca109438882d514de088c06c806881c7037402480890ae6149c03d40e18026022c0128085074218e40058a6f01c6038402840dd81ba0142081c77b0cc103760508089004a004c045839f0336034c2314005800a0372007c005001d01fe002807e8203001408e40ff800a0722034c00500d103a600280e8818f00140634087800a021a052c005014903f6002847080830014020405f800a017a079c0050aed023e002808e81df001416d40eb800a03f2073c00507390396002846681c7001424440db800a103206cc0051db5035e00281da81ab001446140cb800a3bc2039c00500e503160028c1e818300145a840bd800a2fd205cc005192d02d60028b388167001464f40b1800a32ea057c00518a502ae0028a1e815300144e440a1800a296a04bc005164d02560028b1481270014580408b800a3232044c00519d502160028bde8107001469d4081800a23ca03dc0051a1d01de0028abc80eb00145514071800a2bba037c005100101b60028c9080cb001465f405d800a311202cc0051a25015e0028d3e80a30014620404f800a300a026c0051525012e0028b8a808b00146084043800a2dda01dc005150500e60028a16806f00145034033800a297a017c005158d009e0028a70804b00146a84023800a278a00cc005146d004e0028c4100320124004823f14de296c0118005003201240128d3b001208fc5378c411aa22234009848917be0ddc01a8d751a1e0e5c1cd4025800a002411f8a6f188200640248a5b0046045409540238336480444588c8803b00140ec4019800a191c00483910cd202342b481d8802f00142eb800e802700142cd80688013061c002c03700260074013806f002e0024423800512be06844a54005806e004c002801900121f5c44281d511a9004e00e802700de005c01b83790ade00640098025082e1064011910b02f6036c2558617046a09c48c44023803a009c037856f006e004c0118025083220cc17d801706f200bc13385f9075500be013806f002e00dc0098239005d009600e802700de15bc0128345002e0de433a4025804e01bc00e856f004636bc03b82fb0065001600e802700de005c1bc856f0046411c34d834520b200e4036843d0bde17e46d7825120ba41447ad8025000900e60139047029e008c01d88d71b5e094413180388077009c823814f004617bc2fc80a120ba41440c78f5a806f002401b8e3680733d6c8288051000900de013806f003a008c00c800b006e032401c916d161100e600e802700de002c1dd8019006e0324263802325922c2201bc01d004e01bc00b803909ae15bc011803703c610bc0364037806e0074013806f0832135c33380230032002c6d7807b016a0e5404a4037803a009c03780170072002c1dd84330089009e0138017001600742398023049a10cc12e825b075619d426b8ade804f005c10a80d50ece1bc4004800b004e277488e8a02804f03543b3876f0ce6009c0048023003a00dc08a854506fa267c1088f3a806f00642a2804a804f1bc433e80190012008c005833313ba2c8c53688110096025c4dd4023803a008c19080190012008c037801d002e03543b386f10042089c10f82150016012401384e5008615ac01b83c7021e0ccc4ee803b1699010e00e80190012008c010894a806f1914011801d166e00dc08b84a68047007400b80350046010a022c4d70755) (ReplayFast.packedGroup 5 0x173c00985d7005a00ac01d40058116002c002800f001a173c00982091c8a043c322800f006a029c07585d7008600ea006c00d000a003c01080030f9e03e46618031155d010e2eb805500ea01c45ec80a8800b0034005800f006a13b400a800500e6021c0458e450b9e004c17985d7005a00ae0268071111a02a2002c00d07020014264802b011610fc661907d04c61c641db402b800a112c77b400d804e00040058027002a0014264800f006a13b4006808b1d56011c132802b0bae039a015c56f002a00d41ab80b70056216c02880431dca110482440519dd2110483040478cd200541e983c9058a0734023804305dd011e16281cd06b500360068027801600d40a385bd075a399c104804703e6009a023c0a7174900160058004804f029482a4005804e022c00280351986122c67c856f04120242013c08b0ade00140078035004e330c6bd848b002a136c0a085cf00260bcc3b5844e8063011c0284027811615bc002800f002a135c2eb80270061011e3e7827d05e60ad424884a6800b00140458cc30ade35ec0078035008e173c0098dff05e601ac0c285bd075a3c942218113218d011e002808b0016003c01a838120fe001c03985cf155e004c2d186692372010c1d990b4800b022c2b7800b00b601e40008007001e175c02a800501ca039c01383d31f6d010e043800f008e086408083a3008501e6006805b80d2002c01a814700f2363c19e813301f6016a03fc5d5015501e60a381f3014a416a035c3ad0b7a42d202dd00102d605a478f910b20b500d6005805b0ade00d406b405b801e35ec01a805b066e25640a8851f025a0fcc1bc8699075e175c037873880b7016c19b4027821e009c05480e7009a480400480d700a602145a2806a80b7003c6bd863f006a256409381510a3e04b41bb83f30bae01bc11a402381023fec2ff8102803f00dc08d80448023005406b4001802a035c00683750016000400a80c90bb6023c008801f0046010c049809503360e8c91a8d910cc9007e007801100f2007c37781a70bae19740384001801a0dd4005805b0ada0004423401f803e0cba03cc07900160354658801701f901e600a80d7021e363c335887b047e01a403f8097001a0f4c03c808c812f21ec034810f107e363c219800d06ea056c132808f085603c2006c00d00d10236009800b002a174c07f408b81ae001c010404781e601c2016c085008e11b4024802d0349012623d8048810b11a402440838aca012202dc647009100c602d8f14805700ac018400d80160032035c5811c1215fa02ac0850106015402180250046022c155806a8117025c011816303aa010c012809500d6))) (q (ReplayFast.packedGroup 4 0x344033401180060014077400780060014077801100060004002839f000e019a008c003000a003606280078856023a000c003000e0024008800d10f60002006c0110006001c2b78053000a1602001c01f01ae007c00e801f004e00ac2da80210512007c016800f0baa02e4032839f0016015400682d5000635742d68711042e074c363911480070e7c00a8315065a0b5400d90cd0dde1dec0418269014609d4001804b011d00b600a801f011202ba015c01f00fe003a010c015003e0084013c089009d008600f802101120192010c021003e022405c4021803e002c02a8089015e0e7c01080aa8047066c011401f80563df4013801f011d009e013802d002a00ac1cf8f68803f18d40058055005a0054013800f0b9e175c330877b0f021bc43818673003e08b43a880cb0772463c10b872c805b00ac1a9800e8057003c2e780130c8a175c3d080a709ae00ac03b8541108e01a411080628057003c2e780130c8a029c3d08003119a40141108846804f003c2e780130c8a379405380270006011429380c4804f003c2eb804c8043066c069401fa23a007c199400d8172046c0554005801a0054013800d00060014015802101f22d846618417024e24943ba402b800a003410f82fd000621744af808a801b002c002800f006a13b40458cc3040e) (q (ReplayFast.packedGroup 3 0x6400b802301890066000805d00be066c06140178736005629681588027002c02a8003000a00240078019006600dc2738637062a49ac6f6877b0b4e16a43bc4009800600a42b7800f0b9e004c04281df0091001e0018007001201f4012400780120054001856f000e002c1dd80170602032417a919b003602fa00bc003000a005c59b801b807e211a00bc9f91cd9005626b86670002047a004c00b001e175c00180150ade0004037895f0012018405140158006001400b802f0a6a01a2008c003000a15e41cf87810baa09ac059400d8baa013a003c003000a00340038011001601540008003000a023c2c7842b0082) (ReplayFast.packedGroup 2 0x16000c0078055001a000c007807b0002000c007801100fd00060078001007a000e0048013000e000c0028059073e0312003c0130012001c00a852d00ad00561cf80148027000c002800700021a7a004c0010012000c002801300ce00e4036839b0179004e00580550006001400380090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35746 : (runProg 6 (evenMask 217) (s35746,get4 s35746 0) p35746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h79 h84 h93 h108 h111 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35746 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4248 u124 124),(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R Z4971 u78 78) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5538 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),Z6308,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4440,Z7531,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),Z5218,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1928,(R Z5636 u124 124),Z1928,Z1928⟩,⟨Z3333,Z6584,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4737 u78 78) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5325 u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u44 Z2140 44),(R (R Z5802 u114 114) u115 115),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3589,Z6807,Z3589,Z3589⟩⟩,⟨⟨Z583,Z4860,Z583,Z583⟩,⟨(R u84 Z1437 84),(R Z5423 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u127 127),Z6006,(R (R u111 (R Z2452 u79 79) 111) u127 127),(R (R u111 (R Z2452 u79 79) 111) u127 127)⟩,⟨Z3886,Z7017,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4291 u114 114),(R Z7322 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R (R Z5011 u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5558 u93 93) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),Z6380,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4554,(R Z7633 u28 28),Z296⟩,⟨Z1105,Z5243,Z1105,Z1105⟩,⟨(R Z1974 u118 118),(R Z5724 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3412,Z6713,Z3412,Z3412⟩⟩,⟨⟨Z462,Z4775,Z462,Z462⟩,⟨(R u121 Z1271 121),Z5345,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R (R Z5827 u114 114) u127 127),Z2235,Z2235⟩,⟨Z3647,Z6848,Z3647,Z3647⟩⟩,⟨⟨Z621,Z4885,Z621,Z621⟩,⟨Z1560,(R Z5442 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2550 121),Z6068,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4022,Z7060,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4362 u124 124),Z7370,(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R (R Z5034 u78 78) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1825 36),(R (R Z5582 u93 93) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z6454 u28 28),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4604 u115 115),Z7769,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),Z5277,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3469,Z6742,Z3469,Z3469⟩⟩,⟨⟨Z503,(R Z4798 u127 127),Z503,Z503⟩,⟨Z1336,Z5375,Z1336,Z1336⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3759,Z6896,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z710 7),(R Z4930 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R Z5480 u127 127),Z1633,Z1633⟩,⟨Z2738,Z6168,Z2738,Z2738⟩,⟨(R (R Z4067 u78 78) u93 93),Z7095,(R (R Z4067 u78 78) u93 93),(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4392 u93 93),Z7454,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5193,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1898,Z5613,Z1898,Z1898⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6516,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4670 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5301 u114 114) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5775 u114 114),Z2083,Z2083⟩,⟨Z3524,Z6772,Z3524,Z3524⟩⟩,⟨⟨Z547,(R (R Z4824 u93 93) u124 124),Z547,Z547⟩,⟨Z1386,Z5399,Z1386,Z1386⟩,⟨(R u111 Z2336 111),Z5968,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3839,Z6941,Z3839,Z3839⟩⟩,⟨⟨Z782,(R Z4948 u78 78),Z782,Z782⟩,⟨Z1655,(R Z5505 u127 127),Z1655,Z1655⟩,⟨Z2839,Z6232,Z2839,Z2839⟩,⟨(R (R Z4116 u78 78) u124 124),(R Z7178 u28 28),(R (R Z4116 u78 78) u124 124),(R (R Z4116 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4260 u93 93),Z7273,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1714 36),(R Z5543 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2949 121),Z6324,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4455,Z7581,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5224 u93 93),Z1076,Z1076⟩,⟨(R u54 Z1940 54),(R (R Z5642 u114 114) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3353,Z6606,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4742 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5330 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2180,(R Z5807 u115 115),Z2180,Z2180⟩,⟨Z3596,Z6813,Z3596,Z3596⟩⟩,⟨⟨Z593,Z4864,Z593,Z593⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5427 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6026,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3974 u78 78),(R Z7043 u28 28),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4307 u124 124),(R Z7333 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R (R Z5015 u78 78) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1768 36),(R (R Z5564 u93 93) u124 124),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6408,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4564,Z7697,(R u7 Z314 7)⟩,⟨Z1114,Z5260,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5732 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3422,Z6723,Z3422,Z3422⟩⟩,⟨⟨Z476,(R Z4782 u124 124),Z476,Z476⟩,⟨Z1288,(R Z5351 u127 127),Z1288,Z1288⟩,⟨(R u44 Z2245 44),(R Z5833 u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3665,Z6858,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4892 u114 114) u124 124),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1584,(R Z5459 u115 115),Z1584,Z1584⟩,⟨(R u54 Z2567 54),Z6080,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨(R Z4042 u124 124),Z7067,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4369 u93 93),Z7404,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z5038 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5599,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u126 Z3195 126),Z6468,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4631 u115 115),Z7798,(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5285,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5759 u124 124),Z2030,Z2030⟩,⟨Z3473,Z6749,Z3473,Z3473⟩⟩,⟨⟨Z518,(R Z4807 u114 114),Z518,Z518⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨(R u44 Z2261 44),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3775,Z6918,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4935 u78 78) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z5487 u127 127),Z1638,Z1638⟩,⟨(R Z2767 u118 118),Z6184,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R Z4082 u78 78),(R Z7108 u28 28),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4403 u93 93) u115 115),Z7469,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨Z1905,Z5618,Z1905,Z1905⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6538 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4692 u114 114) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R (R Z5306 u115 115) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2100 57),(R (R Z5782 u115 115) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3547,Z6784,Z3547,Z3547⟩⟩,⟨⟨(R u44 Z553 44),Z4830,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1391,(R Z5404 u114 114),Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3860,Z6964,Z3860,Z3860⟩⟩,⟨⟨Z802,(R Z4953 u78 78),Z802,Z802⟩,⟨Z1659,(R Z5512 u93 93),Z1659,Z1659⟩,⟨(R u120 Z2855 120),Z6248,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z4196,(R Z7192 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R Z7297 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4984 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1726 36),(R (R Z5549 u93 93) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2953 121),Z6352,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,(R Z4463 u124 124),(R Z7591 u28 28),Z268⟩,⟨Z1082,(R Z5231 u93 93),Z1082,Z1082⟩,⟨Z1957,(R (R Z5652 u124 124) u127 127),Z1957,Z1957⟩,⟨Z3375,Z6628,Z3375,Z3375⟩⟩,⟨⟨Z446,(R (R Z4749 u78 78) u124 124),Z446,Z446⟩,⟨Z1235,(R (R Z5334 u93 93) u114 114),Z1235,Z1235⟩,⟨Z2187,(R Z5813 u127 127),Z2187,Z2187⟩,⟨Z3615,Z6831,Z3615,Z3615⟩⟩,⟨⟨(R Z597 u108 108),Z4869,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1541 126),Z5433,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2489 111),Z6040,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3988,Z7047,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R Z7343 u28 28),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R Z5023 u78 78) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5568 u93 93),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3021 57),Z6418,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4582 u124 124),(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R Z5266 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5739 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3428,Z6733,Z3428,Z3428⟩⟩,⟨⟨Z486,Z4788,Z486,Z486⟩,⟨(R (R Z1312 u28 28) u58 58),Z5366,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2249 44),(R Z5839 u114 114),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3708,Z6884,Z3708,Z3708⟩⟩,⟨⟨Z654,(R Z4899 u124 124),Z654,Z654⟩,⟨(R (R Z1604 u79 79) u127 127),Z5464,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2634 u52 52),Z6112,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4054 u78 78),Z7073,(R Z4054 u78 78),(R Z4054 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4382 u93 93),(R Z7434 u28 28),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5043 u78 78) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1876,Z5604,Z1876,Z1876⟩,⟨(R u126 Z3202 126),(R Z6494 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4644 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5290 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z5764,Z2058,Z2058⟩,⟨Z3500,Z6755,Z3500,Z3500⟩⟩,⟨⟨Z529,(R Z4813 u93 93),Z529,Z529⟩,⟨(R Z1364 u28 28),(R Z5388 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5871 u124 124) u127 127),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3787,Z6925,Z3787,Z3787⟩⟩,⟨⟨Z771,(R Z4939 u78 78),Z771,Z771⟩,⟨Z1643,(R Z5493 u127 127),Z1643,Z1643⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6196 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4096 u78 78),(R Z7129 u28 28),(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R Z4408 u93 93),(R Z7502 u28 28),Z141⟩,⟨Z1044,(R Z5206 u124 124),Z1044,Z1044⟩,⟨Z1914,(R Z5624 u127 127),Z1914,Z1914⟩,⟨Z3319,(R Z6550 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R Z4715 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5313 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z5790 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3564,Z6793,Z3564,Z3564⟩⟩,⟨⟨(R u44 Z561 44),(R Z4837 u127 127),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1422 84),(R (R Z5411 u115 115) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2396 u78 78),Z5988,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3866,Z6985,Z3866,Z3866⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4960 u78 78) u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1678 1),(R (R Z5516 u93 93) u115 115),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6264,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4216,Z7208,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4283,Z7308,(R u65 Z20 65)⟩,⟨Z882,(R (R Z4990 u78 78) u127 127),Z882,Z882⟩,⟨Z1756,(R (R Z5553 u93 93) u114 114),Z1756,Z1756⟩,⟨(R u121 Z2957 121),Z6368,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,(R Z4532 u114 114),Z7605,Z289⟩,⟨(R u54 Z1089 54),Z5237,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1965,(R Z5716 u127 127),Z1965,Z1965⟩,⟨Z3384,Z6652,Z3384,Z3384⟩⟩,⟨⟨Z456,(R Z4770 u93 93),Z456,Z456⟩,⟨(R u57 Z1248 57),Z5341,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2228 111),(R Z5821 u124 124),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3620,(R Z6839 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z606,(R Z4874 u124 124),Z606,Z606⟩,⟨Z1554,(R Z5437 u114 114),Z1554,Z1554⟩,⟨(R Z2506 u108 108),Z6056,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z4010,Z7056,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4342,(R Z7356 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R (R Z5028 u78 78) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1819 36),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4590,(R Z7742 u28 28),(R u71 Z326 71)⟩,⟨Z1129,(R Z5271 u114 114),Z1129,Z1129⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5746 u115 115) u127 127),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3452,(R Z6738 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z490,Z4792,Z490,Z490⟩,⟨Z1322,(R Z5371 u124 124),Z1322,Z1322⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z5846 u115 115) u127 127),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3737,(R Z6891 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4923 u78 78) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5469,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2723 54),(R Z6130 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4060 u78 78),Z7083,(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4387 u93 93),(R Z7446 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5049 u78 78) u115 115) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨(R u126 Z3209 126),Z6502,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4655 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5294,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z5769 u115 115),Z2071,Z2071⟩,⟨Z3517,Z6764,Z3517,Z3517⟩⟩,⟨⟨Z543,(R Z4818 u93 93),Z543,Z543⟩,⟨Z1373,(R Z5395 u124 124),Z1373,Z1373⟩,⟨(R u111 Z2323 111),Z5960,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3830,Z6934,Z3830,Z3830⟩⟩,⟨⟨Z777,(R Z4944 u78 78),Z777,Z777⟩,⟨Z1651,(R Z5499 u115 115),Z1651,Z1651⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6206,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R (R Z4103 u78 78) u115 115),Z7153,(R (R Z4103 u78 78) u115 115),(R (R Z4103 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4420 u93 93) u127 127),Z7513,(R u84 Z184 84)⟩,⟨Z1050,Z5211,Z1050,Z1050⟩,⟨Z1922,(R Z5630 u124 124),Z1922,Z1922⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4730 u124 124) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5319,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2125 121),(R Z5797 u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3570,Z6798,Z3570,Z3570⟩⟩,⟨⟨Z575,Z4855,Z575,Z575⟩,⟨(R u84 Z1428 84),(R Z5418 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u111 Z2438 111),Z5998,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3881,(R Z6996 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z811,(R (R Z4966 u78 78) u93 93),Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5532 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6292,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z4232 u114 114),(R Z7238 u28 28),(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4252 u127 127),Z7258,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4973 u78 78) u93 93) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5540 u93 93) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2946 57),(R Z6312 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4444,Z7532,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5220 u124 124),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1931,(R Z5637 u127 127),Z1931,Z1931⟩,⟨Z3341,Z6600,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4738 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5326 u127 127),Z1222,Z1222⟩,⟨(R u44 Z2151 44),(R Z5803 u114 114),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3591,(R Z6808 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z584,Z4861,Z584,Z584⟩,⟨(R Z1443 u124 124),(R Z5424 u93 93),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R u111 (R Z2453 u79 79) 111) u127 127),Z6008,(R (R u111 (R Z2453 u79 79) 111) u127 127),(R (R u111 (R Z2453 u79 79) 111) u127 127)⟩,⟨(R Z3898 u78 78),Z7037,(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4292 u114 114),Z7324,(R u65 Z26 65)⟩,⟨Z895,(R Z5012 u78 78),Z895,Z895⟩,⟨(R Z1763 u114 114),(R (R Z5560 u93 93) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2963 121),Z6384,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4558,(R Z7643 u28 28),(R Z297 u78 78)⟩,⟨Z1107,(R Z5245 u124 124),Z1107,Z1107⟩,⟨(R Z1975 u118 118),(R Z5726 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3413,Z6714,Z3413,Z3413⟩⟩,⟨⟨Z464,Z4776,Z464,Z464⟩,⟨(R u121 Z1276 121),(R Z5346 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u108 108),(R Z5828 u115 115),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3649,Z6849,Z3649,Z3649⟩⟩,⟨⟨Z625,(R Z4887 u124 124),Z625,Z625⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,⟨(R u121 Z2551 121),Z6072,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4026 u114 114),Z7061,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4363 u124 124),Z7377,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z5035 u78 78) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5583 u93 93) u127 127),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6456 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4614 u124 124),Z7771,Z334⟩,⟨(R u7 Z1141 7),(R Z5279 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5755 u114 114),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3470,Z6743,Z3470,Z3470⟩⟩,⟨⟨Z514,(R Z4799 u93 93),Z514,Z514⟩,⟨Z1337,(R Z5376 u114 114),Z1337,Z1337⟩,⟨(R u44 Z2258 44),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3760,Z6901,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4931 u78 78) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,(R Z5482 u114 114),Z1634,Z1634⟩,⟨Z2757,Z6172,Z2757,Z2757⟩,⟨(R (R Z4068 u78 78) u93 93),(R Z7097 u28 28),(R (R Z4068 u78 78) u93 93),(R (R Z4068 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4396 u93 93),Z7461,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5195,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1900,(R Z5615 u124 124),Z1900,Z1900⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6532,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4675 u114 114) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R (R Z5302 u114 114) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z5777 u114 114) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3525,Z6774,Z3525,Z3525⟩⟩,⟨⟨Z548,(R (R Z4825 u93 93) u127 127),Z548,Z548⟩,⟨Z1388,(R Z5401 u124 124),Z1388,Z1388⟩,⟨Z2346,Z5970,Z2346,Z2346⟩,⟨Z3854,(R Z6949 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z783,(R (R Z4950 u78 78) u124 124),Z783,Z783⟩,⟨Z1656,(R (R Z5508 u124 124) u127 127),Z1656,Z1656⟩,⟨Z2842,Z6236,Z2842,Z2842⟩,⟨(R (R Z4120 u78 78) u127 127),Z7179,(R (R Z4120 u78 78) u127 127),(R (R Z4120 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4262,Z7293,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4980 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1715 36),(R Z5544 u93 93),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2950 121),Z6328,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4456,(R Z7588 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5227 u93 93),Z1077,Z1077⟩,⟨Z1951,(R (R Z5645 u115 115) u124 124),Z1951,Z1951⟩,⟨Z3357,Z6610,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R Z4744 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5331 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2183 u108 108),(R (R Z5809 u115 115) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3611,Z6818,Z3611,Z3611⟩⟩,⟨⟨(R Z594 u108 108),(R Z4866 u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5429 u93 93) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2482 111),Z6028,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R Z3976 u78 78),Z7044,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4308 u124 124),Z7334,(R u65 Z30 65)⟩,⟨(R Z915 u114 114),(R Z5017 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1773 36),(R (R Z5565 u93 93) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z3018,(R Z6410 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R Z4567 u114 114),Z7705,(R u7 Z315 7)⟩,⟨Z1116,Z5261,Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z5734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3424,Z6724,Z3424,Z3424⟩⟩,⟨⟨Z480,(R Z4783 u127 127),Z480,Z480⟩,⟨Z1296,Z5363,Z1296,Z1296⟩,⟨(R u44 Z2246 44),(R Z5834 u127 127),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3668,Z6862,Z3668,Z3668⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4893 u114 114) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5460,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u54 Z2579 54),Z6084,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨(R Z4043 u124 124),Z7068,(R Z4043 u124 124),(R Z4043 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4371 u93 93),(R Z7413 u28 28),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5040 u78 78) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5600,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u126 Z3198 126),Z6472,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4636,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5286 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2031 36),(R Z5760 u127 127),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3489,Z6750,Z3489,Z3489⟩⟩,⟨⟨Z519,Z4809,Z519,Z519⟩,⟨Z1353,Z5383,Z1353,Z1353⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z5864 u115 115) u124 124),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3776,Z6920,Z3776,Z3776⟩⟩,⟨⟨Z758,(R (R Z4936 u78 78) u127 127),Z758,Z758⟩,⟨Z1639,(R Z5488 u114 114),Z1639,Z1639⟩,⟨(R Z2769 u118 118),Z6188,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨(R Z4084 u78 78),Z7109,(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4405 u93 93),Z7490,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z1908,(R Z5619 u114 114),Z1908,Z1908⟩,⟨(R u126 Z3306 126),(R Z6542 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4703 u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5308 u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u57 Z2102 57),(R Z5784 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3548,Z6785,Z3548,Z3548⟩⟩,⟨⟨(R u44 Z555 44),(R Z4832 u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1392,(R (R Z5406 u114 114) u124 124),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3861,Z6971,Z3861,Z3861⟩⟩,⟨⟨Z803,(R Z4955 u78 78),Z803,Z803⟩,⟨(R u1 Z1663 1),(R Z5513 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6252,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z4199 u93 93),Z7193,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4275,Z7298,(R u1 Z17 1)⟩,⟨Z859,(R (R Z4985 u78 78) u114 114),Z859,Z859⟩,⟨(R u36 Z1728 36),(R (R Z5550 u93 93) u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4464 u124 124),(R Z7592 u28 28),Z269⟩,⟨(R u54 Z1083 54),(R (R Z5233 u93 93) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1959,(R Z5711 u114 114),Z1959,Z1959⟩,⟨Z3376,Z6632,Z3376,Z3376⟩⟩,⟨⟨Z450,(R (R Z4750 u78 78) u127 127),Z450,Z450⟩,⟨(R u57 Z1239 57),(R (R Z5335 u93 93) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u108 108),(R (R Z5816 u124 124) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3616,Z6832,Z3616,Z3616⟩⟩,⟨⟨(R Z598 u108 108),(R Z4870 u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1544 126),Z5434,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 Z2490 111),Z6044,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3992,Z7048,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4320,Z7346,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5024 u78 78) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5570 u93 93) u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z3022 57),Z6420,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4583 u124 124),(R Z7734 u28 28),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),(R Z5267 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5741 u114 114) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3443,Z6735,Z3443,Z3443⟩⟩,⟨⟨(R Z487 u78 78),Z4789,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5367 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z5841 u114 114) u124 124),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3710,Z6885,Z3710,Z3710⟩⟩,⟨⟨Z657,(R Z4900 u127 127),Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5465,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2635 u52 52),Z6120,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4056 u78 78),Z7074,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4383 u93 93),Z7437,(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5045 u78 78) u114 114) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,(R Z5606 u124 124),Z1879,Z1879⟩,⟨(R u126 Z3203 126),(R Z6496 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4648 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5291 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2059 120),(R Z5766 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3501,Z6756,Z3501,Z3501⟩⟩,⟨⟨Z535,(R Z4815 u93 93),Z535,Z535⟩,⟨Z1368,(R Z5389 u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5954,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3789,Z6926,Z3789,Z3789⟩⟩,⟨⟨Z772,(R Z4941 u78 78),Z772,Z772⟩,⟨Z1644,(R Z5495 u114 114),Z1644,Z1644⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6200,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R (R Z4098 u78 78) u114 114),(R Z7132 u28 28),(R (R Z4098 u78 78) u114 114),(R (R Z4098 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4414 u93 93) u124 124),Z7503,(R Z162 u20 20)⟩,⟨Z1046,(R Z5207 u127 127),Z1046,Z1046⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨Z3320,(R Z6552 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5314,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),(R Z5794 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3566,Z6794,Z3566,Z3566⟩⟩,⟨⟨(R u44 Z564 44),Z4849,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1423,(R Z5413 u124 124),Z1423,Z1423⟩,⟨(R u111 Z2428 111),(R Z5990 u28 28),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3868,(R Z6992 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4962 u78 78),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5517 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2912 120),Z6268,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z4220,(R Z7217 u28 28),Z4220,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4284,Z7309,(R u65 Z21 65)⟩,⟨Z884,(R (R Z5006 u78 78) u114 114),Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5554 u93 93) u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2959 121),Z6370,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R Z4535 u115 115),Z7612,Z292⟩,⟨(R u54 Z1092 54),Z5239,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1968,(R Z5719 u114 114),Z1968,Z1968⟩,⟨Z3385,Z6656,Z3385,Z3385⟩⟩,⟨⟨Z459,Z4771,Z459,Z459⟩,⟨(R u57 Z1253 57),Z5342,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 Z2232 111),(R Z5822 u127 127),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3639,(R Z6840 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z609,(R Z4881 u124 124),Z609,Z609⟩,⟨Z1555,(R Z5438 u115 115),Z1555,Z1555⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z4012,Z7057,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4344,(R Z7361 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z5029 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u57 Z3032 57),Z6432,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4594,(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5748 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3454,Z6739,Z3454,Z3454⟩⟩,⟨⟨(R Z491 u78 78),(R Z4793 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1326,(R Z5372 u127 127),Z1326,Z1326⟩,⟨(R u44 Z2254 44),(R Z5848 u124 124),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3739,Z6892,Z3739,Z3739⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4924 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5471 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),Z6138,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨(R Z4061 u78 78),Z7084,(R Z4061 u78 78),(R Z4061 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4388 u93 93),(R Z7448 u28 28),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5052 u78 78) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1894,Z5610,Z1894,Z1894⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6506,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4666 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5296 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2072 120),Z5770,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3519,Z6768,Z3519,Z3519⟩⟩,⟨⟨(R Z544 u79 79),(R Z4819 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1375,(R Z5396 u127 127),Z1375,Z1375⟩,⟨(R u111 Z2325 111),Z5962,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3833,(R Z6936 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z778,(R Z4945 u78 78),Z778,Z778⟩,⟨Z1652,(R (R Z5501 u115 115) u124 124),Z1652,Z1652⟩,⟨Z2825,Z6208,Z2825,Z2825⟩,⟨(R Z4108 u78 78),Z7158,(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4428,Z7515,(R Z189 u100 100)⟩,⟨Z1053,Z5212,Z1053,Z1053⟩,⟨Z1923,(R Z5631 u127 127),Z1923,Z1923⟩,⟨Z3324,Z6576,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4732 u124 124) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),Z5320,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2126 121),Z5798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3572,Z6799,Z3572,Z3572⟩⟩,⟨⟨Z577,(R Z4857 u124 124),Z577,Z577⟩,⟨(R u84 Z1431 84),(R Z5420 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6000,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3882,Z7001,Z3882,Z3882⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4968 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5533 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6296,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨(R Z4236 u115 115),Z7241,(R Z4236 u115 115),(R Z4236 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4256,Z7265,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R Z4975 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5541 u93 93) u127 127),Z1706,Z1706⟩,⟨(R u57 Z2947 57),Z6316,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4448 u114 114),(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5221 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u54 Z1934 54),(R Z5639 u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3351,Z6602,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4740 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R Z5327 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5805 u114 114) u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3593,Z6810,Z3593,Z3593⟩⟩,⟨⟨Z586,(R Z4862 u114 114),Z586,Z586⟩,⟨Z1461,(R (R Z5425 u93 93) u114 114),Z1461,Z1461⟩,⟨Z2454,Z6010,Z2454,Z2454⟩,⟨Z3923,Z7038,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4295 u115 115),Z7325,(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z5013 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5561 u93 93) u115 115),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4560,(R Z7644 u28 28),(R Z298 u78 78)⟩,⟨Z1108,(R Z5246 u127 127),Z1108,Z1108⟩,⟨(R Z1976 u118 118),(R Z5730 u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3415,Z6715,Z3415,Z3415⟩⟩,⟨⟨Z469,(R Z4778 u114 114),Z469,Z469⟩,⟨(R u121 Z1277 121),Z5348,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2243 44),(R (R Z5830 u115 115) u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3661,Z6851,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4888 u127 127),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1568,Z5457,Z1568,Z1568⟩,⟨(R (R Z2556 u114 114) u115 115),Z6074,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨(R Z4028 u114 114),Z7062,(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u124 124),Z7378,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5036 u78 78) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6460,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4616 u124 124),Z7775,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5280 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5756 u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3471,Z6747,Z3471,Z3471⟩⟩,⟨⟨Z515,Z4800,Z515,Z515⟩,⟨Z1338,Z5378,Z1338,Z1338⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z5858 u114 114) u124 124),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3762,Z6910,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4932 u78 78) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1635,Z5484,Z1635,Z1635⟩,⟨Z2761,Z6176,Z2761,Z2761⟩,⟨(R Z4069 u78 78),Z7106,(R Z4069 u78 78),(R Z4069 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4399 u93 93) u114 114),Z7463,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5197,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1902,(R Z5616 u127 127),Z1902,Z1902⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6534 u28 28),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4687 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5303 u115 115),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3545,Z6779,Z3545,Z3545⟩⟩,⟨⟨(R u44 Z550 44),Z4827,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1389,(R Z5402 u127 127),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z5972,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3858,Z6950,Z3858,Z3858⟩⟩,⟨⟨Z784,(R (R Z4951 u78 78) u127 127),Z784,Z784⟩,⟨Z1657,(R Z5510 u93 93),Z1657,Z1657⟩,⟨(R Z2848 u56 56),Z6240,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4191,Z7180,Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4263,Z7295,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4981 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1723 36),(R (R Z5545 u93 93) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2951 121),Z6332,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R Z4461 u124 124),(R Z7589 u28 28),Z247⟩,⟨Z1079,(R (R Z5229 u93 93) u114 114),Z1079,Z1079⟩,⟨Z1954,(R Z5648 u124 124),Z1954,Z1954⟩,⟨Z3372,Z6612,Z3372,Z3372⟩⟩,⟨⟨Z436,(R (R Z4745 u78 78) u114 114),Z436,Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5332 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2185 u108 108),(R (R Z5810 u115 115) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3613,(R Z6819 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z595 u108 108),(R Z4867 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5430 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2484 111),Z6032,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3984,Z7045,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4311 u127 127),Z7335,(R u65 Z31 65)⟩,⟨Z917,(R (R Z5019 u78 78) u124 124),Z917,Z917⟩,⟨Z1791,(R (R Z5566 u93 93) u114 114),Z1791,Z1791⟩,⟨(R u57 Z3019 57),(R Z6412 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4568 u114 114),Z7712,(R u7 Z317 7)⟩,⟨Z1119,(R Z5262 u114 114),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5736 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3425,Z6731,Z3425,Z3425⟩⟩,⟨⟨Z481,(R Z4785 u93 93),Z481,Z481⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5364,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z5837 u124 124) u127 127),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3670,Z6863,Z3670,Z3670⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4894 u115 115),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5462 u124 124),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6100,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R Z4044 u124 124),Z7070,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4372 u93 93),Z7416,(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R (R Z5041 u78 78) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R u126 Z3199 126),Z6476,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4642 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5287 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),Z5761,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3491,Z6753,Z3491,Z3491⟩⟩,⟨⟨Z522,(R Z4811 u124 124),Z522,Z522⟩,⟨Z1358,(R Z5384 u114 114),Z1358,Z1358⟩,⟨Z2295,(R (R Z5865 u115 115) u127 127),Z2295,Z2295⟩,⟨Z3780,(R Z6922 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z762,(R Z4937 u78 78),Z762,Z762⟩,⟨Z1640,Z5490,Z1640,Z1640⟩,⟨(R Z2770 u118 118),Z6192,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R Z4086 u78 78),Z7119,(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4406 u93 93),(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z5202 u114 114),Z1032,Z1032⟩,⟨Z1909,Z5621,Z1909,Z1909⟩,⟨Z3317,(R Z6544 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z386,(R (R Z4704 u115 115) u124 124),Z386,Z386⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5309 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R Z5785 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3550,Z6786,Z3550,Z3550⟩⟩,⟨⟨Z557,Z4834,Z557,Z557⟩,⟨Z1393,(R (R Z5407 u114 114) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3862,(R Z6972 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z804,(R Z4956 u78 78),Z804,Z804⟩,⟨(R u1 Z1666 1),(R Z5514 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6256 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R Z4200 u93 93),Z7195,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4276,Z7300,(R u1 Z18 1)⟩,⟨Z864,(R Z4987 u78 78),Z864,Z864⟩,⟨Z1737,(R Z5551 u93 93),Z1737,Z1737⟩,⟨(R u121 Z2955 121),Z6360,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4466 u127 127),(R Z7596 u28 28),Z270⟩,⟨(R u54 Z1086 54),(R (R Z5234 u93 93) u127 127),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1961,Z5713,Z1961,Z1961⟩,⟨Z3378,Z6634,Z3378,Z3378⟩⟩,⟨⟨Z452,Z4768,Z452,Z452⟩,⟨(R u57 Z1242 57),(R (R Z5338 u93 93) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5817 u114 114),Z2189,Z2189⟩,⟨Z3618,Z6833,Z3618,Z3618⟩⟩,⟨⟨Z599,(R Z4871 u115 115),Z599,Z599⟩,⟨(R (R Z1547 u78 78) u93 93),Z5435,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2495,Z6048,Z2495,Z2495⟩,⟨(R Z3996 u93 93),Z7054,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨Z35,Z4332,(R Z7353 u28 28),Z35⟩,⟨(R Z942 u20 20),(R Z5025 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5571 u93 93) u127 127),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u57 Z3029 57),Z6422,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4584 u124 124),(R Z7736 u28 28),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),Z5269,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5742 u114 114) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3445,Z6736,Z3445,Z3445⟩⟩,⟨⟨(R Z488 u78 78),Z4790,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1319,(R Z5368 u115 115),Z1319,Z1319⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z5842 u114 114) u127 127),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3733,Z6887,Z3733,Z3733⟩⟩,⟨⟨Z663,(R (R Z4903 u124 124) u127 127),Z663,Z663⟩,⟨Z1606,Z5466,Z1606,Z1606⟩,⟨Z2719,Z6122,Z2719,Z2719⟩,⟨(R Z4058 u78 78),Z7075,(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u93 93),(R Z7444 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5046 u78 78) u114 114) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1885,(R Z5607 u127 127),Z1885,Z1885⟩,⟨(R u126 Z3205 126),Z6498,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4652 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5292 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2064 120),(R Z5767 u127 127),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3503,Z6757,Z3503,Z3503⟩⟩,⟨⟨(R Z540 u79 79),(R Z4816 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1370,Z5390,Z1370,Z1370⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5956,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3821,Z6927,Z3821,Z3821⟩⟩,⟨⟨Z774,(R Z4942 u78 78),Z774,Z774⟩,⟨Z1646,(R (R Z5497 u114 114) u124 124),Z1646,Z1646⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6202,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R (R Z4099 u78 78) u114 114),Z7137,(R (R Z4099 u78 78) u114 114),(R (R Z4099 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4415 u93 93) u124 124),Z7505,(R u84 Z179 84)⟩,⟨Z1047,(R Z5208 u93 93),Z1047,Z1047⟩,⟨Z1920,(R Z5626 u114 114),Z1920,Z1920⟩,⟨Z3321,(R Z6566 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4718 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),Z5316,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),(R Z5795 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3568,Z6795,Z3568,Z3568⟩⟩,⟨⟨Z573,Z4850,Z573,Z573⟩,⟨(R u84 Z1425 84),(R Z5414 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u111 Z2429 111),(R Z5992 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3875,(R Z6993 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4964 u78 78) u124 124),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5519 u93 93) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2914 120),Z6272,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4224,Z7220,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4286,Z7313,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5008 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5555 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2960 121),Z6372,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4546 u124 124),Z7613,(R Z294 u78 78)⟩,⟨Z1103,Z5240,Z1103,Z1103⟩,⟨(R Z1971 u118 118),(R Z5720 u115 115),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3386,Z6672,Z3386,Z3386⟩⟩,⟨⟨Z460,Z4773,Z460,Z460⟩,⟨(R u121 Z1265 121),Z5343,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2233 111),(R Z5824 u114 114),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3644,(R Z6841 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z615,(R Z4882 u127 127),Z615,Z615⟩,⟨Z1556,Z5439,Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z6062 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4014,(R Z7058 u28 28),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4347 u114 114),Z7362,(R u1 Z39 1)⟩,⟨(R Z969 u115 115),(R (R Z5030 u78 78) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1822 36),(R (R Z5577 u93 93) u115 115),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z3033 57),Z6448,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4600 u114 114),(R Z7749 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5275 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5749 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3456,Z6740,Z3456,Z3456⟩⟩,⟨⟨(R Z492 u78 78),Z4795,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1328,Z5373,Z1328,Z1328⟩,⟨(R u44 Z2255 44),(R Z5849 u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3741,Z6893,Z3741,Z3741⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4926 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5472 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u54 Z2729 54),Z6142,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4063 u78 78),(R Z7085 u28 28),(R Z4063 u78 78),(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨Z87,(R Z4390 u93 93),(R Z7452 u28 28),Z87⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5053 u78 78) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1895,(R Z5611 u114 114),Z1895,Z1895⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6508,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4667 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5297 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2076 120),(R Z5772 u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3521,(R Z6769 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4820 u93 93) u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,(R Z5397 u114 114),Z1379,Z1379⟩,⟨(R u111 Z2332 111),Z5964,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3835,Z6937,Z3835,Z3835⟩⟩,⟨⟨Z779,(R (R Z4946 u78 78) u114 114),Z779,Z779⟩,⟨Z1653,(R (R Z5502 u115 115) u127 127),Z1653,Z1653⟩,⟨Z2836,Z6212,Z2836,Z2836⟩,⟨(R (R Z4114 u78 78) u124 124),Z7173,(R (R Z4114 u78 78) u124 124),(R (R Z4114 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4429,(R Z7524 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5215,Z1056,Z1056⟩,⟨Z1924,(R Z5632 u114 114),Z1924,Z1924⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R Z4734 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z5321 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),(R Z5800 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3574,Z6800,Z3574,Z3574⟩⟩,⟨⟨Z578,(R Z4858 u127 127),Z578,Z578⟩,⟨Z1432,(R Z5421 u93 93),Z1432,Z1432⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u127 127),Z6002,(R (R u111 (R Z2450 u79 79) 111) u127 127),(R (R u111 (R Z2450 u79 79) 111) u127 127)⟩,⟨Z3883,Z7002,Z3883,Z3883⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4969 u78 78) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5535 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2939 57),Z6300,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4240,(R Z7248 u28 28),Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4259 u93 93),Z7267,(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4977 u78 78) u93 93) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5542 u93 93),Z1712,Z1712⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6318,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4451 u115 115),(R Z7578 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5222 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1937,(R (R Z5641 u114 114) u124 124),Z1937,Z1937⟩,⟨Z3352,Z6604,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4741 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5329 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2171,(R (R Z5806 u114 114) u127 127),Z2171,Z2171⟩,⟨Z3595,Z6811,Z3595,Z3595⟩⟩,⟨⟨Z589,(R Z4863 u115 115),Z589,Z589⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5426 u93 93) u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2472 44),Z6012,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3931,Z7041,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4306 u124 124),Z7332,(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5014 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z5562 u93 93),Z1765,Z1765⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6404,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4562,Z7652,(R u7 Z304 7)⟩,⟨Z1110,Z5258,Z1110,Z1110⟩,⟨Z1977,(R Z5731 u127 127),Z1977,Z1977⟩,⟨Z3418,Z6716,Z3418,Z3418⟩⟩,⟨⟨Z470,Z4780,Z470,Z470⟩,⟨(R Z1282 u93 93),(R Z5350 u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z5831 u115 115) u127 127),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3663,Z6856,Z3663,Z3663⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4890 u114 114),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1574,(R Z5458 u114 114),Z1574,Z1574⟩,⟨(R u54 Z2566 54),Z6076,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨(R Z4030 u115 115),Z7063,(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4368 u127 127),(R Z7401 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R Z5037 u78 78) u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1831 36),Z5598,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6464,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,Z7777,(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5283 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5757,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3472,Z6748,Z3472,Z3472⟩⟩,⟨⟨Z517,Z4806,Z517,Z517⟩,⟨Z1340,(R Z5380 u124 124),Z1340,Z1340⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z5859 u114 114) u127 127),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3763,Z6917,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5486 u124 124),Z1637,Z1637⟩,⟨(R Z2766 u118 118),Z6180,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R Z4072 u78 78),Z7107,(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4400 u93 93) u114 114),Z7468,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),Z5198,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1903,Z5617,Z1903,Z1903⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6536 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4688 u114 114) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R (R Z5305 u115 115) u124 124),Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R (R Z5781 u115 115) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3546,(R Z6783 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z551,Z4828,Z551,Z551⟩,⟨Z1390,(R (R Z5403 u114 114) u115 115),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3859,(R Z6961 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z801,(R (R Z4952 u78 78) u93 93),Z801,Z801⟩,⟨Z1658,(R Z5511 u93 93),Z1658,Z1658⟩,⟨(R u120 Z2854 120),Z6244,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z4192,Z7181,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4264,Z7296,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4983 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1724 36),(R Z5547 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2952 121),Z6348,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,(R Z4462 u124 124),(R Z7590 u28 28),Z267⟩,⟨(R u54 Z1080 54),(R (R Z5230 u93 93) u115 115),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1955,(R Z5649 u127 127),Z1955,Z1955⟩,⟨Z3373,Z6626,Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4747 u78 78),Z440,Z440⟩,⟨(R u120 Z1228 120),(R Z5333 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2186 u108 108),(R Z5812 u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3614,Z6822,Z3614,Z3614⟩⟩,⟨⟨(R Z596 u108 108),Z4868,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1539 126),Z5432,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2488 111),Z6036,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3986,Z7046,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4312 u127 127),Z7336,(R u65 Z32 65)⟩,⟨Z935,(R (R Z5020 u78 78) u127 127),Z935,Z935⟩,⟨(R Z1813 u100 100),(R (R Z5567 u93 93) u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z3020 57),Z6416,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4571 u115 115),Z7713,(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),Z5264,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),(R Z5737 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,Z6732,Z3427,Z3427⟩⟩,⟨⟨Z482,Z4786,Z482,Z482⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5365,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2248 44),(R (R Z5838 u114 114) u115 115),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3689,Z6864,Z3689,Z3689⟩⟩,⟨⟨Z653,(R (R Z4896 u115 115) u124 124),Z653,Z653⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5463 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2632,Z6108,Z2632,Z2632⟩,⟨(R Z4046 u127 127),(R Z7072 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4380 u93 93),(R Z7424 u28 28),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5042 u78 78) u114 114) u115 115),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1873,(R Z5602 u114 114),Z1873,Z1873⟩,⟨(R u126 Z3200 126),Z6492,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4643 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5288,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),(R Z5762 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3498,(R Z6754 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z523,(R Z4812 u127 127),Z523,Z523⟩,⟨(R Z1363 u28 28),(R Z5385 u115 115),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,(R (R (R Z5868 u115 115) u124 124) u127 127),Z2313,Z2313⟩,⟨Z3786,Z6923,Z3786,Z3786⟩⟩,⟨⟨Z770,(R (R Z4938 u78 78) u93 93),Z770,Z770⟩,⟨Z1642,(R Z5492 u124 124),Z1642,Z1642⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6194 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4092 u78 78),(R Z7128 u28 28),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4407 u93 93),Z7494,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z5204,Z1041,Z1041⟩,⟨Z1911,(R Z5623 u124 124),Z1911,Z1911⟩,⟨Z3318,(R Z6548 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R Z4707 u115 115) u127 127),Z387,Z387⟩,⟨(R Z1206 u56 56),(R (R Z5312 u124 124) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),(R (R Z5788 u124 124) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3563,Z6788,Z3563,Z3563⟩⟩,⟨⟨(R u44 Z559 44),(R Z4836 u124 124),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1421,(R (R Z5410 u115 115) u124 124),Z1421,Z1421⟩,⟨(R u126 Z2391 126),Z5986,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3864,(R Z6982 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4958 u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u1 Z1672 1),(R (R Z5515 u93 93) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6260,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z4212,Z7204,Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4279,Z7302,(R u65 Z19 65)⟩,⟨Z873,(R (R Z4989 u78 78) u124 124),Z873,Z873⟩,⟨Z1743,(R Z5552 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2956 121),(R Z6362 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z272,(R Z4468 u127 127),Z7597,Z272⟩,⟨Z1088,Z5236,Z1088,Z1088⟩,⟨Z1963,(R Z5715 u124 124),Z1963,Z1963⟩,⟨Z3382,Z6636,Z3382,Z3382⟩⟩,⟨⟨Z453,Z4769,Z453,Z453⟩,⟨(R u57 Z1245 57),(R (R Z5339 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2198 44),Z5819,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3619,Z6834,Z3619,Z3619⟩⟩,⟨⟨Z605,Z4872,Z605,Z605⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨Z2500,Z6052,Z2500,Z2500⟩,⟨Z3998,Z7055,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4340,(R Z7355 u28 28),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5027 u78 78) u124 124),Z943,Z943⟩,⟨(R Z1817 u115 115),(R (R Z5573 u93 93) u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z3030 57),Z6424,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4588 u127 127),(R Z7741 u28 28),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),Z5270,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z5745 u115 115) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3451,Z6737,Z3451,Z3451⟩⟩,⟨⟨(R Z489 u78 78),Z4791,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1320,Z5369,Z1320,Z1320⟩,⟨(R u44 Z2252 44),(R (R Z5845 u115 115) u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3735,Z6889,Z3735,Z3735⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4921 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,(R Z5467 u114 114),Z1614,Z1614⟩,⟨(R u54 Z2722 54),Z6128,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4059 u78 78),Z7077,(R Z4059 u78 78),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4386 u93 93),(R Z7445 u28 28),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5047 u78 78) u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1888,Z5608,Z1888,Z1888⟩,⟨(R u126 Z3206 126),Z6500,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4654 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5293 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2070 120),(R Z5768 u114 114),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3505,Z6759,Z3505,Z3505⟩⟩,⟨⟨(R Z541 u79 79),(R Z4817 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1372,(R Z5391 u114 114),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z5958,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3823,Z6932,Z3823,Z3823⟩⟩,⟨⟨Z775,(R Z4943 u78 78),Z775,Z775⟩,⟨Z1649,(R (R Z5498 u114 114) u127 127),Z1649,Z1649⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6204,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R (R Z4100 u78 78) u114 114),Z7145,(R (R Z4100 u78 78) u114 114),(R (R Z4100 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4416 u93 93) u124 124),(R Z7512 u28 28),(R u84 Z181 84)⟩,⟨Z1049,Z5209,Z1049,Z1049⟩,⟨Z1921,(R Z5627 u115 115),Z1921,Z1921⟩,⟨Z3322,(R Z6568 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z404 1),(R Z4720 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1213 84),Z5317,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2123 121),(R Z5796 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3569,(R Z6796 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z574,(R Z4853 u114 114),Z574,Z574⟩,⟨Z1426,(R (R Z5417 u124 124) u127 127),Z1426,Z1426⟩,⟨(R u111 Z2432 111),Z5996,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3880,(R Z6995 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z4965 u78 78) u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6276,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z4228,(R Z7228 u28 28),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,Z7320,(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R Z5010 u78 78) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5557 u93 93) u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2961 121),Z6376,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4547 u124 124),Z7617,(R Z295 u78 78)⟩,⟨Z1104,(R Z5241 u114 114),Z1104,Z1104⟩,⟨(R Z1973 u118 118),(R Z5723 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3388,Z6688,Z3388,Z3388⟩⟩,⟨⟨Z461,Z4774,Z461,Z461⟩,⟨(R u121 Z1270 121),Z5344,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2234 111),(R (R Z5826 u114 114) u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3645,(R Z6843 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z620,(R Z4883 u114 114),Z620,Z620⟩,⟨Z1557,(R Z5441 u124 124),Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R Z6064 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4020,Z7059,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4348 u114 114),Z7365,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z5032 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u121 Z3060 121),Z6452,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4603 u115 115),(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5276 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5752 u124 124) u127 127),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3458,Z6741,Z3458,Z3458⟩⟩,⟨⟨Z493,(R Z4797 u124 124),Z493,Z493⟩,⟨Z1331,Z5374,Z1331,Z1331⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z5852 u124 124) u127 127),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3756,Z6894,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z707 7),(R Z4927 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5475 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6152,Z2735,Z2735⟩,⟨(R Z4064 u78 78),Z7086,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R Z4391 u93 93),Z7453,Z88⟩,⟨(R u84 Z1013 84),(R (R (R Z5056 u78 78) u124 124) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R Z5612 u115 115),Z1897,Z1897⟩,⟨(R (R Z3233 u61 61) u64 64),Z6512,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4668 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5299 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),(R Z5773 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3522,Z6770,Z3522,Z3522⟩⟩,⟨⟨Z546,(R Z4822 u93 93),Z546,Z546⟩,⟨Z1384,(R Z5398 u115 115),Z1384,Z1384⟩,⟨(R u111 Z2334 111),Z5966,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3837,Z6939,Z3837,Z3837⟩⟩,⟨⟨Z780,(R (R Z4947 u78 78) u115 115),Z780,Z780⟩,⟨Z1654,(R Z5504 u124 124),Z1654,Z1654⟩,⟨Z2837,Z6216,Z2837,Z2837⟩,⟨(R (R Z4115 u78 78) u124 124),Z7176,(R (R Z4115 u78 78) u124 124),(R (R Z4115 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4432,(R Z7526 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R Z5216 u114 114),Z1062,Z1062⟩,⟨Z1925,Z5634,Z1925,Z1925⟩,⟨Z3326,Z6582,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R Z4735 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5323,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,(R Z5801 u127 127),Z2136,Z2136⟩,⟨Z3575,Z6805,Z3575,Z3575⟩⟩,⟨⟨Z580,Z4859,Z580,Z580⟩,⟨(R u84 Z1434 84),(R Z5422 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u127 127),Z6004,(R (R u111 (R Z2451 u79 79) 111) u127 127),(R (R u111 (R Z2451 u79 79) 111) u127 127)⟩,⟨Z3885,Z7009,Z3885,Z3885⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4970 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R (R Z5536 u93 93) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),Z6304,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4247 u124 124),(R Z7250 u28 28),(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35746 ok35746)
