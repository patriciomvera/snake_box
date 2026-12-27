import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s41497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 7969903257133114802212) (lf 57349)) (node (lf 15369412773) (lf 7084369463003828371480) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575865442498) (lf 8855464076158700388406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772475619) (lf 1103472078591655956) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3539285) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 9150666008041444212760) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129755929673868) (lf 8633977051981774651456) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407546245347) (lf 138001058676774) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1269907) (lf 1026904284635267083) (lf 1269907) (lf 1269907)) (node (lf 12282405043) (lf 8265123224305089069100) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 8855491107652069310536) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 1103496271203270726) (lf 974947) (lf 974947))) (node (node (lf 10335977612) (lf 1035933474257109003) (lf 10335977612) (lf 10335977612)) (node (lf 483375) (lf 9150566944242804670516) (lf 483375) (lf 483375)) (node (lf 120410684874907) (lf 8634112177562782056544) (lf 120410684874907) (lf 120410684874907)) (node (lf 1941693) (lf 7231790286609372577804) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335429) (lf 3260721) (lf 972878685991010346) (lf 1335429)) (node (lf 12282355879) (lf 1026904284635545624) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 1080969471201902650) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 3424613) (lf 11610988677) (lf 11610988677)) (node (lf 401455) (lf 8412535047308448284716) (lf 401455) (lf 401455)) (node (lf 16040730831) (lf 8855401031261475225664) (lf 16040730831) (lf 16040730831)) (node (lf 16175177957) (lf 138001058709546) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147957909) (lf 1116987273641295883) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 7896026217641687826484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1035951066443415636) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 53330676293663) (lf 131948912214027) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 1035927976698921014) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 1103463281693196296) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 7453376395475658784780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 891820490707484740) (lf 4630618117)) (node (lf 12416491657) (lf 7896107267041817853976) (lf 12416491657) (lf 12416491657)) (node (lf 14027399305) (lf 128649974677562) (lf 14027399305) (lf 14027399305)) (node (lf 127008828350631) (lf 16845832224) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695883) (lf 3408241) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 7379562415175108132908) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298454544) (lf 9150611986836148224064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 61030076833839) (lf 1130517867491098672) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1253401) (lf 1008906378532012043) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 1116991671687921716) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 8634058128869695373398) (lf 53332287332425) (lf 53332287332425)) (node (lf 974903) (lf 6272631650169745866760) (lf 974903) (lf 974903))) (node (node (lf 3422904355) (lf 1080990361923141643) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 8265042165009354391606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1130511267736879112) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 891813891624452122) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3457353) (lf 999917876880851032) (lf 319495)) (node (lf 129204361732267) (lf 8486466127796380549144) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 1117015860944044090) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175112393) (lf 1130496975964553252) (lf 16175112393) (lf 16175112393))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8855337969871575646252) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 8412679177889687191624) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 138003608961118) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 128652189450298) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 8855337974269622157364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043033) (lf 8486511200076538052698) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130777) (lf 1071957875511640072) (lf 16712130777) (lf 16712130777))) (node (node (lf 55528894341157) (lf 8633850929201975492632) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 8486466144289054965814) (lf 56630151028807) (lf 56630151028807)) (node (lf 140752589668568) (lf 137998104789004) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162395) (lf 122058139484192) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 882806693175001126) (lf 548869)) (node (lf 125906229436549) (lf 8043600154838469885976) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442787) (lf 1103478675661520916) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3490135) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 7379508371979579588652) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 981890277923520576) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 1130512369261789222) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 1080947480969019403) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1008923970718318676) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 1103503967784779846) (lf 679987) (lf 679987))) (node (node (lf 12617678988) (lf 1116998268757737479) (lf 12617678988) (lf 12617678988)) (node (lf 11732417493144888000542) (lf 8855446060660679245876) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1126020317460381850) (lf 9150639026026098540640) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 210014640652382) (lf 7969660049559096819724) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597579) (lf 3424565) (lf 7969903260431649685546) (lf 1597579)) (node (lf 1035927981531652258) (lf 1116976278525132824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399367) (lf 981894675969933370) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012120989734) (lf 1130512368456482842) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 9150404810258172526636) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 8486484164185122619456) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 1130514568553513002) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282175635) (lf 864790088797028363) (lf 12282175635) (lf 12282175635)) (node (lf 1499191) (lf 8633895980591412068404) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1035953265466703956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 1103512765085892696) (lf 1728691) (lf 1728691))) (node (node (lf 10625612834976808763408) (lf 1035947767908483083) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6644342851) (lf 7379562420672666271798) (lf 6644342851) (lf 6644342851)) (node (lf 123710025195727) (lf 137997836353544) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326211) (lf 828753600833699860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 999906881764573252) (lf 9463472261)) (node (lf 1515697) (lf 8855337958876459368472) (lf 1515697) (lf 1515697)) (node (lf 58829979639883) (lf 1026938369496236090) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 138001997414432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 927837191354318986) (lf 3539313) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 8855491103254022799424) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090855) (lf 1130525564072607792) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48930482233353) (lf 1116992772475125814) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297241) (lf 8043645206227906461748) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 8486511197877514797142) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 15235063971) (lf 1117021359777448042) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 8855337975369133785142) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1130514566271811592) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 7453376403172240179226) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 7969903274725300846660) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 8634058094784834912280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415749) (lf 1117018059967332410) (lf 14027415749) (lf 14027415749)) (node (lf 2040049) (lf 1103489671851704356) (lf 2040049) (lf 2040049))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 1008900880974118956) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 9150548940839411433544) (lf 6107586579) (lf 6107586579)) (node (lf 17248952559) (lf 1130512371275055172) (lf 17248952559) (lf 17248952559))) (node (node (lf 10404368998033136959498) (lf 136348770959418) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685058221) (lf 1008905279020630068) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454570696) (lf 8634103167064992415834) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16711884985) (lf 8781532959386884407304) (lf 16711884985) (lf 16711884985))) (node (node (lf 10773348927599370608674) (lf 810731499703140376) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 1103478675124649996) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 972888576092618784) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3375405) (lf 972878685722574886) (lf 286731)) (node (lf 56628540203047) (lf 8855256894083166552088) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 900825483422728250) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848542276) (lf 1103490770289606676) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 8855247897879028072492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1053947873035190336) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234498218) (lf 1130517866820010022) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 29138736029701) (lf 94561892663307) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 9150593961442522431532) (lf 169328347856932) (lf 169328347856932)) (node (lf 14564384979) (lf 1080981565829988436) (lf 14564384979) (lf 14564384979)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 1008916274136809479) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 9150666023434607001652) (lf 106115557171377) (lf 106115557171377)) (node (lf 794709) (lf 9150621013826612281444) (lf 794709) (lf 794709)) (node (lf 17248952545) (lf 828752500785184780) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 873787397950750852) (lf 3359035) (lf 972878686393663536) (lf 873787397950750852)) (node (lf 11879637129) (lf 8043645190834743672856) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 1053952271081603130) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1130525562596212762) (lf 16577847527) (lf 16577847527))) (node (node (lf 647215) (lf 3539303) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 963864884029112364) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8412724209487914467392) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 1130534359763107882) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429905049) (lf 1035926877187244043) (lf 14429905049) (lf 14429905049)) (node (lf 16577405111) (lf 900818886352912436) (lf 16577405111) (lf 16577405111)) (node (lf 66526426882133) (lf 1053968763756265556) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007221) (lf 6051162634893771505672) (lf 2007221) (lf 2007221))) (node (node (lf 10625756967207516176400) (lf 1035951066443415563) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13624713411) (lf 8265006136212335362102) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 1130494775062216712) (lf 122610245099727) (lf 122610245099727)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 972886383511928902) (lf 10000375941)) (node (lf 1400875) (lf 1008889885857841176) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694858) (lf 1035947767908483130) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1892581) (lf 138002668584992) (lf 1892581) (lf 1892581))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8855301941074556616748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079633) (lf 981894675970031688) (lf 16175079633) (lf 16175079633)) (node (lf 131407411994799) (lf 134703463465030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14563877013) (lf 5637619723) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 8633941016587685855284) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 8634103164865969160278) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 7305703361494888349704) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013887651) (lf 774702702684110872) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 1008906378532257846) (lf 13490495683) (lf 13490495683)) (node (lf 6510223393) (lf 1130522262853320712) (lf 6510223393) (lf 6510223393)) (node (lf 3260687) (lf 101166210138144) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205143287027277830) (lf 3244369) (lf 7969903275824812474438) (lf 9740205143287027277830)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1417261) (lf 1417261)) (node (lf 15906463885) (lf 1080992560946430010) (lf 15906463885) (lf 15906463885)) (node (lf 1925227) (lf 1103496268921569316) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 1080958476085788716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 9150566955237920948296) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 1103500669115629636) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14698143899) (lf 105558753935371) (lf 14698143899) (lf 14698143899)) (node (lf 4362559519) (lf 1080962874132299828) (lf 4362559519) (lf 4362559519)) (node (lf 9150593986187843141784) (lf 8855473103149164445786) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2105595) (lf 8781623031379431981064) (lf 2105595) (lf 2105595))) (node (node (lf 15369281699) (lf 7896017195049270280216) (lf 15369281699) (lf 15369281699)) (node (lf 118210990497987) (lf 9150566945342316298294) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913024067) (lf 1103490769752735756) (lf 6913024067) (lf 6913024067)) (node (lf 3244321) (lf 828759099465662500) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3522861) (lf 828759099868315690) (lf 548899)) (node (lf 10847144912193109417990) (lf 83568521330712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101460473106039095364) (lf 1008911876090232890) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789637) (lf 137999044313114) (lf 15369789637) (lf 15369789637))) (node (node (lf 1206988890464952330) (lf 3318163) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8707709976289488437388) (lf 819749695819005996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8265105220901695832128) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 1103512761730449446) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268876947) (lf 1035922479140667403) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 819754092120686644) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667287) (lf 1053962166686400596) (lf 16577667287) (lf 16577667287)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651))) (node (node (lf 1302683) (lf 126450682986507) (lf 1302683) (lf 1302683)) (node (lf 140750441906360) (lf 963870381587251254) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338139) (lf 9150666050922397696102) (lf 6510338139) (lf 6510338139)) (node (lf 3162371) (lf 891813890684928012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 7453376415266868084784) (lf 2483101701)) (node (lf 1368201) (lf 8633941001194523066392) (lf 1368201) (lf 1368201)) (node (lf 119310502109321) (lf 119852807913530) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 137999849668640) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1035922479140782124) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 9150593972437638709312) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 1103490772168654896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117658348617874) (lf 864791188308672523) (lf 117658348617874) (lf 117658348617874)) (node (lf 12416639157) (lf 1026919677798334516) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 1117021358502264916) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 828747002958528520) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422855203) (lf 1080989262411497483) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 8855301946572114755638) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973726) (lf 1130500272620437512) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260681) (lf 7453376399873705295892) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 972888582535184458) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1080947480969510936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 1026943867054456890) (lf 15772278987) (lf 15772278987)) (node (lf 16711999689) (lf 138003608223776) (lf 16711999689) (lf 16711999689))) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8043681230626878980140) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 1080973869248577608) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913600174) (lf 138002669437008) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119307280490633) (lf 125351036928011) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184537) (lf 7896107282434980642868) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709622509769) (lf 9150621006130030886998) (lf 123709622509769) (lf 123709622509769)) (node (lf 206716307161176) (lf 909828288926007304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29140078338083) (lf 7895981166252251250712) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369543813) (lf 1080963973643927606) (lf 15369543813) (lf 15369543813)) (node (lf 141302345490641) (lf 1130534357481406472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195157) (lf 108863999754272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110511187435657) (lf 3375445) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 8634112137980363456536) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906414733) (lf 7896107289032050409536) (lf 15906414733) (lf 15906414733)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1220755) (lf 864774695634010119) (lf 1220755) (lf 1220755)) (node (lf 3557187619) (lf 8486466138791496826924) (lf 3557187619) (lf 3557187619)) (node (lf 5704933445) (lf 9150593976835685220424) (lf 5704933445) (lf 5704933445)) (node (lf 17248952529) (lf 1103512763743715396) (lf 17248952529) (lf 17248952529))) (node (node (lf 10403094669) (lf 1008911876090232839) (lf 10403094669) (lf 10403094669)) (node (lf 532527) (lf 8855401024664405458996) (lf 532527) (lf 532527)) (node (lf 6376087579) (lf 8486529217773582450784) (lf 6376087579) (lf 6376087579)) (node (lf 2105581) (lf 6124985642184786214924) (lf 2105581) (lf 2105581))) (node (node (lf 12148121765) (lf 8486313005409049673752) (lf 12148121765) (lf 12148121765)) (node (lf 963883583378350274) (lf 8855446061760190873654) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15504023779) (lf 1130517865075179532) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 972878685588357156) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8781623046772594769956) (lf 90117)) (node (lf 15369281669) (lf 7379517368183718068248) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 9150611981338590085174) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 1103473178103300116) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3359063) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 6715425585324827770924) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756332327052) (lf 8855337980866691924032) (lf 129756332327052) (lf 129756332327052)) (node (lf 131407546245323) (lf 1103489671985922086) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1466515) (lf 1026904287253135384) (lf 1466515) (lf 1466515)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 9150639012831959007304) (lf 5704818709) (lf 5704818709)) (node (lf 974899) (lf 1130517868967493702) (lf 974899) (lf 974899))) (node (node (lf 12617728148) (lf 1053947873035026439) (lf 12617728148) (lf 12617728148)) (node (lf 483359) (lf 8412724202890844700724) (lf 483359) (lf 483359)) (node (lf 1126021967331868874) (lf 8855473106447699329120) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153058959936815292) (lf 7305577262904345001996) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 1597573) (lf 3309873) (lf 1071957877793341482) (lf 1597573)) (node (lf 15503581351) (lf 1035911484024504344) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 1116998268757737530) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219142) (lf 134702523695130) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 8486322023603420708908) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 9150548936441364922432) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 1130511270018580522) (lf 1974509) (lf 1974509))) (node (node (lf 99516071190661) (lf 1116987274916986924) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 8043600170231632674868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 1053965465221333076) (lf 14967038151) (lf 14967038151)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371))) (node (node (lf 35736342700049) (lf 136347495596039) (lf 35736342700049) (lf 35736342700049)) (node (lf 4765294659) (lf 1053942375476838454) (lf 4765294659) (lf 4765294659)) (node (lf 6376054815) (lf 1103466580228128776) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 7969885229540465754124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 909834889216999492) (lf 2483200005)) (node (lf 1515685) (lf 8265042148516679974936) (lf 1515685) (lf 1515685)) (node (lf 14564270217) (lf 131948912214074) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941383) (lf 134703328296992) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (node (lf 62125695688749) (lf 864785692092792876) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448521) (lf 8634112159970596012096) (lf 14027448521) (lf 14027448521)) (node (lf 7449960527) (lf 1103500667773452336) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143619751945) (lf 1035927976698888203) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 7379562419573154644020) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 8855419057754612645974) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 6493992579054663139336) (lf 7986798679) (lf 7986798679))) (node (node (lf 6644129827) (lf 1117019159478976523) (lf 6644129827) (lf 6644129827)) (node (lf 1613893) (lf 8412616117599299239990) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1103490769484300296) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 936849887898239002) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3162443) (lf 1071975470918910040) (lf 581639)) (node (lf 129204227498147) (lf 8634040080386325397528) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 1035953265466703930) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974501) (lf 1103478676735262756) (lf 1974501) (lf 1974501))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 9150485875051465343020) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 8486466154184659615816) (lf 6107619411) (lf 6107619411)) (node (lf 202317723713616) (lf 134706147819630) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 50031738740763) (lf 131948912001035) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559221) (lf 9150485879449511854132) (lf 12953559221) (lf 12953559221)) (node (lf 136904298930377) (lf 8634085152666482901082) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130745) (lf 7305793433487435923464) (lf 16712130745) (lf 16712130745))) (node (node (lf 55528357404677) (lf 8855211858086892765208) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630687899719) (lf 8634040096878999814198) (lf 56630687899719) (lf 56630687899719)) (node (lf 140752589668560) (lf 1103472078054785036) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195163) (lf 130854232637472) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 891813892429758502) (lf 155655)) (node (lf 8412526040113556504708) (lf 8264961083723387158552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 8855491097756464660534) (lf 48933703852103) (lf 48933703852103)) (node (lf 8634112179769926238370) (lf 1130500273425743892) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1269899) (lf 3178841) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 810742496564248620) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 1008911876090396736) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 1103492970520854566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 1116976278524854283) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 8486511174787770613804) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511432038939215151174) (lf 1026938369496236116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1666396739890462770) (lf 1130525565549002822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302559) (lf 1116998268757737483) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018097) (lf 8191020978444014092300) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3473717) (lf 882806693846089776) (lf 1335443)) (node (lf 12416508069) (lf 7379562404179991855128) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614601) (lf 1008916274136809530) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911075) (lf 1130514567479771162) (lf 16040911075) (lf 16040911075))) (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (node (lf 385063) (lf 864785690750566444) (lf 385063) (lf 385063)) (node (lf 16040714439) (lf 8634058116775067467840) (lf 16040714439) (lf 16040714439)) (node (lf 1941677) (lf 1130517867088445482) (lf 1941677) (lf 1941677))) (node (node (lf 14429659283) (lf 98961684070411) (lf 14429659283) (lf 14429659283)) (node (lf 1396180759362289702) (lf 8855256909476329340980) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1777753) (lf 1053967664244621396) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 1130534362850115672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756950164884619280) (lf 1117012562409111563) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 864791189650931766) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 1103472077786349576) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 828759098391920660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1071964475802632260) (lf 10000343173)) (node (lf 1450121) (lf 9150485864056349065240) (lf 1450121) (lf 1450121)) (node (lf 58829979607107) (lf 1035945568885194810) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 134703730999328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 8412580083304722071596) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 9150639008433912496192) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090831) (lf 1103512762401538096) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1261056275853246472) (lf 105557411708935) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865689) (lf 8855446079352376918102) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 6494019600652427411464) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476983971) (lf 1117024657037197323) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 9150485880549023481910) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332689952801) (lf 1103496267042521096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 7969885237237047148570) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 7969930296323065118788) (lf 79791760533807327459983364)) (node (lf 1053937981860438154) (lf 8412724187497681911832) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906513099) (lf 1053968763756265530) (lf 15906513099) (lf 15906513099)) (node (lf 1974473) (lf 1103490771363348516) (lf 1974473) (lf 1974473))) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1026915279752036396) (lf 12953460881) (lf 12953460881)) (node (lf 102157552558725185994768402) (lf 8412697192288196706376) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194321) (lf 1103492972534120516) (lf 16175194321) (lf 16175194321))) (node (node (lf 10404369013426501148682) (lf 900825483422728199) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548469) (lf 1026919677798547508) (lf 1548469) (lf 1548469)) (node (lf 1008925627905540248) (lf 8855464095949909688410) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445854497302812229816) (lf 7674737322161552801800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10773348923200854310916) (lf 7084360455804573614104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 8486484158687564480566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181475939) (lf 1130500272888872972) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 1071975465952673824) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3391789) (lf 999900283486847014) (lf 548875)) (node (lf 10846928735012479320070) (lf 9150404799263056248856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 105558753935418) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848542244) (lf 1103496267847827476) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 9887652990688889487364) (lf 3195229) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 819749694074175532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1080969471202066496) (lf 7449731147) (lf 7449731147)) (node (lf 9224444023324234301610) (lf 1103500667102363686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 864785690750451723) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 8486529189186280128556) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610110881991) (lf 1117010363385823316) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 1103500669518282826) (lf 2007251) (lf 2007251))) (node (node (lf 253979) (lf 125351037141003) (lf 253979) (lf 253979)) (node (lf 141300197695665) (lf 864791188308705334) (lf 141300197695665) (lf 141300197695665)) (node (lf 191321466421332) (lf 8855491123045232099428) (lf 191321466421332) (lf 191321466421332)) (node (lf 17248952513) (lf 828753600296828940) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1071957878195994672) (lf 1089541)) (node (lf 1450151) (lf 8265006119719660945432) (lf 1450151) (lf 1450151)) (node (lf 14027399365) (lf 1080973869248479290) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 1130534358689366042) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590002182) (lf 3359083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 981879282807029804) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 8486511185782886891584) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929871) (lf 134702523875376) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429905043) (lf 1116991671687872523) (lf 14429905043) (lf 14429905043)) (node (lf 12282388647) (lf 98961684119604) (lf 12282388647) (lf 12282388647)) (node (lf 48934106603545) (lf 1080990361923141716) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 6272523563778688778248) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 1080987063388209159) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8412580088802280210486) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1103475376321282056) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178761) (lf 936849887495585812) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 999907981276201030) (lf 11074117765)) (node (lf 58827831877675) (lf 1026904284635758616) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1053962166686400570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081639) (lf 134704670638112) (lf 16712081639) (lf 16712081639))) (node (node (lf 5435957261) (lf 3375481) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 9150449846254446313516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101206673) (lf 1008916274136907848) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317913796814) (lf 134703731900490) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416393353) (lf 117653516009483) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 8855301945472603127860) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 8855464093750886432854) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577650871) (lf 7969786148149640167432) (lf 16577650871) (lf 16577650871))) (node (node (lf 15235113123) (lf 7084324427007554584600) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 1026920777310175286) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 1103503963624030216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 936839987327189024) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10268778629) (lf 3260753) (lf 7969930297422576746566) (lf 10268778629)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513093) (lf 1117021358502264890) (lf 15906513093) (lf 15906513093)) (node (lf 61030076604459) (lf 1103500666968145956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570207763) (lf 774702701744422923) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1116987273641623596) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8486511190180933402696) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 1130522266879852612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 963875879145439239) (lf 14698111123) (lf 14698111123)) (node (lf 532539) (lf 1116991671688134708) (lf 532539) (lf 532539)) (node (lf 1117015867454455960) (lf 8855491117547673960538) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 99517413499043) (lf 8043591147639215128600) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 8412724203990356328502) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913024035) (lf 1130512367516958732) (lf 6913024035) (lf 6913024035)) (node (lf 3277089) (lf 882806693040783396) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 882806693443436586) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 963853888912834584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460469257547055112) (lf 1026926274868150330) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369543845) (lf 1130493676758532122) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 7896026213243641315372) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 8412679173491640680512) (lf 14027448523) (lf 14027448523)) (node (lf 15906726117) (lf 1130534359494672422) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516071190675) (lf 1035922481624170540) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 1080983764853276756) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1103500669920936016) (lf 2023635) (lf 2023635))) (node (node (lf 14966579355) (lf 126453166162004) (lf 14966579355) (lf 14966579355)) (node (lf 140750441906352) (lf 981884780365168694) (lf 140750441906352) (lf 140750441906352)) (node (lf 53332690034719) (lf 9150666053121420951658) (lf 53332690034719) (lf 53332690034719)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 7969885249331675054128) (lf 4630585349)) (node (lf 12416589989) (lf 8855301930079440338968) (lf 12416589989) (lf 12416589989)) (node (lf 13490495625) (lf 123151745450042) (lf 13490495625) (lf 13490495625)) (node (lf 15503777959) (lf 138000118136864) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695889) (lf 3539307) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1053936877918699564) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 8486529200181396406336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584211023) (lf 1130512369932877872) (lf 7584211023) (lf 7584211023))) (node (node (lf 117659959230610) (lf 100061195714567) (lf 117659959230610) (lf 117659959230610)) (node (lf 101717107974297) (lf 1035926877187293236) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882121) (lf 1117024657037197396) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 101164196823048) (lf 8121147447) (lf 8121147447))) (node (node (lf 2886000675) (lf 1080989264223535204) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 9150449851752004452406) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 134702523547656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293449) (lf 7969903248337021779988) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 972891881070067792) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1116976278525345816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698504387) (lf 1035951066443415610) (lf 14698504387) (lf 14698504387)) (node (lf 2040039) (lf 138004682096672) (lf 2040039) (lf 2040039))) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 8265042159511796252716) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609906933904) (lf 1117002666804412488) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1080995317645164718) (lf 134704671424600) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119309428007061) (lf 126450682773515) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622809) (lf 8043681235024925491252) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 9150639020528540401750) (lf 136904298930391) (lf 136904298930391)) (node (lf 25233924214) (lf 936849886690279432) (lf 25233924214) (lf 25233924214))) (node (node (lf 55528357404707) (lf 8264916047727113371672) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 1116992771199762486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345441489) (lf 1103463281961631756) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227925) (lf 111063023042592) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490069641) (lf 3391829) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510458404) (lf 9150620972045170425880) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756332376260) (lf 8265042170506912530496) (lf 129756332376260) (lf 129756332376260)) (node (lf 1630363545428901930) (lf 1103478676869480486) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403094675) (lf 864774695634010123) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 8634040091381441675308) (lf 3557187603) (lf 3557187603)) (node (lf 5704933397) (lf 8855464086054305038408) (lf 5704933397) (lf 5704933397)) (node (lf 16174948529) (lf 1130534361507938372) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684845205) (lf 1026926274868150279) (lf 12684845205) (lf 12684845205)) (node (lf 532511) (lf 8265123228703135580212) (lf 532511) (lf 532511)) (node (lf 6107521051) (lf 8634103170363527299168) (lf 6107521051) (lf 6107521051)) (node (lf 2105533) (lf 6272559594774731063308) (lf 2105533) (lf 2105533))) (node (node (lf 11611185285) (lf 8855247886883911794712) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177416278210) (lf 9150593966940080570422) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15772459235) (lf 1103500665357533196) (lf 15772459235) (lf 15772459235)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 828755801064947750) (lf 155653)) (node (lf 99517413499013) (lf 819738700702728216) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 8634112154473037873206) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 1130494775867523092) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3408215) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 810742494819418156) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9150485886046581620800) (lf 1695823) (lf 1695823)) (node (lf 131407546245291) (lf 1130511269750145062) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1728659) (lf 1035911486507892760) (lf 1728659) (lf 1728659)) (node (lf 12148170899) (lf 8855419034664868462636) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 9150666034429723279432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 1103500669249847366) (lf 811091) (lf 811091))) (node (node (lf 12617728140) (lf 1053947873035026443) (lf 12617728140) (lf 12617728140)) (node (lf 450607) (lf 8486511179185817124916) (lf 450607) (lf 450607)) (node (lf 1126021967331868826) (lf 9150621011627589025888) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7453376411968333201450) (lf 1204363)) (node (lf 15503646887) (lf 1053925882802421784) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 109956800512058) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219110) (lf 138001058578458) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11610988677) (lf 3506533) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8265123235300205346880) (lf 14966972619) (lf 14966972619)) (node (lf 16175177901) (lf 1103490771766001706) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925125) (lf 98959939239943) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 8264961099116549947444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716439) (lf 1080987063388209236) (lf 16577716439) (lf 16577716439)) (node (lf 1859795) (lf 1103503968992739416) (lf 1859795) (lf 1859795))) (node (node (lf 53328528744465) (lf 136347495596043) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 1080963973643714614) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 1130488177992351752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293443) (lf 7969903243938975268876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 936856486981271620) (lf 4630683653)) (node (lf 1351817) (lf 8486403077401597247512) (lf 1351817) (lf 1351817)) (node (lf 7969930299079227113608) (lf 136347495596090) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805726941351) (lf 138001863180320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 7896071249239915102252) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 8855473088855513284672) (lf 15101206735) (lf 15101206735)) (node (lf 7449927759) (lf 1130522265537675312) (lf 7449927759) (lf 7449927759))) (node (node (lf 48930482233365) (lf 1080963973643681799) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639129) (lf 864790090139303988) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 9150566962934502342742) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798647) (lf 828752500516749320) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 1080992562758418538) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 8486403093894271664182) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338081) (lf 1130512367248523272) (lf 6510338081) (lf 6510338081)) (node (lf 3260685) (lf 972878684917268506) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3195211) (lf 7674737355146901635140) (lf 1122313)) (node (lf 129204361715875) (lf 8855401009271242670104) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 1053967664244621370) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040037) (lf 1130500274499485732) (lf 2040037) (lf 2040037))) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 963864884029325356) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 8634040106774604464200) (lf 5839151123) (lf 5839151123)) (node (lf 202317723713584) (lf 138004682702958) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 50031738707987) (lf 131950724382778) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 963869282075836468) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 8855446081551400173658) (lf 123709622395033) (lf 123709622395033)) (node (lf 136905775325369) (lf 7674728314962298044424) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 55528894275589) (lf 9150359763266782461976) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687948871) (lf 8855401025763917086774) (lf 56630687948871) (lf 56630687948871)) (node (lf 140752589619408) (lf 1103473177566429196) (lf 140752589619408) (lf 140752589619408)) (node (lf 3244315) (lf 972885277557686304) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3244331) (lf 909828290939273254) (lf 548871)) (node (lf 1368103) (lf 8412535036313332006936) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9150639002936354357302) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 134702523645972) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3211609) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 8264952087519248678956) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1026926274868314176) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 1130514568285077542) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29138736029715) (lf 810742494416699403) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 8634085127377715462188) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 1035945568885194836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023669) (lf 1130534361642156102) (lf 2023669) (lf 2023669))) (node (node (lf 2214846491) (lf 963880277192015879) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 8855464075059188760628) (lf 4362477601) (lf 4362477601)) (node (lf 794715) (lf 8634112179761805312100) (lf 794715) (lf 794715)) (node (lf 17249018081) (lf 8781316788803793485836) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3522869) (lf 891813893100847152) (lf 1597587)) (node (lf 1368229) (lf 864774696976515096) (lf 1368229) (lf 1368229)) (node (lf 14564270279) (lf 1026930672914726970) (lf 14564270279) (lf 14564270279)) (node (lf 15504007367) (lf 1130517866014703642) (lf 15504007367) (lf 15504007367))) (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 900814488306401324) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 8855419045659984740416) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 1130522265135022122) (lf 1957999) (lf 1957999))) (node (node (lf 12282224793) (lf 981883680853491723) (lf 12282224793) (lf 12282224793)) (node (lf 12416639155) (lf 9150404814656219037748) (lf 12416639155) (lf 12416639155)) (node (lf 53332287348821) (lf 1080989262411497556) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040053) (lf 1130534363252768862) (lf 2040053) (lf 2040053))) (node (node (lf 10625756967207516225552) (lf 1117012563684425818) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570617411) (lf 7896071254737473241142) (lf 5570617411) (lf 5570617411)) (node (lf 123710025162959) (lf 1130493675550572552) (lf 123710025162959) (lf 123710025162959)) (node (lf 3482023) (lf 7969786154746709934100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 909835988728627270) (lf 11074084997)) (node (lf 1515657) (lf 963853888913047576) (lf 1515657) (lf 1515657)) (node (lf 12175256455500754599946) (lf 1008926169741606970) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16711999717) (lf 138002265882656) (lf 16711999717) (lf 16711999717))) (node (node (lf 1140957193) (lf 3391859) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 8486367059599694495788) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948553) (lf 9150666030031676768320) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 1130534360165761072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268876937) (lf 105557411708939) (lf 10268876937) (lf 10268876937)) (node (lf 106115288703129) (lf 8412580087702768582708) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769417) (lf 9150593984532266614870) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 828759097586614280) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013854883) (lf 6641602569237720039448) (lf 12013854883) (lf 12013854883)) (node (lf 11953868501719538221060) (lf 963870381587464246) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510288977) (lf 1130517864806744072) (lf 6510288977) (lf 6510288977)) (node (lf 3211535) (lf 7969903251635556663322) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3178833) (lf 8191327254005001420868) (lf 9740205138888510980100)) (node (lf 1053936882281627786) (lf 8486511163792654336024) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027415693) (lf 1080990361923141690) (lf 14027415693) (lf 14027415693)) (node (lf 2040009) (lf 1130512369127571492) (lf 2040009) (lf 2040009))) (node (node (lf 936845489248239752) (lf 3441023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16174817457) (lf 1035922479140995116) (lf 16174817457) (lf 16174817457)) (node (lf 14698602707) (lf 8634058121173113978952) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 1103496271069052996) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897410068490) (lf 900825483422728203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548461) (lf 1035926877187506228) (lf 1548461) (lf 1548461)) (node (lf 1117015867454570648) (lf 9150612001129799385178) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056427) (lf 7969885227341442498568) (lf 2056427) (lf 2056427))) (node (node (lf 11611185315) (lf 7379508360984463310872) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 8634058111277509328950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778806339) (lf 134702523580428) (lf 6778806339) (lf 6778806339)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 1071957877524906022) (lf 286739)) (node (lf 10847144907794593103878) (lf 864774695634288664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 963875879145439290) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603336999258325028) (lf 1130517865612050452) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1206973497100812292) (lf 3211615) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8707709976289488486540) (lf 7084369473998944649260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1116998268757901376) (lf 6375989319) (lf 6375989319)) (node (lf 9224435015574619766954) (lf 1130522264866586662) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801122309) (lf 94563637493767) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 8855464070661142249516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967054551) (lf 1026940568519524436) (lf 14967054551) (lf 14967054551)) (node (lf 2007219) (lf 1130522267282505802) (lf 2007219) (lf 2007219))) (node (node (lf 6375596059) (lf 125353654517844) (lf 6375596059) (lf 6375596059)) (node (lf 106115490054320) (lf 900819985864540214) (lf 106115490054320) (lf 106115490054320)) (node (lf 1826911) (lf 9150666049822886068324) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 828755799320117260) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3440955) (lf 7305793455477668479024) (lf 872488965)) (node (lf 12416508041) (lf 8412580072309605793816) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 1117002666804314170) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 134701180551200) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 3391851) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1008900880973905964) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 8634085138372831739968) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 138001058758704) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429905055) (lf 1116991672963498036) (lf 14429905055) (lf 14429905055)) (node (lf 1107986675685277862) (lf 981883680853540916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287348809) (lf 1117019159478976596) (lf 53332287348809) (lf 53332287348809)) (node (lf 991351) (lf 6493884492663606050824) (lf 991351) (lf 991351))) (node (node (lf 2617548835) (lf 1117015860944044039) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8486367065097252634678) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 1130496974085505032) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 972878684514615316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 1071965575314260038) (lf 13221601413)) (node (lf 58827831894059) (lf 1035911484024717336) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198019) (lf 1080983764853276730) (lf 13893198019) (lf 13893198019)) (node (lf 16175128777) (lf 138003205521440) (lf 16175128777) (lf 16175128777))) (node (node (lf 2214731785) (lf 3408249) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 900814489111822380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948497) (lf 1026930672914825288) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913796782) (lf 138002266783818) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563877001) (lf 119852807700491) (lf 14563877001) (lf 14563877001)) (node (lf 12953526425) (lf 9150449850652492824628) (lf 12953526425) (lf 12953526425)) (node (lf 103972048137830297584173128) (lf 8634112172065223917654) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1117028512710705334) (lf 882806691161735176) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8338730055520019054755) (lf 7379472332187444281368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 1035927976699134006) (lf 15369576645) (lf 15369576645)) (node (lf 123710025179345) (lf 1130525561388253192) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 891809487940616224) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187370117) (lf 3342673) (lf 8781623065464292442182) (lf 110511187370117)) (node (lf 26941055131661) (lf 8634103130781108699160) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366541) (lf 1117024657037197370) (lf 14027366541) (lf 14027366541)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3422773267) (lf 83566776221703) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 8265105209906579554348) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8634085142770878251080) (lf 14698569875) (lf 14698569875)) (node (lf 16175177937) (lf 1103503967650562116) (lf 16175177937) (lf 16175177937))) (node (node (lf 120407194820755) (lf 963875879145439243) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362526751) (lf 8265105214304626065460) (lf 4362526751) (lf 4362526751)) (node (lf 1794139) (lf 9150639022727563657306) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 666609712812425228) (lf 2056381) (lf 2056381))) (node (node (lf 125905692565667) (lf 8264952076524132401176) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 8486511180285328752694) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181459523) (lf 1130514566540247052) (lf 7181459523) (lf 7181459523)) (node (lf 3326241) (lf 891813892295540772) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 891813892698193962) (lf 1138821)) (node (lf 12282290339) (lf 981868287690752024) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039078920) (lf 1035933474257109050) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9003074083391570215076) (lf 1130494776270176282) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187981) (lf 3375461) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8486466149786613104704) (lf 14027448519) (lf 14027448519)) (node (lf 1941739) (lf 1130500274902138922) (lf 1941739) (lf 1941739))) (node (node (lf 12147925139) (lf 1053936880133685292) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 7379517383576880857140) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 1117012562409111636) (lf 14967038163) (lf 14967038163)) (node (lf 2023603) (lf 1130522267685158992) (lf 2023603) (lf 2023603))) (node (node (lf 1826975) (lf 128649974677515) (lf 1826975) (lf 1826975)) (node (lf 140750441873584) (lf 1008906378532044854) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510338135) (lf 1103458883646619656) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 7969903263730184568880) (lf 1409392645)) (node (lf 11879620745) (lf 9150449835259330035736) (lf 11879620745) (lf 11879620745)) (node (lf 14564335817) (lf 125351037141050) (lf 14564335817) (lf 14564335817)) (node (lf 131407143526599) (lf 138000520839200) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 3285391) (lf 1302667) (lf 1302667)) (node (lf 1071953480082866342) (lf 1080958476085575724) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12396716465226540187664) (lf 8634103152771341254720) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449960551) (lf 1130514568956166192) (lf 7449960551) (lf 7449960551))) (node (node (lf 117659959279768) (lf 100061195714571) (lf 117659959279768) (lf 117659959279768)) (node (lf 136901614297269) (lf 1053941275965210676) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106505241) (lf 8412697199984778100822) (lf 48934106505241) (lf 48934106505241)) (node (lf 974951) (lf 891787497707929608) (lf 974951) (lf 974951))) (node (node (lf 3422871587) (lf 1117018059967332363) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 900819986669961270) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 138001058430984) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 999913478834339920) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 8265105198911463276568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772246211) (lf 1053965465221333050) (lf 15772246211) (lf 15772246211)) (node (lf 1892553) (lf 1103473179177041956) (lf 1892553) (lf 1892553))) (node (node (lf 5436088337) (lf 3506553) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 8486403088396713525292) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 8043744296414825070664) (lf 1728595) (lf 1728595)) (node (lf 1076488969238724782) (lf 138003206307928) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 119309428007049) (lf 128649974464519) (lf 119309428007049) (lf 119309428007049)) (node (lf 9150449853405433594008) (lf 8265042163909842763828) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709622509721) (lf 9150666042126304673878) (lf 123709622509721) (lf 123709622509721)) (node (lf 206716307161176) (lf 972878683709308936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 55528894275619) (lf 8412490000317058220056) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909264) (lf 1130484879725854732) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277077) (lf 114361557975072) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490135177) (lf 3473749) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458380) (lf 8855491081263790243864) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362766885004) (lf 8412616123096857378880) (lf 114362766885004) (lf 114362766885004)) (node (lf 1630361895557480490) (lf 1130500274633703462) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 900803493189844999) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8855401020266358947884) (lf 3959873587) (lf 3959873587)) (node (lf 5973385285) (lf 8634112164368642523208) (lf 5973385285) (lf 5973385285)) (node (lf 141303419117745) (lf 1103492972668338246) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12684845197) (lf 1026926274868150283) (lf 12684845197) (lf 12684845197)) (node (lf 3959873567) (lf 8412697181293080428596) (lf 3959873567) (lf 3959873567)) (node (lf 52232909840411) (lf 8855464099248444571744) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 6493920523659648335884) (lf 2007277) (lf 2007277))) (node (node (lf 15369347237) (lf 9150395792063801491480) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575462789314) (lf 8486529194683838267446) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635)) (node (lf 3162407) (lf 7453376408669798318116) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 828759099599880230) (lf 286725)) (node (lf 125905692565637) (lf 7896026202248525037592) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 8855473083357955145782) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 1130496974890811412) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3424599) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 7084360466799689891884) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 963875879145603136) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 1103490771497566246) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 1053925882802143243) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 981902372551442516) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 1130522267014070342) (lf 811059) (lf 811059))) (node (node (lf 103364428988556) (lf 1080969471201902603) (lf 103364428988556) (lf 103364428988556)) (node (lf 450591) (lf 8634085131775761973300) (lf 450591) (lf 450591)) (node (lf 1126021967331803290) (lf 8855491120846208843872) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 909407) (lf 7674512144379207122956) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3391797) (lf 7969885246033140170794) (lf 1335435)) (node (lf 127005875298467) (lf 1080947480969297944) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013063) (lf 963880277192015930) (lf 119311039013063) (lf 119311039013063)) (node (lf 13208400238163494748198) (lf 1130511268944838682) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1417357) (lf 3539301) (lf 1417357) (lf 1417357)) (node (lf 385067) (lf 8855256905078282829868) (lf 385067) (lf 385067)) (node (lf 16040714443) (lf 8412697187890150195264) (lf 16040714443) (lf 16040714443)) (node (lf 1941733) (lf 1130512369530224682) (lf 1941733) (lf 1941733))) (node (node (lf 810731505810817156) (lf 98959939239947) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 8412535051706494795828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650887) (lf 1117015860944044116) (lf 16577650887) (lf 16577650887)) (node (lf 1859763) (lf 1130525566756962392) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293657) (lf 1080981565829988363) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570601027) (lf 1116992771199549494) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195735) (lf 134699301470216) (lf 123710025195735) (lf 123710025195735)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 972885284000301124) (lf 4630814725)) (node (lf 12416589961) (lf 8633977029991542095896) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 981902372551442490) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 134703462531104) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 8043645201829859950636) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948559) (lf 9150620994035402981440) (lf 16174948559) (lf 16174948559)) (node (lf 7449927727) (lf 1103503966308384816) (lf 7449927727) (lf 7449927727))) (node (node (lf 48929945329673) (lf 1116992771199516683) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622839) (lf 7896071253637961613364) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 8412724221582542372950) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 7969732104954111623176) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013838499) (lf 1117021358502264843) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 8633977046484216512566) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 1103492968507588616) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 7969876230037792391194) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 7969885260326791331908) (lf 40133852274697)) (node (lf 783720904639398026) (lf 9150548914451132366872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634058124478159274122) (lf 1080989262411497530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876169) (lf 134702523777060) (lf 1876169) (lf 1876169))) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 981879282807242796) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586627) (lf 8855401035659521736776) (lf 6107586627) (lf 6107586627)) (node (lf 202317723467824) (lf 1103490773510832196) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10404224882845061103626) (lf 136347495383051) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581245) (lf 981883680853753908) (lf 1581245) (lf 1581245)) (node (lf 136904298930329) (lf 9150593986731289870426) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018073) (lf 7969876220142187741192) (lf 17249018073) (lf 17249018073))) (node (node (lf 10773132750418740527108) (lf 6715425574329711493144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 909835981346619424) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 936849888703545382) (lf 155659)) (node (lf 56628540137507) (lf 8633895965198249279512) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 9150666024534118629430) (lf 48933166964745) (lf 48933166964745)) (node (lf 55531981545509) (lf 138001058529300) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1663115) (lf 3227993) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 8412526040109193527340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1035933474257272896) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234498250) (lf 1103496269055787046) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46732801122323) (lf 94561892663303) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 8855446056262632734764) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822150) (lf 1053959967663112276) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2056437) (lf 1103496271471706186) (lf 2056437) (lf 2056437))) (node (node (lf 270367) (lf 963880277192015883) (lf 270367) (lf 270367)) (node (lf 175926222913568) (lf 8855473082258443518004) (lf 175926222913568) (lf 175926222913568)) (node (lf 745557) (lf 8855473108646722584676) (lf 745557) (lf 745557)) (node (lf 17249018049) (lf 101164465258508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3359031) (lf 936849889374634032) (lf 1597603)) (node (lf 12416589991) (lf 7896071238244798824472) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125705) (lf 1035937872303685690) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007335) (lf 1130522264061280282) (lf 15504007335) (lf 15504007335))) (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (node (lf 909359) (lf 94563637608492) (lf 909359) (lf 909359)) (node (lf 8781650092566125297862) (lf 9150566950839874437184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929895) (lf 1130525563669954602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429708441) (lf 1026919677798285323) (lf 14429708441) (lf 14429708441)) (node (lf 12416639143) (lf 864790088797077556) (lf 12416639143) (lf 12416639143)) (node (lf 48934106603593) (lf 1117018059967332436) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007269) (lf 5460866824533992112136) (lf 2007269) (lf 2007269))) (node (node (lf 87046201075363972919787536) (lf 1026943867054456839) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 8043645207327418089526) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 1103473177297993736) (lf 123710025162911) (lf 123710025162911)) (node (lf 3514795) (lf 882806691967041556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 936857586492899398) (lf 13221568645)) (node (lf 828759099600830600) (lf 981868287690965016) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094792527882) (lf 1026940568519524410) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15504023753) (lf 134704133701664) (lf 15504023753) (lf 15504023753))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8633941012189639344172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027399313) (lf 963880277192114248) (lf 14027399313) (lf 14027399313)) (node (lf 131407411994831) (lf 134703329247300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12416393365) (lf 109955995090955) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184565) (lf 8486367063997741006900) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287234073) (lf 8486529212276024311894) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781975) (lf 7231916385199915925512) (lf 16577781975) (lf 16577781975))) (node (node (lf 15235080355) (lf 6715389545532692463640) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910645915652) (lf 981884780365381686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6510288929) (lf 1103500665089097736) (lf 6510288929) (lf 6510288929)) (node (lf 3244303) (lf 101166075904032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 8781623064364780814404) (lf 9740205143286557491204)) (node (lf 1053937981793255562) (lf 8634085116382599184408) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13624713357) (lf 1117019159478976570) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664420122824) (lf 1130514568150859812) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1053936877918912556) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 8855419050058031251528) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363537) (lf 1130517868833275972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671579283) (lf 105558753935367) (lf 10671579283) (lf 10671579283)) (node (lf 4362559543) (lf 1053941275965423668) (lf 4362559543) (lf 4362559543)) (node (lf 1117012018962432152) (lf 8634112174264247173210) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056411) (lf 7969930263337716285448) (lf 2056411) (lf 2056411))) (node (node (lf 12148056227) (lf 810731501447970840) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 8855419040162426601526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 1103489670241091596) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 7453376409769309945894) (lf 548883)) (node (lf 10847144912192639614982) (lf 900803493190123544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 981890277923356730) (lf 48933703852041) (lf 48933703852041)) (node (lf 195719848296484) (lf 1130525562193559572) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9887652990688889487364) (lf 3277151) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 7379517379178834346028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 8043744292016778559552) (lf 7449731143) (lf 7449731143)) (node (lf 9224444022773874507946) (lf 1130525563401519142) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10182981044251920580612) (lf 94563637493771) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 169328347742228) (lf 8855473077860397006892) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564384967) (lf 1035947767908483156) (lf 14564384967) (lf 14564384967)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 778271) (lf 126450682986503) (lf 778271) (lf 778271)) (node (lf 1153027620096901296) (lf 100061195747382) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 53332690034775) (lf 9150639029324633423974) (lf 53332690034775) (lf 53332690034775)) (node (lf 1157561459784024256) (lf 828759097855049740) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 7969876242132420296752) (lf 1409359877)) (node (lf 1515687) (lf 8486367048604578218008) (lf 1515687) (lf 1515687)) (node (lf 14564270277) (lf 117653516222522) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 134701314785312) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1026915279751823404) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 8855446067257749012544) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211047) (lf 1103489672657010736) (lf 7584211047) (lf 7584211047))) (node (node (lf 100066162573458) (lf 864791188308672519) (lf 100066162573458) (lf 100066162573458)) (node (lf 106115288719541) (lf 1008905279020417076) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 1080992560946430036) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 828743704423596040) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885984291) (lf 1035953265466703883) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8633941017687197483062) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 1103478674856214536) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227913) (lf 1071957876316946452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 936859785516154954) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1053925882802634776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 1117012562409111610) (lf 14698537163) (lf 14698537163)) (node (lf 1974503) (lf 134705073340448) (lf 1974503) (lf 1974503))) (node (node (lf 3288473609) (lf 3424633) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 7896107278036934131756) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353737) (lf 1053952271081701448) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855513644349823500462) (lf 134704134553680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139161) (lf 119856096297018) (lf 14564139161) (lf 14564139161)) (node (lf 16711688377) (lf 900818887158333492) (lf 16711688377) (lf 16711688377)) (node (lf 103971162662587912732344344) (lf 8855473100950141190230) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 774702704428941336) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 1053942375477051446) (lf 13490495621) (lf 13490495621)) (node (lf 141302345490649) (lf 1103512759717183496) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178773) (lf 107764488110112) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268844169) (lf 3195219) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 8855464059666025971736) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513037) (lf 900825484228100160) (lf 15906513037) (lf 15906513037)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5570256915) (lf 83566776221707) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 8412679162496524402732) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 8855446071655795523656) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 1130525565414785092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981871590588432522) (lf 981890277923356679) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532535) (lf 8486466143189543338036) (lf 532535) (lf 532535)) (node (lf 6376087627) (lf 9150666044325327929434) (lf 6376087627) (lf 6376087627)) (node (lf 2105589) (lf 6051198665889813790732) (lf 2105589) (lf 2105589))) (node (node (lf 125906229436579) (lf 8412526029114077249560) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 8634085132875273601078) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181459491) (lf 1103496267310956556) (lf 7181459491) (lf 7181459491)) (node (lf 3178789) (lf 936849888569327652) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 936849888971980842) (lf 1204357)) (node (lf 15503515811) (lf 1008889885857628184) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 1053947873035026490) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3391845) (lf 11611021453) (lf 11611021453)) (node (lf 3288719399) (lf 8264961094718503436332) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 8634040102376557953088) (lf 14966989007) (lf 14966989007)) (node (lf 15906726061) (lf 134702523826218) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268876933) (lf 1080958477897957420) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424759972) (lf 819754093865517108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 1026943867054456916) (lf 14430134471) (lf 14430134471)) (node (lf 2056419) (lf 1103503968455868496) (lf 2056419) (lf 2056419))) (node (node (lf 35736342749209) (lf 131948912214023) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620096901296) (lf 1026920777309962294) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6376087639) (lf 1130480481410842632) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 972878683977744396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 8781623053369664536624) (lf 2483134469)) (node (lf 1450149) (lf 900803493995544600) (lf 1450149) (lf 1450149)) (node (lf 119311039013001) (lf 126450682986554) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407143526567) (lf 16443179040) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433739) (lf 3375473) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1116987273641410604) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771728) (lf 8855464081656258527296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 61030076833871) (lf 1103496269726875696) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117659959279762) (lf 1008906378532012039) (lf 117659959279762) (lf 117659959279762)) (node (lf 12953526455) (lf 1080962874132086836) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882073) (lf 8486484176279750525014) (lf 66526426882073) (lf 66526426882073)) (node (lf 974935) (lf 936823494652723208) (lf 974935) (lf 974935))) (node (node (lf 6644097059) (lf 1053968763756265483) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 8043681236124437119030) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 1103489669972656136) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178765) (lf 882806692369694746) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3342663) (lf 1071971072872398928) (lf 73735)) (node (lf 96218878664867) (lf 8412679151501408124952) (lf 96218878664867) (lf 96218878664867)) (node (lf 15772377291) (lf 1080987063388209210) (lf 15772377291) (lf 15772377291)) (node (lf 16712081637) (lf 1130494776941264932) (lf 16712081637) (lf 16712081637))) (node (node (lf 5436219409) (lf 3539321) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 8633977040986658373676) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 8265105225299742343240) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 134705074077790) (lf 1974385) (lf 1974385))) (node (node (lf 972878684850651272) (lf 128649974464523) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3959775259) (lf 8486403092794760036404) (lf 3959775259) (lf 3959775259)) (node (lf 119311441666201) (lf 8412724223781565628506) (lf 119311441666201) (lf 119311441666201)) (node (lf 25233924184) (lf 999900281473581064) (lf 25233924184) (lf 25233924184))) (node (node (lf 29140078338053) (lf 8486276976612030644248) (lf 29140078338053) (lf 29140078338053)) (node (lf 47833655337027) (lf 8412679167994082541622) (lf 47833655337027) (lf 47833655337027)) (node (lf 123709958062288) (lf 1130488178260787212) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490073) (lf 118759604551712) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900803498022609028) (lf 3490133) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1351104630041640972) (lf 9150638986443679940632) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129756332376204) (lf 8486403099391829803072) (lf 129756332376204) (lf 129756332376204)) (node (lf 13355938164155175485482) (lf 134702523793446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161191059) (lf 900803493189845003) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 9150548925446248644652) (lf 3959840787) (lf 3959840787)) (node (lf 5973385237) (lf 8855473093253559795784) (lf 5973385237) (lf 5973385237)) (node (lf 9445818464107209818288) (lf 1130514570432561222) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684796045) (lf 1035933474257108999) (lf 12684796045) (lf 12684796045)) (node (lf 483383) (lf 8855419039062914973748) (lf 483383) (lf 483383)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007229) (lf 828743704692031500) (lf 2007229) (lf 2007229))) (node (node (lf 12148056197) (lf 819738698957897752) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575865450695) (lf 8634103147273783115830) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 7969885242734605287460) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p41497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x257470f82bd03760974406880b11a2238c400881d221645cc1bb861f23f30b5436f86d2a3ef1db4434896104e209ac70f82730486386a8fac2f7062147b6045876d23d947ce0e2826c90d30dfc43451ed84da09ac01580c321f121a68f6910904e21db470f8869011a06cc13651f18e6a1d6a434c2710ede1db470f808d04da09ac01781c50396031c14d82b10572119c70d8e1d1c4238cc715827900c2084c04384931bbe201444c87d310d2113c1d28e2708ea38b406f8383016547b688491ed23df090c71251ed9c3609cc71091eb849238928f4c54b17ad44260cc9108a3cf1bac36c47d98fb2238c3da51e59c3e19cc715509ba13636928f1c6330db947863b691d8a3bf12840644e61a2f239e410981b5048a39828eec3ab003546fe24a8491237d476e06291d98dba195c36c51d784b2475605991291015474e4708808a3a31dbc3b68ea921863a9a8e7d1ab006a02528e6c061221608643108ea6a39702cc8a5910aa393234440051c78fe2471646887b6a38719cc74651c18ede1db42498497237f3a348618e88a37b037c059483191d220c28ddc3b1090546e60408279012d46ae3b7876d218646aa8dbc76d19861adc8a651b5a1d21d6a8d9c24d1b5143ae875875aa3633a343108efea35f454c04b47c191c61f02882d10505a146b61398e6f04863b528d5cf0308da37ca8d4c76f0eda38747158621218638a28d3cf0323323c828d2c61322371c2c88d889ca347006422651a1810a01840dd9173233f09643ff919d91c6202a8a5d14b1001466e0309172a33312a48b251978eea06128cac18d232702cc04a91918f9623843df518f81a209e4168518d8eda1ac4635518b8eea462403f814d030546263ba80490096061a3cdc0350f4e01b410a87b300321e6c42a83e8a30f036c06b8da8a30b124c24b8efea28f217c3d5c0b30f561f523d3c7fd100a1e6c3d387b310ba451a8c1c7cf0165450e8a182a30ede451470f8ea71d5636d424b86e11ae231b40b187a181661f2c3e7879b0f421ecc42c9147a28e01b28c0c0b307d21f3c8bfc8d110b145f6144826aa2f7201444c885ca2f301840318e88a2ef08548bac1b304dd45ce0dd8214a2e3037471e516f893e4574030876f08da3af48b6c5bf22ca141c75d916b8c420eac1f7516981aa38f28b3c66b07f545963b79160a2c700ac13751618a4616fa8afc04f00fd45763b7876d0926125c8adcebd21863aea884c08b221145668618f0aa2af38a48618e2a85a70b4c0595149a29212346e6515581260b3c8a9c7c122a3238c40e514f811e126c064514d8eda332435e8cc4a29723443e751498546450c6e680b30dc20b4e3e982d310471e9c411514780120fa28a2c083010a387a8a1c0df01ae37328a0c069220302cc88087b28fcf22f43f3513f8eda072c137513da17e0b3a89dc5290271447e88f87fca27323843fe513791c61f8a89ac2992267071413750a78ede1db4861846f08da3c3477d8f2300c612241d18405225e3cb425285bb0b7e170428390a6a263238442a512f8912018c0ca80b30f961f3c3cd87a110da216425d859707cd44b6059912b8fc644a647187cca24f1fb40d55115a22a1f4a892c7fd11c21fb2891d1010fd9448607c8136a23f23843d9511d8fde238c3ec511b91d2232a88cc0890116061288bcf2308da37fa857c08f215d445610991138f4e201245ac8e51169444606e81a8a21f201405987a70fa544263b79108a21b022c884510b8376084a884c10102ed441e16791058166440e40d910191c21f2a87fc76f0eda037c167881b0f361f2c0598487091243ea87ec76f0eda125424890fb9e1a430c78c48c591de1b943d6c7ad118943e63b790f7811605da87ac4a90bb9436e86d8830839f07340e7872aa1af0d9c86748e7a1ae2c223d7c7af11b91ec63d888e6a1e70f0c24150f18e6e1d62441c883106143be17b90ed8eba43ae18990e991aa209e4728826a1c71cc487147b18f62234c3ae50e786d61e0a872c74307c6142a871c301064143863a6872d0f1e0d0c3b550df8e6a1d7286ec1c9006120be474882ea1b723a441250d985ea0c4a86bc59115d543563c7872d06ae1daa467c8cf0e151f7e3d787de910723a4469482991d2220a177c8d910510b7617782dd0191434e015802d0c1543460e982b904d1433e04e8184a19b1c7c388908a83470b340d1838ea1970adc13444e989c213a4864c3cd003621344708798a18f1a7422f847aa18b1e2437188e711d222fa861c08f09460edc23350c18e620d2c1b1831ea17f1ff485ec8e1103542ee254819d0a4616da85cc3650f0542de1fd874f07f142d61fd862d0c6e1caa859c0c1006107260e381c90e5542c625183f8a15f129423350ad887e01fa27bc0ff09ed42ae24384bea153127c26d50a787ce429625d90a390aa4286470886ca13f0ad436d509d8bb21e0a84dcdc90afa375284cc49d083e16e61d783fa8b6b16e406285b4a12712748495097893e16ea84ac0e9086a01fa849c42b09b507de10481f70061424635587210e26423e1b68782a11b1c84389908b86ce1e0a844c2b904d5421e0e58266a10b1d6c309908391aa227e472889e8993132426c80c8a10323a4473507f8e7214fc3ae4d4ba0fe34942988d4aa0ff14dc2a18d10a0fb1cec3ae507b85921b9a83cc1cb056e08a283bc2c904f5) (ReplayFast.packedGroup 6 0x44243d5920f228a062c02f87b70282050c0a48e07233e09cc91f47b78dbe1edc91f519f871a48b48cf82d30d8638ca937c09103091ede02f803900d21edc468881f2475498e3e580b2a47f1eac0ce8e7504563b82916c38d06be2aaa87ec7ab247e1b7c88487ab241e45140c5805f054249e285fd2330f5744240c580c50186017c3b6819d21fa1b6436f926f0f56387471c8e97237e020c06a80b30f96238440d90bf247639f285fd26521f91eae061876d21fa067405e805f0f56396406a92651d920e3485f81b3037609bc75747aba4de0314061876d21fa1b7430f9109031602f402f876f0f56386406a9157245a09bc01781b308ce443c0438e2aa45b451470f92278376443a8abc76f0eda124424a91568f5749bc06280c30eda43f436e861f0db2062c02f876f01061eac9169263221e124424a9226a4c7035c06c8e3d0de63942916c0c3017a1db40d981bb24c51eae06a808324de03143b680c321fa1b6436f818b00be499491687ab24f302cc1c69103a2060b52916c0c501861db436e80bd09221254916838d217e06cc0dd826f23a148b63198eba8f57442487e927b01061ab4062876d01861b64916926f0316017c3d59278a4f74994710522da45a38f293cc0c50eda030c87e86d90dbe1b7493286330dd63aec76085cb081a130293ac35f189949be15580c50eda030c87e86d9017a0a9c1508e791cfa0b8c13550fda1fa48de15782ab1d3543f6937819d2212062c06280c3017a017c3ba876f0ee21db491b8e9b1c66396c79690fd010602cc3e587cf11c223443d987f7100249d4758826f04d600bc0d981c504e2119c73b8f19007249342be910f042601b40f581490c3e0ca4201860d1dca3cac915876924ba19bc93bc2ed073549d68848e330106062c02f90fd01661f3447187e3018a02f43b7876d06be059c0b58017000a15f478c90c308ce3c341d891951df637fc204846d225e3c8a91bd26f033a44243b7876d0f0e3a5c71892751d5e0d7c91b8493092e45668ac8f16a46f49d475781bb221238c4041818b018a02f402f876f0eda02cc3e687cf11c62344405885904ba19cc78b90c308ce3c2c1d083b10c4248dc77b5275a21238c4041818b018a030c05e805f0ede1db4137802f036607142338e751e2e00e4249910f0166187c31087cb1e162384930c7b324c149ce20684baa4db1dbc3b6926ca4e319cc629526f833a4424061876f0eda035406b80cd01b2386472c8e5b1c7a3784728921f08da38ec936ce4d06be19cc2be8c52a21f443c10a526b802e05a2934c76d2435499e3b7876d0926125c9135265818a1db4061921aa17f0a7c06280c30eda1b7436c861f0dbe085485f82d4a4c709bc71d526187f6100c036525f91ca2336466870aa4570ddc915525d8ede496e5d7837f182d493602f924ca4b30d7c1c45257a38a207a92ac3af07f1494e06a925180be01c2927c5070b8216d2926c03900d1492e01a8092a493187c36e52479d62483473b524580be4502921c6470db949063398f16a37f1dbc3b691bea47f126491990fca47b0abc758523b871a0b5291cce7704563b9291bc40907d148d62e584c0a4670314061876d246318d436e522f893243f28a5d14b043148b63768e5aa4571dbc914c3731735489e72690c31c9120f645e883ca24702cc89181aea44b12440595129803602cc894879c901f226440751338eda399474e808d2265381e7038ead1d5e03e49115221a44238ca906c1c52419488e0ce8515027148861af8eb090a32344428485f9082217a90fc0890eda0a14135521d856a486e37686d8a43322643f45217a32202ca90ac7cd016544ae1af80b32256059a850c0b3214212ea909c0b30982428685087caa4230d7c74e520f811a47ca906c76d011a0a0c136520ba38e06a2904d1c50f85481e1af8256a40b021412b51fd856209ba8f9c76d23e520ce4728832a3f721d442087c88f8f203c44c87c6908b235c42247ab8f5621d28f9c1cb056e09ba89fc8990f4923c637986d88f5f1ebc43f48d791b2235a3e9c7d301652226444889b11e121ee472887aa17b0bdc18946c5a2121b124aec38b0eda2572362c76d0d8a44fc1c5895da3f62572404c809217a0b3a89fc7710eea47cc362839b10d31db490346c58d8a030c8f98e21054221a439187170eda0ca41108e1d066a018419f913f057238cc70c818f071a036c4c291070f0e125c71891991c51467e3b68abb06e62b3a89fc0611c3e45140dd919f22151b168f98869227e1b1470e513fa40a1dd43b8876d227e47f49048abb06e62b3c19f8396a4131dd43b99208a3fb1dd43b991fd24130a441158e24a40f47ec60f51fd8eda47f455d46c5a3e61dd43b8820d07361b12902c7750ee61db40468089052a2472901c0a705311b163628e18a40301843b6910b042645d470f46c59c3a01848f98e21054221a43b6818f071a036c60f8985059e441c1bf881f090a2344400821923c21b1471951ff84920cd28fec37f154947ee1bf876d23ef0dcc5db4bed97da163c5eb486990d247ce88491ea92bb0ddc5d14869a212389471088690eda1dd43b7877123ee030c063895d1c3609cc70f82b91c661e1c71885bb23e631c4164839b183d47ce3b8877312c3134437f495d90d238848fb876d12c209c411582411b4a035c8f98e1d018e3884150876d12be)) (q (ReplayFast.packedGroup 6 0x3c8c8bec49f0baa16ea6ffc08d0386017c3b7876d07ce01b42838035007216fc6ff8e77018e45f2923c7cf11a220043e588e10f663ac404691f31d3648dc0e1805f0eda491c15881b5249a09bc109814100560ca409b52998eda12b494c9231857648c294cc1c325024a8c94c92afa3324ab69558eff1d4e121c91f8f02a557123c2448ea9247e3c42951c2a1055639f294cc1c3095a064c041805f0eda02cc3e788d110b2200494c91991d4e45dc15c9248a3c71db415c91e2a2ef017c3b68e891d4e023415c9176a5331dbc0e184ad0b7e141c2dd805f0eda48f41d583ef07ce187c207840d0dba0ae494aceab0baa3ab291ecea9247e48f2940c4ad21471db490e4579a14615e494a82d325313bde310910e85a73bdc041819306be0b4a77bc0cd01b24a02169cf2d05523bdc3b6876f21863c2c24b805f01661f2c47087bf25563b2416992ad1e4211b49518dfca55b1dc43b9876d09621b8437f86bd18e14aae3b6876f21863bdc7968f0b092e0aa402f80b30f9623843d987cf11a2216440082331e5a0aa478584970386017c74b81bb0c42086c1f483ed06520024283806b2553050409e5299a14615e4796876d0ede4a548618f0b092e023c0418eaf23e63a5c15686212532064c95452998af23abc94a80d725320ac476452a99dee1db43b790c305a63c2a77bc76d0ede430c7858409081a3bdc2348f20a54f192c952c62118d5487e158921ea54709d4925529d811e4a72950c3b1253f038c241529d893603ac064529b84923b928cfc05f1e1a467c77d5299811e070c06580d7019a036493680c909363b0490f8df8a4c3188416950bf8f0e3c62737c05f0eda02348f9826f1d1a00bc0d981c5055a39bc05980390f96443c470861f24c246c2851c0830386017c3b7876d217e15e494a808f2186129c94284671e163abc1d083b11dee00ec20490a31e4211b46fe80cd24ce0a6c15a82bb1d923a5c13a81bb04ae01b494bd1c51019499e253876d24ce1b62851c08300be036424490a30536064c92150a3891203643b686d90dba1b7c30f84bd21464a4a94ac5790af63c5a948c48700be0eac948529380be4a4620683e88f57017c3b691f304de3a5c0e282ab0f5639d2947c0d7019a37aa916cdf5052a09d491652878eea1dcc3b6808d04d609bc06481c5250d4a361f3806b0a0e4a2e0a08138a513485c0495267811e46528eec4a10eda479a85fc16502c642fc04181c30eea1dcc3b6835f1d5e02348f982b904d64a141378e971e2e06cc0e282ab1cea00e48ee8f2109424a228eec05f0eda0364243910f0166187c3e686dd11c612ac3ce91dd1e15445688a80b2a32b135406450bf8afa058c04181c30eea1dcc3b6835f217e499c04691f3057209ac13781b3038a4a1477f9195093a4a2636c80c90de64a1e0728298a50b02343b682b904de00bc3b784a708cd465602f876d1dfe3c4474684ab01b2122c15586dd225f187c88750bf86be058c24a808300be1db489784b1094248fc71d926d01aa00d48ca829b054242fc36c523f89421db415c91e6a25f12542be808303861dbc3b9876d247a023c2538467005e0e841d88483012248fc897926d057209ba897c08301b21034897523f8eda0a6c15080c904de038c74e523d80be1db47268ea91e22035404691f3057209bc2068e8d038a0aac73787ab816600e491f41c38eda030c06291090386035c06680d90f5638846ef8e2d08da23c491e52838eda1b643c28ebb0de63c0a940cdfd08da3c82936ceaf1bce3aac2be846d1d5142fe74e86f31d551eae0e180d5019a378406c8e5108da1eac9078e3b217e396c936819d1cb149fe1af816ca4fb11348e852418f0e49023eac7d5016549ee9078ea70f0a47442498eb0a1f71dbc3b690faa4cf47442be8eaea48702cc91fc7cb11c21ecc03641c38f5608cc0e151b780be46da91ec7ab241e442491cc6c523ca38ca919c67308a5484e153923ca36f02cc3e588e10f66017c8cfc03b081201b28c2c5cb242543f643684bc8f43471443847858eda490a225c2a706be005c00c816d089609720e1c1c30f5608dc75a41c38f5648cc0e142d380be1e820e1c1c30f56483c15082d3221245140c5805f0eea1dc43b68e5b24ce02cc3e78e191c760e6c468835f183e2164339878483870b4c72d805f22121eac169920f054245140c581c31c7619cc93380b30f9e234442c8785a4ce031405e805f0ede1db435e8e4d2186119c72483a107620fa42048e44838745143628e3b03160d7c3c281c31016238c3e692670165096e8618f1683871db412e825b038606dc1648c710cd2198c639908518c91ede2bd8c5285a70e343db87ab018a1db406186d90ee21dd41cd82d321fa483c1509109228a062c02f876f0ee646147198eb1244248b460b8c1f052a441c87f84491e4611b478c5185a2121eac90791450316017c35d9106a1fb0b24062876d01861b643d5920f221243f460f8869244208948db50fd818a1db406186d90f56483c3588eb104e648e2169c7710eea1eac062876d01861edc36c839b241e0b4c1c68c211992094c7588787033a3aba169c7ab241e03143b680c30f6e1b6415087710eea0e6c884818b00be0e348a2876d05a6308466486c324411ede3d5920f0eea1dc43b990fd217e0e6c15087b7045a0a42703d1851e1a123c78c47b78dbe) (q (ReplayFast.packedGroup 6 0xfb2953c76f0eda487604784669cbf125c3b781c30b7e141c2dd805f07ce0fbc20786211cbd463643684baa2871f3c46888590f962384436840d00be1dbc1d5929107ce18842838e7d0b6a1b8490e4e95a31a31b2736ce6d0106017c74a8ebd0dc24412736c2a3055a39f26f0c05f00ca3a7473c8621228515e62bc81c31cda03546f09231a33239228d6c49f09523c0a6f0ce6d01aa033406c8de10112035c71e91cf06be032c0e191ad24de48c42368e50a4df0acc06451ad8af212948d6523187ba1c7c38b876d2146192c7268e5b1c7219cc95250a79e223c8c33990a6a39f38ec90f8de09bf337e490f8eaaa35b39b406c8579093e15ec78850a787ba1c7c38b876d254e3a42736d1ad1cda023c3b7876d0af2129423383b121863ba41d081610eea3bbc01d805f082601b43da88e3109e163c1e64eefa4de46aa736d1cf0af246b42528e6d054e1db424b8489214e48c470ac08f0ede1db4252846707620e840168e1508da3bba779c40f08123bca777c77502c2061270ac2a70106070c02f8e911dde06ec01d840900da1ecc47087990ffa006c88580f10652385409b814f1db1429e0e1808302c21dd48538184a593104c25d529f811e1dbc3b6846707621dcc159929d253e03228e7d1ad011e1dbc3b68579094a119c1d890c3038616ec1d085bf0a0e39b415380830326017c05987cb11c221b43e788d110b24b243df85c10a2a473c96acf07082e12ea964c05f222e0f9c20784091de6175477751ad8af2070c8d691dd25aa4b223c2c2bb0f094b562bc8e6d235a47741af84930892070c24292d521464ac296ac1c323321dd43b8876d1d7639241cd92d3871a307a8eec76f038612142dd85c10326017c1ee848f0912381c95d8f110baa47747268f15056a052475e838d259701c48e381aea35b15e40e191ad25954b463b69230a59f070c95852c3856649a2960c05f225d482625484ad1e1946b673682a70106064c02f80b30f9e234442c87cd11c60d7c2bc81c30ede15ec8d685bf0b76141c95d920907cd4aee207840d1e2a175478852098fc6020c00b8166a35b39b415380830326017c05991ad0af648243e588e110da15e424f8f11081a08cc75e92b58dc212f2959c05f244f0024036521d8b821302904d1ad07ba39b415380830326017c2bd8e8d2362489a8d6c5790eda46b49048f19095a48c2904ce6d054e020c0c9805f01661f3c46888590f9a238c40587e30af2070c3b7844b2566031c15d85bf0b76141c1f3840f081a48228d6d21d1cda0a9c041819300be02cc3e688e310160d7c95a8e8d1d7a06ec8d68256a56b39b415380830326017c05987cf11a221643e688e310161f8c3e588e110da206c128857903861dbc3b6844b222e46bc92785bf057a141c1f7861f0da61b7c3758ec124763942959ce6d054e020c0c9805f01661f3c46888590f9a238c40587e30f96238443685790896445c927521d8af21db49598f19095a4872959ce6d054e020c0c9805f01661f3c46888590f9a238c40587e30f962384436857903861dbc2259117235e493c2df85bb056a141c79183e70baa4a562078f2aa49f070c02f876f0eda46bc2df85bb0a0e0f9c1f7840f0c3e1b74904cf230baa3caa8d7c49f095a3c8a88bc05f0ede10341f3924f097539b60c9857901061dbc3b692b3088e023c86184a508ce00bc1d88e6d1d0a4a14137826d056209c488b90fb1d763ba4246803b235646bc96151178eda1dbc861849709123bec88b919f0076482404b4e85888e05843ba91d109123aac23681849cdb1dbc0e184a50b7e141c047876d08ce0ec41d0802f2186017c94a91f3250a09bc91b82b101661f2c3e788e111a21ecc42c919f1d0a39b47444e8580be0f9c1f784090c423a1294ac76f038612942dd85c1011e1db423383b10742111c02f91d11d464a54204885510b22384468886d0f9e12ec0598eab0536499c90952b38af2070c94c92b525660abc0c985790106070c02f80b30f961f3c47088d110da2164960920f1d524aec966d20f00be1dbc1d59295093e08cc7558e9d0dc21034260924f07cd4a560e1805f0ede16fc2dd850707ce103c2069294a5834acc2bc81c325724b04965c57b2593466477f52c7838646647444e6d811a1f3c46888010f96238440d87b3055e070c02f876d1d764b0c138826d005606cc0e282131cda0ca492692c5828204da961c2af059e0e3472452c1855e020c0c9805f01661f3c468880110b21f2c47087b303860f7474a8e8d2362085410c8019000e0ca41f780692553141c9544e958106017c05987cf11a221640e1876f07564b0470280c70b7e16ec28383e7081e103472fce950baa3a42702c08d0f9a238c3ce87cb11c21fdc3d9808300be1db4135826f04e2008401581b3038a397c01c801b00d2079c0788141061a049c70252c18756023402f80b30f9e234442c81c30ede1db431083ef0a0e16fc063826f0366443a95fc76f0ee212a42df85bb0192144c07585e4a57b017c77b52b9855e020c0c9805f01661f3c468885903863aa473c92b92577466475352b98386017c3b783ab0c420fbc94885071d564ade24f85bea56715e494c81c31e324acc95ad1991c0d4ace758808d23e648dc0c980830386017c05987cb0f9e238446887b310b237fc958d1991e1937fe0e1876f075637fc207840d1e56) (ReplayFast.packedGroup 6 0x314431d8f0b094a3bfa975ceaf09523a9a94ac19325294b861d5844ca52b086c9078f1d2426020c02f80b30f9a238c3f187cb11c21ecc94a840d0af24b341af92d582da001403652cda41e3abc25292478f9e234442c87cb11c221b49079247259a3aa294acf1d0106017c05987cd11c61f8c2bc927d0f0e491a78ec21b241e15e4041805f094e12ac0c98f1d1d4e3bfc153914b81661f3447187e3101621949594f1d8106017c8a580b3054e086c9078f1d1d41452e78e840d094e12b410d82b30eda1f2c47888e10c3e21b436a86df09823b84253840d0b3a4bc278ec22f043523c63e788d110b21f3447187e325ca4a4a228d14b01650ba6152910a84b71db415a88f0843711440e1821b090a096c85182e91e0f4664777c1610eea3bbc70342e98ede12140e185bb0af205841ee84971c0e3c8c94e84690baa132c1588ef3244230a212dc76f0eda0ba49178f2d092e124c12d92f485d31214851421b8436114417481930106017c0e190a3246e02cc3e788d110b23c7472f87cb11c21fb43b785bb0b8216548d385d5233239247839241829206aa78ec76f038616fc28385bb00be3c8c96785d5252a4bca174c5790ede1c7c38b876d0182031c24f84a9095a12948d791ad1d223c4432586211ade314433983730d624ae46548d7105ce09aa10dc21b21464bfc0c9808300be114410d90a3246e02cc2bc876f0eda0ba41ee90c31e3a4b541af924118a54b560e187871e423abc07592609e3b064c041805f01661f34471886510161f8c2bc9247256643ea174c57903861dbc38f87170eda192c97a8f1d0c4235bc628835f0f0e1ac475782e91ae13c763e688e30fc6064c2bc808324fa491a10dc4511e3a48dc10d92f5093a45d679087871e45086e38f871707ba192c97f81930106017c05987cf11a2200406380c10af21dbc3b692d50c4231441af837f0f0e3abc8ba821aa5ab064c041805f01661f34471886510161f8c2bc8f2d1e46491c24d90bf2567112c2264f1d818e064c22885790106070c02f84a7094212ac7888e911e060eac15580b30f9a1f3c47188d10fc6216495983e907de103c28392e91e394ace3b692eaa22f215c737c8e310c9114622884850912123424390a321f5114673784b103861dbc3b884510b7e16ec851923725c2445a930c08d0562032288bc76f038616fc28390a30106064c02f80b30f9e234442c8df30f96238443685bb0b82145496a4df380be10349794451832639bc041805f095212b4252923701661f2c3e788e111a221b442c84511d123a341d5911688a3020c0c9805f01661f3447188650f9623843df84a50952031c06085790eda498420692091dfe11442268673001237ca930c0830326017c05987cd11c621943e588e10f6612b425484a50af2498477f92b308994986041819300be02cc3e788d110b21f3447187e30f9623843d98579038649841af926b82da03bc00b800525194986041819300be02cc93092469cdf49ac73792e78ede1db4245848722b139be973926b214648dc97a92ff0eda1dbc86180830326017c05987cd11c621942bc8e6f25ee4bbc97c9274a5df1f3447188650af2020c97752f78806020c0c9805f0742006489783fa9cdf1f3447187e3032615e404192f71cde49f61af816a9cdf1db43b790c30f9a238c43281930af2020c923927d0562113473742e985620ba2980c05f01661f2c47087b300da001c88742e98eda023413582e901914be691987871e2d4bbe2588773089a4bbc8e852e7a4d6017c2bc92e7090a020c0c9923701664bec97a81c30f9a238c3f192f9082e1e1c793851725d14bee3e688e310161f8c0c9808321f6491c22592faa5ff3a5c97ec7871d354be63b6876f21861f34471886525ee4bec3c38193090a031c060857901064be297dc7cd11c6219424285790106113487d52f98f563c5c9198eaea5ef1f2c47087b325654bd678587871e194b9e0c98485018e0304041876d094e12ac77f8e89055602cc3e587cd11c2238c3df87e3101621942268009089637ce753921f04d637cc1388096a4d74b9c85192370912020c02f81930166122420690a30f9e234442c87cd11c621943f187cb11c221b40c9876f0eda49d4935808f08ce0e8425e86b7252549ae206848907ba15e4041926b252646c431084531d2e38e43579234a4eb12c43b885e30af21dbc7968e5b248e172c93a526b8af2020c93552f387ba0f9c1f683a107564a9c8d88f18a5db238c432844ca5cf1224041805f03264bb491b80b30f9a238c3f192f30a0e15e40b081c30eea1c8c38b92e7027e04e419a814f03054bce3e788d110b21f3447187e30326103424485790106017c93583e6a5e3017c3e687cf11c623443f1885925ca0f9a976c4a703261224258808300be1dcc97680b3054e0aac73c92efa43e11fa976c4a7018e12243b687cd0f9e238c46887e310b24b9494992eb8c3e1bb436a52e98e461c5c973813f0272055c19a52e78326020c0778168a5cb064c2bc8083002e0eac0b6835f24794b8e24f80c8a5c3144c2f252df819202240c252dd8a2a179296dc08908fd4b6605987cb0f9e238446887b310b201ac00483e6a5af1db414d86d90dd63a4414f8ec0a44f02cc3e587cf11c223443d98859244e0f9a72fc49707ba1dbc0e185bf0a0e16ec02f8e5f07420eac95391b12576)))) (q (q (ReplayFast.packedGroup 6 0x1f8c90784b104361dc43b980f50dfe12bc2bc90bf095237ca85fc76f1e1a3a9c370835f18a93a260c980f501ee48dc2bc84af01ea12c410d87710ee61bfc3c284a9018e03043b68e8904de09ac0d982711d2a4bfa78ec7871d2d3a56041805f01661f3c46888010af2441c109832924553a26041805f01661f34471886510161f8c07a84af0af237ce9388787119b43ec9598eb08f0b1c7c38b8f0d0c9646c207bc21b01ea12bc75d8ecd01ee19d685f81c322c903de10d84a9217d03d625785790106017c33a80f5241e4b4415084a70956064c77f914b1d4d03d60c984af0cea1ab42bc808300be1dbc3b682a101661f3447187e30f0a0d7c629816d002a03dc07a88cd18a217bc39e862324be22aa466c63325823a223c2c08300be12bc33a82a101661f3c46888010f0a1b747538e6d0c66100c20983fb075e3a8a36ec76d0572478c36e861f22ed1e162bc808300be1db406080c70956064c74482ab01661f2c3e788e111a2206c40087850c3e1b5436f910505aa09c4915826b0652442c75347859d12017c8b991768ceb1ab410d85790106017c3b7876d1d76064c86184ab23c63af43c28e9d242239f495181bb18a64b04059867518a21f3439e88e30c461f8c455816d11ca03dc07a88cc91e31ac46b744af832623c46f9920f2426020c02f80b30f9a238c3f187cb11c221b43d98579043612c43b887730dfe3a54257840d03863c743b78eb10dc213043c385c10b763aba6f9c21b11e212bc2bc808300be48dc6f98193016537ce1ee87170e3e192c91b84b10ee21dcc37f840d03861dbc3e587cf11c223443d98859100237cc28385bf2266450c8d8c6e10f55450e28381c300be3a6c0368071000e05041098329027944ce76690bf8f0e3b22478c4af25a2064c206808300be23c415380b30f961f3447088e30f661f8c78e4dff8106017c10d82a701661f3c46888590f9a238c3f187cb11c21ecc12885790386484493548f184364a8c6ff84af081a020c02f876d016639b494282b9249223c2736c08300be02cc3e788d110021f3447187e30f96238440d87b30af21db473c930100da187c00280070da605b410986df06de0b526ffc21b1d3a4a1415c9299217e3b22257c1930af2086c257920f1bfe484c206808300be02cc3e587cd0f9e238447188d10f661f8c42c8e6d1e3b0d7c2bc808300be4b5274ac76f0eda48447668c530d623152736c4b10ee21dcc37f876f0eda3a7475886e11ae61e1c35e8eaf252212947544dff8326129c063840d0106017c3b68f1d094e12bc907821b0af2020c02f8e9d1d520a841d59274895f064c25747ab8ede1db46b986bd1ae112be10d87ab246e12bc128808300be02cc1ee87170e3e192c25887710ee61bfc2068e6d1bfe3a5c74d84a506be450c8d88e949cdb094491b92fd1bff020c02f80b30f9a238c3f187cb11c21ecc2bc8161260201b43108005244205b26f0c7871d9912be3b9877504361db406380c102c212c420687ab1bc209ac13781c5053209c41ee808300be02cc3e587cf11c223443d9886d10b244cc92384af1cda37fc78c5247881a0f7423784bd0dc2467a6f0c3dd0e2e1c7c32587710ee61bfc6f08eb0a26739f48998ecd036a4af23d5c193095a031c060840d0af2020c3b7876d248e3a5c15587ab26023abc30f835f0daa49a63358c28a48f129c06390bf881a086c041805f0eda4a8c05987cb11e24bc4470861f10da1b5436f859d09813c7615380b30f9623c4470861f10da1b5436f84bc9d5b4ba4756421b83860afc10d920f05663c7424290bf248e49ec941922f0af2070c3b7927106be3bbc4ab92bea48f42fc24282b307ba123c8d6929d04b6381a8d6d29f1e2142fe2428489091a121c87d8785253e3bfa78ec193217e3c7410d82b3241e0afc2bc81c3235a4a0c96792470ede4a52923c7871d6146b68d69233248e493e3c39270a48f48cc791849d1e1948ce25084ab1e0542fe78e821b0566483c2bc80830386017c3b790bf24d2484c05987cd0f9e238c468886510b24b3493f82d30b764a7c92392bb075648cc92752cd8106017c10d920f05663c7485f9269242602cc2bc81c30ede4bb494ac35f12ae1e1c06480eb1e4542fe78e821b241e020c02f90bf236e484c05987cd11c6219478e91b70436483c2bc8083259a0b4c24f84a5235e48cc78851b7895a128479050bf9e3a086c907857900be4a54909808300be02cc3e688e310ca1f8c78e857925da0d7c8db816d0f0e3bec00b8f2308d2113485f52ed8f9a238c4328f1d04360acc90785790106070c755929d25c23aa294ac083094e12847888eab07560a9c93ac0b325da1f3278ec1931e3a086c94a927525a24b3e159920f0af2070c3b7876d24e216fc967929f25860d7c62989570ce64afc77f52c38a463a9a938c76f0eda3c2c7578f2d21860d7c9388f16a52b3c7410d920f0106017c2069275252a484c059927f8f9e234442c87cd11c621943f1821b241e15e404181c300be1dbc16985bf0a0e4a7c1f39247002e49fa169c57901063cb475782d324663c5a94ad2c3043549d610d920f0106017c94a9213016616543c39274a5d70224047847ea52b086c1598f1d24d148ce1d59232988f1dbc626859d188d3c760c9821b241e3c74909808300be02cc94a85790ede1db497d878725d60d7c62986730d7a) (q (ReplayFast.packedGroup 6 0x1406680d5239d086e16d91ff1c0905ae3b7871f0e2e1db47608f231bf20d7c3c38c531e4219cc35e8f1118a2430c25291ad0c95019e00280d901ae15e40e187750ede1dc410d84a104b612bc1af80671d7605ac702839706aa04f450e81370a2e03e476281471c15019e10d84a104b6001406b81c3251e1dbc2bc80d9095e0d7c2368ebd015a02a4041805f0eea1dc41d5816b1c0a0e5c1aa813d143a04dc283806701de0f9c0b6913710ad05ae0e1821b0942096c00280d901ae12bc1af857901964a3c04480c9057639f405480ab02d5086e00280f581b2035c76082491db10016002821b0af21dd43b787710eda1e1407a8de106be314c361839b1cb603de1c68c1681eb1e140028df301ea0aec3b684850db2070c2bc876f06be255c8ca40f581ea03dc3c2821b0af2070c3ba876f0ee20d7c169839b182e0e3491842d385a61dbc2bc878506be03d4002821b03861dd43b88f0b0fd238141cb8355027a287409b851701f23c9c0a38e168fd30d7c2bc87e91d2d0b4e3c2835f0af200148df821b0eea1dc416985790fd302bc058816b8106017c194910b100a22643f4816a81eb37cc07b8785000a125424780f5043615e41af8dfd1c2a47726fec2510eea1dbc3b98f1708da0a546fe8275156537ce3c2800501ea070c3b7876d1be63c0c8618f110922469a6f9c005090a4b4407a848f092a3c4470a8f2081ef001424280f50436070c76080f705764a0c933848f1d7903de10d8785000a070c6f98ebb01ee12448cc8ec89c0b48ac92e4df3800a03d410d848f092a3af470a8ec88f0b001424280f5043615e40e18785245e37846f98e05092e124c7838e5e9cdb0e3492e4e5f8ede1db48ac4e0583861dd43b787230e2e1dc47588f2d011a47cc2dd85d50736396c795838d029249745188dff868a0cd26f9c00501ea1dbc3b68f23092e124c77790c31e2137868ae8ecc8f0b001433a878523a2111c24892991d5d1e1674292aa8ceb121494291e3255912be7608e9d05724a1a002c00503263782002c005241e3a84002821b0af21dd43b8832f05a748ac1cd925c800b064c169808300be19d491b80b30f961f343e788e111c623443d987e3101620043c284af0af203d491b819301061dbc3b6835f18a605b400a825704ea46ac00291c31d3500160c980830af20d7c0b6800501de070c02f910b00d21eae19492c4895f1e1433a84af1d364b1c78e44af8f0a03d40c9808300be19d491b80b30f96238440d82d3043615e43d58dff095e37cc063861f1c0a1dbc3b686bd0d6e42fc6294e058106017c05987cb11c21ecc87d8f0d1d1242640368efb080610541ff85171e5537fe3c286750af23ac48e884472572493a3d5c7710ee63aac37f8f231be6187c35b87aa9be7023405987cb11c2206c3b68451221e0ca40d9922b04da09c416744af811a0b4c3b684ae8f0b064c041805f0cea48dc05987cd11c61f8c3c2835f0af223c6041816a8f0b15e410d80f50cea1e140c9808300be48dc05987cf11a221644788e9b1cf237cc72f8f1c9be7031c24d8e0507563a32478c5790cea1c5c38f83dd0c96064c041805f246e02cc3e788d110021f2c470881b05a61db46f9808d11e21b7c88282d504e248ac13683290366084a478c7170e3e0f7432585790ede1db46ff862111e21eaa6ffc579043603d43c283dd0106017c05987cd11c621943e588e10f66467c23492e11e3137ce1ee876f1d624734310837f18a112be13784af04d51e1638b871f07ba192c3b787710ee61db474886ff1e4618844788d708ceb064c6f086748dbb017c05987cf11a220043e588e110361db488592c106ee47e233ac67501ea064c3c2923305a6020c02f82a101661f3c46888010dba474473c86eb0106017c05987cd11c6219407a92330af21db436991a325811e163c28de1854e15e4041805f01661f3447187e324f9233637586d28f0b0b4c07a821b0af2020c02f8675094248fc96b8193016639b43e6840911c63a8c3f1886508d24b94226923c8ceb0b4c07a876d1d223aac155808d057209bc1358193095f06cc1388e9485a703d410d8ec1095e0b4c75d849d0cea3b32169c21b0326020c02f84af1d9a0abc05987cf11a221643e688e310ca03d476081c30ede1e149078e9d1bfe378420782d322fa3b123c2cecd1d8244cc24f8e5e895f086c07a8ec10eda128425782bb23cd12be10d81930106017c95180b30f9a238c3f1821b032603d47608579010648fc908816a81eb070c07a848925ce4664257848d0912121c87d84850af21dbc3b68eff011e119c9428e8507620d7c774841324d112be2438489091a43ec3b684850db20ae48e886d30af21dbc1af8c550966197461440f78ede1db48ad40f58962086c3b8877301ea1bfc257857903861dbc07b8df30f0a483c46686e10f0e3154938835f258616fa466c0f50f0a483c909808300be15e4257819301661f34471886510161f8c4664785832603d491b808300be02cc3e588e1103603dc258821b0ee21dcc37f85790ede1e143708c55217f0dcc16a478581ea48dc041805f01661f2c47087b30af212bc258821b0ee21dcc37f80f70f0a37cc87d8e8900da100c20b84131e563bec1d7851707f13a26041805f01661f3447188650af200242264df381ee03d4744920f2426064c041805f01661f3447188651016) (ReplayFast.packedGroup 6 0x381c8bc817708ce12de07592e288cf00146ec87871ba90b4e054921f0ee6096c23f421b8ee611fa0bbc0051b6237346d68d9f055600fc0699288815302a40bb8193247105de0c9928105a502a610d80a902ee48e20d2c2db019105de12580050ede1c7c38b876d1b6237246ec835f0ce6314c84d91990c964a946e240a984b60ad40bb8005034a36947168e1901ce0374054895701910696851825b043605dc8a28485095a12ac0548467034a396406e91b688cf3c4406e8e4c834b0d7c23391790ee2178c3b787170e4215f436e8c4d188e238c2ce852910ae055450e81a51c9239441d584b707cd1b76432880b0fc615f49594467800a36a406e8dcc843700146da82471d4105de15388c8815312ac8bc84ad090a096c8a28005016602a40bb821b08ce36941238e2488cf12b419480051c0a426c1238ed50afa3b8210dc485095645e405987cf11a2200406082b50436480470e421b890a12ac8bc80b30f9e234440084ad0e461c5c10d833522163a3474b857d1c09070e0e1825684371214255917901661f3c46888010f9a238c3f184ad000a0d7c0e18247042636c20e1c015037605b4746857d1d2d05de3b8877501eb09241cc40a98fa222f444b87cd11c61f8c2428ea91c3e3a9c7558eaf1c7615f42e585a50a0e14247564097917a1f72038c4ad25a1001604b800500e202a4907821b01ea05dc0c791091c3105de3b6876f2186023c223800503861b7487d8e2902ee00b423384a51c2d1b7600281c300be442471091451c66035c24b80b30f961f3c47088d10f66216436e92a7005a0e841d88e270076102494640f5894e4b42054c76d0ede01c486180050386017c07a80a9015e0b4c25285bf254e141c1d083b1221214547138e291de600ec3f4806c81eb1db43b78071218600146f9809700e2442495180f5088e001402f8e331c4238748d4849701ae1b7495383b11c4e102498087a70022085236ec4a51bf903d63b6876f218600140e1805f094e4a14953802d076243e47138e211c5238748a28e1f0076102406b806d0f6623843e587fd016645cc244861f119a38b2038c0f500e244240028e331c5200140e191991bf103d603880f5241e44243cd4579871a06a2257cebd1d3a19cc76640f580e2025c91b910907ba381c0028e331c56387407a818f1c3103d63108087000a388406b805f221e06d48f78e1a80e303d4968807101ea025c88492a3000a070c3b78e2b1c5238748b080051c52478c70f81bb010e388406b82d31c62455c36e4071a21203d40028e2b25a20eac2478097000a388406b81c30ede12bc2df80710a2a38ba038c76f038616fc283800500be103c1f3885511c21ecc03881491c3112be0028e1d23c20ae470f81bb091e021c15080d700be1db416980b3221e1f2c30f88e10da621b436f86eb1c5a103425e40f5812e442407a421b854e0a8474e40f5800a12b416984a101ea12ac24280c71c4238ac7168e290542086a04bc57903861dbc3b9876d012e377c90782b30f0a12bc3cd84b1011e119c950926e9bbf025c00281c30ede1db46ef8e15011e430c2338e29005a05da70ac579012e442470a4e178f0e397a70ac1c30eda1e6c04682b104d6382e17080c89bbf15e491b8097000a070c02f876f0eda377c2df85071c16111c0478467005e00b41d090f91c6638748d4849707de217444c880523fa001402f91731c3d382e04b876f0386377c2df85070af248dc88483dd1c0e001402f8e331c3a38ac3cd8621075648341f78e1b10ba06d444c88050429377e2bc91091bf91e163ba876f0f091e6e0029238812f08cc04b44af800a1b140e18e2d1c664a748f24097800a025c3cd84af221238b424e8e288f37031c06080050d8a070c3b7876d093e46bc2528e2d1e2205dc339802b04de3aaa257c579012e031c0e184af253a45d2257c00505a615e491b9109090a031c06080050d8a1db47198e1d1c564794043921f04de377c0d980cd2579025e11980050f3612bc1698579246e025a257c0c70182001436281c324124afc25284af0ce63bfa04bd10901b2121406380c1000a1b1402f876f0eda38a471990c323ca38ac906921f04d6021c70d8ddf04e202cc01c9191012d1e6e2bc9109000a1b14719879b241e382a3cdc0051c660abc20680d9090a1b1470e86210f36382e8f284a51bf11e6e002805f243e1e6c6ef4dfd800a38cc6fcc7871c61255e3b992ea91930aac73c4785811605dc07d8957019115e612d80f52146001425682d30956129c2428579054e096c15a8df911921e126fcc0051be7442471448c9800a086c8848e2a8af3096c2bc920f1191255e0718188919300148848e1e8fd30f9c361d1310f65096e250825a8af3428c46482b5000a030425384ad09561b0c257857905a60aac3f448c9819a03646fc47e9890a0ad4002821b0f0b442471644af800a070c3b7876d1c5212bc75346c3800a070c3b7876d1c3a12bc73c4579800a070c3b7876d1c563aa4257d16302ed0b4e0cb91091c61086e043840d00be1db403380b30c3e1f2c36a88e10dbe43f2033c05f010e451c9484005800a035c06a8e3d0466019a0b5c8c9109621241c7406783860014065876f0af20b4c1af895701b2019c06b80cd02d612bc06487230e2e086a257c76f0eda314c38f8717093a192c62886bd25350b4e00280d722d2))) (q (ReplayFast.packedGroup 6 0x1dc4054821b2546064c04180050ede070c6e48e8d1d7a3c647268061071a036c12b86551e2e465c02480e10f0a16ec2df88650bca19d43f988bd0fa2208405986bb24751e1624287ce8cab00146e48e4d0326020c3ba922f01661f2c47087ed231206140d681a901c2172c2e481411e2242b478a42579d7a39341c680051b923c643b8877507361dcc3b682bd1d520b1c1af80890092038460f844901921ac424f86ff1841070e3b8877501520e6c10d81c304ae12bc8cb86551c8200148d94655a546064c04180050ede1dc41c680db0caa3a6c6d891c1009203843c285bb0b7e21942f286750fe622f43e880b3233245e23c2ce9b0e3e1c5c3b88773093e12a437f8e910c961e1232ac0db071a064c041876f0ee2018432a849301661f2c47087ed0f36012407087cf0b7616fc33a88c88f9f0184046876d018e09ac13891068f37064c04180db00c2124c05987cf11a221641c680050ede1e6c2df8507233245ac6e2479b811a00143b680c7093e09ac13891488cab018406d838d0326020c002876f0ee2376402480e10caa16ec2df88650bca19d43f988bd0fa202cc24792b08ceb17040708049035e05046d6465580c202343b680c7235e09ac13890fe895f02a410d919708ce195425792fe8cab255c72c44af81c201243b8877507361dbc3b6838d095e15ec3cd8cab0d621af40a98cad1952195403f44af81b60184951819301063cb4917857d01661e6c73687cf065223444008241042606d473b42578ee24a8c0c98083000a1dbc6dc8e7d1c7a378476687871d92095c02480e1095e16ec2df88650bca19d48cc8ebb0c4245bc3e6d17b042919d6046876d036606d413682891cc908560308214895f018471e808d0eda031c24f84a904de3b0475d81b301ba3bda12bc0610326020c3b78deb019e02cc3e788d110b2095c063916c84af02343ba87730eda44d413541c38ee21dd4054839b04364a8c0c980830e3e1c5c3b982bd095e070c225919701120384064849f09521bfc8bc864b0fd20d7c33a8c470f9a238c3f1880b04ae00542bd816c84af095c12e82730ce6091473b47e99d6238ec755838d0f0b1b848a64675a14e3c0a225c0050eda37646da8da90ce60d7c96941c381521dc43ba839b01ee19d40e1844a8ceb465c3fe80f6895f1dbc3b684af24221eda10dc21b05721db4046826b04e2094405492a30326020c3c28e8d1d7a3934030838d01b619d4883478581521db410d82b923b61dcc3ba876d011a0ae4135826f038a0a640d9827104a24a8c0c98083000a19d43c284ad019203846cf8db88f0b1dc43ba839b2546064c041876f0f0a367c07080c9094212ac2f1917910aa3a4471c87e91d2d21560418193254621543e788d110021f2c470881b0eda085430f86d50dbe255c72c80db2475367e0028db11b52461c030838d220d1e16002876f0ee236e471e8ec901c215f406484a10bc63b042e58ca506e6313210dc21b018a1db406191d88897255c74b421b8152086c754835f1d1a01840028dc91d7a1ab495181930eea1dbc3b8839b1c9a0e3406d82c701c201242248595095a16ec2df85c110ca1794258844100fe05040d787f10fe6234445e8801104245cc91d873d218911263b78c17000a37243b88f170b3e166460a8c1910ca1782163cea91d7a1dd43b9922c8437086c25080a92546064c04187750ede1dc43b6839b058e39e473e8e3906be0e3406d894b183e305c224857d01663a5c3e585bb11c217043f681ac858f1dc43ba80a90736086c25092a30326020c3b78061038616ec2df85d50a0e465c0728d9f06be06ec6e68dc10f0a375472a8ddf089637cc1638257101a23444008377042537ce250876d08ea13442658e450da6304420386331c91377e2479230889701840c9808301661f343e788e311a246643f1880b10b2112c7244dd580c212843b6838d01b6307c22484d1225e1b4a6e0c5d5000a36a46e8838d08ea132c6e08c112332101c6e24dcd8152086c0e184a10ede16ec8cb80e5000a36e40248eb502a636b6265807e8897112c1f384032315367e3b784a10b7617049518e9d1c760e3406d8d9e8f0b012404487230e3e1c843cd8e05026604c48cc9095078209043c24d9f8326020c0d687f3117a1f4495780b2919b1f4405941c380c21dc43ba80a907364a8c0c980830eda03dc8cb8d9f06be36b4466857d1cb20e3406d8c1f089202cc3e688e30fc6202c0e182731cea09047704dad92ae3b226cfc049012203a43b88775073612c4951819301063a7471d8eaf24da036c73684910f3602cc19487cf02a6234403f88010856398207bc0050ede36d46dc8da921360d7c07b4c47890e46f24abc57d119b09343cdc7750e461c5c3b88335072e381210dc79b0ede1dc410d80e100921ff425685bb0b7e23262f288658aba156403f485590aa3b047288f2101b6489242ac4870166037c8b847fd81c21dd438b87730e42060c8c5847b01f2053421c842522751fa61c6857d0b9632923cdc0050f3636d23eec0f102cd1e6e1af876f0ee205dc25685bb25ba16fa3c2c1d5006102a63c280a9033a092c2334785a4ca02a236ec5650bc905de3b885e3000a1dbc84d8dd51b9a36a42e58c4c815347ac054808d0562487c0bb821b05a703ac24e80c882ef02a43b6808d0562483490f826b04e20b4c04181930496) (q (ReplayFast.packedGroup 6 0x4410a5089810e124c4315087a1ae0d9c96f4f2d8f0211ea795c3af08420fe2793d1bb24393c8e3e088569e430fa478ec6c300d93c66300868e9e2f1f4c3db83889e2b00ec20483e91e231b0c0354f0d8b623c2e27685829e0f1aac2404f038aca177a726c0931c9a06aa77fc38d031e201277dc345027d3bde27685a70b053bce09b813f0a2a057a717c3af0a4638ba777c0d30082024a71ec69b1c793ba604180610556064c88a4ecd8a2e109c09d8ecd1c493b8605381849dab00e403647fd8c121ff2321c63d0c861caa766c32d06623b261dd83b90e553b1604282a722553b061b5831e84b70214153835f04b53af688f82149d7709247cd4eb5893a0fea757c42707fd25761258f58907b20f44ae4ead82ae488a755c1b5249a447c1094ea786020c7a751c42f00fd3a7625484009d37108c1fd4e978916218a74ac03501293a4628b8e2487230e443c14e8d806a104c744c8e900d53a163de8e7d9082130273cc19d026d39de15a82f10d461bc43c146fd8d3a1a5237bc6fd0dee1e0a33ac5e90c29059e066803500d100561af82a70cea474c0b3801504b9059e1af819302cd39d635187829cdb1b6c36c8e658c021a52730c5d30975397e1d183e68d971b2c0644e5b81f204fa72cc139005a0fe272ac1ab1ca30254726c7c10fdd39266d883da9c8b12a429183fe9c7b17ec34a4e3b8d321a5271cc7a1097538c630d8dd09c5f12a41fc4e2d8cea05a2713c8e900d1389624e83f88df3174c0d546f58df21bd43c14e21882e174c9288e1b8f7238663f981aa9c2f00ac1054e158a02045a703c863224d37f628a813c8f47025c3d14df98d2a17ec304820a9be70ebc2004deb8392082a6f0d1c500d9377e398872d06b937661d183e89bab1a7c1484293807a024a147c2930f020a3a6e8c3af08460f6a6e6c69d0f05372601581030642082a6e2d1c524a137068e280689b7b063401b88049b731a7c14a4809810a09cc0db88089b6b4a5c0364db1876a0ecc3954dad832a218a6d4c29f1b4b034401f827911a1367e18e8c4780ae049a474c7b50f820252472c517085a0ffa471c0d1053e00fc0da827904261ffc470c7c1012523663a983348cab018432a480180be2002404c29d101123460409154838702040e148cf81024a22274c061221d1146030845089cf139c2744067891e019a3d3c0630f4d232e0429206918f036496448bd891648d245cc2a1247522ce2449292915f020492548ad854a4682036c05f00d901a602f806880df017c037406b80be01aa0b3c08302cd084e030821284b3021412c4169810605a20b6c08302d90fae03183ea87d3018c1f440938102024a227c087089d0f9e03183e687df018c1f743ed80c60fb210bc061042d08660308218889b021c22640958102025204cc08101310976042825c88a7021c22948a991b2233a450c8d91159221e46c888691372364450481391ca204a3cfc8d10f3d223e468888e8ff723443fd47db91a21f6a431c8e124c51e6647087989097238443148499096212241cc84b107120b6425882c9033212c40c487f913621fa451c8c71171225e46388ae90c3231c4304893918e228a385c8e90e15224647488b290eb23a44544841908221d243bc8bd112d213e45e88908fe722f43f9459391c6164a275c8e309d51e76471879c8ff3238c42747a991c61fe2385c8cb0e15164e449859289d721dc275401b8f52006a3d2c7a500351e8e3d1801a8f3f1e7c00d479d8f3a006a3ccc7990035201606a805f100925761af8193054e0e224abc05f031a035c0a1803710090ba603082e88fbb06343ee486992ba21a2464c08d21a1226604690ca90d703a484943238e620c8a192c73106491a463b6869084df02341374267811a099a134c08d04d109ae046826a90cb0234843426d811a09b22c2c76f0b091a563b686948b0f1dbc2c345898ede16222c1c76f0b051876397861c8d271db434946978eda1a5a347c76d0d1d0c863988320864f1cc4193431f8e620c7a3b5c72d0ed5162e3b7858a90b30edc8584855800a374241fc0051b6920ee23b87829013202412c48178d4e1e0a405c0f9024d201690580688fbb020c3ee48018ba6105c96547fd8c0e00c23f4c27f0fc720ac3f0c8c7102d1f461b282908f9f0a8406d838d059d1f2e8a8880a8f6f226441f439d855601840c99259073a442a3cdd21910090e7640088d110750e561ce877b07291e16420886a8ceb23843f04655a216094c89e4467894211fa224c08101a209e401f8092858f006c89f880482ef022c0cd84b681ef00b400f843507b502a60028dbc80e3442400280a900e2369411a8e2480e31dc43ba8177073602a490780050eda03dc6e48ebd1c9a3aa4163838d06be01240708c1f089201c478c86b10d7a308432b8c1c88970ebc1ed40f7815205dc3b88775073608e490780051b7203dc038844a82ef02a4002846702ee02a4118920f000a1dbc3b68dd91b6a19cc1af87b682ef02a4159876d02ee12b490d4467846237220bbc0a902ee08c4233425ba3aa09720bbc0a9241e096c11880051b6a0d7c0bb44af811a4222054c0a91c4a00141268da484af013c84a40b381661b84881421b8952192a0e1c27901a2441a054c21b01524a8c0e182571d1a3af47268061071a036c32a819d1e2d095e0e1819d0152086c25791328387) (ReplayFast.packedGroup 6 0x4c760c88e54a637161490e47b18f621e2298cc03d1ca94c5e3ff8212a62b1ffc10a45db8bb61e0a8e1d205101e47628dcc7f103552116422875e8ff7033471347c384f206d414f8da523720e2c3e187fb2392470c109830d06520d72989c2c9071d4c4608581889b8337043f8530f810a06ec3ce530d807a033c04a530b8fb61f9241dc5db10754c268d386e2a60f1ecc03453058bc615ca981c8db0ebd0e4e194845087230e4c1c852ff836a084a97ec6b70c451ebe3d7875ea5f722044168316a5f31e442f052f78f2a178297ac417209d4bce78084131dcd4bc60dd84e8a5df078418b92eda456185a8cdc2a523354bae3d4881ca5d31a943c152e78e764b968da90d8a5c73f742068fd8a5c3235441390d89c37386c92652df88ea062296ec65107b54b5e38588d2a5ab39bc3ff52d3904e0c5a968c4092089407680e827520594b3e39a8788a59b117c34752cb8afe16ea964c6ab014e120a951c1b525454b1e1d5844ca587209c18852c18bd2184291ad2350ebd4afe0f08616a57b41047ab4f218032001c79052bb89be4392820c40d0826410295cc7b322620f9a959cf2301293c561d18f14a56345744e152afa4ae0b42956c73d0d6e43128cfd19f02d14aae1b690faa54b209c189520da41a42f28add15b063d4a8e14f84e88f4f1e9c10a52a183324a7e28b815502714a761d1840707cd4a6e0da9299855a085294bc4bb1bc3378443840498092038403f5295890e219e22683cd10a2219a949c4ab07f54a3e2be816ca51b0efc395528988ae3c32943c36d030a062407d90f6a50705842238586a503027423f527f9122209293ec79124f713442f2527582720094064527191aa227c308526f8ea61caa85cc795217149b63a683470ed5458e1e491630a0a1c14384861524560c4a8b1c87d1102224c4169162a4d70f24934c5eb0c210cee19d90fea4cf1de41cd526588be1202931c2ef113626c64d88312a4bb1ac48b4c5eb22d219da92cc6af0bde19da14ac36d0d56029c14a4e65811e0234732524f872e0afc372524b9e924024204900aa493401480686732029491e44d88c2a47f17ac309915da2ba229a75ecebd00d948f61b1831e9f2b09e47ca523b811e022c2c352398ab6478a918c08f011a38f40448029003a1a7491852378d2a1a5c34c86daa46b235441390bca467152c08990eca4271a8c9095231890211fc26583daa45f1cec842522d8c2648ae449882aa44b02240458186a4430d9c88c521f818202f4047808b23f216f42c3521b85de47d290cc8d5104e47d2909c08f0112134423f521184a619e2906c82d1101482e315872aa4130d6c8f1520784a60d8433c88a3106d48062f58612a2871cc48a151fd89b611fa8fcc08f011647ce2768588a3df0d9c0c251eb86ce0e628f3c7810309439e39890e6a3cb132c2f251e38e961daa8f0c365214547763a585610f1e1daa8edc1d103a61caa8ecc085053a1f4a8eac061036a1e6274dc3af1d35474e31083eca3a3246490e51cf810e124443151cd8556065c8c151c3836a079a8e0c4ab07fd46fe1588283237b071413351bb809a01fa8d6d1ad1a7146de30b91b3a1061d6a8d8c5eb0c2946be02d8e48a35b163c6ba51aba14e19e28d4c6e5234f1eb446d4f119e220f9a00dc785003546962be844ca34719cc22751a1875e11f28cfc7e70f8a02528ccc0d30dc245de01f91769c2b011470a51978d3a1a428cac0d700d1464628085568fb31054280806b0fb2045a083c10721ed462e3ce87b4915f01a43da87c1115d462602d8030a30f180c3a8872a8f970a7416787cb240945e614e81b704e609628bbc27922a7024c8a982d0a2eb1b8416a51738332040409f51718a2645ae25483fea2a3128c8b550ff86020dac19050fb814e062273ac4ad213d270e2f48612938318944dfc875113926de2f491a49333159c2f0498182420c824a1c1f9063d24c63c78782923313b42c2465f9332250c4e1872d0ede197c48c90ff0f05246648c89b7128619944e149198d5624644df87791cea270432f89431386020404288bb103209fc13e915103c20afc4c08931069e0e7a73ac65f0ede250c4e1895b8e5a1e2c73a465f9286270c0418081010a0db41b589191262256c17b8361106e1f8487d827f1382078432f89b6a2df1a643c1516d895a1b6a87fc78d21fd45ae1db83faa2d318448b2c89b116d458e18a91618e0e18528aec82d0621456e393861ca2b30d6c3b5515788be3bda856c8d523e126c63838610928747c446a8833215a250c4d851558786431a4a1c94312b545460408085135145361a68326a28b1cd42fd845f0b064514347514b8f221e0a8a4c07d02bd451e3c884d70bc9451635685950f11450e1b18782a27f0d8c190513d88be162289dc83505de42f289ac5950b0944ce358867aa25f027c23f512b8bf61a3a4a1c083010a0d841bf82f712860dcc4988981066e449e1b587950731445622f8582a21f1e4c176839ea2171cbc40b51098f261e0a882c3c30c21440e2ff85fd006143fe85689b0a1fb021c042867aa1f70204042836706da260448c89a9859209f24ccc9a90b1e2662868c81904fd432e17b8360a17f071413449bf8d3a1a9c4df89b72163021c0429094a15b16444cc50a791ae22da851c2df072d426e46b875ca12b17ac33e509380c221748bf91132306))))) (q (q (q (ReplayFast.packedGroup 6 0x57a0d3c1a7071d510635886e299f333e4a1953f18a86151c2a58a42a35746ac3ad47e98fd20c425f4c58f0b222fa29f0d3e127e14b5e39b85ef25ae43c2a1fc73b0e6e2f529aec6a701464d72a1ec5ef0d7a19e267cc5450a9233e2a1dc243047e0e52a1ccbfb0a822f2a3d7c7af0a094b2ea1c8c8a96c74b2c5b18b8b0a822dca965d43b259615345ab543b96ba151c5b454398a9a31daa1bcbd10a8e2f02a1ac5910b1e3292a19ca731496150452d543188ae11eaa14c4a50b7947f6044808f016a03048fe5427a8522deca12c58d16cd4dee2f786af27b94ca6a13932926f65092a16c58d1a3550aea139329283a296c9918d12a84f50b4a159426a85f45cc0c1542d9a12349c29d8cd2a85714c42a38cdea8532dec5b4542799f214bc6a654259a2614d466d54238bfe07c430e54218bde1abc33c541f8e761ce4590541d8aa214dc2a68a40a837506c29f855319bd506e521853b14b9506639d873917594eae9d58480a82f120407284daa82b0ac413450ed8e6a43b2a09c6b1259d4c2698490dea7931d449e454118b3e4b3aa07d1a923e1503635b86e2a81712ac1fc54098b3e1e229c0d38110295016a0294078b22163468c54059ac6348aa01c3e3252950060f093d18e6a4f429d6d3ad062d4f469e891f0a7ff07848db92bf0e0645729fec81311a918163a886050e554fee6b6858d1afd16662cf85991a99089e392871b044e192a9fcd0830eb14fde17d8312a7eb1d3c39553f381b64a8a5e7cbcf0b1a2f428d9d1b324d14e869d08c88a7e334742c68d26a7df34542c68d1ea7db137c6a253eb82264eba6b1c58f0b22358a9f4c4d126e54f9e02d83daa7cb4d149de53e38d7a1cf43c453e18b22163c6b34b7b8b1e16445bd51638a92458a9eec3e30a764f7246bc8d727894f769ee875ca7bf21d446953dd91b6225c31153db83c217a4916d22d25194f660f093d78bd21cdc84253d585ea1d1438553d38bde1af49b653d191aa209c188870721094f3e9158316a79b17ac9ac53cb8b2232e26c4c5911b114cae176932aa79308946ff53c783c217a417a915d0c294f1639b875aa7870784946c2f506210ef61de928ca78314c42a18d46a77f078418b53bd8bde1af433b53bb83ae42121dfc3bf0c154ee625885dca76f0ddc5e753b58936136a9d9d0bd06260bd45cf536786ca4d9a9d8c75f11aa209c85e831305ea2e8a9d7d3790eb94eb6874875ea757487424d8482a1371cd484d53a9916e226c93453a7805600b413780c724394e5e06180c5272d4e960b090caa74700b40118126a7431634645539f899e03229cec72d0f1a1e0a9cdc4ef00614df6268879126f94c862f7873726414e6685e90e923e14e5e137802f24394cfe39b933f24b14e569c39361a6c223b29c9c55d0a514e462a1854719e94e3e2a1854719ed4e3639287190a514d1639a9345116d4e2e45a938991821b8a9c3c73d0d6e1e229c1d3831a6d4e1666486b719854e0e35b8d30a7030bbc18b4cff8d621af467f4d838d621af46c1537f8d621af469953198a8a4c629bec2e30dfd4dee29b854d199d2116422838ea6f34b4c46a537789e21caa9bac58f1abd4dce3c885e2a6e31c343c1536f85ca0a62498c72d1261436e86590db23e94db61f186228cff17bc35e867ea6d71ac43d8536986e631a29b3c2df053133f667e8d00a6cb016c24152e187ae120a83ed2e120f94d8e1ec82070c394d8646b91f0a6bf1c1c189535d87b2120a9adc3c9236d4d6639a9084a69720b485e5335a14e44ca994c5410a8614b467453198a8214b4520530f8a6e293272bc2e10531394e72985c70ba6395a97ec2b90db1394e72985cb1e494b2e2a0854316c54a5e06c92969c9b033c7264ef3833a3bca8a2c69d22893b360ab8ecc9d8b064c7624e2181b2388212dc19304b5200606c88009b9303e46e448d181a2234244cc4a711314a860679318a52b1cf497e528f874a4a528bac0df22e9473603091cca4830354920406781b2019a942c739266948e6030930ea41f065494751d3892e474a746c0d3012938ce0698e8c9b7b050c6de48cb854e232a45ec0dd117922e606d88b89c57121c9944e2983364b2a4c0c36b1301387e08092a09c3b020c3b6876f010e38ac8618e29010a387c9078e1d250a38cc38f8717269544ae34d912aa3bb1e3491c433b82420cea1acc35923b9232634488c890cb0adc432535780a6082a8b3c65722cd4d569a88958a6a718843d3535181060214865534f895a4d3615c80c8a6971884325865ea69312a42898f2aa68f078413f534591ae1d6a868d0b103c2434445d52d9925a163c4954f11a5b2000c0098f10a687007c01683daa683218c00983e6a67f429c3ae533d8dce469c3af533b828600dc77f533987460faa72dc13d1cb6057a99bc2730f9d3c8625382b90d161b5a3d3cf210f4d4cd629884df0a1933f635b86b119f922be01a88aea667055421f8048a66306d41558212a65f181401847b18e6a1ec2996c3af1c494cae3c986fea6530e9422653278c664a4a44cc68b23a1072e0e58898915f033445752cb894a4b2a992c69d0c0e117434752e986da1e449745195806e465236ac301024d1b4e36980c70da927062f489c30d6e2702991c5330a7214fc693443b809e10ec03f52718e6e17a4938875aa6434b5c3ad52998c424a6298fc77b0311) (q (ReplayFast.packedGroup 6 0x1534691536f81364dbaabcc05500b20602abbc0c3018a1b62abac69110ca192a6d4d0311ff23e7c6d49010aae702240478480aae3022c0478588aabb557464a556f86e62cc2ab6d173030155ae2ff81f1043a0c1c0ea55698bfe07c4ab3c21d03a9559689b87b48c8b1914395556386ce0622a1bc5950bc127fe1b989fe9e1b160c2c48f0d03360322965d437259555860c4818501f6311aaafc059024d16760b98119030d0c2618490f68b3316642ce8d66aa5313bc1e04209841254a2aaecc850a5e328a908c5ef2421556e1b58189030a047480c55598602461aaabc25304f5337666e85310a8e31e2aaac5a7123149fe93f8678aaa7169c2f053778e9e4dda80cc08b00613fbe2c88b109f2b40647ca8feeaaa3408481882751f3d54ee047953aaa9b1dbcaa6554f86ee0dcc549554daa1a49baaa5cac30b222b228f9d1f30b0e552624f85bc8cff094c33f54ed82e653b2aa3c2b104d549be276926eaa8b0ac415a8690aa870ac41335541833204e2746c0411d1954fe0e2826caa7b06640808136aa5b06140c4808b2a5a03ec02c80712a770ec40185539aa4a30ac2a38c3aaa4b150ca9255318a862862a96c02f00561dbc87b80c52a3b4a9c0385437a86e1534a9654638e5e54c4397951d28c554a61b59528a85350a42c4553782f2057aa9ac4a907f554ce0b78182aa630c0493753ed88b611ea971d2e31e75138627093ed1a3954be0b88584aa5b2ef45e08543179554a60fb95152a5154ae3a8950d0e553516a7c8d44aa530474190552786e62e529e5d3cb1929507601b806aa8375074a0d55258a9a3092a91c1050e555486a868334aa3f40c47fc8273204154763a99376aa371a543668266aa330474018551795b6150c56a551586060c14018550d860e5432a89c32d0e552b8e5718b110a822bcaa88c12b025e43daa87c5190a221caaa86c30900615346a688a3f0aa2334aa68c54b0a86290aa32c7890e7a31bca19c373198d38860a48e209a8b308c1bf8bba8b3b16746a24cf999f250cca328d26947b534451e550b8ea613c4184872a89c7138c2cf90e4aa1316549b05507814e11faa82cf5d115e3e7aa81c121064d54063948334a8730dcc1bb8b98a59750e45ed4cb9a596321464a854119714b2e96585470a8631eaa7fc547184d53f64f9859f13e14c66818838d1fbd14d698c85349e23018c78854fb98260dfc5d554f986ee0dcc5d354f782e21622a7ac0fd01fe1caaa54c735295153ce0cd8184a9e30bdc17a8b9ca43348648f854ef81f6061212dc1bb04b54a1e064809b250d53b627a8584a9d72c6c1bf8b2e97172dcc2c88b8aa6c34d8496754e98d3e1db485c4a3d947a3252a68d4d10a6253442a58a2e99db335c2c78ceca9cf1ac486254e581ea0e6aa6bd4d70a62152c53154e38a7e2962a68cc870a7e28b2a67d4d1299e15242998ce8947b328c2998a3c9e4f3c9c23f54e193de154c5ab54df8e6a13f48d954dda9ba151c2a589d4a9bb2b542a989d6a9b7151c2a98a4ca9670094a5954d9a9b214c42a589d8a9b32b9429f89d6a9af343c29f8a569a0f341c2a3853119c9341e66b853b1a1d337663b853b190d334666885470a623372668cd070a763342a6ac46b0f05534e297854913e153466898a5b0a7a336aa67ca4b0a5e299aa66caf315fe14cc4f252eda5da0c4273cce790a51532e204814aa98f0944a6354c984f222baa63c4470cf953161d783fca98717ac33b54c18696443aa5fc2c9296d52f62c78b04a977163c5bf54b9a92a0c7aa5bc6b12352437aa5ac565228d47962ac91e4a96700740939224a6db1abc9b654b1a3f612fa9c4c89f271152be2c78ac6a77316549dc54ad868e4772a55c4cb0add52a639f874117cd3c9e2528f26a94f0d3c1cc54a59cde21baa51c56323c9528626586dc89c313842718d12a93f134c26280c8a93b14dc685532f8e9e1cac301c603265d526e3028030a9334d84a095303a606184aa4bc5911a2d46c629b854315c945768ae91b08fd30bd43f4549583de07fc018549386aa443aa48c6a3090535fe6bf85911a5d523e42587bea607224c98153a9a75251e2a45d48b0ebd470e14e91c2a91b1d64a45d083240129762a5853114b9522632d8d8090ef233443b85a49acb52246b251638226458aa44c58f1a49521e2f584df0e16227441291b10a060c52580cb010b1e2ba2a42c0a30311520e2c88d2aa9030bd408983129c2f015c70b52098ac248220d3c2c9034d51fe4219312a8fb0f0c30a547b8b1a164457347e983c21fa2a3cc5eb0cf14e060f0938104fd51de0518184a8eb078495f827f1032229a675cceb0b1e3352a37c59128dd50b62c8942ca8e70bd4a38c1e1247d05ae0b586e696df16445b754258b225092a37c58d1a2951b625285b6a73f130c9cf546b9d921002a34c183030a14e602881268a6b14d46678539147d5156a2a8cdf0a66290a9bdc73926f5519e05d85bca80f501c69154658a9e336a423c7ad108d518e27781f6a8c3041409d545f89de0fc41e0545d86a22602a2dc34d13015166358940ea8af111c1e1847aa8ab14bc2a48a5c8a6b14d42a78a4ca8a71cf4671545185921b9245fc875117d513e35887410f11513635882c9281d512e1288678a89350348d390f0a88f236c44b8624901b05840c1479f836e1e7c4069204a88b0714a0a544386aa) (ReplayFast.packedGroup 6 0x591c23795891c95368e0a0927b0f9a0f0c85d8da30f6a1f04780840f048609247388ebf1e7e11246fb50bb82161dfcb1f8f1f80aa0622775c4890975368e0378069082e103c0668f011dce11d46f8484d821614ac0af43f78fb2394c4268dbb1b7e14046d5927b0e5e1cb4337861f0f9a05042958345046e09246d78db700c20a7c0da82150ffe200c40387c1109e217c77583f70822372c6d184491b39368e24e877701ca136c2368dc7010e0e943ce80f11b4658dc8b943f78e5e1cb433786331bae36dc3bf877d0e6233646678cdb16ae33542ab86e107ee50042e08dcb01372b5404d84da9dd736fc6e19493267121367298dab24f61f64397872d0cde187c6dd8237049236bc6db829f036a08543ff88070f82217c2248d9d00aa21346e88dc29ca7090c6dd484d909a101c2058dbf08ea372a426c72f26720fac6df83a107b51f36397872d0066001c01b803d008a010c6df8d9d1b5619bc6e8846f045a08fc30f84751b86371c6d78db71b96123c14f840b0f9a0fb23ecc07d0a560504085815f068a591c12182490fb21974729884d088a100c79f4e1b83ba4ac2426c52b0eee179421190bb2c8a390c7348ef5109a064470d4e538a561ddc2f283c30a02111485d884d17a2322c1b78c3a909b14ac7298f1f1c9d1f6620184290866213402287d8909b36fc721933b1d6d1f66280884d1b86391c03780d50f6a1f643fc80170799213628083a308da0f34775884d00de44c4ad28dc69dd71ecc3da91310ff2567477395a51dd55676280959d079a0e9477e4f3f9c9611bcac48db71b96371c6e18f3f0ba6122485295a4ab1300dc03787b322625624ad28f010ba6121c94b55899dfa3c3c2e995889c97391c6d3803700de1ecc89895a508de392a85dc7130a4642ec8b995e70b113c7e2e485d31e3d591e3bf9310a5674accad25645884636faac0c0d92b01590e27f8556ab8717a4ae155af8eee16bc2f05493a9263b9c767840f049a36faa49c407082a3b441268dc2a4f7524c295877724f5524e335872d0efe56bca498cb8ab5f1cb4994813125960e2c39695aeac83013c225563f8e5e112ab1ec7770bc217942d784c8ac7734842a88a54ac73150c2a58a6c94e3150c2a58a70ac6f148c2f0563582161dfc9124a5f8a96297a059c0df016558ce17b825306c158c63008690a35717bc35791aaa1470d5c851409b81360a62b17c2bf2b0958b62898858ac570dac753562981ae4932b13c4ad094a3c6279fc0d71e7d589617c83129e7f036c06f8f3e83cf035c14e81b7007209cc16792eb03cd588e2e581ac9b4b0e341508da4a4af495c92656218ede1e0ab0fd26b0a8e4fe2b0ec6b10cf1586e3768f20ac33123495a56178ffe1f04224561581f603fc2c2561386723a9ab08c4d108f5583e3648f18ac1b1dfc0c14a7b9ab229ec2998d34ac170aac10c55018e365402b04cc1d06fe2ed29a9c49726a5581e066806cac0b063c06e87d4ac0712741ff5591ab221b9ab00c7f3104137068ed8266836337040d85257a4ae0b3a20fc41f265957fe1d5848f07d157f601a806aabf7041409f55f9888e160a548ca91217a2af2afbc19d027902ce15180b2abeb06dc13987caa62b0a9498a5107810a0a741399106abe7187caf8c1b5042957be1b6869f273957b63c685e4a12f067484b46f981ba1be2aa0c1012a8157ae0258126abd304f409d80b7003e01fa6c8cd791a52150c6c855e789460edc20055e58026578e00c84e89cc3102c730432b80c20caa98ad23926295786024824e8fa31a943e855df81f204eaaeec11325494abe06b92af00d9576e1b39492abb3121c25e55d780b6082a08dd5150062046c19055d58e6e1af43c449dbaba2276c2a189d6aba72bcc588854513c957462a8854b15d15336a6c94ccaab31cc4aac55cf8eda1a7449855cd8d624e2490055cb8d6e270c44f924f9182493aae4c6e3248e1842ae3cc5906fe2fcaac1d583281d57162d088ccab871adc308889d10ea1894ae0c20d066956fe44b88eeab6f0d8cadb55bd86c60804adb446588ca160aaddc1df23e956e61a08394a1c70cdc87155b7866e3a9aadac0df0916441aac2c5eb1126228cac28612ab671ac41cd82bf281d4e2e9c58676ab63016ca9d55af86ee32e2ad6c57d1f7956ae65895a98b22323295ac0df25691486290851b23b5490e02f9242ab4f00dc07880d502d25594035529d892a4a72ad2c48f07560f9aad1c41f1c5d5686078818d02d1074e135826703a61a3aacfc5c9032249023ecc0370fb156761d184072b3714041e652fd8d164bf2accc0d700d908461088624ab2f07844e155958b861b8a285c4df0a15564e31087b0a38f03540d491c700d556468d3875aab1f0bdc385558d9e9218847ab558b80724a5aac4c489252d561e24a91cca317462c0365585a8f2075c1288290ab070afc1cb550381be470a378c6a50ef61bc414c42c7836a0b1c99849c18e7a27028bac2a322e93c1e0538f06a9830daca81536386c65302932c7950bc5423e355936293331a7493247c38f1a2662149c0cf05250d263a6878d0692423a32ac0cd0f85095612a86549c37035470d5581882600ec035557f90061ee403480070429013602690dcaafb0544a9e42e585ca0b64064557b86ce0e6a9c8c56f1db5250e1b48942a11f159c3b54d238d56423a66bd39119ae))) (q (ReplayFast.packedGroup 6 0x32279ac3772a4d3cce39f94529e63008477dc02f07b5266e02c880a932b3bec0af4905920a152c4cd49039206152c4ca4e6d81be57d2361c0350d86581a711ce6d0d25386e35391fd07aa55ca6d1d01d1f3129365268da31e6209cc79a4da384ea09dc7a149c58f26450a44ac9c5112934be06080bf011e023491b4d2790be58124e2ce6f0899247e48f89c504a62592526cf331e8209e47a549a3a2a23ad423f49a1805e00b4185499f852e498414c4997a7f249a2446c48308fe0f0c223925c90d7115c2d4858285b31aac16c82e5293e115c23f484d8ede314a421c08d011e38f23ecc55f22911f3639787110e1a1cb433782330c951e962c8858f1466169c5184799881a39aa307c72f0e5a089433745558c9619ba2a7c40d1e0913ae44f916125850eb606c80d71d7d06f60da81bd06210be639d91b52519083e383831080df13fc03741118d865692037c06f0a561cbc3968731022227bc5b28b7316d6154c5ab866b0cba2dc41078b6c82230eb4088806f0e5e1dfc396877d09d6294c52d854d147e197452a940127ae0be44eb44eb822205140a385511c7e1cb43978d2f075a04442e0806f0efe1df412682431b56078490195d2875b04442e0806f0e5e1cb43be82bf075a13ac0a2854f0aa2336c6978d3b0cba34d42f485552ba60b7c64a838f02d6210c258889f0c22029c879455583c2270c44f88c10b9a1b9a275c06f02220eb4397872d14a6296c52c854d147e197452a82bf28024f144eb88db11be0b7c3d68849145a1b9c2e9838e875b1cbc39682e3075a294c52d940113ad0eb6396854f0aa219ac66d411180de1cbc396811114a2349c68f81450aa6534432e8d21075a0afc9e288d511be227c424838f19160b7cacb89da875b0444037872d1a4e29443978d1f28025744085877f0efa029c14a8187053209440b081d721b630ea088c06f021604441d6872d14b61cbc529877f280243ec4eb43ad80de042c0a28147075a01246d343ad8efe061c1d683292a790eb61d6824d1b3a08dc12182491b5e36ac4718db6875b36ec6f6824b048a08e47598e6711c639fa17cc1d724050446037852b0e5e1cb43358111149a294c52d8a590cba2954107c5e909d647c2088c1450222083c32e8d0c841f01bc3968d130e5e342ca0094d9278a237c424820f057e0b7c1c78a3c841f1cbc685872d1a264f5c0eb806f280253643bf877d2405044632e866b08061cbc3bf877705f2083c0888d2917aa50041bb8aed191e0b7c1cd4111a3e2234c840852b0e5e1ddc0888d2d286e4e1a088d1f10222043429585e909d6267c4d087cc841f0444086872f0e5a26946978d3b0aaa34d45ed89a311160eb43cc81dd041e27021d6c5e90e7a1adc3d28611113a21d49ea83ad0c450be6335872d0cba044408684030e5e1c3438a860f134a34bc69d85551a6a268c35b888d111e1cf42f482f90f3a1e94ae18611067e22744538c95210221d442481a3270e188cac386248f4b17a439e83a3074e4a54455889f24be0c3c4e142f98e5a1cbc69782f91c35183e295865d0cd61cbc38687770e2647c446990810c1e34a469693870b2a14a421485dc8c1f14acb1a866b0cba044408684030e221dfc3be94010c1e197c57689970f9a17ac69893d103ae1e9434882910d2a129c84f47cda3e2235444f88d30e6a1844842830f03ba1c2c1d390c88c1f47c446d88970e6a1c443be85e909d62bc430783dd0c461ab49bf8d370d221e96130963c8c1f47c446990810e221c343be87130a5204d42ca85ad0b4e4d849f186ad1a6e1a44130928689d7234c84088db112e1c343899295270e0f742ca852887ef446c308409b83c24ac2037c06f06aa1dfc3bb809b04960e7a04dc52b0216510a037c06f0fb201cc04d963f0e5e0f6c1d8824d074249ec396866f048a08e4125861f1cce39fc7598ed11da606d414f848f042a45ec1f7409b80de093439687d924f601bc04d872f0cde091411c824b1cce0fdc767872f0efe1df439885011a162d940f0920315c90fde021861f0a563b3c20384111da23b5c73f8eb310d601840da829f2b5e08543ff91130f8211246f6846d1da63bdc04383a50f4a03c48868e22813701bc04d824d1d9d026e03787d924f60504397872d0e6214046678cdb16ae33549e881dd0c1e0c3c126866f0472092c30f8e7f02623acc5de829f0e7608543ad87ff10062354427925f0aae163407983a709d501be0a083f724f61f643e6884d1b46026c0df806f0f72213c3d9913922620d14397872d0cde08dc12182490c3e42ec8ca850119b631dc5de855706de54928cac61f1dce3a0c73486332c8a57c20dfc415082e3bb204dc7d907ee21346d1927b02821cbc396963701361054337863b0c66090c124861f1d063be47348eb72536447c8ca409b82820fdc93d87d90f9a01bc3dc884f0f6644e4b1b849d109a368c397877f0e5a1df4337863b0c66090c124861f037e3a0c73d850119b231dc2ab82c90b82026a0dfc72f0e5a591410a8219037e06d4734850119b648bc66a5645855a0a7c76556378fb20fdc4268da324f61f340a0872f0e5a524c03787b3226244e433782370486092430f90bb1d0e39ac75c959d836a562614f8214a1774ce41f683eb1d0602c4725c0190429368e7258da29e7f1ed43e0930c9c971dfc23a93109b47050485d8da3082e) (q (ReplayFast.packedGroup 6 0xac6ee8ddb045208d47c186410c921caa11acddb1bba0414081802b045218fc7c681011ee659dcb3282351e5e5964b2e81951f16127c7c38233256959766ed8ddd0c7e08d47978f8d092e018c04196712cb95996b328025035a03240658ddb1bba0414081802b045218fc7c6849700c604047b980832cee59c4b3a965dacba4502b3ac18d1ee959c66ed8ddd035a050409e874f0c5e1caab33c69d1e311916206966e8c7f18fc3225297894e1a1c8e851df8f7a2104463518583224612302c03b252d089e18382270c0939862448e60a1770ad48ef424781aa052403541adacde091c0d68f8721763e0c062841708263e247c091a18a2e3caa123c1ad1f0e091c2459666848f06b47c3964723423cbcb3a8f7521763e0cacb8f7900c2062c06280b7055623343f9819d1f16172c12381af028259c4217851707f259a6011807e848f0e3412351a1acea06b47c396472342565c7bc818b05564c02b23c0d92cdd468630f90bb1f06591c797843121763e0c0d680c507f645448d056478c3e42ec7c1818b018a59dcb3483fb22a20ebc7c28f81010e591ab3bd59705563de2b34c61f21763e0c06296692cee59f674d8f80acef00ecb3b5669a17610b47c156478076490a939c06b00120fa285dc1ad1f0e3dd406e848903323dcc041818b2b2e3de403082ab10c621b40ce8f8b0b9642ec9398f2ea177565c7bc8061035a3e1c7ba80dd091206647b9808303160aac8c191c922fe02dcb23966902aa42ec03f8329009e57a47c085072cdb101472f5669835a3e1c7ba819d1f16172c7c485df2ce2102c2848a43025e337ab23c1ad1f0e12240cc8f730106062cacb8f7900c23dd406e82ab230645fc0ce8f8b018a030c20191850dbe110c7c4850907da474c30f86db1f1942eeacb8f79016e46ec4724899892a22647c148e5a6623dda0d6c1ad2cdd226624c84911f1a22647c241ad835a595a44cc3b7264d06b60d68f7501aa06647b98083033a3e2c0c580c5016e0e3444c81af0b8223942e484db087a3e22472d5971ef20aac030818b0dbe1bac45c8f8d2176206a44cc1ad1eea03540cc8f73010606747c595971ef20aac030818b0fde1fb43f9919d10c655fcb3484950c3e3e3444c8f82835b3dd406a81991ee6020c0ce8f8b2b2e3de415580610316031405b814111ca591c7c6843d1efe1bac26d87690b8259b47c18495119a1fcc1248f7d071a06b2b3dc23f1eed59e637984daacef591cacb8f7900c2062c8a09675810606647b950f3a3b609ba44cc0b12b2e3de4062859509223e141db95e703323dcc8e888990ce23dec0dd90f2ace7035cb375339a6723e02b38d6472cdf514c79748e591ca591e7c481491ee923967ba8f7f11ca392e11b8f7891cb03140a096691efe1da4b368f8301aa062c02f82af03323dcc0419183239245fc4728e4b0a0e15bc20184372c8e0fa2725ce4b07dd59b6216966b8a2e15ba472c61f0c4223947c156698932599e0ce8f8aaccb08d4797565981ae5962b31c22f1efd598606c9242acbf12ac200565d80724fc2b2dc487074a113ab2cc2331ef908d611a8f7eacaf3df4b2ac2491efd50de1af816c87e73e3406383f307ea50daa91c1032a45594e283813eac9f148c7c5518589164612b26c40301963e1c07484271eea3cbc7c49521829249429f8cf7f04563dda120c2411eed26560c782a110c502b604282a7230501d603a80ad0c8f055c7bf407582aa01d44ca8f8680eb054c0988489090e12347c18f851f1a023c1db95e710b21d4432380752a4102b60af832f1ef23cbc0988141065202b42428f891bba376c0af8331065a26547c38489082e3e0c928946b0f66187cb274995826204a409693f101d226529f8c131025a05041948f891bba376c9f88f2f02be0cbc198832d1ef259347c18ec92ca310a4712564fa272582ab26c0ad01621214207848f092e3e147c6808f01920ae47bd81bb223f084c88f9250ac973dfc1978f78a31336c48c45649833a04e20aec29f0912018c06f80bb095a129c7c58f85010e3dd40c885cb10c621b4775840508163e047c4815d0875591e1d18f80ac7f036403642479efa091c7bf563d865e3dfab1bc15504ad58d603087d509d21e1400c8452a5e302149785609831606447c5849f0baa14542de53078432114489c8003260d57c6ae895aeaba7188424b917f23920fa400c929882bb05747bf55d181be0ab42069352915b09cc45655c388d23e02ad7cf2f048309047bf4ebd8006004475e52b59efa0a8c06f840d26a63de495a822b1efd4ad67be840d0912037c7bb803900da1ef442092b4ab2f08dc7bf55879efe549e0a981571e5e103c7c45525831e3dd2a68d2991f05514e1268f7ea86f4da41fc53f182a63dfa9b4c52325871e1c7c5520b81be123437084be8c6318c49054f6f88464c9a7b3cf6f1ece10348354f6f880a10247b74cf999f253449f885530a9a2942943c54b0aa2347a93dd369198149766468373187948be9178bb3246f0dfc60d522f86ee480e1b98b9ea3fb58241bb8373174146d6aa78a9506fe2aaa8cacbb122f70dfc60c514393b6574a88dc5270e5543ee2769114a1e70d7c12e4de181b23784aec50c982ae36ea2a7c54f1e3542ee24c8862a03b0154b1f4f4b87620f6a4ffc9ff14013d0e5928a9f03c22fca7a0c37306ee2e722ddc5bb243e) (ReplayFast.packedGroup 6 0x3ddc05c8f750dd6128401281ad1bba376c21e87690a4a3ab46fe8f829d5b18cc74d93270dae19bc1dd869b0c3937f66fe861f0dae19bc2fd8e4b82ae04e409b85110a32544a6fec1b5053e59cc01281ad042a44e43d9924d028204e4283818f0481149601285251d5a3e2a321cf7f1c9659547be8f7f1eea59cc12682431e5e3ddc3218f890292493434bc7b90fe637f2321c29f1eea59cc37584a1087a136c0308025035a37746ed8157026e04e434b832d0a223dec31882b90c8537f60a4818f071a173c0d74899831e18fa410c415081e3e047c186331d351e6e30f846926711a5e0428025035a488c09b8f8b065214940c891ca8c930ebc7b746438dae48c406446418322473a31fc38d035d149624a8f830852226225bc0eb2175100630f957e8727188412042b7857249ca120d0932bca0fba111c22300d908d6acc8223800e084a0b6cebd08a1054eb318f78804b59dc077802d1bba376c0808103020a3dcc041802502a6088c7c682b505720aec7be8f7b1ef259cc1af8061048205b47c186491f1620847c2920f092244b20b6c02504463e3415d8f7902da0ae47bd82b51efa0ba47bf832902023dcc1af967304863ddc14782732a9e57d20b6c02504463e3415d8f7900c204047b982b91ef60d7c0dd82b51efa59cc0a980c7010659dc077802d0ffe47248ce9137230609740b6848f0ce208d2120c02504463e3415d8f7905723dec0dd82b51efa59cc06381011ee6041408196771bba376c30f86431f0614943cd8214844700941118f7d05620acc7bd8f7904821ffc15b861f23350ade12087ff004a088c7be82b31ef20ac47bd81bb29a200941118f7d05663de4030815302023dcc04196770482190490a96471f0e031c016842907f509060808f73004a088c7be82b11ef60d7c1598f790376054c063967701de00b48ce913704ba05b43388673046b15d490e8f84844708d47bc94531e5e017c0808f73004a0adc7bd967301de088c3208ec4846b59cc0a98025018e04047b98083005a08d47c5849907263cbc2008f830482187c21883fa848359cc1204401ace61884120d2a304810e4e0a9806102023dcc0419677230645fc3e99113035a0e4c7c186212532114400c800706520fbc95491408727054c0808f73010659dc01280c7020a040c0168ddd1bb6096c20190b484b74c04921861f007659f211ac02d046a123424b8f871f06148cb284235ace659bc0a9806102023dcc041967723060094063802d035a08d47c186212ba6114420783291efe3e24a938dfc846b148c20083f90c3e100c9804153820259d47b94025846a3de403081011ee6020cb3b80ef0056064c0a9863f096e1f9c0128485095612b425387d51f063e2c7c287850afa483c1d5835f0726114a012c4b70fce054c31f81011ee6064c11a8f79010604140819677005606b46ee8ddb004a187c3218f830a4a3dec137825b0ce21a2c7c58f85092a15f4b1a4525832659dc077802d03760d7c978919b02da123c3ff85751f0a467490e867104b9096e13786890d161cac2c48524804b00940d680c9096e1f9c0a9863f02023dcc0c982351ef2041408180ef005a00ac34b929704b63e1488d826f215e3dec2ba943684b700b40a992970c923e0c31f81011ee6020cb3b8193046a3de40308103020a00940d680c90d2e1f543c284b70fce03bc01583ab04b609bc7bd835f0af605b212dc061035a37746ed867108a615d4292872b0d12096a292c5250b7d4a5e0a9863f02023dcc0419677032608d47bc8061005a040c0828025035a032434b87d50f0a12dc3f380ef005637746ed8f8b252e3e142be920f06be3dec13786890ce21cac22983ab1f06149cb2f52979ee64c6c88dc0610ce21a2c12dc25b1ef51a5e6ee8ddb0d2e3e2c24a84911f063e14410d65f252e446a34bc6491f0612247c384d50db51926291965e896f054c31f81011ee6064c11a8f7900c2020c08281032cee00b401281ad1bba376c3dc88cd090a032434b8f8b096e12242438f831f0a148c32195e6896f00b4081810502a61ee40808f730326020cb3b82351ef2018431f88cd004a06b424280c90d2e3e2c410880300563e1c25b8f751efa0e3416a86df0c923e0c2478f850db6187c8cd8f7b24e71a2c13746499bba376c32446979bba376c24584951f061926321964d252518fe01281ad0196591c06484a11f0d054e01281ad1f1a054c065964701923e1c24f92c2872719c41378f7a82a73e340808f73032608d47bc8061010659dc31f8641230645fc0a9850726d23e0c31095e307dd054e9618641005a3a747c18f7f046a3de4310806102023dcc04196770326460c8e2917f072657dc0a081532a4e49cc7974393846a3de431081011ee6020cb3b81930725190624c849709263e2c7c18f850a46579a31fcf8d046a3de40308101005a00940d6861f0c821c643a78751027a18fc32484850932123424b8f8b1f0e3e0c2de84c91c4919267c68f730326020cb3b802b119a1f9c3f987871f16192425296270d2e1a7c13346498282064c07781ad0b7e16f42ba85c102da3dd41b981ae8c7f04047b98193046a3de4b3b802b0c7d190630f8f8d02023dcc0c982351ef204140819677005637746ed872b0c0218fe1378f7b25e200b401281ad0932123424b8f8b1f0e3e0c9cf85231c4908d6b1e81050206)))) (q (q (ReplayFast.packedGroup 6 0x6489c815306520ba47bd8013237e23920aed63d02a7004c0a981ad004a04dc00880131eea03ac7c380750196514c797815d1f06145c2918f8902be3e2c0c8823b10023ddc1bc83771d55057600c91310022004c0758f8700ea141c06594531e5e103424491d32b4a0fb47c68f850c3e586c7bd82a52a4a3c4200cc01302a61ecc00880131eea03ac7c380750a0e032ca298f2f00323e2428b85151f063e2c2448191055605b200cc4172a41004e03a80131f06145c7c48f7d02ba3de414f94531e5e004406581cf082e3e1c00c8f750d2e1fcc0a48400839f514c7978f7d02ba3de411a87f1003301d40098f830a463e2c28b8f891efa514c797801101963dd40a481910b9218fa009cf7d02ba3de414f80750a0e073c3d991312272004c1158f6f042a00641f5422ba8a603b40084013839e1ecc7be815d1ef20a7c03a850728a63cbc206840f1f0e3e247b7851500263e2a0e7d4531e5e00440658025035a073c09b81412b0e49420e7d4531e5e3df40ae8f7900ea141c00880cb016a00946ee8ddb0ea6073c7c5851d0a2a3e2420787ab00da49447bb803b1d5a07248c48f80839f0a7c24a8dfd02db004406594531e5e017c1208f6f1f0e10340b6415d804a06b40ae963d026d05b691380031d09057603a8011017237746ed813102ba3e0c28f8527039e18ec114415d8282004406594531e5e05743d9924d27e1057603a81411efa141c00880cb28a63cbc8988f7f2a4e08ac07695a51eee3e14926879b1041004e24a91310022032ca298f2f00be0fbc0098dfd10c501d601281ad027e592c0b6815d1f060044a2980751ede03b203ac16d1efa0a7ca298f2f02ba3e0c01281ad027e04e403a80110196561c3d3416d802200940d6813f0272050419480cb28a63cbc0b68f7905563aacb3d416d804a06b4b1e813e82bb00940d681390c8e00940d6813f027201d40a083290022032c05d94531e5e37746ed815d1f0e03ac7ba815f1efa0cbc198832d1ef251ac14f818f0c3e4c1a0aecf89004a06b409f813900ea0ca400880cb0176514c7978ddd1bb6105c0ae8f7d1eea057c1178331065a3de4a3582ab031e187c0b6425b8a6e150c643415da8a612c400880af857e03b2008c0af1f0600440ae84a9032e3e2a0aec25d04b63e1c0ae80af1f06595cacb8f79053e514c7978025035a04fc09c832902820fcc3d9913905d2084c10c8f7b000e187c04695e71be603247c28f81057237847c643f384ba096c7c380af1f06514c79796572ce612649288f810806495212ec25b1f0e05740578f832b2e3de4b2b967328a63cbc28b85231f123e2c20b85c7046a02ce43884ba8023096c7c3815d015e3e0cb2b95971ef20a7ca298f2f2ce606b40598f7b011a09747c0803b0826126492187b30f76021c008913910463e1410984a301920ae47c6837722e909760598f7b011a05740578f832cae565c7bc829f28a63cbcb39805f035a0ebc12e9183010e3e1425180c90572149430f83f31d7a100c42c4525815e3e0c0438f8509463a6a12ec0b31ef602340578f83035a149412e83fb01920fe415c83f284bb595cacb8f79053e59cca298f2f00be02bc7c184a31f0a12a47c591cf1036096c7c384ab1f1a1b8445c8f748167096c7c3815d015e3e0cb2b95971ef20a7ca298f2f2ce6017c04281bb25e247648c1861f101e471424c8f81075e14948a892931f0a3e3433980b306e60972292d4531e5e595cacb8f79080608d224cc03b082658fa12dc5252a4a3dcc7c280872176595cacb8f79053e59cc7b98f85010e514c797815d015e3e0c24e825b2126187cb018697093142ee0ae96572b2e3de414f94531e5e59cc02f8025035a13a4228800706524b148a05093815e10a47c14f73815e3e0c2148f8d015e3e0c9b488589d5b00940d68141026e0cb47bf44998a2e3e221c9c633238105760578f83004a06b41c9815d02710e4e0578f83004a06b403a813f02bb148c7c5848b09323ab47c340af804a06b40ae80af0726141c09c8075027d0576acb8f7902ba3e1c7b794531e5e595c14f8f732ce61e9c2078f892c123dd27b9d5971ef205747c38f6f2cae0a7ca298f2f2ce600940d683930a0e04fc09c832902824c1a7b7c6211d590e4e1c9848f1ede3e121c9c15d1f0e595cacb8f79053e59cc1c98eac9edf05747c394531e5e3dbc20495c29edf05747c396572b2e3de414f94531e5e59cc9a98ead8a4a3e320aec3dd2cae565c7bc94531e5e06b4ae8815d1f1a3ab47bd808d26993ab6acb8f79010a1224a298f2f081a595c14f967300be00940d6952510c6489c3d9850725164942742c40d2c7d37862098de1074a58fc35787b31096113a6ecc4170b8e3a14b1f4645819200a41fd4223891210146ec415d9f063de41118f7702ba3e34ae8966e84470a7c0319647090a00940d695f11f1a129c2568f851f16021c1d586451bfa1f4c431918322261ecc8bf83e72ca60ca411195ae82bb0a7c2538f85095a3e2c32280872c8e12140ae8f2f0072490c6fec1911ee920861158f770f76208c19790791ef64cdc7ba47ab80720cce065806c839b07341998228846b0a7cb398025035a47148e492510f5608d234bc40f082a3e0c84c8f808c8717ec30e4525894259547be96731efe3dd432180e91e5e08dc7bc82430a4a3e240a488210d2e4942292c0e91e5e) (q (ReplayFast.packedGroup 6 0x362c6ae852d1a7509660dd82a504b1529ead0956528c510862109150a94b1a7c30482630d21526e6c18d86a8db219419a4f238a62538a777d2f11e463bba9a7c08d269d36b60418daca283035c02f82a3092e4502878c0b7018a136a853d0f1214e5082a35c3412c912b6e2a3854315b5284e231946a8a6751b42998a130a62281a299c5330a962f9aa36ca05179a14fc5ed546b8b52161aa32c3d127d9518e01b80d5028601a2a2ac0eb09b506868318ff920b641440d09010a22f4b1c88b95a4a1ff0ce487f54538336129487c802d254d50de1e1852583fa14929fac2630c12559a9f8c077049d4e6e22f9666a7133b24325536f8d5a3a8a9b4c60903a94d2e9a588a6a54b1c0c9524883a196220c3ac50f58ef6127487a534d8da23c62718c05b1c614d062149326a67307b40fd8030a65b036c1679601035d4c8e1bb8b1986e62c6298ac83306c14c3e17b923ea60f0d1c8f142a785560a9c80253018e3a1c54391872921e541960c69064a4371cf490d5093831a424a851c36521454bf61b3936ea58f123c96352a38e224a8a913c0eb244d4bc6244966c835b05640d6416d81d605b2976c6a32c214b363b695ee8fa30334afe42e785ce1f42962c0352c0d129e25392fca53b142494e484d8eda2132961c6992c1d44360cc910ca57b4b3ca324f0d89da3c3295cc6992a354ad639c93dca2ef03448bb47758eea54b2937c77b2aa520060a488009b93007c6e4520b8ede49ba29ec53d299d45d642c932d08fd454e347869509564d3252ec57f14b942be02b90dca0cb033c0d54f6b86b64772459c4910b9638aca5288c689d31794111c77908f5068611181a11f3d088e0da929922721ecc01f8e851eba585c1259030834306d494c880710be18841119047034211bc82c41a1836a4a6440386211ed6472440f8841055a125c1d588b32062037c8ba920b09d206847ef4f6b836a4a64403885f0c4202040438f9f20b211b482d822308de411a459c6212536201c42f88b304963d727b3c57f215d3d9615c868b217d3d8e06891528fc71f8c7b3840f0816101c7b247e38fc63d8c20a84111ed53d8e83284171ec51f8e3f19066a5534af482752a38e321c9c38f8f2ea52f1a9c26583d508f5467e3c7919e9efb0b1435c86e48dcf0afc25886e6970f05f423f4b6f86ce3df2594cb2916de2e1a945c343104146a609c8349027d2d46265847a967b46a43ad46d9895a1b62406c10b10192ca659e837306fe2d445949159867e2082839d56105313bee1ab88208e931d248ac47e38fc641ca462c2c90d6e23149c34d9b80b63bec1054d9987b6015423f4d979b2e366435e8d9a9b2f1ac435b8d96a4e71a9c22d83d30901489e2509678a43717bc35e8624a41f3c3423180c923b316cca97430b82060c2a684c56d09ae15ba669c5e9270e56fc94a4ccf8d624e249344a518d2a1a3c520c2b90db51a5e35b86968a7b14f429d94da8a7b14f429f854b199d14f651f8531148114d629a945519a6294429e8d08a3af02148eb51d380b20f6a8e7c5f927e9472e07c8e78a37f0bdc18a51a5a79e270a753c35f20090cf619e8ea6a34706ec98a519f86c60d3c18f871d0ed5466e1809462a2df1adca0747d982421f62321c69b0c852bfe17e925e91af164457f8ad50cda2bcc32e8aed0d6e235c2e3936091af503446b88c295ff170420185410a9a12d4571865b0cca2bb457585e90d6e1b8c34b88c3080e228494a4afd95fe19a457e420f83c2227c413820f0c2545361f58725227944b690d88b6a23b15848f142dd85ba1e4cabd4e3b8ffa38ea88dc5152a814426622859118c1438e69d85911b1542ee0a28e14a127050cad34f8d85ee4bb27c5c78f06c6529a03ac49300e93e2602c93a307b53e1e04882751f293b2676483f89f0b049408e86029f0701647244f8180aa39227bfc6b128f13df61a083988b4b12442e485a49ef7051437c911d1c293dd62048f749ef312448d24f779d0a122495c4f759e3a56927b9c05f053e45027b7c253284103fe07f939a9edb0c04aac949a9e5f3b241fe4f118f22376a75ed43917593ab634a846f052d3aae2d5952e9d471a749664e9ba7f2185a74bc02f04ce09b415c93249bfb0104067919e9bc30d44a604ddd8d46452a6edc76d22dd1b2e36686ca9a9b0d8c8a64d1386c656dc02b90e295b3042c955436986d207e4b094545a64615142a585511a1129ceb1c963a94cf1de43c083968a8b4c8c2a28d4c94b7132c2414545a646151468948e591ca29cc52d852d14cd29760cd946c93ff066c87b48e591ca297452848e58a864c3a314c3e30c5120863ca91ea8fc73d9c2098f6c8f57443c33747a78c0217ec337479b95b6163456c46978bd25722323c0eb215118fe3f183108a4f1abc37145258d52187228ec3c3088e3c1a200c11925550fce34e874f0e3644f488a81712c4e16f21f5c45f0df909763559506847716643c442358916065c431422f86ce4422115c9ff06ee073e1bf8a14835b012c751416d856a1bcc178415d81ba3a5a0a9c36321c501d61d291a2804b0154a9d40198da61b6c253869480271164b3340118022032ca298f2f00be00940d680750a0e004c0758f871eea0064898815d02a64b140a4963d1f123de428b8f83031e0aac206934082bb004400980eb1f0e01d4244848b2c9e3e0a0a9c15d1ef2) (ReplayFast.packedGroup 6 0x5bb65f9859117a545261b3942ea1830d448a440ffadbe0d2c860913f03fe03faa5ccbf90b222f6208dc11b005652e2b75c37f188524662d38918add30d2c410555582e655526a6c36f1885048e0ff81231a995b9e081872a9e471e54a504a659e4634442a58a64a50f4a1c2a1855114092f76b738bdd17a15b9e2a1853717995b962b29148adc72c942a18b1e96eb150c2988b74adc334b42988d52a94f0a7c9574bdd8a622f729e0c57d294d347e9e08d1eadaf1cdcb6b52879416152c5e84a6b97ea150c5ea46a1a50e29aa117c6a10e5e08ba0e7c1cf14014b86b6e81ff03de5b6a5fbcbf70b222f5a8e5c0a325c11f661a887d881ff03fc8e556df8e520c1473c56dd86d63b0419381252a295b6e1b595192a2a0c82b6cc37f18255b5e39c873b17c15b560fe95a6ada72f542c88bf4ada33004633836f197d5b3e1008de0ad9b066c2de5203a4062ecab65c5950962177ab64ccb717f20dbc62f4d0b8a76151c68556c78e6251741b587231bb95b161bf8c3ca7672c9c5068bd302264eca919c73b05ea48cab61cd2d0b2235f2b60c5530a8e294ab5fc0f92c9151ee05d82f0960351ec580546ba8d60cd2b5ecb3f25070dcc5a9467b84a658cc941867aa1171e5484556bbaa26160ab5cc2012c255ade19f82df2c0d3496621858f18a929c65388d250aa22962b56d6ad1a655ad610181f100615ace9de95f98b2a57e26c5c54d1b15452e1b5914aaa17546487f519b8e5e1db42fd950a84b7096c64c8531191513567ae8fb502863f7a0fbc1f70bfa466a263c4d5098e032269ecd0b0b1e34f2b53d0d329e9297eb538a5f1a155a96646858f194d29865308d0d0a7e2952530c54b0a622982a4bc58d292d29ae535854314a52e165c2859116d952766598591191d35e6b528d78a3b313b48ec41d383a61a4aa33c0b728cd347ea4e8d1e9f0311ec7c0847e99ab33842988cd4989b163c2c88c4cad63152c2a389ecad5f5abc4f7853f16c95abe298854b13e15a8eb518b82ad5b163c6b856ab96e216445c456a99926164465b56a78a7e14c452956a58b2234a2b51c59116d53d2e26895a704ba4b2402d8f4a99ef33dc2c88cd8a65f13bc99756a196ae163c5ad4e6d9cda1b8ab4fc35510415a4e0eb95ae98575a143a0d69306fe1d04615859118495a765de859117812466a9e89188e833cd4b4e8740ad273cd43a0969317295a761769688ad27576c39a969326c62c72b4dc58f10ed5a660b0969786da3b82afec54b2bf95a565ca837317515a4e5de8c292bfa280ab48c76f1bb95a3e1298f7ead1b0b7caf09366ad170b7cb44c7952af51d063a09684977f1e541cf47418e825a2c3a0837f2d122efc58e859117823cd43ca957b28020b7c54b5689ad121d065df8c2d172a2cc43a082f5280243ac56c8aac977f2efcb42cbcb06fe30d25e3c60107d52efeb428bbf1e6a2f1c1bf8bc8978f2f1cb45c37f17792f1e1b587310b220dfc3b78bc10f2a56cc6e68bc6ad130dfc5e1568586d62efc3988c2518661dbc2c88c2b2d0a3cd27c8c6b11f215a1e23685dead0b1e54ad98dcd186130a65de854b14052efe5df837f18523092b41c1212cc55a060fc95d0977f2ef42c78bbe8da31b3c36880c8acc744340c14f359e6a2ea479a837f18213c66b318f18acff476c136567d84a651e22bdc57b212959ee44e889128f159e600d844cacef094c84a4e0b85ae382ab3ac2f728e11b9e37392c8ace707847c6548ba9162ca2b17c36d2c5d59c6a9e8182a7131c943949388acdf3e240c441a585d60692b36c1d72b91599632d8a44acc72164325565fa51e1b8ab2ec4b120f559660eb9200acaf094415f8294acab13e457f565383ae4d9ab28c36712b5593e4158893138559362b395ecaaeb1804aba55cf86ce573a0b2c16524013cb62588f2cac97075c6f056478fc2224c83b861304a2179c348562f8d56029c14b4f918f5a58bc3724f2d888e3cb2614c58f185105967c888a682c7058c0b29128ac7b551407182f09b333664863563b91825142232d51308ca00c2b1cc7fd0e5558d60f794950c0e546a423d313108e5142b0dc3550729584634e908d2229232e34f87828f8f00fc13b81b701261f1c4655519824a5462b07c0f90271548ea918138a6db17bc9b656098f2a1792893c34d224d581e3ca960186ce0e7aafec11321dd271635189c4abe3094c9d455ef8d5e5142af2d1390f665662af1c48907cd574e12195d18492569aae1c7372b85572617195a6ab871abc59e55bf95b24362ad7c2bf2b4f0db405386ab0531565e2f483e30c2226fc94a558789625642a23c5e9288d55fe7518725222955961e18504aab308b42aa55538d1e1a54aa7c2b91b8146c60cb88768d671acc25986e295eb46c457a853115d154b60c487810905549e3bb85dcaa4b54947ce80df1f2d549606880d3205d4e3e3bb877f073d3e4640c95569b17362c9c78d249ac309cc7c84d219ac2163c690552199ba328c2978c9480eb39bc03a43ed892e0fb28fdc487097647ec04948e586fe30822a2c54511c9460603184972301546e3b7872b2a2713d42798030aa0f1aac52d48e191c2215aa71c48d0dc213029a6d34d14a1536e3ad88d5116a2cf41398678a9a31cdc35793c523564f5c59e88db2bea1eb406f86e2a3571cdc8d554cf8e6e2cf26aecc831a970dcc619452d9a96))) (q (ReplayFast.packedGroup 6 0x28b451b89eb09be4f520e0d5e92e25068632e81a1175a2eac26f840328321d6446d87ad112e2ed42f783e5264219ac5dc91ab0d5e570c293829d0382189406f8213100e21042c884ba8343197420194190eb2236c3d6889711aa22d433581a10b820f7464e8ca10bde1abc92c95c30a4e188c24395a501be42921eec66b2832199c3ac88d507ba323c65d84df0bd62bfc60e43dd8eb223542f783dd09ce323426f8aff1835139e3ac88db112e17bc357862500c21eb429395c301be46ac1f2948d29a20df488343dd8eb2235464984df15fe3082191ca2f24662d1a0f4c5ef042246ac35795c30a4e06dca6d80df059e4bac0f441a18eae15b40d0866b080650643ac88db112e235445a8667293a17bc1918975193625cc650948d132e53448d586af24b2011c0db8aff0c46139c88b43238bde199c3ab856d28321d6446d87ad112e235444f86bf06460934b5486af0a4e188c25883dd2e22111235fc5ef145a28ec51a84df0d7d0c8eb89813b2bbe040c1228322834319aca0c86670342321c64e8a2f19362d1c65095fd29a106863ab835d25ae5c4c09e84410472091421880c3018a1b5c0d052d7945a27ac26f82f525ae28dab89d5df09a9452e398914aae230f0c93495aaa7ab17bc9ea46bf95fe53421f2c5ef0d7e0f9431142118bde1b04108570fadfe2f22b86cbdf28022a6ab85d51724d15c261e193b0ae0f1adca2857058eb2236c3d696f4acaf46acb2b95c2abc30a4414c90792bc156feadf8b28aa6704eca99813cae030dbc63556ff8bde46ac35795c304a2189415f828f041a5782b75cc0117fa2ffc9b68bdeac471dbc6e654e381be538a730c0dd1cc12b8e06e8ae2a9231344a4850a38f1e428a163c061058d462e02f918a8cab00d432a4f7381ae3dca7b6c7311ed9376606c8dd8836303540d8520f89da483a7bbc40d1eed3dd601d8f749f0f00e477f4a7b857e3e1a2d2c1910b49265606d899482bb06440ae4a6194c229ea92bc0d724ad4d4e156935295c70644b11454d8a9a2b8a9b6c74326d9082610496dcada33244aee8a388bdb50042f68acead931d7c46a88b5113e17ac93495c7a402545e1e181d72761531e5ff940115491d063ab8740a76358bca638f068bdb2a941b78aba878b0f142f6861095b74ec4594454daa2e2b6c2a68ae8a27f577c09d8305227d561eac3854b0a8e28aaac3ca2d0aa631da9feccb50b223242893d1270a62152c50d5127943214fc61b4e578d56027c72b506f857e561a07fc0ff20d707e4ae88d8b83f2250c18187d8834f0a640d382968fb358bcad381a785ae09ba091d06b206e1b84837411ba3e23e4446d40ff8ca2195c07f405d8146017207fc0ff067603fcae3912701fe571c8a480ff2b8e069c6f081d702420d8c9108123023600b41a887570fb230ac9fe87571b15571e0d387570e6a197461596c92da2587cb758c0a81ff506c0d380ff2b8e5b242c896e92cb1571e39a8a652d925b44ae38bb92def0dcc5d255c7ab8e5bae1bf8c70ab8f1d64469870b05fa35361bb8c208e1717ac8d984f90e1503fe3ab8d4d06962084910834b0e9e4b84017865d07ea15cc07f4d4d834e3534b64858f1232571ab64d6eb17b159665fc837f18bd3536b648591192635345ec55c7995a2fbc1b78c54834f069ca0dc3010ea20ce49adc2250669069e32e87571856069ca0d914926b550be090942ea6b71cd49ad853b0a8e59c45e65495acb23782a0dc1a70cba5254a0d450f8f0e143aa4ac75718565ba4ae3970123ee571cb809494ab8f14ec2a98a1b06fe281aa0dc1a70cba1d5c615941b0e6a1d6446a88b5113e5bfc1c595c717ee5bb4a5b8f7f24d652341398a98ab8f571cb7b97038b220dfc62e55c79cda5b142c895c6adff5c048fb949586ee51761bf8c1e834f19743ab8c2b034e517489396ff0e6a4d6ea4a970117ae4d6c5ff5701a1be235445a87350d6252dc91791b528f20b2ca4682c904a657d2a4ad0df11aa1cd491794952dee4d6eb25935aadff449cb7ec5472df759c45cb837317555be61bb8c90ace30ddca7d545d834e19743ab8c2b28ba5ba486f88d5113e59c491791f724d632266448a98ace3437c46a922f292a5bdc2c7891906fe314aa4ac89f24d6358aa2ec5470aa63e16502837f1431069e32e81a706a23e141b5945d02423784182922503ae52549fed3fd08b63c2c1228ef29f0b1d5ca9c837f2595069e3a7865d0eae15cc0d3834b24424b8401783f501fd069e1b5865d0eae15cc67c874f185644640d384ed1f0a0c0cb6f83f52a325214a8a4f858ede0dac88c87310e563e14b38561d89b611f22bdc1ff00b20c9a0d3cbcf16021cec3ac88d511be227c41988b510925874a02926b0af6304c50c81a718755876ad5836f2c394ff661c8189179e2c04048873b04fe4ff43ac561d98b21634627544d8a5617942a2514982424522a03d40723ef47dc5d154078e6a1d5c299875911aa22d4a5f8b932d1e2eca6b1c3772db13226a268baa8af70bf41b7825306c215ec6444bd197a228145d581a7153130e65808c391ac6094c6264c39a80e094c5f4cc390b1a30ea5e7cbe9179d39b639d875911b61eb446a88b5291a17ac35894b72c3a0dfc73656f786fe3102927c6b1249d5bd63589450ade749442438e38ade31cd48d9411b86a2545408d56ef97ae2c7c54c9633172d) (q (ReplayFast.packedGroup 6 0xbfa483c4e501fe08446618c910cc61cec3ac88d5113e32f42f492c12caa307a272c73b04221d6446a8827165213941b78a2529023102272cb291472520464841a183ae195c0d0421186ee1cec48387590296141c27280ff12761704b6c88e523fa163c46d87ad112e235445a873b0bde1abc99f82110a4e188c31286e521fa037c24380632362564a49dd6d90b2245ea3fbcac31926323c7b78c1289cb241c272814b12761fdc328873b0eb2234c84088db0f5a235445a882714ae278477b8447128a49648fe4a579586324c4b78b45191e52dca09838705960bd418890a70a4e122c8834a318da6418a3fbc73b0eb2235441387f72db127862c78b49290228c23fbc5910fee2d2a4cbc651191d24ee3ab835d0e76241c3ac88db112e13940fe86a90ca20db433395e1057e24eca5b894594762d4cafe8c209277324cb7f8c8e920f198c27247f7a90228ca313cc1304a62b0a272c4e506ee48da272c3770bd613946b1873b0eb2265c46a84f915fe39b461045ed85fa2cba285c253214d13969178d630e761d6446a889f24d619ac3a043e58eae19ba0d0c35d0cd606821eed70924d10c8e38e96df07e254520e0cc8d15864f0c5a241a185c61a94af0414b8296068407f81c1176e283c5f18c0520fe236c3d6832307ca2a94b83866318150c8e0d081c102960dac07f8c052dae1cc41918aa517da2fdc3b78ddd280e302a191c1f92b4e0afc1718c0b0d6e2cf20e0c14b07ba06840e080ff2dae052c3ac88d310525be427296d70eb2234c414836f250a199c1918c3089cb03fc661928507c6199c64043dd86ee327a191c3e32e0107060a581a101fe5b5cb7c83770eb2070446a42ff86de31020edc4cb0bbd07066618c9f197a17a426f8aff183d06860a58b2903422f5c5078be302261ce48778ba28343052c59481a103b61d5c1ae873b05ea1d6446a88db11a6237c41396d10f5a20bc414884906560bfc331865103825204523890714c629e453e89e107c63df4989907b28a2142c2c88191091a12e470341c18eae15bc0e08a5685ff199c0ed41e98f5207aa0edc14b16520684a638b290e761d6446a88270bda34aca408a748343052c59481a117ae283c0898ada8343052c3af88d5104e56fa0a5c1a1029607a419180ff2dae1d6446d87ad03b6139433189e72dae1d6446d87ad05fe0f7460394bf15450f762f783dc89cb076c1f2832283b70c8c07f96d70eb2234c41488db112e235444f81e90eae052c2b787f703721d040ed926b17be2ff426f90e50b2a4be4b7641dbadae1d64469882911b6225c46a889f127624f45e68bd317aa2a64a4685eb078a4ad41f181e303b61b0431382130ffe1e74272850c8fef5b5c3a096eb2c3e2512191c1e90eae052c0d0835d0ebe236c3d683230ca2198cb6b89450fee0bfc4f38a830ebe236c44b936d2e0a2a8a541c75f11a620a42738c0693cf2f1454b95ef17911fde32896d70cc618343af88db112e07f435487f717ca5bfc5f047f78ebe236c44b96d713ce1d5c2b78ff904e21fdc1b695e08fef092c1198f5d202200e40da81eb0fee44e410b92ff0bde1b0495a49e7ae1e2f124a2cbbd179a2f549bd8bd8864707a419187df0ebe2354413889f029623763a0926b27651f7e58f8bd328022a62191c75f11aa22d444f8757029615bc1ae81e90e820c8c9358b27141a2f7c08995dd0e724ebc7da870703ae3e249d84323979a2c7c5e9873906450f966c582012ba10f7635e92b4837307e4ae4414b8cd6279c0d083dd01fe07a43ef86672dae1d6446d87ad05fe052c0dc42ff97ca2f84af78a9a8373300455095ef17f9052eb6b87590b1e236c3d6889711aa22d44698403291a17ac4cb90b1078e0f2c38581b90a06052c17f94bf180d0bfe1f295ef128a2e9412982ff2cf219f20a5c75911be21244e78aa71526068c17f918b02951f7e1ee866b01fe5b5c3ac88d5116a07a40fc86672c5e25cc1288c0128422ff20a5c8dd0fbe052a503ca9f2d222a724f3c1a107ba03fc0f48bd52dae1d6446d87ad0cd62f64af7965715310f760f4875f11aa0f745038b21179a044c95290ef17310f7639c81e907ba279c541866714192a0e3af88d5116a25cca0089ce87bb199c1ee84df0e7219ac0d081e917e62a0c60094bf15412a0e60e8a83297e2caa60ed5fd28022a4a5f9c75f11aa22d443d80a70b2225cc5938bf302265594a834973a91a17aca8b899687bb1ce40f48b1f0646199c5e943238ebe235445a948d0bd6265ca0081d707864ec454c41e986ee0686a0c875911aa227c0d081e917562ea49358bb30ca22ea45d694190eb2236c44b8bb526da198c5dc41e98eae50643ac88d5034215bc44f81e901fe0d743288741038228b49358a3483d31d5ca0c875911aa06842b788db0f5a225c44f83dd18f2321c64e926b0bde326c191830d0402198c65085270d5e07a43118ff9081a09347a343dda8321d640d088d310520f745168a371456139e1f1928487bb50643ac88d311aa06841ee87570ade23743ef882911b6225c43d81c10486139c35f84df250a25cc63f836b183a042c192830502753076a65850492e750643ac88d50bde0f8c57f8c108d7f323c649936d18ed139e331875911a620a446a889f09ce4a1435f8c7f24d632ea35fc3e30e81139e6468c8f18ee17ac35e93dc87bb1d5c2b7835d0382) (ReplayFast.packedGroup 6 0x570c16483719532164454f41df80861d7c46a882703be0dc42c884e486e32c7c8fa8b9683bf010c07f814b0b3a2f3c2ba875f11aa20cc413814103be16445928b9d29e242f427d865126422fd20efca9917562c7c5cb96ef03be42f407883708b3b2f3c0a0866306da029c70d92730d6a081c0fa859d00611ad633194b90ebe237c42488db0f5a569c28582bf07aa4cf4372969d096612e435a84b51762250449f838f031e381a272cb2523ea2e7207fc4e500861f5cb7694df0bd6052c6f080ff27751f5e0a5804309ca5bb42f5964b2605139602189450fae5bb4b7187df09ca4f423ebc945008621a21b8c11706e21f5a4a2c04312e65bb4b718bdd06da4f440eb894492e71d7c46a88b5113e5bb42f5970b260520be0eb93d08fef2ec42a18baa81ff03fca1f45ed81fe5b5a2bbc75b0e725c34a0f404386ee010a17acb0d0b222bba021c04328b903ce0468089052d010e1bb804311ba03ca021c0f30086052c090836b05ea0cae0c489852cc50bd60a580f30e761d6c46a889f292a56aa079c9e10086052c079855d0e761d6c4b988e481e7052c4f082f5028217b4079873b0eb6235445a832b0b222b2465b8c190ca23dbc659432b8e761d6c46a88b50ca21fda079c73b01e61d6c469870b2b550bd6053836d0312042c39d85ed21d653aa079cb4505ea1cec3ad88d3105e0cac46a8827168a323464590eb251a03cc2bb4a078bd6571c8d949e18cc62782501d43527412786021873b029626c43ad85ed11a656ac38596d89363157493e49858aba3bdc2d3968692e7234c84088db0f5a1ac4a27879fad961b8a0e0d08503ae46cc1e1875b0382235235fc0dd0975189e9f7946f26e90aa685894c3212a0aa43cf4537984a14ec61b45339a2214ec66c44e79516164454644d796ea2d9429b8b6886fb342c66a42fd85c63d2a021c3770085073e5998591166d070645a93b08087052c0e096cf0296010c0e081cf0e76199c66e875911aa209c2f682fd264219448fe42fd89f6137c86c8b46839f5b3c643873b039e198c66e875911b6225c32886be839f1cec1be84d7168907060a580430382073c39d837d19ba1d6446a889f0e8249ac91741cf8216048439d875b11aa209c0e790d9130a2d3426f85eb0bda497a0e7c73b104e22d486c8b4d168e14c44b941c18086052c39d81cf03820dac0c1816109ce4aac66e87591826189c46a82fd2629139e2b290c08383052c02181cf06fa337439d81cf25561d6446a882703810df68b981830ef652820e7c73b021604849728b448087096c0e789b10086322c64c873b0eb231ec469882909ce19446594043839e052c2c8825b0e761d6446a85331066209c0a080432d9e2d12021d28d21b2010c95586271826432c1be80f1022e16343ebce2d0fad26c633381ce91bb5b3c0a541cf839e1cec12d875911aa322c64c8cb109be17ac57f8c18839f1cec12d814b11ba073cad448ddab5615de39d875911aa22d441389730b220702299c10b024241f40edc5911689073e3ac88d5113e52520a5c14b03b6073c8f48a0e89af042c97241db8296073c26b8a050a8e280c94387570a6614ac2c78a090b4e076a26bc14b0a96154c0e78757175614cc9438c2909ae15dc3278bd48aef47c4469908111aa22d49de93e3088e15dc77b93b689af073c0a5928723e2234c84088d5116a227c39a852b17a617ac8d9920103ae26c4b8488dd0f22135c2ee859501fe4f8c5ea49b1a3e2235444f8bd32402075c39a91b3078617ac45a93b10fbd073e1bb81ce933f0dbc50c41cf839e0ddc0a5854b2db126165a38ac528e6326a3d1c6670a790e9e5168543146503ce021875b11aa22d42f590b12366077492f80f3074e1e8c70a498393de150c4fa493b8eb6235445a85eb2366545c84245ed85ea17b2373c6a707a64fb233fc5731cf10846964953b04b9052e108814b23ed142e37395a683430f0c08589b0829708440d080ff029619fc2858907adee52fc8da48dd99122f62285ca9517722ed42858b928cff41ac0d041b997b250845ea414b8cc608440d0814b037203fc46e858f0cfe426c45b467f8b820dac3988ddd140e1dbc0388beb1736111c33f48dd95322f545e98b970ebe094c46a88b51275052e0d080ff042223740a583870ebe236c46f87ad1092241c2c88a9f17f257bc5fa414b842206841b5814b03f225165e780a70d564a2472b91d9133d2376331821111ba068407f875f11aa480c45a96fb0b222a7c5fa8b9d04a624ee35e947891bb06e40d0c211034223744a28b190ebe236c3d6893b06e65bd4549493b94222e9449d8bd8928b2c6c5008bab022648d45c9493b822648d2483cbd117b12376331821103421d7c46a889f0cd6209c46e87de90d31d7c46a889f2dda1f7c90084e58b223d0a0d0c75706ba08441b6875f11aa22d40d084e503fa1aa432886672bc20afca5b8c072c5e17bc35e944a89cb08443af88d5104e5b249d941a185c6198c0d0866b1e950686331836d03425bb21c3cbb10b222eaa0d0c5eb0eae068498143859882164462e421186ee084217fc3a31eed084617f8211199226144c18a390e761d64469908111b61eb40a5850709ca03fc6618c9110d217049c29387281a503c1c2838701be122cb4d48698b2232d2272cb292466324217fc21109ca241c17f836b0e6221a46ee42ffae06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c69708c998c0e0f0674b83c099170a3c398879717ae32260218d4498f731ec334808f25c20a3c22e804308b64f8263dc28f011e4b8422e80430da6196c1478d449853162425696cc8d0302e405d86da88ab1b4c3fe86890d0202fc22a4bb18c0e2ec215ac2b505e1307612287e2980b3af41bf943918292506265894097f31ac469d4bf3adfa35125f6c69d0dfa28e434749239246094c4b44be38c861a6ca9d955297c3372409d4bdf8f1a1daa5ebc76d1b992f468b885e2979b031ca3d4bbdaa2a3a5c5864bb787f64a4c8a880c703a5237646e8f3a97631a6495c868e9747030c05b82f096eb1e5c6e6494187a22502586c72707825452147c28f06760a3c090807d16ea2c325cdc6b71b01226e44d87070c252dd614781210abe4522590c607078128b61338690851f5ba4147434d8b6a0d324a0c24508891186116833488ab181c51890b30db50f0622e86fc869716446c2428f851e0d2c1ca4363a85216121a6c59920c10a3e11f828e864f47642308f0c8647189c61c909528090a3e090866b06960e541a595b7227e0d2cadb82db06c60484193923d24420b7cb6e81250cba0bac15f866d0cce1c9c394828f07e20c8c29584370782117422a80c923b254f40c2809108e20d3486f8bb111a90d366cb93fb21c61b9446086b523590c7ea5e8af0851f1c7421e84292dbd04861a5812082a70a3c14c869f21e504860908153048a53020a9d22125c2008c4a0812186962084090834b2b6e054c11f877106c60e5a0a9c9c5024256f4090834d0ea60c0468987311c922e6c0a942058d3a1a420a9c1211a260c041a6834b02a60474adb8b210cfd04861a5882106960484391945b06c60814590831e840b15cc5ba41f3adba07cc10296da824348841a5812104120d8c1008972824327141b1834b02420c84092811d174648841a68a2d0cff1cc4337932f25c104865d1922106960d341b1867f02425304586839f263e145402981832a2a544422d8f0a8cff0c1438e8729174648841a5834d25c228b433f4ba3847e0bb45d14bb1902630e413e8b0097470d2c7608363069a4884a6096dd064e04747c58ba2975b189c61c94050d624ea25d5cd7d2936317c58795f11b0d2e8e38e87290cff19fc1fa866e9737022404780b5018258725ccc63b049d2e4ea9e818496eb33e442a4b538bf61a6c8a949e58eda18049bb932f00610d3ea6e8af30a9227921a6c34b069a0d3c0908125128301fc1758394869f0d2c1a68363064e08f41ca434d92822d4c3c7834d0ad60d3c4104b53928215a43ca834d0add25064a0919f164308fc516494196424d8c1a588211282186c1e98e1b2db929ae1da802d005e3a5c5354b3797e2163c5ed4b2192820d2c35383630402456a4a0c941161b0484a214941a6c619bc1a58941227d2b6e5ed8ac98b222fea552d0f1005a116c23690f703092a7e633837f180118d631a824e952b21648e0912a88c311840644a5794ae3d224a0c22512812a4e12991aa951b33fc67e4a8387b60ec423f4a7d8d3e4d9a53cc741149529aea9d86fc94c71e4c6ed4a57a0161034807469180321a4251cc2b904cd28c63488693011e1ff2516c363069e1e3c1cf434d869a0d8c1cc48dd91ba3f72507c0cf2245279e7f68f9304ee40124f0cd071ab634e42978d02930b18dc76449738d4e0f4c8ad4283850651124a2c49d28a92506180893f8ea20cd2483d2a9120e4b447ad4673a0be415c339901e927724ec7ad840b1ead24ee20792f4927306d4b0b9588926f1c9c1e04907a08210147aa48dd88263f5a434cd971461219e6c385911a6d1fde9ef875a8fbf17bc35e93e30a12188a3ebcc8d0a62326a3cfcab30b1e2aba35ac89f116a49a4a2b94c28bdb313c2c78c3c8aef1cd435894da8a4b134479392f8874f212c226432ba12a51e41d2849310cd077e9de95f927c506e622d81730061052ead38295259209740e295b129da4e9a07fc3a70aa2152c645404381fe010c8fb40ff83be19440dc80ff02960cac2ae85ed008615dc0a087350da61d6c46d87ad0a4a1ad48318feb048609241269003207e3e1c7b846b58d621af460341b983be19440dc46618d621e7ca0941b981fe052c195836d2556047c08c9119008615742f6857703be05040dc45ed8cce077a292c5250bda151c4f38ba88bdb2eac54c95ef17a914965ec8547179106e688180a704e21cd43ad88d5116a14941e9803103ea58bcad382510492092c0dc95050a8e5a522cec48b1bb10cae19588dd03bd0cae0ef804302960cac2bb859d0e6a1d6c46d87ad0bda2eb454d96f517c917b63ad88d32102235445a88330b1e010c2988907126e24e458d8bb9152a2ebca0986b1296e16542d185a105860b2c33d8f168b3b2eac5e68bd915321ce416486b1167915de33181de86574aac1b6810b0232047c88c91030e6a1d6c46a8827065615dc59090bd173115de29884df286e1eba195cb1f217a2e5a0efc14b01fe15dc0ef812106d60caa0efd22f03be15de2bb8043240515de0a5804301fe15dc27287df0b1e16745919401153916762ae85a70bbe132c3a083c92de115de07f8043029613942bb88d5113e49a41e187df07921d042b2807d0996111432e95e709d1139639a893a83bf052c2f685eb2c96421207fc0ff02965b3c07f80430eae077c96587f70c9e198453594b92cae) (q (ReplayFast.packedGroup 6 0xf8c5524321843a0884516420184020da402e4201864208044dd470180723a12190c3210cae2bfc02e870112071d4c18084611d811c0619087570e0214ac93e866b26511c0619087570e02240c2b7927d161a01741808aff051e43fc1b58ec1024a44640f783011d82075c39a875911a6420446a88b5128235e431395ab2a26077c48249418e6a1d6446a889f2402270c9fe837318d524161b98c64920719ac19043c1878223163fe89408bdb4fc406443c1817a04e2190c05d06022bfc2f6805d051e2bfc1e0870117722c3418087311d8207bc46289050d425b0448192e1064233aa482c731051e017418083c1161a1c0457f8bb91d8207bc0eb88c5120a4f5cb564905851e01741e0870106022bfc76081d717721d4c3ab89c1120a29cc97083210cdd2706ae089c0918b482c1df8f0b1dee165453880ff13b6231453945338a6614c42a38ce6961b2bfc5864bb98eae449c1b98a3c937701741808aff1d811c0619d805c878301741808aff078217b63a8935a87830a3c02e830115fe3b040eb83c1161a2ee42f683732d490f06147805d21fe0c0457f8ec103de049438083c121be235446d88d3116a1eb484089bb197e306c5658cbb1ede32f24ddc9bb177b0dcc63149bb977a26ec6c9951303bd2ef61b986b728a22ada1e0c05d06022bfc76081ef21fe049408e833b177a1c6c38c957107812ef618087312c6a02f48fc81388e030a3c0eb8bbd0e021d64a4688d5113e270c635837319852ef60f781d70e6a1d6446a889f0c26179c69783c18782542a5dccbb90e031c049814bb98eb2523446a889f138635bc2c78d30976317a43124bad895a29425d0c4b1218d2c361b5911919612bfe19c805c9503164462c4a6b98be16446214a1f9832164460946e9a92e34820ffd42d1ac9017602e866303fd0d4650f854b18750c967a09194860b117c940920e83ff0174335805d0cae0a3c0ff835318560d44586405d851e07fc1a98c89051e29ac14781ff06a601746a24303a512117c528405d86060a3c0ff805d0ca21cd4100875b11b61eb412483052b4e46d2182d45106e60ddc35b8ba0860707fc02e82010dd209243988a8106d60c94394871d06060c14ad385fb0eda0f645f14a81851e07fc02e87350eb6234c84088d510f61ba41e1866706a2042cac396fb0b1e141426e914524b5017614781ff06a601746444a6b94d60dcc1bb8ba494d723945dc405d83fe0d4c1478d4503fe0d4c5d6805d051e0dac3988a81245e47f493883c314d6431a540c7350eb6235491791fd2df649c42f4858f09f22a0457f8377182d2ebe05c868103a52eb632e805c9757029c1e89506973728745bac58f14312c3e587859115e129ae3b684cb16e901760ff835300ba19ba0fcc0c7045101760ff824d00ba07e4ae881fe80bb01741b581ff06a60a3c1218a6b064a32241b59225173529ae09291d314d6322202ec1ff2d0207fc147805d06a6322202ecbab03fe090c1b58325244a01745de4bab83fe0c64085828f06a630ac3988bad1a8a3014b7d84df17552eb608586010eda1d3c39584dd1a8a2eae91796fb17e60f243d74a81a4522eba53fca7f0d622a025cdc36b1e3e2ef25a8c02f17612c36b7d922f079247f46a2822b245e4b0439a855327f107fe1b581fe8647182419149e5aa8a0bc24b9d0f507fd250e0ce8e5a92830f04018467f805a4c6a22ac3c92df50fc69da848086471ff422a808d146107fe19181ff2d8e0fc4334927d0af719ac2b743f1851e0c8c39881ff1e22010c8ee8d4486430fc42ac894083ff07fc9708027175507fe0ff832323ba0c8401684f31d5604fa190d683064607fc8ee802d027507fe67e83230eda07fc34e939c83ff250c2bd832303fe0c843aa876d0e6236c41de8cb683ff0c8c0ff8321a4624b820ffc3231232250c76081ff06420474014876d040219fa4a1c57b0e4e34bc9708023128625ca4c0ce6f0fdd25ce2bd87271a5e4b84011832312e64b345de49738af61c9c69792e112e60c8c2bd87271a5e4b8448c866e928707e45de491987a21a7422e8b508af724644c0857b12863b043288be0923315eca178305027615ee48c8ec103fe07bc19191dd051e2794014857a93cb1cc44f28c8892332eb448c828f064647745cd49198e521d3c1918633175a2c3448c85a727252c36b41802300521d3c18287230e521cc4a9e8137030a030cabb80a71b822c325d6c30325c22eae00e857b8112556a191cc7b064615ec1478669173735149928042954b17a431189bf0c2524de3ec85912936360c5cd47d9a6fe4e0a191c02f0af64c943ec8c8b051e010c6a2866506460f0c1d9893686470a3c2bd9325008635143368f350cca48bc01787d919160c8cb7d83b9079224da3ecc1f90fb124deb7d922f23fa4b0444e9081112224dc2c88bad1e82077c65a49378b222eaa191c28f0af6322c9928cfd0cca48bc8fe85e91e6a5bec1e48323126e3b049608245113a21d42c896590d6e4a5434b840d1ed10c8e011802d005e111c22d8aa504224b0444e88910645322e147857b264a010c64549378e5224da67ec28f1911322e32d8d4498f7446497046e98402190a2bdcc7b00e215ec35186e921cd15ee63d8c8b0af6335632d86d28af7199465b857b19aa19b41ed4cd5805e00b41da83d117da07e410892272b4d32de34e95731e0e) (ReplayFast.packedGroup 6 0x117c2d485ab08fe0274064934d0e4a1ff40b9913c8b5b19742d6431f863e50045f045ad964652843af88d5113e1dec076804309963c0c03e8565123236142d7812b21ee061407680430d3a2c8c2658f0329421dec58d92310eae159448c807d0ebe235444f8d85025600c42d685af11a642042ca809d019209945188d878d5a4af26c2c69d1d3a11141e186110bce2eb422c846f29e616fa5d6cbad0d1d35e622e8030997b3b6c6fd824d115e373a591c0ed2df616441924b1996025004a1341f38d3a55cc783845d03e503b602e80ec88cb53b42324a7388ba0f44303945e8fc710b43254755814e1a749b383672ac11b2e8ec928903490c0e34e83028cab03ecaaf428f849a19743f1874081db03b405386ab051d0af601081a6851f0d9c16f9367072a0d54ab040ed86a20d9c14780ed09b21b2c15e865523e113663518793219903b61a880ed0eaa197426c475586a20a3c65e82bd0d960d9c3af86558d62235444f92690786236c3d688b529861b8c372844709620afc933847a857b1954b5540ed997a0a3c1a8836701da0d541cc83950ef20af46bc87570e6a1d6c46a86d30d962c8c8ec893720c629cc35a42bd86a20a3c16d82eb0eae1cd43ad88d5113e1b2c93483c32442183415e8b2281db0d9c076877929c903b61b383510eae2c8c3b78b190eee03b48ec81710eaa060ca7a946881db0d441478cbd0c1a1d5c39a875b11aa2c8c44f86cb24d20f0c91080ed05d60b6c15ecd850cdd03b61a8828f197a1d5c39a875b11aa22d444f86cb24d20f0c6c382510c1a2c8c3699221072a08dc1ca82bd0cde09340768d849b0f1b2c49b94789b0b03249cf94309afb1c5c9b84cbd8f260d9c93b4b1b823e521257fc45f0d3a027457f95629307093c21d848108f611040244655a8022c3a076c09d05d6133c07645519306152c2a88b6887e71a7422f8ea3176e1b44528428f96320a3c05b809d05d6586c58d428f96321ddc91086550d3a1db41a88367051e0fcc39287190c12180465e8355072a2ee473a86931c52060ca3b8119118932f61a88b230e4a117c89e94f702e62c6c05187fc87e70a3c58c87770caa0d441b3860d197a0d541ca8b230d3a1db422f8ea307d62fb42568e7503a20fcc32e94551f0132f6591845f1d460fac5f6934f0056066ca34428f851e0d541ca82db24420d4465e8b229af304bc57a8d37a802135a65ed115241e2dee5db95fa851f0d445bd828f16462ede22f81710b0d2dee392911516472edc5bd428f96322c6c91083510caa0d9c591828f030651a4015961517da0d4465e428f9a6e0a3c1bf92869a6f058434e875f11aa20cc69b845908f61bf434783c304a21b446bc9401219649c455c4d79a4e22e1269bc69d01924d3422f8cbd96f6117c5dbd40116012dee5bd8d37179d2c8e34e846d0dfa2fb4347826509421b4436d4b1ba63e47bc07d955f133243da58cc36729c92ad607c94688cab0d4432a481f956a1644557465586ce298c36f838b0eae183433582ed2bb6195c26c85731db63b0c1218237049a39cc7498dcf0072195414f80d71bf60b54051881f238a566434e8c99176e0f6c54eccbd1e090b6605391ef0336488416c968886a320841249688851f0a3c1a8439f86ce0d541cf46cb9652500417a436b83da0daa263c79306ca131a146cb1916350a2e0ba858f168a0ddc58f417596460ddc5a4409fa42613443c8869d08be131c863847f00aa027c146828b0dfe453471d81750d952a6e54d8d79152d2a6e54d853b15392a6e562837715352a7654e8377158e2b342718ac4953b2a7455184e3153535e61bb8ac09acb1ab435a44c78d56117cb1187130e22160c2c48ea303361b3436584c7225d358e17b870a9ab702941eb89989ab31c4469d4b33966650045574d3b9d46445435695089a6f0dfc59942a9888e0aa2697c6012a55349e5a29401158534862f494029a275ac4a704d0ba9b2297ca0096ae864f00a41934b5390862d4a0b1c08302c5341e3b695529a0701746f54cffa3da370267ec0dd2309119691d846499d7100ca904cc7831a37f265ec4091de132deb2f94c296c748ac95f454d9a4e0f9a26cc75716c650042a6407989b201e40764cb186ce588229bc5370a6253fa645d53b2d75322606991fa98f706f48e14c5f89be563a61dc34102be04c42b442278ea2072c136826b095e59fc06382270a3e4e2260cccf902624ca25f1c433086e17725f0d4bb16e12ee68ed954307292c46150838d26592c366028f3507c647f24edc4370ad1240e6998d1107c633623a2c1b52c2e4a62264c2791f3111865f98f3487831db4b1c436b84c63ab21b4d5131ed90d4e881951a867b180478c4339acf6480200dc3ab00364b1a147c5512a61080626485e4823b04745f38743181104763a287471ab1017608e941b00b9047608e835306d60174180874d08c20cf20f7c3db2ae50496a4f847e823b017419c890306d60804147805d06d20ce419d90ff2d72584c092811d03ae07bc1e089db0d462c3488c92e127c2544c22d85890b0653dc0bc954908fd2c36351836b2c260c0419c914b045a1c5c19a49db93b633341b98c7493b7276c5698cc1198e308c66589c304a645947bf49db9b2e0dcc55f89db248e514257fc99908fe133c8e94a73887a15a24edcc6f138631a24ddc3d90c39250646b8b10920b))) (q (ReplayFast.packedGroup 6 0xc12537cd8314dd06e614a80a72b4e3c1c0e2818703f606e2102c69d040a0c848de824e8ad715ac870493b860e24ea19cc1e106712f861b3805d21ae02740b981892ac257ac1274b1987020e0cada43238d3a2c64191891887af0f5c0518998972732641b380a30a422662591c76d060e08740e491db26d12c6634e8303064744f40b98322920b07844824a9b8bd24ab4afc938a9463137c43fc87f258126fe3a1926b137e4f4a504c45d1e0d2296053825d0bbe15fc0c2487f90fe2292502c1e105ee521a4ffcc99024527961b38b1a90ff21fc282499f90b245d424049838762148215ac681056916de2c485b6927707b49fa4919a22a3a8c1f5913d28ce066c9a742e9a58e4b5417448cb8d3a445422f8bac8657094c19548c5a69a527a456c05704151e9622c81d28def1bdc23f475d8eda34ba1b4c76f06d11d3e1318464899f133c1ed46558e461c5469144618eda232a052c0a507ae541a22ac24b048a569a0f7c01d005207ba145c6ab03da56c496d933882eb0c1c10e8334815f05d4053836d04e202bc07680430eda0b8cad3828b0dbe1bac37a8243048a3b8c7598dbb1bda0abc01a8f62851705d405780ed00860b8cad381d70c1a4b2412e83c308b211743359167048609143a0873512763a6a0bac0ed008602bc14591f111aa227c0ba845f0eda1bac75187250bce1c442c486f502fa44144cc428b80ba1154057866b08c218340768043015e01743358c9902461cd43ac88d50516083c8da4455815e195c22a80af24fa14ac076805d00861cd43ac88d3105223544d894b50c1a3264091828b041e2a6a2d7c7fd1d4516b602783da8a430f6c8e9948488ab1484076804300ba1a743068c990b5a0f6c05184548b5b03b402190c71631148633580ae88ab11fc22f8b1887cb028c9b240af88aa02bc59180ed0c1a0f9426984cb0e82561c2a38553133e2812269c05d25921316053836d255619540c2445587ca01740578b2308c2132c22a4461a9ba50046894455964602bc29585df07ca0174591860d015e342c076804322ae03b43068d0b1b82163c2a587a506ee28221f2cb2301da02bc1f284cb0eae1182222c0cf1ca90f9605780ed0eae18341f28bf30e810f9659180af0a5617943bd8b1b01da010c48c91190bbe28c403e83e500621ff434e865d175a1154222846f13fe061222ac0ed00861a7459180af0a56177c2f28bad0e6a1d6c46990810eee16543b695e70a42465c356878887cb0464b31436b84c658ba057c0af164603b4021923106d6029c1b68b9286d70f9405780a706da09c459185c101da010c34e876d0c1a050458d92ab030a03ec3fe836b0962132c26284d30e8232f484e875f07e6236c87b88610316574c7cf8fdf1c9a22bc020841c86d70db434e92c906d608421f2c0af014e0db4955957d03090c7e3688012815f03b43ab805d015e0d7418f804307ca18343a0860d19325bec11583c9208e0f6c8e9804f09a90c7e076805d07ca1d5c0218b23015e16b42b787350eba23544099157063e180422a80ed0eae010c59180af07ca16b42b7805d0e6a1d7446d87ad22ae0c7c3a7869d09621b8c35685172ae91156076804319322c8c3ab856f22ae1a7430685af090611547c483db0ef6060400f89ff0bc516be076804319321d5c306874106ba0244051804907b6241c9938d8a8b5b18343374455acde120a1f2c65d0c1a03b4021869d00ba05d422f8b230996431c1eb828f015e11fc04e83c30eae0d743af88d5113e18442f383eb2c7a41e44c1428f841607146fc417580ba03b4b7d91b50b1e50040ba421f8d3a11fc34786fd013a4d3a057cb2301da010c30685ad015e117c9188c9902461314269821f0c02599c1f985ab0da1087e30683e48247117c34e8d98815f03b40218b2317c21d7c46d87ad00ba1a7418f89e5015e12c437186ad2cce11b4091874f043e1dec2f085232ae9087e886818482472c8c05784c501da010c02e860d0b5a1d045f0831f0ebe236c3d684b10dc61ab4b33846d13ca048c3bd85e1033a16fa091c75f11aa227c0c4810b1b820f243d787050c2102be4f2805d0c1a16b43a080ed00862c8c5f0831f0e6a180434e85e50bbe1dec58d821f0b5e02bc99283db090658f422a8122815f1a7473286ad0da22cf404e8077015d087e59189e50bca1dec58d8be101da010c34e85df2c4e16b402e831f0ebe235440985bf033606140c18091023232641fc80ed00861a7459186011cca187c306874100ba326446283db043e13a460e828f11592796076804316462f8430685ad0e82017418f875f11b61eb443086010d3a15746c284b109a61b8c4f286ad2cce465c2368db100ca10741e48dc09b63219430681571b61370607696fa9b630174ab6824f023e07141054d859646157430685ad0e8203b40218be10ebe235440986010c3e1a746d8877b0bc63264b1383f90b7e066c6c2957907b53616076804300ba1a7423d8d85090536c607680430c02187c6d88b1b01da18340218c9907b536c6591855d0c1a1d0402e80ed00861a7423d848310b236160488d85049a091411c88ad81da1cd402186711b161ab42538b3d08aa3fcc80488ad2035362e0768043232e0944b7d91b50b1e500413e82c9169136160ab890697c318343ab866f0b5b2c8c076804309965284781877b24622c6c2d68a318d3a) (q (ReplayFast.packedGroup 6 0x26040e945ed834a17b24c0c57504ca129c36d834d175a1214994856920a2416c7ef905920c203742e583ab032211344c081ae9493198c328869b0bf628b4aa295b8826704d4175920f026643dc1b3805d024e060a502c5510d4250048a1433d940a34146a58c8302420cf46a58c8302422d841b38a051a0a47c446a88330e6a1a9c619939902163364afe8a492556060c570816106fe432cb198bc904a23404adc865105b6360a58fc76f1dee169c93794d50bb928165028bc906fe30ca502cc3319ee52b41738cd900ba2d843c6872d0e7e163c677876f1a462b841b98c832b9e0d9c680910b140a33ea19ec7350eb6235467d8b6128022b8419e81d715532b64969433d814e1aac9b38d5c85cf0b9c19e498f8e5e37aa173caa9131e338433282e695930bdc56b880d240d0b9e6738ce905ce338c8f888d32102236c3d686b71e662b2463c8b3d1b0a0afcb448cde95af094c93f90bc9553263c3318ce0931f309c1b98c2705ce18347998ce3131e263463c8aa919d230ac3ad940111b62b5c19f87ad06ca2c648878ce696334e5435b86e31632503a554cc2705ee0b9c671878f256207841ab91e115ad25260f0964f23e91b26107963a85cf196c173433d80ba2d62173c2e719ce2524138833d0d5a263c4c68ce90e6a503c9b0875b0542065c46d87ad0dc62b24ada42e792921944670833d0d5a1b24672865319d21cd4554875b03ae235445a947904a20b9c63c8ac986e6309a4a4cad700ba2d643288ce12802196c674433d8cb633a402e8b59067a2b5c328940119c10cf64a4869f0ca2196c67489490e821d44112833c9293196c6748949155219446704aa9a79a33924a4c65b19d2339402e8b590ca233840f08ad70e6a47c446a88db236622d43d683c30d56195c67386b10dc63e4479694c2918f32141b98c34840f55bc5a141f5840e07d4018430b964a164458f41c7838e0c2a462c063010e123c8c1486b853e4bfa316d62b2abd0f6e28b813a814711fc23d80a307b516ae9e8948a8b5303b4021459d9eb23d7c2be8f388a37146c85a42dd838a0174105421f92922f6c10f8c0f0d461e4c846858f0b222fc45fd886b1d560b7210fc21f023a2cda10fc62d155104765ed8ac908be087c60792c318121a743b691570f22027c9768be7023a439c55483c3165a2f6c5d384df0cc6300c33a85e92b1e227210fc6df15b6117c34e89490eda53e45dd908b0b3a1c442d585a9118a087a316cc0d15b62f6c35882710b1e2fc431694f90b3a2eea376c4d10f221a8c6b286fe8ceb078433a462d955218b4475876f174e22d4129837328f22eec60183670c6f1e54885462d8b2a169ca5487888b3b2f6c3b783670f2a4994b0893e90962132c6068c0f1796442c60183c9199d166e24388c6828f051c0b342159fba03640da80391c7e39043248fe3055a166c30f862d0c6e085489c87b32c7e493420b81411fbe145ca9180c51e55166e3248fe3075e108c7ee80392a6a3f842cd8fdf0bbe105c2e3859d0d6e33ca2cdc1d700ca10b48b891511fc23f6c376859b0a2e53122cdc0871fba122c01c80651fae237424c958b2cc21ecc2cd884b1c551bb6106824f055a3f8c25586ed213d28ce01d806b2b0203547e94a0b94160ddc519429784c20a5a645c9d313d6500451a4bdf87fe0ff405d966890d31d345ef480380be018c7ab464b8652012412582451f3e40c44718ff88ae30124a7795ea869b128436d41e789aa199c19f8821067e079c26a8665071615c4a15834d0092092c1228da8869b13541a6866528560cfc2b88f5d0716200c3258c8a869b0cfc0f384d52a022084332833f0ae250ac3288663069a21a42fd891883cf08e40f34deb86ce205a0f3c4d50cce089411084d50cca0cfc1c5856f0a7a3d746f58663046608b48188ff901ae1a9cad3873510ca4084a8f8d83053a079cafa86d324ae57f43ec90629bd7199429e856f044a088410e833f0cc621a42fd869b145a378616f96d489ab456426a4c8b9f6a449c9cc96ae8ad703e4af544d589aa092c19f839489ab15ac3368403067e1354401c3670a8b550455a44d58a8a15b47ae838b1f6a00dc7ef84d51006471a325d5411f8a36f47ef42d385a6192a10dc4ad043515ae19f88210ad520f6015801f04151eae8058495202515ae2b5857128560d9c3d54803831a55047e247ab867e1eac19f822520221d440ba861f07160ca41ca960b2a820b7caa188031f8a20f48104c299f663ebc2028fb08ad70cfc410856a9393118c2c141bb80c206ea491c92313910a966148c8a837706ec15291d69bb70db48394dd988d247ca0d3c6a90c86069a6e6c6a90bfe07d430e44e189ba232c2704dc98e7214ec3ac88d310520f8c2864dc18b2a539a6d8d16b2bce0ff41dc8582911322249c34d8babce580ca62847a9b131db434d908a9b0b50342e1938684771ac42f78f6f240e22dc4518161115223bc26e9387226a08ea6c1c5fb0d2119ee86f88d5116a20cc33d4d2f8d5a32f449b4d0ba1be469c35b86e5057e56e2279c45b09e519ee9b586b10b2a19ea1eccc9900625ad41ec8642997b17ec75141d388c6074a58dc3d307b25432279c4f327da55242c14a838d4a0db405384d116362a0ca484c1d878626625f9cd891a712ee63b7869d1d46117c39287110e322ee4349451d999e14749c543058d3a) (ReplayFast.packedGroup 6 0x235446988b52102096c58784d90d46423469d82f507aa195c233425b82d60b8458080ff06ce560c35686b70d62119c9cd82f482d703fc1b3872d2b9e1e3c0b58b0105ea160440f876f161e205c47385eb0cb6119c357805d06ae139c17b866d0e7a493c44f925f0c22137427c8a9b15d212d456a416ba14603fa0a5c18704a24e9207fc14b01fe046e1df93ca81ff046c0a582950986029c057805d01fe096cb3693d102d6509212dd66d27a2096a07fc4c3015e029c23180ff03ae4f440b5825b8aa204c426b416b8ebe420c2d540ff8986164405784632b4e0afc0b596a901fe1d7c99e88d50962227c964825d0786117c9348c9081ff03fc098825a82d7569c15f859107e205ac5b885cd0a5a04c453845cd8b9a29aa231ca03284e07fc9e8969308c5046e0a5811b18c20dcc9e5411b82960a5426180a70b9e280c08d873523e2235444f88b5140e32d422f899925860f0c9388cb28237130c501876f0d5601745a593d103ae569c15f96a906da1e5c08d940f1a4632d435687111d45173e0a5829509860dcc2e786070c1701740e74607acda4f422e7c6550ede130c355836d10861e5c08d8d232122356462e45ab8c2e30742d544c3820e56ac261837318b1173656c92348987041cad5859109865bb41b78c3c898716440838d7f09864aac61e810b246a13ce02e8b6a898735fc35081311a3d118e0b583f18ba21734422416ba67a173c0b543bf86e644221b1d0bd104a20c417b836d2c5e09441b081611dc10c8e02e8b8a85c33fbc579414b82960a56aa58373103d097e3b4903a82e705cc27a913c82971aa4334814a83730ddc50f414ba43e196c170836d0ede1cb408386ab014e0c8c0dc946504ba115c12f8e0b2b4e07b499c814b0c1605cc2de81870e9653d212fc36d04bd06e690f836d0372097e0b88ee08373130c9cf8e0b052a569c12f81b91bb20f440b993388373569c0fd9513020e0db43b7872d1e0e06e422d83bf267205cca7a874b06c50c8e05386ab243e0b841b6872d0646118c878954929da0af41f884f32672395a15ec0a70d56041c1b6876f08d2160c38d8729235e0af47244463820e0db4964898304b90c8e083921f05c21dbc39691d909da4a243a58e0b052a569c8ed90f303f602e426d92c926860842170c6650cb60c8c17080a103f607b423240a18d3e0db414c8dd501421d3a170d21f05c2118c392845f2afe0fcc250825c88c7160ca9784631c150c8e34f836d014e117c4cc8bad0e4a0c8c6ad86070a41210eb54837314d51aa650183730cab31345f4458196021a8cb1044679616164457643d5ad665752158c52f2575006e0318087003507f622c8467225507d6a8688d8834f0a6412582490151049611a918c820f1aa4397836d014e041c69190910caa35f438f877503fa17b2083c95d14121dc4955836d1dc203ec421808b014e1cbc09281f507a649cc78383bd272e041a092c36d1dc24434ad382b106da3b8404592ab01f628243b88843014e1aa4138872f02e209bc8798dcd09da16041ea824b024a092402e8665034e276c99481412a0928261b68ee101161c6c4ae81fd2b4e0ac4504817115c2115c7054ae184ba05dc2c14a0986da44347704843941217ec847884303ea0dac0184a0987a6282254ad39721f1069e1b680a7098a37340d34a498ffa232a4c0c8dd18dd25760fe962e91bb0d2ca1942fd8cc619ac17e434b869631ba42ed39f04b90d2e1a5837f1811216e3978d88869734d48ac834a900b0cfc8f04803867e443c369902285070cdcadb828307291e9639f86b128111b4606a8e068bdb1cbc30e87730e5516d66a280af245d129673286d085771b4c15d90790d210f661d28f7905d7523c04a426582b2557a118c737288e4f120edc1db169508561aa82ed0462100c13282eb047e08cc12588dd25c63f3c79d82151fa10bae12582ed06aa08c4201826502820e2c1758485095212b41ec805f01aa063c0d488050fda000c43182af09490f6617584a907160d541ec84ad0b6a03740a0818f22221fb44018f611eb20abc84445b586aa0bb4118840304ca3d6a175c2db05d60d54410819d0b75129682f8f61081a4152132c49f10425152118c2db046205dc24f819d210d08c611884a506aa092c79d4231894a0d54118824b1eae488413242318b6a12941aa814105b60bb41c585ed0db257fc42d885d0fe6444c118818f22211b661258f610c4208cc7a442319eb6417c118823d201e4a6c7fb45ed9cea187caff88571cde123c1d586d90ce2113a132c4a904c916d625283d906aa2572252c35502820e2c25292510f721fcc2da818f035116d60a08355033a129492887b50f823a542da85ed095a06940448f8e8bdb0d547f145b582820d540ce84a524a21ed43e08e950b6a3f647c784a9011206922dac35526a608cc7e844a581aa03647ee43d9811e1294132c19d034908162ba85b483a72bd469b8d1e82673784333884300ba074c0f3919b07b20cfc421805d03a6079c33186510ea619942fd872f22b200841839569043a2c8c132851119f2404432581330409074e332869b0bf6210c8ac833f071604c433186510642292409681f1060e55a413285ed090a1a6c183956904ca06cc01585fb06422a540a0832903a643dc3d2834d265215a482d90111fbe3f1406e8ee88f4b1a6c3d241d384ca)))) (q (q (ReplayFast.packedGroup 6 0x3fc02e82c906e60e140e794590d624424364866505e9074e08e86a8839704749fe416b823a19a4331805d0cae05ac0b2c0ff02ca442446e89491715069608e816bab560dcc17a411b823a046a0b2c0ff2802073c1b9812983b604760b2865703ea05940e58751023a0ca40b5921f0c3e03fc13887570ede017419f8225043e074c26a814113ca04b4094865d0c0615a476d90111fbe069405d8457063e086c0f38587044e091411f95372aa106962de81a520c240c42e28191053e036c0d591250431087e0e5816b243e1b2c1178777043d08be19f9600843f05940e5865d02d6487c365928909da089419f805d03ea1d4408e80ff04e21d5c3b78131140a15cc5f0901109b6192c1278a6707ca340a0e5c11d01da072c0fac65102cb05ac0b2879306ce1a8cb10811d0ede271411780ff04e21d5caed866b140a15cc76d833f03e905960b5921f01fe0474135816500ba08ec10f81cf28020bd210fc11d0eae05ac07f821f170a096ca0096c31b2219ea10fc0ff0e6e1d6c46a88b5242203fc10f93d91651079e2c18725067e01742c18f0b0e361ca40f3946d13ca559ca89423b84d608ec19f816b243e03fc138869d02e60a943fe88cb057b0c84a80426b823a0af439d816b1a5e03fc02e826b05c21d6c17c88db0f5a199c18282730dca0dfc53543058e761d6c46d87ad06fe29ac1c291ab0dc630bc25a8c5a85c30af40b583290d4e117c2fd830311962eb45bd42bd857a0b84172c05d06150b8607f811d02660174b558b85039e2a4c59442bd82d634bc08e8757061a0af409986d3067e0b84333824503ae30649d69063021630ec2b942e182d603fc1388133067e1b4c697921f0cce3fec1708305204609b401082e4860b05ac07f811d0eae09cc81982530d9654e42b4906285c31b4c170886685cb1cbc1368e972a8e17fcaa695b903cd0b8608e875704b6335c8318d0b0ae50af60b58d2f0d4e04740ff94b905c20af439a80ff17ee1d6c12988db11a646ac3d69081052a2fd2170c1ff06ce03fc2f385fb15922fda15ec45f0e6a0c0c1f58bad0b0e2f741288161110509ae1bf81ce847704740fac0ed0397072cb76416582d603fc138816483970dfc17a41658d5a24dc0b982a50b5d047608e832300ba0d5c0b583670ede24c435396512b9e1e3c0b2811d01fe2ca4b5582530d62072c2c88b6b28f222d492741cb84a62e0c5b493a9079219b45ae41658c1604760b5876f06ce0594397811d04d6442208ec16b0ede059411782bd21c6072c5f9837f026604720e5c0ff04a619c40b282bd02d6487c17b836704e21ac41bf8adb067e194446e88030e7a09b40e58e97047600840fa42bd82d61dbc397836704d71e3c40b416582ca35fc1ab816b01fe09c417a95cf043e094c3b796512d861e3c1b386b1072e551c66a9022843f520c6bd416586ce05ac3b78165126203fc884821f2cea2fca10fc26b02d603fc138816519322bfc10f42a587ae2e4a10fc16b06ce1dbc4988173054a023410f8ea30f4e0f5c3fe42a582e60fac8a687250e4e1c4438c87a701160f5c1e0421f82d60d9c3b7893102e6117c07f827122120bdc04688650572232451c920f03a20a94a7b8bb70e3651ac1bf821e854b03fc0f084a51302138439e89b684d70d9c0b5876f02ca24c407f91090f26136484695712cea2fcc75189190d9a1bac182425b9b021644698416581fe07840b2869d22124c3c5f94165ab9e03fc3bc81e10d46059412d826b0bd64804453882d054a4a3432d8bd4854b1644a7883150a06044c27d83f70cb629b45fa83590e8e3522135c2a50b22522212dc0ff03c20d0c107825b1056224c900861704d60a9632d8d3084d716441e48d810cb233d212dc36723ea29ac927838482cb03fc0f086a30ef20d9c1ab81652b96219a0b2c35701fe07841358a6b04b60592135c35701fe07844e1889f11821abc372825b857e299a0ffcb970b222e720b5c05d284e03fc12d93e102d61ba432894010c4d05ae02e942704b64f8407f816b280a4f643138133179e0dfc32a416b80ba509c12d93e101fe09c43388c3902d646aca0081ff045e189a0b5c25b27c2501402e942706ce03fc3b8816b03c2189c33195b303fd096e02e942701fe09c4ae7865b280a30e43348665126e0ce4313416b80ba05aca13417784d6031ca8e416ba432195207fc05d02d605dc9f080ff04b6378431380a70d56509cb2993d082ef0b8407f81770eee0cfc8f5417781fe096c35583672c42487c0bb8793054a031c05d80c508ae217412e8f0721520af2152c0ff04b61aac05382e10ede0a941a083370722376a152d21f06ce3b841ca817105c905de17080ff0ede096c05386ab06ce117c0b9899904ba487c263815309420efc1b883eb14a205dc131805b06d2544c15281310ea90efe3bb880482ef1aac263845f269a097405395a725fa47bc0bb83f286e31c9c38c86090d124624b174153814e26640b9845f0ede1aac75194a50d261c9439387110e32098489e8ae12312054a170c16b01fe0b84076910902d603fc076837f15b50b8607f825b1bc20b84b7642f5950230f2170c16b01fe096c6f08d7f00ba4aac08592e72d45096e40f825b06fe0dc212dc0ff067e03fc0b5825b0f262c3c1708b01072a0afca0794590d5a2ee417a42958d625654a09425b82d60b8458080ff23e2) (q (ReplayFast.packedGroup 6 0x1f04094400381c23e4c075900f02d6402408e900b01ce401c00181651d1a1f244209619202a10c40edc523072505ae08e900b000602ec73f8e81075e109428d83f8823b03ac80784891fa203847c9800d2022059405b8e6110e221bc8bf87c1261a3ea403d800907ce141c0a6960e80f703840948f92801b01ec00681da80f701ec7c98f4902ca032c962803511d1046e7c98f4901d6403c24481650196046c43884bb01d61744807407b800605940708f491fa2019c92987b300060034070806700f640247e880e3200e03ac807900b0912018c0b2843701670e344ca839512d901ee7e880e3200e03847a480eb201e402c244806302ca032c05d80b900763c54035861f0f661ef48e2884b108201ec36f86e1202a1b5c338818f015a596c802868b201901ee075900f22624bc42838fd101c6401c244806302ca032caec84c1201a170452e8fbd01062652033cfd102d63d22006c003017639fc7408513085a26148b540038006404c075900f0b963f42001d0130006402c0068f931fa2020403180eb201e122c0b280cb00f6019c075900f091602cc7a480e7200e0a7480281f510de39bc3e0811d201a0eac7bc844d1f7a07162ba910c823b032c05c868b08923fb485f8271013102ce075900f0916059406580b3023700d4032816501d6403c05b80b51cfe3a048bf91c50fa2091c0a0814301fe40447d480f92c1e141c3a9851125e2578c80483a1215e18b2033d01500ce401c0738f491fa2018c0b280eb201e046c0e288bd10e21b1c08e41c580ce401c7e880e71e9203ac807848b02ca032c35c80b3023b059405b917f238a0fb43e885070282050c08e411b9fa20204075900f09160594065807b82ba4632033c08100c603ac807816505461b8467e8fd0801b000c805806320260594075900f01c6401c7e8800d201a021c033901505461b8467e406781c23d24075900f2026059403d8067201101ee245860480cf40340438fd10322038c80380e11e92018c075900f02ca046c802829d00ce01ec67e411b80aa40340708f4901d6403c08d81c50512186c16e41c59e921c047f6411b81d6403c245816501961ecc3de913110824a44260807b8c3e1b7c340400d801a1ef4420816501d6403c245807a801b03847a480eb201e11bc0064003a026000c075900f0916059405b81f510e221bc8e287c10236401c07180e71f263f447a4930d006a1f447d482470282404428b960e82370594075900f1cfe3a04151829d202a401410d8f9308923fb40e28e8d2012016c9628f49043e046c7e8421f817602d41d7842500620fec85b863d29e9086e0708f49202a03ac8078649001b1264804400381d6403c809848b001a3e4c07081f51e92017c7e880eb201e122c0b280cb10da000c6d6814102923ef480885172a8107d60b280eb201e01ee06584ba8007017c438886d238a0574001806a801b3f4404080eb201e404c2458165017207d4283821b1096057402f8001001a3d24073900700f64034644844f04e209e413a86711fda42fc802407b80be3d2403d885884370594075900f019646320fad01303220204075900f0916059406590a102ca03ac02f8f4900f626344c885170bbd0596075900f017639fc740840302ca4044208840b2012402c1d783f9043607d428f90b4843703ac807816504334044205900b082240242018e2e83eb03ac80781652022104480484171e92013c205900b075e02d4a868fd10ba6039c2ef8395064905960fa840302ca07fe28b839282cb07d405d901502ca4684804416583fe404c075900f091a032c2098f4901ce03848038f931fa21b840b285cb296107fe075900f03ea100c05d80b72692144c80483f9082600b494f8f4883eb03ac52b81db83b6402a0f3cfbd02aa446a0edc0e7200e018c075900f09123f440708f93010205944ca87be82cb11241228fec81d703940748f931e9203ac0b241d3882a103c80481cf8c92402a0dcc1512c1d03ae0748f4900be03947c9803501023f440759007016e05040a4814320223ea4b0785170a2a1eac0dc8333132a1eca0dcc0e91e923f440a49011016e05040a18fa92c1e145c07c81a5a4960174aaf416b8282050c28a96bf1f5105960b387b50f8203a47a480e51f2600d4094c0cb01290476b078fa882374c347d440ff9fa23d240a191211f51028e2f580a7111a12c428e402180420dfc010811d0371008601082e501fe04a401080a329720b245e7811d02ca2b6c02180af08be5bb489586510d5a533c08d416582ca196c08d4165804203fc0ff82f701361994b764129804204741c3411b80425b4a051c0210cc65bb4057866915b5008608e816b1086074c90f80ff04e2046c34e8c9908be028c300865117da0084094809d08fe133c4cc4129a7361b3c300869d094a06741f940a383a6046c22f80ff04e21a7402e811d025205945d7866d08be03fc1388c990d3a028c85484db094255fa0b2c1650349072e22f869d1d46232c5d68a510e26161c2508b8717ad04a622f869d0e5e17ec3328bad14a21e5c2c381fd02fa2f5a08dc0ff03a6017408e81cf143e072c094811b03b6196c9e594010cf656ac3278cb883b70474a4e411b823a03fc13881d3039e287c02e812905ee072c35882530ede187c39e85ef1ede46ac369811b116e1cb43a683471152408c26e967e839f) (ReplayFast.packedGroup 6 0x53403f407980823e4c23a80411f263f440bc8fbd031a00842e08003201e03740d587f1238a01e40258f4914ae494a03cc0411f2601440108001075e01e47a48093084a177ca9a8651089501ee2378129097501e60208f931fa205e47de818d00421704001900f01ba06ac3f98e3100f501060108091008240240258f491fa2039c7de808b01f6033480780790806038452b84170ef20ebc80891d30412557c2ae9174819b039c7de817b1fa2012c7a480412012008473f8e81019a404423985da819b00d40668e7f1d0211cc04a909d0f8a404c3f9959e81cf3f440258f49006a033401085c10006394483240e18bca178c9a48a568197405415190068083010405ec0cf1fa1010605e9011008200842e0800301f205449119013263a3f4205ec0bd00963d2205ec041000602d620a80b38fa2033447440ad8536032204ec46f2de6403203cc0dd000600d4744404b81f2012c0a6807881333d240018dc48127056421d407b8f720354001924d1fd9019e00084050826402c0d68f48809b5324803400d874a0f32001cfd100063d240a0800d1f520514012d011002f110c00091bb00923fb47c9824b1b4a401a006c0031e92050407c805d2bd5000e0a08065028605247d4901101f2019c8098003001a145c1ed81392a8224fc0628fbd1be6579c1ff9009201a109c2be88b3201d003600180650292404403381431f520504006804d00ba030c05e9013032203e406a955f002e04ec19a874d0a7215b42b791e714b5005e032924b20123ef43d5900b01f2017c73f8e810a0e144428c80251f26014400b83c121e5013603281492022019c3d5900b02863ea407c80d5028204e4283805d2abe4024925803b1e3a397a006c0650292404403387ab0006404c0c881431f5203540a081791f26550428885072a7a402c07c8065006a0034806804d01324aca026c5070ea6022c8058e7f1d023b040e4805703ee46246819009249609c44708e5e801b5504288953d0ea6022c07c8e7f1d020ef48578ec101025504283819901f2017c000955f0132402472f885722fe1f048c18e8d0536453c807400380ca05248088067202606440a18fa901f2035402f8141000239fc74087290e3a1c9c0018f93010200d403d83070602557c8048099013a402c3d5804d001a3ef4045910d033255047858327229e141c04990af201e279c777400d806a404c0c880d507b20034806404d81860a6ca9191830a0e45fc72f400d811e058401a901300be01340499005054e0032049c08104ce0adc138901501260abc90b409d81f239fc74085170272550405e8fbd07b240341db95e710b242bc3f18fed056e1f1c802409981f2557c804803500ca100c925851710b2550480683d91f7901ee0018f9300ca0524808806702863ea407c80d5028203fca9e95df07b602f4061850720161eac0d2804c80f30174093404d9f7a404c012900900b2049c18d95151fda0e841d887c707ce403480288570afa4c04737867108a500961d186c307cd000e03281492022019c809819102863ea407c80d500be050400181991f7a0094aef83db0f56402c28380830186014404480011cfe3a040bf801703a200c41d0804d07ce45fc8c182a1055e401c80a82851cee09a4ae7882114e615ca00bd00b200a3b14056801722fe0f9c026ca5708ea492a012c05101f21b52006c59f06be020c47887e72b89000e02880f902821b5407f4001801a000c8098fd101d6403c2e5848b02ca032c04084bb10de21b443987c10fe62b8c04a8001007e00d40ae8fed1e9208f480382c10131000e012900901d6403c0018f49039e38cc006c09d1f25000e0129009000600347e8818f0e4e1c74075900f019602dc73f8e8101ce03848038f931d1a1f143f9838d02d606a2012c0031fa20594075900f019600947a480e701c2401c7c9804d20224d2421c900b00c6122403c8fa9030200f408e809301661efa026c1cf004a3d247e8818f01d6403c37c87f5108201ec02683af1cc2402a03dc0eb201e073c7e8818f0df21fbc3e0802500f63d22026c0e11f26000c38e8729016a39fc740803f007a3fb47d480fd0099038e8498fbc804b01940e7805f1fa20034001816501d6403c06580b70206592409f830703ea3ea40af8037269201ac80587b30912046c0718025200e086e8068087132907d6001800d020659247e881512022063c0758e21201d073e00680030e4e1c7405b8e7f1d0205ae0a09522823b000c38e8729017239fc1388275023900360b5800d0a46402a006c00d201203847c9804101d6403c28392f110ae1f0403d416b8a0e003480480eb201e3d24291900b00760bfa006c0eb201e00342468489039e405208eccff200900367e8811d1e92039c0278395001a1454808407980ba03f4132400d823a3d240739007071a0a840c7800d1f260204283800302ca03ac80780b7016a174c03c8141028a3ea429191212016543403183a10a9901e60408a0f12f225ac03c88f8823b063c0068f9302ca03ac80780350a2a40442e982470f721fcc920400d81d6403c07080e31e92401c7e8838d031e145440090108007003480880031e923f440a4816524a603ac807811d1f26003480880031e923f440a485d301c6401c06587b90fe6226208ec11d1fa104a6243900c823b000c7a48035001a40440b282470f6a))) (q (ReplayFast.packedGroup 6 0x3c8068087031e0abc1d280151f521404022918310a20f3203cc05f082a03548808078816711d47c9404d908201ea020ce2f2015005e8098017008202cc02680d301fe295a066c8b9132a206a026c0b320260104007900d002e402c2478063010e000424f85d509b61b7c026924b02b21bec3759007202a036c1519278817b208c45c404da026127c02085d50002136c007900d002e402c1d5848f002a3ea423a8f93261a1efc425844f02f2003c73f8e810df61bac37a804d2492016c30d828705b902ce80980151f52000c05980bd1e9200dc06a806b0f6a1f04066847502c9033680980d31f26403c00b900b000600547d480bd1e9200dc06a806b0f661ef4420819d031e0224007900d091e0eac89883e900c6021c00088630536032425690150d7212f205ec00102f202ce020800f201a005c80583ab091e02f41f480cd027202cc06a80db200e489c36c40b38272127c007900d002e402c24783ab0a2a402406680b30f6a00547d4804500c6021c001800100d63d240ac9215053606740aa92748273003c80680172016123c1d5851520120334059886f0f6a02f41f48063010e000c8078a3301ba57647a48139242a05660c681e682731b7c30f829b0d7245b480a40cda0120104007900d002e402c24780151f52000c2e085d5201e037407084bb1e9221bc3e0930d01fd02f628a800f201a005c80583ab091e215c8bf8871016617042ea86bf201d02ce737800f201a08142264041886e02cc28a8040816710dc804800f201a000c2e085d5201e03842218f48808310f4804800f201a000c80784431e9256043d9884b040a38aa00bc42d0002005c289804122e2196c04ec5130ad1005e25485d5084e136c32b9170801f003c00b8f9301a602cc213809d2c5a404a059c0171f263f4400a8fa901a604e48048045001e000c0b580b31e91027600b8f9301a6003c28b809c802f3f4405e9013032211b48078017017b056480580cd001d005e7e880dd0006404c00b80bc82b33f440ac8fbd031a020c236900f0272000c9648195055e0a9c80a81a58d1612ba0cac48900c603742e88e0682b30564238800f1cfe3a040be87830bae145452e415988da403c7e880dd0006404c00b8191017b172c0d540178272402400780030fe21fb48e280bd2b023d2400b900b085e216200bc003027240243f891c52b023d248bf90131fa2003c978811b002d02f628381392012003c89892f10a2e402a059d24b016502762238859017a027209cc46f035e3e4a007c1391f2606940078fbd02b2404c0ca80151f5203c409c8f93202211b48078f7b1fa1056609c8f9308de40247e880151f5240440078fbd01e2000c70a87db031a3dec807819d02b1003e00781c92025003e0d6900f02723e4c8088fd10332003c0d2c46f2011003e06e85c7000606440d587f1111e1f6c3f6808f088e00547d48001082242ec005800f034a02b40ae41ad827211b47c941399fa206b480981391f7a07262bf910c82733f440d6901301a606740ac87db027105663f88158835f11a406941ad802a3ea401e90110006033c0c885c91ca902f623680bd1f2506a67a480b58496401a04ec4270856404480680151f523d2401b8003016a403c20b85c7091602720d2c5c7201a00547d480030946402c284964281c700547d4819901c63f4205ad011002a3ea47a48037000611b42348f93016a40220cdc0151f5200dc001849b093a4034805840f0a120446088806a82f73fb413c9007002a3ea401e800304961fec7a440d381a609140698fed0496401c6d28fd081a73d2400a8fa9201e034c01e80031c4d01367a48fed000601320bcc155087505ae234846d02d640247c987c50f82020406787f302f63ef470f817882f700547d4800301e241942c68cc682f305e40cd857f22f905e680580630002404c3d58191242a0a6c0cc914e827300547d480f10006404470a813882d700547d4846d02cb4c347c941598002126c00a8fa90fca1f740ac900724c23a9a0acc18d000604a20a6c129200d04e623490088253036c2bc411d800636941c68f93035e11bc10d87ec82371424075c1552021010602083af084653141fc84a901d6267c3bc85e281d70ebc02a92dc813b38e403540418b82403c0019009013a01040c580eb1e92560406c87b90fe606ac7e840eb818a000421783f900ff008c0aa807e8083403c7e8809d002a3ea480485c1000603ac809848b032201047a4842f254203fe7c980fd82aa0122075c09d2012170480780030952039c7a480e1019a4032073c42f02aa3962070d5810f42166a066c42d2c590276804900f2022104400a8fa90a0201142ef84a9033a17943bd81830b7e15d42bf928f2019024e265802080f300ec12340678006100c2128f4901b20272020c5c10006477cac04015800601e48048093201e01047c98fd102f23ef40c680210b8203740d587f510821fbc89b87ed02fe39fc7408ddd00ce404427484111cc212ec805848d202a129c802801506be19c447885752185019e00180792012024c80780411f263f440bc8fbd031a00842e080dd03561fc48e295811e921fd44208001035a019c775900a812701e480480411f263f440bc8fbd031a05fc01085c1000639fc74080931e9200ec06a81ab0fe24714035841510764042049c0411f26014401080010996) (q (ReplayFast.packedGroup 6 0x3c80683ab238a45fc000900f01ba00547d480032bc60094a0e8f4880530004005900f0b9603740c880032371005e006800101a63e4c005900f0b96003c80684910322000c0708f490092005c20880ea802f037425d8e1910e500360058001201e172c06e800f201a124400a8fa90006100c006900b002e402402283a501c212ec7a48871085e2144acd9010802f0034805800101a63e4c005900f0b96019a006c4030002034c7c9800b201e172c06e800f201a0eac0149009002e404428495e322fe0032014c00f201a0eac0058001201e172c06e84910006038425d8f4910e200948bf95e2802f100c00080d31f26002c80785cb01ba10e404c800d90e201ea000c00b0322003c80680151f52000c0069009008a005c0148001080610fc2138f492016035403591c51189000601480170016003c80680151f5201040008f93019e4c343df87c10c82013402f900b1e92127428b819901cd0006014800d0002402c01e9333249500060208001005100f600b80151f520034804804500160644007900d000600f4462917f238a01acad280251e9100060008e7f1d02145c24e847702fa176c3c184db0f1615a2026c017001e403400584910322021c031803d24290106007900d001a40241d2800b002a3ea47de857d2b421fac3c28f78807b035406d81a88053003c806800d2012002c00a8fa9202200a47de81c5001e4034043800d2012002c2488191002e404403c8f49002a3ea428085c9000600f4445804d080601042ab404da02200547d4800f201a002c006900900523ef424883a5009a22542d2404d833216540078e7f1d02141c28491732016127471283ff0772461c2c18308807b003c806800d2012002c24883a5074d00a6078857d21764c2cad04017801a40240058595001e403400a8fa900020a6c01e8507002e3d2402080252016127471283ff00520ee4064804d2022196c28081991f7a162c2be8cd11a39013600b8f49001600f402080010a0e0094805807f1c490096005850902360092020c42b087e402c2849010802f00f400580170852402c284843d2021005e032803d0a0e003400b924b093a022a00bc00d007a141c14d90090016000400b900b093a389401480410191005e00180ab0536003c80684911e2a187c1509007002e1bcc1a64017a02a1ae400b833c8083003c80681992b5a038a01ec0ab002a3ea40069009008a003c8068003009a3d2401e8041012e402c9258110812f127428b808b87fe18cc027c2af202901067a49009002a3ea4001901102be140420a8a3e807b00547d4800d20120114007900d00161244001840300d61ecc3dc9131109e397c8058427202217248c840178df61bac065400d801a3d2400b8fbd011606640209011038a00f2020c0d500be003c806800b092206440438003000217240cd80ad0da100f601e900b001a3d2400a8fa9001e4034a3187b310964b1a01ec517083d005e7a480151f52003c80693c100150036027800d0806005c80583af25ba426200bc00b04ae055480885c9001e4034248819100c609141258fed200e036c08e400d801a404401e8fbd0116066400b800f201a002c2488191002a3ea4001800100be00dc06a806b0f661ee4898884b0c821fcc14d81ab0192128424e901520160eacad295ff0b2e1b04229403d801a4044005800f201a00547d4857d2126005eb1b8f48801b002c0c880030b9200340d580cf016500363f787c108ea00540b28fa88017003c80690130016123c243900b201e0034ad19008801b404c00b800f201a002c247900b0926405401e9011002a3ea40208f49006e091c3da87f90a020032020d013001e4034005848f2016121c8078493202a10ac0ed403d8806076a005c03d202a005c808800b03a63d240ac8403031e404c007900d010e00040209009033a38bc9a7900b200a0a9c03187d3104609141258fed266e401a020c03d202a005c808800b0806404c20381db2015002e01e9015031e005c8089013001e403404380151f5200040058f49006e03540b582a7033a4d3a005c15900160104026c2a10169002e00b9011202600547d4800b00c6402c08b90090a02025a020c03d202a005c808818f001e403404388630fda460c42880031c0e04a437c85c1200e403c91384350272402201ec18f002e4044809800f201a021c00a8fa900061ab415780ff201201347c9803d019e034c020816b2b46402c03183ab2302422436c87ed029905ae02f8178808303fc80480172022404c201816b1e92103c020416b809a3e4c06980151f52033c07f9009055e063c809800f201a021cad1900b00c648543e0824502f60a4a026c0ff2012005c809804d043205aa026c2af031e005c808800f201a021c00a8fa9009a3d2402f803701aa05e68808246809b03fc80482af002e404480981172016018c026816b88ea403a026c00f201a021c06e85d3009a581208bc4251c5d03fe157818f002e4044007900d010e00547d4850100f23d2407f800b00c6402c0b58097801e40341d280151f52011400183cd10a6025c08b40ff801e403404380172022063c15780791e9203fc203900b02d7100c00b90112026092c80383950a4639141c6865b19d503fe007900d010e005c808818f055e01e47a480ff02b3036c05a4139801e40341d280151f52140402283cc81ff) (ReplayFast.packedGroup 6 0x1b9437185a10b4615dc0db95028013199c10d88d32102236c3d68861044e289c0d58a1b145223dc47a817b0a7608bc51294130d661e9403f94b70b4612e415088630faa1ecc3c2823b258e38ac226841b001201a211dc8f70436236c3d68227144e05ec1178a250d66234c8408a290356286c29d94b70542504c2d188f500fe12e43e9880f0f4a28743b786a70d62008439788d5116a19dc89985f7240a51448458a14845f05ec51481ab143614ec5ba8a1d197a117c35687b10b2a55042c342278cc600845108a29044e2894117807980f22742117c21b11aa08ae17186ec844f1a64510821b11a642040d58a1b145201e44e8809f143a5044356937c80f3500403c421ba3e228a20d5c21b144228a40d58a250042089c32792971446111c9f242278356289410d8a211452013c3318a271432141c47b88f502f6151c03f936b296e12e4259819705425a6a0d5c0211432455c0d5421b80ba28a4020940113a247c446d87ad27a2075cad382e3144e131428541ab8b1e28720d4c6690352086c85181ab0d5605ec32d8d8b044e288c1b98a36844f089c50d8373145d089e0ca93870d6e0f8cacb804d0b3e41541e183c909621b4c8638a4e843706a48518347045506ae3c6874b0ab64c1c86a822a83531e340d489d90e96156c86a930713a60ddc4e741a982f619a44f189d70792565c32d89de82f705ec19e81ab043606a44ea8227145604840209401149506a61138a2b02f60cf410d8a4b035203b20bdc0790436292c117819b23e2236c3d6817b148e50044ea869f14f223fc47e93d103ae285c1b98a2b16320cfcb468225148908be0bd8a470d361cbc3b68021211608ba10dc6650e5a08bc3c7817b148e04744ea8a170242010417b819b013659920bdc21b0cca086c0bd90a3045f28ac113c373142d087e334833c82f7275402e80410336087c19e817b142d087e334821b80f2086c19e86631496066c8f8940111b627541b686a505c6195cac286bd1489086e525821b033617ac9ac940128b2075cad789d48437292c30691f128b2236c46982bf0f5a420414a8a432d1228ac1bb8124843321d43114209a79e19d20acc78d02b104a60c7812883fb1a6c0fe42058ede2a520fbc69f052d07d639c961e81cf040c07341f3815a2e42009c6cf0025079e39e87de83b700e492241d38e5e0d4a0e7c1071e950726201834e838b1a8c29241ab8cc6066a092c19b024a06aa0d7c0392bca21aa092c665004206bc2e08663020e07243288663067a47c446a88db11a620cc3d69081038a4d4419e81cf06e64b3c1c0896b18fe45bc092940c839f0cf435b837318fd072619e83670f2a216c19f8651151a560a0e2cc11155a0b248b78651185d06be66d872f0d4e163c678876f2116231a0d5c1ab033506b61b389308357198c3328651067a2f2c5e291f1272a236c3d681aa824b037c24581248357165435b8107152e5144a068ba90962170c9328bc083531e4c402419b835231f4616819b004106a61b98c2c8343156c983419b83360dfc9458bc28337456461541958bd21adc47588ed11de227c45087ad25824a5420286e283275a3c594404583c217ac17b825323ea436c8ae882b008a1f8445193472aae19e433e80d1055e124c0c99192831b0894000417bad1e0784896417985be0d941aa8bbf004105ae3b48f4c82cb142c0d092aa82b31e3c192414d86e633320a5d2fb0a0904e63338d6c823b0d94230407980ba0102035d3670f2d019e2b18020809b1adc69088bf0dc5010603c89fb00ce27f402089f70cce0132033c07913f601ac4f8866d13da04744fb89ef0792565c033411d80d627bc010866d13da534c3c689f100f227ec32689f90d6e0f8c0a58db1023a1da483a81390da5052e4f8807913f627cca7e888909c504764f689f100f236c408e81398bf6072a08ec9f907c601e44fd86b70da6415207fc78d004101ae035872d13de00842c7855b0f1a2c7c4f9406b80f227ec4fe80410e6a27dc33389ed1a261d6446d87ad00d62ca435880fe80d700844f7915700d501e603c80410cd227f208dc6b12be1010602089eb022f03b4088d159004101364f68d130ebe236c3d689ef01fe1ab40268cbd00d5013659486af009903fe08389cd28a21b8c4f584b506ce27d442d87952b662ca2075c0eb1e7a036c7a840eb81ae03547ea40e7865a04ea071c5651285038666e83730a6d034e55f837315a5033e39791ce819705444cd40c989a20082051c6b10d56028a05ad5df2a6502ce02e8b2a815b2dc404c94ba815704c40214099967e0264353876f0e5e2dc42c88b8921164a0a04cd6bd00422e348ac80ae812f46cc594408b81f6406203fc6b1261101ee26886b480f3198c4fb406b8b1e27ca033c65b13f1013e2e08020809b19444fc404186e627a201ecf0708ba07cc18e836b2a3100a61b680a7029658ba012c7370fee189200bc02f0046082a00ac0d722f200e46da400f8f16478a006d58d1ec1002e21194c48007053c6cf40019fa200040698f93002e4024006800b201e172c2ca800300be018c7a4900b009205542ef824b0c92401c80a86e1136619a432b8663136a531409880af135d000e0058001201e172c06e800f201a12440c880870006381c00b900900520054324804e802b003400080d31f26403c805801514ae102c0758048802b))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4496c431b82fa1d5c4b1935101c10c5618a805d11aa20cc9a8817d0eae198c0f943158cc6258a180c58f12a9020e11d830111aa22d404380852266235404181cb80ba20cc17f408381061b140e5430b921a0c169a889108397072c02e8304839705f407688d510664d44185895511aa20cc9a8817d01da256436f85fb0ca2072a185c58f0d3a264c3978309a1160082182c17d01da24bc2fd86df0ca224ac2c7892d039700843ca81ca8603044411d42ff96524d444af42f58c6e0082172c83300ba0b869aa892e85bb05f40438085266a47c211dc2d911aa20cc11d42d9a3e205f2160d345216108ee02e823a856f0174486423b92524d444a6420592c60dcc4c3417d82fa0adc4c5837312cd05f6010872d0f1a05f49668d23010e0204042876f1c3a029c6f382051be905f63c68087010202140be8e1d23da379c754846d28a6178a0bec2b700ba1e34a5182d904760bd40be878d1ed60b941708301273a1e34160423b85ea05f49ce878d04760b9417082dc84771e341a4964d0f861654180823b26a220d441b88870fc20bfc49e836f12e10bfe04280810d461d2432f82ff056225d44d489a685ff0204042896d13520cf211dc087010225444a789530a5e11ac23b8fa482fb0204042823b1ed60c0417f8951129e254c297817d0c9a25641e4947485ff1f0c2ca8081010a4d4441a8837110e1f849a382ff12ea25f44b689710562193432f42ff810202149a888370fc226a4040808526a220dc3f0934705fd0c064898373122108ee11d82dc82fb253c4a980830102197c4b983e31f4605f47e542ff8cd219944dc42f58ace08ec16e892a847708ec16cc929054f0dcc493423b8f1a021c040808505ca044c2c782a712aa24444a682d90cc6258c4d48811112208ec899895e85cb020404288fb11e623dc9a888370fc24d1c4d489010cc62422170c113054e244488582d885bb020c042891712a2436c0f0866513250b66040808502264e041538958856f099c15b4205a74e0812160c69d221626741608992856f0adc01082dd138e53a438989a50b1e26ac16c911485bb017449982dd137a42c445d883926a2259a16ec107056f248415b89c700421e54040808500ba24cc16e8811104a09f415f9607073e0cfc48589472902269216ec2c1137a198c4e58087010a224489942c18102021486842b792420084040808510b626f402e915912661fa44a342a7a2764d42152c05d16890a7635189608537010485e80a0852f023404780bf0182388a14ac08f1af10a4e2ac8020851340b41c68fd8850f17f4a9442859c1a383c3c1426b9f1a0282134cb632785099e1ab81aa84cb48ac960425b89e25b9a12bc61b235d08be1bf8c6483f30ff41ff802f03f1079e9778d8e838b01745bb41c18792565a0d5c8210041038602e81f2812f14ac3ab8021012e06ac29e84cb23e2582446d8a3d0f5a038452f8663020e193c53294cd0fb25142070c1ab01c207048f888d5116a227c3ab853d0e6a100c04b8575236648045038257008e2b941958c368383535c0d5c09700421d5c0d589e11e4632441b98c40835714ac01080e1012e49f40d587390eb6234c84088db0f5a225c29d866103ce0cf4699864f04ae5b820d5cd0f1a2247c446d81ab11a5025e2a3853105ce199c04b85310a8e0b9c010852b14be35448f894b511b6234cb7081ab8f5a420433040978a560084298854705ce132cb04804309fa0384a6f94d70dba0cec39a877b012e4ffc4528afa81c306ac0708cd10cce34f42988d1481c306ac3ab80e10f46297a070c1c101c20084295927d09963c0c2ca91f10382163c4699081038a504cb7041c58c9e08ba0e0c58f0eae34ac33389e0835700843ab85a903562784a6b833b165250040e0858f15de1aac05384cb1e4e3c0a0e0cd410a6234620d5d4df0bd6008429581ab014e071412d87390381096e0518d10835706ac02e825a835716a4010852b0a7e1ce43ad88d511a6227c840927d04ca06aca00833b0eae2d9c3d281f284cb2bc43d28ae684b72d94a008ae481c30084295837d0e6a198c29980e100861e54b0484b11b821782070c37d0cc614cc3ab853d28b20afcadc80e084af47c4469908111b61eb444b88d5116a227c01087390a62100c2ba852b236648040f38047228e095c3588cb684af19746994247a4022ca211ec05d16d908be3ec9360844f00bc99294148143008403f866d0142199403f40a180ba01041138a25173628640bd807f144208bc0f080a10ab6286c4df865b1445028603f878d0e5a2c7c11e8a1b144e26fc050423d8356227c46086b12b9a514425896091429089e1138a210cc601fc3c68b9b047717ec32681ca844f08bc0bd822707922862117c07f0cd206a451342278c1a0174020807f04e24afc64c889f118228642c78a1d2b9e048c50a84b109a241ec513421b86da11820d5d20100ba078402040a18ca6288a03fc07f044e289c00486b7144618043568ea3173501e602e835c801306ac0048a2114521cd48db80a100f106ae1138a271452086c46d87ad0dc612c446990810356286ca088a1d22aa01fa050ca29044e289c10d807f11a642040d58a1b2822287446d87ad0dca0afc967859503ae028203fc0091442086c469908111b61eb446a88b5113e089c51381ab143628a447a8a250bd61ac4a0992011efe) (q (ReplayFast.packedGroup 6 0x83cb5b8af8854b1a9c686872f0042163c69f876f211609d662583731939058e245819702c503c602e827501e2323213acb4505fa324c0268c9523e2236c3d688d5104e05a413a83c30a16075c8fa8c1284eb05a40268c9523e22354419889f0c2e075cb17825118265a64865404d809a196c6474169809a323c32d80f1191a2b0c64a9401054903c64cb804d85fa324c35b80f1009a32520b1c325071103c6b7d91f111b61eb446a8833104e0bf46499395032e0ca44b78c1307020aac561916f281a0b2c245805d039609d45a291130fce48649cc82f72b7621ac0ec8273004a0d842f880f102c605a2155cc1323e22354419805d168a48640eb819580524e62026c04d0cca3232026d6fb05fa324c0738c95009a19b463b40e78d6e17a419491f1004a4e548b793d711b621ac44b87ad23924a54a06848901be0a3a026c2fd19261adc2f4896f00ba06545a29387032e00840268c9523e200948b7940111b60aac3d682b72819013617e8c930d6e5bec02e8b450f1a49b42ad8c872b2e013407383c309624b2456142fd80420bf4331832b0cd23252195c05d1a4e3232094c18f054204a43f98274864f4f24aa043258f6e072a191cb331879002602e8aad001200841e48a85069202842a48113068e196c8ee8ab914622ac2004caad079201745428abf0a8e1d7c93888d515721e7c44f92690c222aec2f38705273634ec3d786ad0e52044c9e4800883eb2ab430681f51576134464c81230f3d0c7e556805d186a066ca008b3085030e3c140818f08890c761bf8b3086370a1c98b40cd8e221cbc2aa4081810203320edc08103b50c560408e06861702048a0430581024fca180c0811ee50bfe040899482bb02040ae4235810208d2172c08124890b86040887685bb020467e42c781020b1a16cc08122510b060409242856f0204ada42a781024752147c08123990a1e040879c84eb0204466422b810248520ffc08110c5073e0409182839702043e9409f81021142002c0051db501ee1948124805f027c8ac807b03c200bc560810d86e62ab203dc07b0cae01745af84d124e24554b50407b8cae027c02e91f111aa236c44b807b03c204340178ade821b027c0f281dd03c222d444f85eb24d204341158adc821b020419486bd277a486c33c83a505564cc416387ff021a46749cc920480f747c446a8b2916be1af4351807a813f0504306805d03962d5c6898735291a2ca4268858f16b6027c22f8b510245072e8f8921911aa4b4c0898c24834b1b4c1a684a108d24d320bed631130105ae2ad802081cf1d0c482409983c248b2041cb7f160a50046b540798c7e41da029d46f1abd01460b58f52805f0b8c0e740238a22518200fcf9514f609dc7f8400580de3832001c491092a09c42ca8003004602640d2800508da0142002c4950b2a12440018023013200bc03c832d02ae001400f86872a1e0d1c0294079892a16542488023013200bc0ab800504e2069400f86870106039c09b817d0ef655ec3b4807882fb041434185db02fa1bbc21e90f082fb1e0c082c7770efe0e6c6ef40e78206041423680510e55020e0ab87650a32014ea55856c803f12542ca84850922008c04c802f02ae007c38d83310a32020c33f813a803f16542428005092a12440118099005e09c40d2846d00a21bac00f862b0da5007e04780530056007c01681032a364872029c6eb2aee392a028cdf11d4a09d475c402f84e240b40178f6508da13247fa402f88da368a011c023209a109c0ff4023800a0144011810101f23f247dc8dbd1fcd008e002805120723bf40ab8271004600bcaa080e702763f247f38329065e0cc480b8957073a3ee481288c90e56161c27b402f800a014481c8efd04e2144428c802f204a09d41398fa11ffa022402990dc805f1464288800500a23bf4aa74023805e001402882710396144428c817d00463bf4138827504e63e847fe8475050e340a0e5c02f02ae550409d8fc906520cbc80b839d02fb28e4812405182ae109c28b81cb005a3b34396856e800712441539059207a01440018fbb26763fa2001c2710006400413984af20510146248849502fa0a9c82c903d04e20a3c0288fa504f240047f4805d010e3eec07c814f188d014634288c9011a03948a981991fd23f346de8fbb029e014402e880a851f09c471e902904ea09cc7d2900100a61a7402e828e854f1254248817d076e4d0211dc6330cdd08166cf831d1c2d072e21385172815000e07c800282fb09c4838903b08da3e8c13c82751ffe3d948134099876e109c74840879e7e518a042c1010332055c72595410a2e3ae2041c1572a79011604080448053042c014408182fa42b4042809901020c040eb808700ba020a043c1cb08be20cc413889f061a0c44170870728fa3c1a040c3010396021c040845f014e3aecad34083854e020a04cc107010b081417288130396020c0be8081010a08ec01093471352017496c809909a219ac4ff423b856e20cc18242059066017418580810106204c04289a901060e2c3318204839708ec0be82c1039605f211dc17d0476072e8f881cb11a908ee16e808307160814331808306e62562041c2d9047623544198083062a0c6c18f805d10660b8441988b521620bfc34c879319621c4c3888d3b02f90c7e46a830180ba20cc96c831f26a20c0218fc83312a2) (ReplayFast.packedGroup 6 0xbc236901d00ea038c74184151b5d038e3be87110d1e187c38a873100c206d4ac487ff227239bc3fc87b301c636fc6eb8dc7074a124c143844f01de03cc2a3853b079e01bc2d48da1279214e2079c72d17f214042a48da1029e29fa071c72d082a58a477c85530a922fe469c4093803a023c21486330c76187c6e78ec31e523a4c02f80d705424a6c49c87ff239237ec737846d203a3c4c77883a50926113414781cf0aea3c940c58523256d023e397872d012619ba03ac08f1b7e011c6d54065848608b40328ecf1b76017c00e8eb301ae1cbc3988001053e10cc71893e71da211a404680171da600d4138848f115e233c71f819f11a101966dd803b00ca3b8c00e8eb30e5a08b40008075085200bc20a8edb0a2e21642b4856f1da617540a084931dbe38fc0c8830080eb007475980d71dc61cbc388870d0e5a5564768840326a5019600e822d004e1c3438a8eb31b760004768803b053e10241d1802f2b32197421e87b30f6a3b6c898929d1dbe0cd40328f211d3e48e4077819d026e050477f8e3e80cb36ec204803b003a3acc06b8ed3091e3dd416085070316396a013c72f0e5a10a411d401d826a007401380f50efa267c80e88591e0e009c00e80f50efa21644cf901d08f638943978731002e038a013c2491da2092400e802f081a3b5c00e802f08120924032802700ea22bc046cecf08ea37b203ac0f502820662013c23f04e2007407a8027049602347128859083e580c30f80e31b5636fc6e38233072636bc6eb8227253636cc03a87fe81c703d4046841f011e03d400e8e25005a1cb412482330df6251407181410a7a4e42071c5c11c7e03d4386871503620e2c5d18335027d023e01d80391cd1023600e877f0eee092437d87cd073205b2013c02704923b5a013c24b0306050400e802f0e5e1cb4124823303de06b4337401d8efe1df4071801d047e03ca00ec24901c602343be8711011e1a54044801d004e0afc397872d0e62082c74f8ded1cce19ac32e892304ee247c48d95c31239038e07a8183035604b412480e2835701f40c1412d85b60924119812d0356099a096c18300fa092407a80e380421ddc2b285e101c604b410041838492060a0ccc19905e5060e07a877f0eee1df40c182fd0509060e07a877f021655040c14135849204d217ec77f0e6215120cccdbb1c7e1dfc3bb877d0e62050c0cc8ab505090bce71f877f0eee1df46dd81432c1e0a12169cc750d6231ca159c713139104d61258dba81eb04d43bf877701e9081e0378e0083df187c6dd80011cce0364206924d1da21ecc319913925363b8a09ac1350e5e1cb42da4135826a1c3438a81ef056647fa0f7c207044a19740f780210eee179428a85e283df1cbc3be81ef0e221c3425b82d285571b4c6cb8ee284cf1c3438a872d066a3512103c72d0e5e081c337877723ca00820d5c7110e1a1c543be81aa843f1af410f42619b1a1ac46c7421f8d6e364a103c24b035907d6283804b0a2e00120d6c2490efa36ec37d866b1dae00bc20b8413081a3b6c7678ed10842407423f41abaa8a0cd4021417b8aba0082099cdaf1b8618846eb41259dae1034768410d84c255146dc407b8d56029c22d83d1090100be0178267043e01ec63f8373185d03fe1a38ee480f701ec1bf8125155a01ec194817a80f701ec09280ff155a2a5c0868ac1026600bc0d581ac821b049407f810c835700bc3b7879b06e64a2c56040ff8d6e1b7c30f8133005e1cb407f836d04361e0c3698ee5068e05ee01790a31e6903fe07f802e824b06ac0fa833d02f600bc092809b03c20bcc17b8b950e9a0d1c4e041ab80ba05ec0178b1d16620dcc5a1819b868606aa0bdc17b033601749ed831c826704cc155805d040d0aae15586ab02660bf4560869d190251c417b8c1085fb1dcc017878105fa256c19e42fd85fa1aac08642fd8d920dcc358869d18610b9e35b86c885571a9c0cd421f8cb600ba0fac669005d05ee332802e8267099c017407b843e00be155813300ba008403d819b23e2235444f88b5005e091c59487350bd6281c5448577063e0cf4b3e83730d461344356932b168500be1558133004201ec0cd873527a250048f888d3005e2b7c56a8d63063d00be0eb819b0b5250048f888db0f5a2354413889f005e059419e407b855604cc010817b0cc60cf4397860d0d4e07d403d804283eb1e541b38cb12b6633b20bdc05d1652198c19e817b0f2a0d9cad9417b80ba041c5448b290cc60cf45a182c92b860bf2099c021055604cc3a0915900ba081c1558133033605eca0081f503360cf49e881d723e2235446d87ad104e227c0b242b790b2454c30092a282f704cc0cd82ab015e0aac099817b004107d618f8373158105ee15b802f833600bc0bd879113622a0c1738ad503ea0dcc5b78ac0856f47c446a805d0d32066c1388021041e5a84268845f19323662099c2b70652183409282b700ba55bc0998b4285fb19445af42b78042216c79a42ab986a0aac01091592d090aae1b98c848407080c4dd42a5956e319c1648c1a84eb52bc07842158c42000200fcf95003e35847cb41c5842a0e7a08ec74318bd013e13a804f023a19946a7411d80ba2ddc08e8af9009e573c6aa967518950476027878f0e5a071408e8d54838b013c3348d570cca028c6a7404f838a26041528d4f01da47c446a804f1a92))) (q (ReplayFast.packedGroup 6 0xc6e580151b5e018400c829f1b4e0b746e9802f0eee1cb40328dc3085a373c2f285230a59019601f80031b9600546d7806100321224040403f807e000c3be847b007e000c6e580650efa120c042802f003219743708dd71e42394c38880150e2a0754398806f01c63682037c77d0216472cb0686d302020a52032ce53003a00541278157003a0054729824f068a021401780190006372c32e86e11bae3c846d98dab04e61dfc3be82910e5e1ddc3968dcf11ae17944a080af161100fe7298003010a00bc21b8dcf007e01946e7873100de266c6d040658eee1cb4283944c807f0054042802f003a108c03281331b5e370c31080031b96122421b8dcf049e19746d583c300320a7c06f877f0efa024c223846f1e42293414c8d9d1b6600fc072881d10de463c46b84ba81cb06d48ce87a901ca0962049c3450006373c049806f029e3682049cdcf0eee1c4c28385091ba645cc0ce84ad0bca16da032c085005e00542118dc31b5e36ac0da80192b1224e44038d9d10be0192042c019002a000c00e872f0e5a100c0428dcb1b5e024c6df8135049e36ac33781b50c3e562449c88071b3a217c80e846f1b86371c244840b07560fbc6e7850702ae15ba09ac0851ca5024e0428e53000602146e584051b86100c2088dcf002a0074049824e810b100c0018085026a3bb40df84091e363c040498ed6826b000c0428403026a3c042078f1b028e090c76b41478e5e1cb4001866f0c3e04d478080151d1e00741d680191ce2567449c8807227237dc42f87b308de493478781410756123c2b7850707dd04d63978003002a3a3c00c877d075e40749f389a31bee39c430f8938810b100c00c8015082610340428e831d0e407471886491bca397474c82a3233102162068413010a090c7678e311da1021600c841708060054001801d0e5e1cb4127866f010a023c0498e72810b187c2068417082600741d684032b3a1ffc8e491390f821ecc926808525e6024c778408582821cb422480851be23c14237856f1dfa1454243828f1e1102163be901d133e145c6fd4019802a000c00e872f0e5a3afc6db8e7b075a00643d99139010a100c209840d1d6e3ae471886490cde398cb2295f2810b000c00e8ebf1b6e0eb400c87b50f821ecc00a8e7b0eee00bc0428eb3029e051c7318039026a00743988437085a3adc75c8e8d074637a415380ef0a71051e00e82431d6504d62f28020810b00740018ebf1b6e005473d83ad010a000c07ac02f01e71ddc36e8020810b00648e2801d1d663824b069541010a141c0378ec2810b0074388870f010a446c244828f1d8d038e07c85388033007439780191daa4b1403692511cc637a401b81411c123acc043c0a70409006600e84991d6e1df42018417081a3b0c75c901d0a2e267a00ac003002a08dc76b4015846e08b400e8003010e0eb4071872f0e5a19bc201801920f23acc7338e9f01e6005477180b18ce21b4a00cc72f0e5a19bc201820d003a08847598e671daa1ef442080f5003209cc74f80210b82538c7718a41090a12ea00cced50f7a21043da87a90f6644c401c801d1d6602c401c801d1d661c443be86e11dc6006452084a709563b4c7689291004a08c42f981ea81eb1cbc396866f0806399c76a87bd10821ecc425913100720074759821d04421c443bb877d01ea19c4348813501621b847718a41094e12ac25682b31da63b4476f965b2b4a3b3c2838be30b3104d6388877d04e228b2058d2af016212f2096c72f0efa1cc4aeb9357090503d639682aa81c7021c001863b01c503ce01c872d0e621b840f982a30e5e4abcacc81e10f7a34b4420859129c503968b481ea81c7197411b8074811f1e647384075824a00ba032c46f2bfe371a001c075000610f40328dab003a36dc047861f1b4e063c0438daf12720c146ce848501ca11b426d8dc70baa12446e94087846e36ea001c075087a1cbc396802f010e01d4047861f003a1dfc39880f50ade145c0018f8901f214e40c2957d0c1e03ac20480e31d6d03ae00e8eb91c8e36946f8400380ea1cb407a856f0a2e15cc2ea85c1005e021c295801d0e1a03cc2048eb91da203ac7238e111e120a8411b818f071a050c58880cd0006076a079c0750e5a03d42b785170a0e15cc2ea808f0c3e0074096823701e63b9c75b8e431dea3a0c15080d7031e1254120412d81e63b3a07ac02f010e00e403a808f00ca00740a0815702a22e6431a80f31da2102475b8ef91c86063c18540f38efe4b7a043c075011e0194398843d005e03cc73584091cd211d46f180cb1c02021c71a40f3887a00745cc80938e5a055cb354075811e197403a808f0c3e019400e802f012603cc6e78ec31e0a102477884751bf63b6c49c82371d2503ce0178065003a03cc6db8dc30542018c2038dbf08d211d46e38d9d091e00fc0688279119e063c6d340f3805e00743bf872d0efa10542078ee71d7211d414c8df104f222bc0a081c8812736ac735840f1ce501d6032872f093a10a401780751b5639cc20a8e6924aa0ebc8e98507040d01d604784290c7618cc049802f011e187c00e872f00ea36dc7658e7b082a4a6c75b913908ea0ebc8e987b31bd2051c7044075811e00bc30f872f0efa01d44cf850707ea01bc07991d301c610546d789391b3903ce70189390021038e74189391bdd01d600e80651732) (q (ReplayFast.packedGroup 6 0x98c01d86b7130200fc02e8027170100fe12e845d08b24a9c053836d135a016cad8803f00970dfc5f8403f80061d443ae94f50212061a01dc033014635d413188c1006a097422e80a70786315c37282bf2b4e075c02d8f8d2ab62e02019c3c30066075c62b805d1f1a2e02019c3c318ae2304b178b07023635d434e803300760dfca2886e508de2fc465782bf067e007a01dcc5711d6230401986fd06fe1b8ca28860117e232bc1a59159270e170c6b3403780ba2e0201ac3c3096211a4a2086e30d2e35d43569667130100ce35686b702f9009e56c8362803b0f2401740198cda00ba00acc4f0cc63152003c66316f900162c780f08007000c0258003003201f400a80070e5a0014283824d0862197411c8ee31da20854530400580060054295824d00090066013802f002a001c001801d1dc63acc15180191dae00cc7688407006e091436f8e6722ee0232019c00300323b5c00e8eb3000e3b8c00a872d093a091411c8e67000200ccb01885907f24ca430f8ed30742567424987ff1cde11342ba801d1d66005429587771c7e1784182818b0b7d00ce0fa8002803300bc00a840b08223b4400c8ece802b001c001801d0eee1df400a86ff08820914126803502aa00cc11c8ee30002145c01d86211da10056001872f0e5a00fc337824d0472091430f8015007500fe0018443006900de00380030e1a1cb401b403b800600740248e671d66000449c8dec806f08e406640358006093476d4007800e009e1268002800f001c010401980061cbcb204007804e00bc00e8eb300323b5c00380030e5e1cb43378239048a187c31980011cce3b4449c840b1bda03f476d40278032000c3bb84430bc900662658003000e0074759872f0e5a00bc12280270cde399c76882390c3e000449c8ded011a0124203801582aa3b6a003c4d100061ddc0038443002a3b443198bd0802b00747598ed701be1b7c2e08063091238fc01f84be800f3b5c76d8015000e3b4200ac0030c9210c47678411005d001e2058006800700543358002802b00d40108015005e00642078417000613447804035802a00bc00c80210006134400e87770efa1bfc32481be8033000c0648015005e000c00e87770efa1bfc6e5840b0822370c3248dbe802b00646e780150e5a00d46e1802f006e36fc202803b1b9500de00c8dcf002a1cbc9a190c9244500d600a8003003a1ddc3be8513006a17541c986fe8033005400c85230006005432b916a806b1cb404e4019805e00543968035006e0064209840900763c0200cc02f006e005439680190077175401d4035802a0074397872d0e6200d47828eb900be175423a85731be20504457827104f2366c735405f802a1cb401d872f005e017c77e83b108de4f9c075808e80bf391c2e08f010006007475c80d700be1b7c24390ab007f0bfc4364035805e000c206803509a200fc787848f1c9e007475f805f00061b7c040403f9c9e007475f872f0762474c9f38e131ce2050c7c34035805e103401a80150e5a00ee28a8568806b0054001801d1e363b0c268846908ea035c7898dfb006a425c2ba82eb258d00dea498a9c802b000c064801480671cb46848eda802b00dc6dd8037006600546e785171b86372c001803b1b7e1014003403b802a00dc6e781570eee1cb421b9304806f00cc00a8003003a1ddc3be86ff0dbe1c34396871300be0eb401f8065000e100c2068413007619242948f091d7215cc24585c1006e12fa032cf1b000e1ddc3968403260900fe0198015007e3c6c2af851702ae01d201fc003000e007400187770efa1bfc01980150e1a1c4c209803b0c9214a40ab812480773bc428b80188067000c3358032806f21b4150823480670054001801d0eee1df437f872d072600dc017854f0eee1cb401940379b9e00ce2f1856880333b9c776840d1b7d00562958064800f19ac01740038006021401780f3000e00fc0428019002a00dc121801d267638dc0198e34806f001c1218007003a000c01f83ad010a006400a8731006e021c72e8e0300da1ed43e0844901c6379201bc02f0efa1cc401b8e0101f2472c0934037803a00ce0d783290209001e01987bb10461ecc00180150032021401f8007003a093c07a8ed700020a7c1d6805f0e5e1c3438a8731007638fc167815d04e23b7c41e8c47066a3bca019c003010a00fc00e80f5075a1dfc3bb877d0e6201b4019803710160a1201dc2c90f76208c3e78e3e800f0074001803f075a02140178019002a1cbc396873103e600ec12781d70cba000414f80930282494400387b3294e44e40374093803a4e3c71f838d0e621cb40f98ccd01e228ec662854b02261cdc9d7403b803a1dfc3bb839b0032000c00a8085007e00ec396873103e6024c6ef8329035e02641c68ccd01e228ec8f8811326f102661218e34812700640018015010a00fc01d8345003a0eb414f814124a21eec41182d1012600741d6829f028249443dd882306ee0b52049c72d0e6207cc3978c0f28023002003c29f24a21eec41182d5000e0ddc88f403b803a0eb47478e37012600dc01d8035010e380c7418de50282056c23792511d263a2c3de85d3090e39f2049c06d017a1eea043c72f006e00d401c8e031bca021c72e406f84e201bc6ca8981025a17a40d98099223d01be17c821323e243a40de4065aa4e008201fc085007e) (ReplayFast.packedGroup 6 0x2b1446a88271066037e0148c1481af01745a391f111aa209c0788113217a3052001c0032d4d033600182568193000c12d40bd8006086a04ec0030ded02660018cb08127000c797408f80062f5a046c0032a1d021e0019522810b000c97440838006341a040c0031bb901d60018f8280e3000c691406d80065532032c00329e9016e00190b880af000c84e405380061caa022c04515ad00962f791f111b61eb419491ab0d5e149cae181b7004a037c12a87ca806b00d400a80210006010c353908b0e421c5c38f87230bda1dd42378070806b00d40038015020e015c2c791f111b61eb40298bd91532008442d94fb2e0e19445ea4053802a00d4003858f0042216cb3840358e6a1d6c00a8053006a5bea029c8db0f5a00542fd805707d6117c0838bed03a2016c26e8ea30d5a094432183c30d4e01743ab802f0a8e1ebc010885b0ca22944509816100ca1b8c37284b900da53ac1bb805280db1d5c02b80150bf60fac321802f0a8e117c0838bed03a2016c010885b0d4e13b475181a5175a177c2b7814111b6218408a8057002a117c35385fb14a212141f5810717da074402d84ed1d461ab432183c3005e4d841508b0d032e0b9420d406591aa20cc0f990cb1a9a2e9202dc0031d461db431888ca80af198c00a405390b60a3200ac0af002a48ba01fc37717a50056017801500a6015c00180ed06ce016c4ee80210f2a2f5c53a803f1441016e07696c101da016c02fd6c517a5016e39a80ed21be235441395fd29022e7a02bd69f0041014eb4580208033163c0034015824203b4593837f1671001e00380150032496a003c0211df6001a026c907005d006600c819b000d0066003805f005e00540368ca90cd232b400c8c97009a19940e08ca68033017c0178015000e0d1c3348cad23ba329425a806d1952013400c8665194d006602f802f07921a5a00ac05d00ca0ddc0038015003200ce1a480208033005401080072c9a1f0c334865b096216545f792ad17d50056019805700a6001c0f0801500da016c8b1801880b7015c68d82e71a2d015e010805700b501b632d800680af001c02f865b00ae001c3c681a10006015c019806d000e1e3410d8669005e35cc6b88d43137e346a036c003000e1e3410d86df0da601b40518d6e80db000c00386b701fe348a02fc66d000d015e00180070f1a0e2c7028d2280a70dcc0504033800e199402f40158cd2001e0198007002a5004040401580a6198c0364007802a015c0038107189d001e00a803323e22354413808500ae0174003805280af005402b84e500650056559801506e62b1a02bc0150106015c0198053010e198c03686990eda00540109401229601d2043c01519560dcc62940838006014c041884d25d20082041c08300ba021a041c0830065021e00a83731691020e8f8808711a900a68fa90bd03ae00a202bc05b158d014e019805d00a6015c041805d00ae2dfc01991f111aa3154043c827010b0bdc188806f83ae009a02bc015006601bc0409401010a2b1c8f888d51066015c0ca8c16810b00cc03780812802016c0378033010247c446d87ad11aa209c44f805702c9020600a805d00eb01945a4406f80a601b600a8ca700bf0dcc627405783ae0174029805700be01961b98b3480bf00cc90c93d1189d015e019805300ba005465393d11691014e00a8057195a0054019897700ba19443338ca9005e03c439b854723e251249ca86b722de235446d80df096612d40cb82a1104e225c0e582e10c52305c029911306fe21aa02bc05706e6315202bc1070ca2015c02dc3731565015e01982c906e645bc6284053802a2d248fa8c1680971f041154015802a012c029968b002a012c5818021000600540258c4f00ba2df401983670f2a2f5c01f8d688097045c019403d85be0174adc8754802b00d401e80331bc2183402e83670cc62dfc5828d73002a00fe8f888d510664e644069632807b0084019805d007a1cd41b387952b6629a45948c532bfa346201ec0330e6a008401dc3550f2a581c0e2906f0bc500d642d8020806700cc6bb80350cc635b201acc57009600cc6bb80350f2600ec4028b068077000c01a80331aee0d9c5318d750f261a8c3c18c5704a659d45c08283066e3a8201bc657210216546c34033806635b401e8107006e0f4c3538d750d622c1c36f8c5704a600ec32886d302ee3ac201dc003007500de001803d1aea00cc6b68107160e1a9c01b871f0bfa17e49d589810122315c7b782531176206401089a9211632ba01bc0331ada00f46ba8107160e1a9c30e803f018e42fc62b8253048a20fc01b8035806a315a01fcc57007e00cc6b68107160e00f46ba82530d4e1874a9f81d700ba2e0401a90db06ce058412190cf06ce00bc0198d6d0dbe091441f86371ace136c25a901e807f00cc09c403d80061db40198d6d0d4e315c01dc021211600d201bc36705e900ce62b8033116a00dc6ba968f01462c1a01bc033104e227c01b8b0700ba083c5c04037806e075c01d4037935a00dc5c08ad9237d00ee0538a7d006900de30b83c3007a4aaa01ac373195d00ce4608033006a028c783850b259235d425886e30d5a52949558057052a03ecb4b403580ba2e04583800318ae0bdca3883731aea32bc3b6869d061100ce62b83c300662c1cb398036806700cc460803518ae028c12e8d750d1a)))) (q (q (ReplayFast.packedGroup 6 0xdcc645403ba3e223544138041217a21ec18983170e0e1c24035858f0a0a001c1e1803b004200143ab8ab700da319c3c884d126e617942d3857a80db47c446d87ad000a15dc6329159218e597460d403ba3e2235443d806b0b1e001c3b78041104e0c4c384850507861c0c3838317217a236c3d68021000a0d1455b806d18ce00ec2bb8c1b18ca2e8483d406d89a219ac040949124fa4fa4976802f02fe58b4614406b808247c446a8827217a0014298806b02623122035c54b23e22354413805d05350106010805d00d6041c0208a8b00da02b404b8b2928b20afc164968901e1025e02e806d015a01ac08380411516216c0b482c922de194411e404180320084035805d00da02b4020859529322ca42fd936f00d60084036950900830174056809d1652026429580970a964bdc0558040813b53b491d81070d3617ec333820308ca07c4a118651006a2c6c52483030642117c38d85871bfe550204cd0df11b61eb4a76923b00ba19c435894590dc60afc258968900864d743738651006255ac12890a716760dcc5a7406b8042001402e806d167201ac04c8795013d026602e80ad000a2ca4a2c82bf2d122d34045c373167101b600280210cc613cc3c8805d0b1e001c3518b39013201ae1b98b4c80b3036c094403da3f25554881806c805343ec003401b89962eac00d828b2591006e073962e800b006c8f888d5116a17ac002803d27a2075c44f83dc803700f49e891f111aa227c00d88db0f5a20cc4138005005203fa00dc03d105e01ac08b803d015e47c446a8833104e001404e8141005258bc9558263068a022c08c811f188608442588059005e00f48f888db10c22354413800504e2151c1e4858f09d6106420e800703ca0774457845f01fa006c17d810f062503f682184751f35027600286ab00d60a5c08b803d23e2235441988270eae0db40538029017a07dc3cb808b09a6527c2ec8bb71a4901aeae4800480b300149558005007a47c446a8833104e00a4053836d00b2236c3d688b5113e1aac3ab810b0232047c96981d72c5e03f4038809d00d6039e053836d030a1aac2658f03175611fc1088f670d16529204ec07103ae58bc12895a7014e0db435584cd013a1bc41088447294a425407f4059800a00f48f888d5155247c446a88b5000a00f441988270052227c39a8a0706da0c34a5988db0f5a075cb1795a701fe098c02c858f000e01ee1eb807a80b300143aa82e300b2310a03dc07b01cd03fe0eb95a705c6059463840e784c605cc018403d80ba47c446a889f007a091c0eb88b5165200142f583dc81c32c8499c403d800a1db401e87570116038406ec0850041022e00280af127647c446d87ad11aa227c02cc6df000a1db403880a706da1aac3ab82970f2e03740eb95a70a160afc37286ad264a06240c2805901150376053836d0d56184c30b85e707860434964850b0902527c0fd829502de061201ec05d015e47c446a889f000a0b7cad381d7007a091a04fc367011d01fe2c18006800b045c02e800500fe03fc8f8940111aa236c46f80ad10261eb4424907b0592514498986ad091a0abc0c780dd2e0e51641b98b29124a2cec34e822b2c62591c3e0825103c602544d4400580fe008407f809f23e2235445a8005000e039c8ab805d015a064c59740e780ba01fc0028007013e02bc8f888d32102235445a80ff015a2cbc073968f169e2ca4300939b08be34ec3568729259e16541938586813f500403fc07f04ea01fc02e8a87155602bc8f880ff11a62b4439a80e7159a089407881052bfa18044e98d3b068a540203fc05d00fe0dcc542407f81fe02bc9e881dd03ca47c446f884911aa209c44f80210b821cd41b98abd121e039c55c807f071e503cac8837b06f21aec06e811a80ff1d5c07f80af23e2235441388d321024f441b981dd157a243c0738ab9044a1cd40f2889f06520b3416281090f120dec35d809f0cba00040178345078a01fc16c810127ed046e18a865d020200bc18983c505f60b62084c0ff0eae00842e080af23e2235441393d106e62af416282cd01ce2ae4112890f03ba079446d87ad113e0ca41bd87870dc608d4245886d013e08ac000834500fe040418982fb050e0f1425d410182262aba07fc05d020203fc8f888d3215a22d444f802102122aec4878a85155e1cd493492010e160f0c1e383cb05f60aa49764109820203fc8f888d300ba0dcc082caab150e2b3c07887351ac5040602e8021215a083c07f88b5113e2ca493483c325da111cb3b93bd0cae2cea07fc02101fe134464c866b0c1a048c003858f06e60caa07fc4d1193219ac3b68699229618345998123003103f63b981a681f314bc01740f5a4f635fc1c580f518060dfc63440f5a2b2330202dc6ab00b503ce606837f18e5014e317863900a503b682490430afa3efa075c36d2ac103964ee81a913c5038e0f0820881af008406b80e306923012071ca2f01ae1e34071802f00ba2d1c06f8c9b01e2458c0f0858f158a001c3b7807081c719b406b40df8cca035e071802f00ba2d1c65180d7145e039446a88d3104e420406f8c9b0cc61a9c0838ca1158a03c4675858f000e30548fa867b03ae327c3288035068a17ec15e914481bf328c07288d51066209c02e8b472802037c56240e581c600bc6518ceb21bd038e6518667193601745a3940123e2) (q (ReplayFast.packedGroup 6 0x163c409810101e609f202bc69d013200f402b8080804b00f404c8081004a1a7402bc65100f20012012c69d01b21adc36480050bf607f4528858f0201004e040803500760294194836d020e029c002801301b21cf435b9311234a075c0f295a7057e1b9446088c3104e2284931831317620f1c17d82c68027041c0028035007602940098021004a028c00d402583da07ec11280a70d560db43b69697255603ac07d834504220a54a8080570b1e01fa009c0a5006a0094ad382d72c5e5a5c02f93010026163c07f8e0a80bf08943a891fe807700dc06f803a8087040434e8007020a1c945d640378042010c0b2804300ba00dc1b98080806f198c002804300da00dc415889306e6057495f803c806f010c1b980430cc60014036815d007a078401b8311114e458201bc8191092198c00285c103c24efc1888113022a1c1c1408615057e22749f4803700bd010e02e8097013203c403680210cc600142c7809f010a59cc021406d828e01b4021816301e101b60a3805d012e03c41e1806d0132056c41588a30b1e008435184cd25da198c0a68447000a59dc00d415b82b647d20a3c14702cb0dcc01a406d803a01b20b1c02102bb02142c7809e82b7078403641478cc619ac0a340cf8bf61db408080291c7a2fb45d681d1019d055e080912b0bf61a5415c91bd0c39054e096859d0246053e8298fc10afa413209ac1351f5d033e06e80ce829b040423d40fd8226038a07ad06920da15f47e3401981ba006407a80fd0b7504b60969056828f00740024139a096049482a41359e6e04947d8413381ba01fa098cf9d205e09e47fb412da0ba15f47e140078202001a017c3e1005d04a6259802e824f102c0174125881200ba091c40d005d0486207802e823f104c017411b882a00ba08cc549005d045e25a802e8223101c017410f87c600ba086c541005d04262ba90f6800f161c00341058b12001a080c45f000d03fe0b8800681fb16c400340f58b66001a06ec4ed000d027e3b7800680f70ecc8e9406b893a3aba02dc05b03e603743b7806a80b701ac04f80fd010203d4356876f0dbe041c00280a708be266412e83c30962128434b80d9178e01ec37188c1113e185c0eb83732b4e025c02d945481eb03d407ec01b020e028c00240f586da01ac04f815280d701ac00340f384a21bf203ec08106fe01f4010837322b2025a03cc1e10d921ab4b18825120ee01e444d881480db198c002406b8b1e01b2020c6510009006e00d806b06e60102002c00501e9039e00282d281bf00140a640d3800a034a06cc005130102be002955c815b001457e40ab800a365a052c0051a89027e0028934813b00144c44099800a308a04bc00516a902060028b4080fb0014596406d800a2dca035c0051995010e0028ad280830014639403d800a2afa01dc00518e900d60028c44804b00144b4401b800a044407940198b0a001a00ac21f04c1001600281070031001600a801b000a009451a8373144100960208735004a163c003876f00420064042854b21be236c3d688d510f64fac0eb95fd0226001463390ed0e1255942854025804a006e010968b0031005600c8107004247c446a88270082005418b810b2556006200ac015006a006c00c803b02a24aaa01dc34523e22354413803b065200641388041000a1d5c76e80850cde187c1128001037a085c3ff87a903d600e422a8f5c8077050400c827100820014201807d0aca5b947ef8f5d0216494c18b96250f6a00e40f4401b803200142a185310262351cb4587d706e6312200ac019002a00840528401003500d600c8107004a05e400c4025800a497200cc021006a006401e8595004a00ec331809c807b00ec01285fb26de4d82012c035007600940358042804b00d401d806b065247c446d87ad112e235441380350076198c020858f000e009401e806d157a243c55d865128b25264a208ab9059a122c1bd91ab18f6486a036d1f111a6420446a88b500da259463886a70ca231b40ef943d0e361c9439484f504a2080cab581d280db47c446d87ad2e0e0b24a2c865118d500f68f888db0f5a2aac4a58c1f18425164a4c944105860b2c0b14025806a163c00391f111aa234c41387350076198c02091f5217a0dcc0eb84fb09fe199c328958f005e1a9c2f382030c3a0f4c01e80df010201b456780251599020666285ef199101b633d8dc9198501ae3ca858f000e1dbc4c7403580d603c401d806d287600d2036c06b22b203c2035c03b0cc600ec32891f111b61eb41b98c3f155e5c1c62140358cce00d202fc791053900ee02e805f0076001464683730645017e0109159000a017c01dc03b000a48bc0109689004200ec176879506ce001404f8a9f2b6608bc5ff403b804245640208021007604540878113021647c446a8827000a01ac1a296e5005e01b45658c1b23ea0764040813101ad020639a800512f6151c8f888db10c2234c19484df2b1e020465d82250002085c3ff9139050e1ecc1d483df0836106406c80688103137c6e4406d80d60104010803b02160d14b72802f06e600148f888d5156e1cd41a28115021e044c46f884911a620a440985c10b1e13ec0038131189201b41c78281031e4a84187827d24be09442f383eb18ca4c842fa8c6323460632036c005054a4fa432b85950562318a035c005008200ec089805d1442) (ReplayFast.packedGroup 6 0x46c7a840d39e9e40d40909036819f024401040c18182043405240cd81223ad4067404b819a012caaf40d180e22c52067d5350bb903367c4831900e9029e052801d014d0016072800480a301440024007800e2392065c25f0009031e0d480048183056400240bf800e282a05dc869000902c600382b4815f001c5d140aba3520012053c007245d029600396fa81474b34002409dabda001204dd1dd000902668f18004812f158c00240958ace0012049c55b000902463c6800481131d8c00240878e9a0012042c74b0009020e00380d68103001c4bf407f800e03c203ec007197d01e60038a3480ef001c51d4073800e2d3a037c007169901b60038a3680d3001c65d4067800e3312032c0071769018e0038a0080c3001c5d9405f8ed2001202dc76b0009015e0038a8680ab001c5664047800e2b42022c767000900e603380048067001c5e6403186b60012017c007264653aa007c0050cda0014007803300ad003e0178245000a00e4018802f00ae003c2b08ed900ba1d8432d866507fe013406689a127cd00e611f802e80631214817805f0062000414f8061001e015c02d81ff0f6605540a88f5b1f66518c7ee4031845a00be0028669000a001c02b800f0ac200bc1068047049e196c332803107260ffca62905f0182031c05d80548063001401780470cb63fdc7ad8039006206d40228fdc80ab031482282f100c61a7c15b4047801e055402b40459eb6415c82783ab091e011406a80690f6644e44259299089e02c482f403180ae003c7fb802f036a083400d803102aa093a018c005000e015c007856110b2413c022824b1eb601342378f9d115e059c13887b3056a44e494c905e805f000411c80051fee003c0228f5b0ec208cc32d8665205e58a43d987b510961f04017904f009a4d0c79884491f3a022402a846f08f200c482b83a1076a123c2278047057641e433940478ce2088413786d30ce500be0028057001e158476c81f9012608840e6400f800a196c82d8057005e45440078f5b023641142dc94c5095204cc0968005223a1de4a9b847e801f00bc11c8001048a3fdc0238329001e0ffc1fe80c5005a04fa007c005005e454402b911d001e1de403b80730cca01946e8806f208a417c031868f052e04ac3fe4047800a00bc02b866900ee01cc032806f20be011ca6290450cca01b40314047800a0194037905f055a01e406280c1036a01848a8905700ae1994904844b0ef241141d2804700c60c6c8a980ef0ff901e602b83ff025e1912037c4ab0db501b602b915100da4c941fe406d800a088c9044065800a454402b80bf0186031c1ff83fb0b72199490483bb208a1de48a986d320be018e00a801d0fb100be82d904f02224114017846f20ae416c0908f5b049640bc7ee848f00c6011402c405f81b63f7202dc18f1fb900be002905b02423d6c334824b2a4a3e748178063048a3fdc098823900020a7c0da89392c2e4bfc94c802f20be1b4c338805b0572407c0dd83751011016e000829f22da41740cb81c3071a3f7202bc00500ae416c00d805b209e04840888f5b208a01248af824b1f3a19a411c82450d0240bc0008ff70e8a417a02dc0050036015c02e805b1eb601245ef91e30ef615c498f405b800a006c8a8805720b6011408d90450b7253141d786490176031425491dd001e478c82f905d0ef63f7429085c916a629ba02bc00500421e342f180570cca4d0c9114057800a008400d878d0bc645c402b804d009254b202bc00500ba3b6402b876100b6199432d915108fa11ec34e80030a71016e02e8ed900ae15ac0264057aabe3e2400287610097186403240459fba00ec02e80451eb605040a4814320b63ecc065804d0a2e06e406293a307f10116002804502d60014336805d028215acaa080490301011602e8fdd0282416c0a2856b1f6501061a380048017002c0358faf023e3eca01ec73d0e7e013a01dc66d000900de3328004806b3cdc0918fb0804f03b42ce8125029d009614481112631006e32d8004802719a4002400786a20082002c02106a2017403e802501a60014012801b0d3a004c01b803b000e47d441588250fc2420401383730b1e027408080cf0cce055c71e912b01ae02bc1e182510d5a137c39f814b04fe09ec3c4811501a2025416183830b42012a003c01b000a17ec01280370d3a0a5c3b68013014a075c3218b1b06e603c42c786510202033c1908043175a03fc03f871b1bfe021a002c025000a001c0f080d2800f0094002801305ee006c34e80a5256203643a88601004e163c08086fd17da020c128802b060e037486d8161000e4f24b24402780260dcc0784025803600dc34e82970eda017400980a500b6041c17b8005004e075c8fa92b1104a036441887510c025a5c955816100ca432c12880e080370174009801b004a016c08382f7000a01bc91f402580360174009803b014a0ca401b80d300fa009401a85eb008100d6009803b0d620dcc04e80450081009617b801b01b202ac2f78f6f0136481c45b88b5000a0bbc45088c123ea076433386e50dc60b2c0948ee92435004e02e8035013200dc01d80a50102004c01e802501ce015c32886c90009015e00d8099065203642f797071182230c2c788b5114250f49de929505d2486a012c03d01020264012809100ae036435b86c9000a17ec16497071182))) (q (ReplayFast.packedGroup 6 0x403f8061290220ac41287ad21021b8c9dc93868003005c01b80030c3e00fc006800f002a00ec01b8003000a0044089837700020b24ad38aa08003008400588551f5a00049d180cc8033044c43f87090031005e009803b002e046400f803b002e046401b8003000a008c03c83771419008e003873d003a17a49608697113a049c10c401f8006001400f8a10802f000c0524011800600ba000c01100163eb400b8000803f0ddc03b40078076000c00386bd0d6e00140098037016628446058c0117b2044c00e80e3154e028c010400786ee1adc0098006803313ec27c8265062500060288000802f012c0004015849a0002008c0890001003e1248000801b090c000400b80be0002002c0310001000e0208001802600840008025012e0254024809b00ba15ac01340018042000401280970006007400883c3004200dc00d809b004a025c36980151ec2047c09c9603001d000e00c80a9000600040128021012a021c0ba80370036005c00f80050b1e002401186b700160034014826d0226408c050825314e9002e0108025012a026c00d800b0da500a60128095012e01748258f891f6d008e0108025012a000400d8037000600140048bbd00d1002697781e1022609aa002c09b007a009404a8097003214ac00281130046013c58984df0a0a483400440238032026c01280970a561adc0118af709be043c282887d1102225c416935f0c45008e960934b0011007e00180010032008401b8025012e017400f8a8f00ae0dcc004401f802e008404d801b007a00dc02e801f00e60dcc59d401f8136009404b805d0d6e007c045806e803f4b042f4889d113e21d4460862328a2043c04140178042026c00d803d0006000401b8025012e14ac02e801f171a2de45c784df021e4b0400b889c803f026c0128095012e024402e801f01a200140568b170bd2044c55e8a91023a209200fc09b007a009404a80230226007c0f3402394ee0784135401f8136009404b852b022603f46a984df021e141443c801790521432008c0010b1e0036010801b0136009404a800baa82010a001c0210122115405480708003008401b801b0136009404b805d00fe00045b58b71047a2d9435b803d0bd2043c94a8aa5115622840eb889f11864b04a2883c30a162a2a000c0010042024400d80a30da61f6477280708003008403f80370036009404a800114aa296452982e713ad0006010807f006e006c04d8025012e170400b800115da2bac5788ae5122a17a4087929519a622c445085a30b3e168442488c303463df42c9822a8003008400d809b004a025c008800d0002000c005803501a604d2001c0190152024401b801b004a0254043805d0a7205fc047800280030084008800d004600dc00d809b004a025c00f8233006602bc058800107fe06e47d38fb71f6207843108d2880470064012809b010e05d401b801b012e017445695d7001604d200fc011049e219400f401180ba009404a80970092092c1228239000215ac00840178042009404a80970046005c024810b0136009404a8027aa82060200bc0210036026c0128097001a2bb45728059021e3d5a006c021002e01fc01b801b0136009404b82c91e9a08fc119803301623d141ff800d03c234a200bc0370036026c012809700ba240c6968af11eae07841fe80171e89008e04d801b007a00dc01280970a56050c01189031a6634b45788d1103c2083c442850f1549008e03f80370036008c35b8d2915da083ca3f402380fe211c1b98aae802300641948fab0022238c7d340198026009401b802302f654f428a8517052600e400d8019026e44840819343009a02a404690d30052009c23681808033006c0128045006e008c0bd953d0a2a145c14980930072030c05b80c521e2013479882290032054c06a83b123a202f40574023804a008c04a802080470094011813d0276030c062802b005a040ca8e805b00a608a202dc13d027602d401c836d015e017401b883d049d00e6065802500720554af44059812e02440358bd0804b00ec05d80cb004200940ce80dc804b024402d8733004a020c04e800f0036580c03380371cb602ac09e824b00fe03dc0a080f900f601a40408075003a431481b8fe520ce125c02c407b804a020c03f80f9013a003c00d960301b101d62ca80dc804b027400780370036004c02e80d7010a026c04c90f10ee2009484c93431e6204dc03d85292152191c05c80e90452057c12781c700e901ee01b84ef00f616b40af402581ae02643b8877900260274007809b21e2021401b801b01b6009424d849f02664e3406481090182029c07a4025813a003c0099455004a038206dc49d22a2505a06bc09d001e035c074801301be42a400d960301b6009401b80e12686067405540e1a0560e347eb40df81ba008206bc09d001e004c06f894301ae037487840df81b64c64afb853501bb02442f040db8496036c04e800f002643c472d40db8122250c2f0406780ce008206cc10f20a1019e009801b01b2019c60340d98026026c04e800f0036580c06c806786ee019a06ccbe517b2043c07c905080cf0274007801b0026019c010809b2c06020c087905101f201fa06ac03b26860ec4ad885ad049d0276258809d0041034e23a800e8197026c01040bb81760082028c0d301aa014409280ca81af00c472d40d58222) (q (ReplayFast.packedGroup 3 0x1c402a40078002006c0344001806e000c008800b019e00ec0098015002e21540008007001a30045ec8113003a038c0388aa6801b00040058015002e2154009803b019e00dc008837700fe01f400e826900e2011a003c001001a003c009803b006e000c002801114b2284453b801d278e569c4f14001807600dc00180050022001c000801900c6283436480c70041006600c8001007600dc0028011003e0ddc03c401f8006001400e93db0d2e031c08b80be8033000400180051f0900060058015002e215401d80cf00060044000801f003a006200fc00700fe1b2403883771531000600380cf001600dc00180110042) (ReplayFast.packedGroup 2 0xec02e803700360014000800700060ddc5ea40058006001c000800506ee2ff2002c0050022000400e800d0b1e027c0058009154500361bb80068017033c0384007819e001c03f80010022002c00d8005000600ec00a806d00ca007408c826910aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41497 : (runProg 6 (evenMask 217) (s41497,get4 s41497 0) p41497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s41497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7553,(R u1 Z3 1)⟩,⟨(R u84 Z905 84),Z4800,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u67 67),Z5496,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 Z2544 121),Z6114,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4901,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5594,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2746,(R Z6412 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4027,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1265 121),Z5285,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5702,Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z6634,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4451,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5395,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2339,Z5843,Z2339,Z2339⟩,⟨(R u126 Z3208 126),Z6893,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3548,(R Z7648 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z4820 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1846,(R Z5518 u93 93),Z1846,Z1846⟩,⟨Z2632,Z6252,Z2632,Z2632⟩⟩,⟨⟨(R u78 Z290 78),Z3778,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5216,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u71 Z2013 71),Z5622,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2809 126),(R Z6456 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4247,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1337,Z5318,Z1337,Z1337⟩,⟨Z2232,(R Z5769 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z768,(R Z4579 u106 106),Z768,Z768⟩,⟨Z1659,(R Z5426 u93 93),Z1659,Z1659⟩,⟨(R u63 Z2418 63),Z5958,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3322,Z7016,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z4840,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1863 116),(R (R Z5547 u93 93) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2655,(R (R Z6312 u28 28) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z326 71),Z3827,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,Z5235,Z1184,Z1184⟩,⟨Z2055,Z5641,Z2055,Z2055⟩,⟨Z2838,Z6516,Z2838,Z2838⟩⟩,⟨⟨Z546,Z4343,Z546,Z546⟩,⟨Z1426,(R Z5338 u93 93),Z1426,Z1426⟩,⟨Z2253,Z5792,Z2253,Z2253⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6794,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z828 1),Z4699,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5447,Z1706,Z1706⟩,⟨Z2454,Z6000,Z2454,Z2454⟩,⟨Z3373,(R Z7355 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R Z7763 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,Z4871,Z1053,Z1053⟩,⟨Z1908,(R Z5570 u93 93),Z1908,Z1908⟩,⟨(R u116 Z2704 116),Z6356,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5255,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),Z5674,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R Z6560 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z599,(R Z4408 u93 93),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5360,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2278,Z5818,Z2278,Z2278⟩,⟨(R u116 Z3105 116),(R Z6847 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z882,Z4780,Z882,Z882⟩,⟨Z1771,Z5476,Z1771,Z1771⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6044 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3441,(R (R Z7450 u28 28) u80 80),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7589 u28 28),(R u1 Z7 1)⟩,⟨Z910,Z4805,Z910,Z910⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u121 Z2551 121),Z6126,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5196,Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z5609 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z6424,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),Z4039,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z5754 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z6642,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4461,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u31 Z1574 31),Z5400,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2346 u110 110),Z5848,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6897,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7674,(R u65 Z30 65)⟩,⟨(R Z969 u67 67),(R Z4824 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 Z1850 116),(R Z5524 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2638 u52 52),Z6268,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3784,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5220,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5627,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),Z6472,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u75 Z522 75),Z4263,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨Z2236,(R Z5774 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2963 121),Z6698,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z779 u14 14),Z4631,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1669 1),Z5431,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2429,(R Z5972 u80 80),Z2429,Z2429⟩,⟨Z3327,(R Z7097 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7745 u28 28),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4846,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1885,(R Z5553 u93 93),Z1885,Z1885⟩,⟨Z2659,(R Z6324 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3832,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1197,Z5240,Z1197,Z1197⟩,⟨Z2061,Z5647,Z2061,Z2061⟩,⟨Z2852,Z6524,Z2852,Z2852⟩⟩,⟨⟨Z564,Z4364,Z564,Z564⟩,⟨Z1430,Z5344,Z1430,Z1430⟩,⟨Z2257,Z5797,Z2257,Z2257⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4716,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z5451,Z1726,Z1726⟩,⟨Z2461,Z6008,Z2461,Z2461⟩,⟨Z3380,Z7377,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3668,Z7804,(R Z162 u20 20)⟩,⟨Z1072,Z4879,Z1072,Z1072⟩,⟨(R u102 Z1951 102),(R Z5575 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6370,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R Z5270 u106 106),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z5678,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z2909 116),Z6604,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4416 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1544 126),(R Z5375 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2289 u106 106),Z5824,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u116 Z3117 116),Z6862,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4785 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z6058,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,(R Z7475 u80 80),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,(R Z7593 u28 28),(R u1 Z13 1)⟩,⟨Z935,Z4810,Z935,Z935⟩,⟨Z1829,(R Z5509 u93 93),Z1829,Z1829⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6142,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,⟨Z1124,Z5205,Z1124,Z1124⟩,⟨(R u7 Z1992 7),(R Z5613 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2767,Z6432,Z2767,Z2767⟩⟩,⟨⟨Z454,(R Z4199 u93 93),Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u75 Z2219 75),(R Z5758 u106 106),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4485,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z5415,Z1643,Z1643⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5855,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u126 Z3304 126),(R Z6949 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3589,(R Z7693 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1002 84),Z4830,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1854 116),(R Z5528 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2644 116),Z6284,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3792,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5226 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5632,Z2030,Z2030⟩,⟨(R u63 Z2827 63),Z6492,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u75 Z529 75),Z4295,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1377 75),(R Z5328 u93 93),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2245,(R Z5779 u106 106),Z2245,Z2245⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6717,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z784 u14 14),Z4655,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1692 65),Z5436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z5980,Z2438,Z2438⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7750 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z4861 u106 106),Z1023,Z1023⟩,⟨(R Z1895 u38 38),(R Z5561 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6332 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5244,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2070 102),(R Z5664 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2864,(R Z6542 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u75 Z576 75),(R (R Z4383 u93 93) u106 106),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u84 Z1434 84),Z5348,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,Z5803,Z2261,Z2261⟩,⟨(R u121 Z3059 121),Z6832,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4770 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1739 102),(R Z5466 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u46 Z2469 46),Z6016,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3386,(R (R Z7413 u28 28) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3691,Z7819,(R Z166 u20 20)⟩,⟨Z1076,Z4886,Z1076,Z1076⟩,⟨(R u102 Z1960 102),(R Z5581 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2719,Z6382,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,(R Z5274 u106 106),Z1232,Z1232⟩,⟨(R u121 Z2125 121),Z5685,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2913,Z6614,Z2913,Z2913⟩⟩,⟨⟨(R u78 Z629 78),(R Z4431 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u31 Z1556 31),(R Z5379 u106 106),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2293,Z5829,Z2293,Z2293⟩,⟨(R u126 Z3195 126),Z6880,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u84 Z894 84),Z4790,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1793,Z5486,Z1793,Z1793⟩,⟨(R u57 Z2521 57),Z6074,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3471,(R Z7512 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,(R Z7633 u28 28),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R Z4816 u93 93) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1839 u52 52),(R Z5514 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2589 116),(R Z6236 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3756,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1128,(R Z5212 u106 106),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5618,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),Z6446,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4235,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1317,(R Z5313 u93 93),Z1317,Z1317⟩,⟨(R u75 Z2225 75),(R Z5764 u106 106),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4571 u106 106),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5422 u93 93),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u63 Z2404 63),Z5866,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3317,(R Z6994 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7712,(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4834,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1859,(R (R Z5543 u93 93) u106 106),Z1859,Z1859⟩,⟨(R u116 Z2648 116),(R Z6300 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5230 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2049,Z5636,Z2049,Z2049⟩,⟨Z2832,Z6506,Z2832,Z2832⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4319,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u84 Z1422 84),(R Z5334 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2249,(R Z5784 u106 106),Z2249,Z2249⟩,⟨(R u57 Z3021 57),(R Z6769 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4683,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5440,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u127 127),Z5988,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3355,Z7152,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z7755 u28 28),(R u65 Z70 65)⟩,⟨Z1046,(R Z4865 u106 106),Z1046,Z1046⟩,⟨(R u102 Z1900 102),(R Z5566 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2700 116),(R Z6340 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5250,Z1210,Z1210⟩,⟨Z2074,(R Z5669 u106 106),Z2074,Z2074⟩,⟨(R Z2875 u127 127),(R Z6552 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z587,(R Z4399 u93 93),Z587,Z587⟩,⟨Z1439,Z5354,Z1439,Z1439⟩,⟨Z2273,Z5809,Z2273,Z2273⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z869,Z4775,Z869,Z869⟩,⟨(R u102 Z1757 102),(R Z5470 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2488,Z6028,Z2488,Z2488⟩,⟨Z3413,(R (R Z7446 u28 28) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z185,Z3707,Z185,Z185⟩,⟨Z1088,Z4894,Z1088,Z1088⟩,⟨(R u102 Z1969 102),Z5589,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3997,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u57 Z1244 57),Z5280,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2141 46),Z5691,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u116 Z2921 116),Z6626,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4441,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5387,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u46 Z2299 46),Z5838,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3201 126),Z6888,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u84 Z901 84),Z4794,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u67 67),Z5491,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u121 Z2535 121),Z6084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,(R Z7527 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7563,(R u1 Z4 1)⟩,⟨(R u84 Z906 84),Z4801,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z6118,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5193,Z1103,Z1103⟩,⟨(R (R u102 Z1976 102) u110 110),Z5595,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2748,Z6418,Z2748,Z2748⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4028,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2154 46),Z5703,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2941 57),Z6636,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4453,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5397,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2342 u110 110),Z5844,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6894,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7651 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z4821 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 Z1847 116),(R Z5519 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2634 u52 52),(R Z6254 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3780,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1139 7),Z5217,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5623,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6464,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z480,Z4248,Z480,Z480⟩,⟨Z1338,Z5319,Z1338,Z1338⟩,⟨(R u75 Z2233 75),(R Z5770 u106 106),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z775,(R Z4581 u106 106),Z775,Z775⟩,⟨(R u1 Z1663 1),(R Z5427 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2420 63),Z5966,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3323,Z7018,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7742 u28 28),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4842,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1864 116),(R (R Z5548 u93 93) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2656,(R Z6318 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z330 71),Z3828,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1186,(R Z5237 u106 106),Z1186,Z1186⟩,⟨(R u102 Z2057 102),Z5643,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u63 Z2839 63),Z6518,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z557,Z4351,Z557,Z557⟩,⟨Z1427,Z5340,Z1427,Z1427⟩,⟨Z2254,Z5793,Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z6795,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z830 1),Z4703,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R u46 Z2456 46),Z6002,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3375,(R Z7357 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R Z7765 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z4872,Z1056,Z1056⟩,⟨Z1911,(R Z5572 u93 93),Z1911,Z1911⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6358,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),Z5256,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6566 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z615,(R Z4411 u93 93),Z615,Z615⟩,⟨(R u126 Z1539 126),Z5361,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2285,Z5819,Z2285,Z2285⟩,⟨(R u116 Z3106 116),Z6856,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z883,Z4781,Z883,Z883⟩,⟨Z1773,Z5477,Z1773,Z1773⟩,⟨(R (R Z2504 u80 80) u110 110),Z6046,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3443,(R (R Z7452 u28 28) u80 80),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7590 u28 28),(R u1 Z9 1)⟩,⟨Z915,Z4806,Z915,Z915⟩,⟨Z1823,Z5503,Z1823,Z1823⟩,⟨Z2556,Z6128,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3725,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,(R Z5198 u106 106),Z1110,Z1110⟩,⟨(R u7 Z1986 7),(R Z5610 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,Z6426,Z2761,Z2761⟩⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,⟨(R Z1282 u93 93),Z5293,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2210,(R Z5755 u106 106),Z2210,Z2210⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6644,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z705,Z4463,Z705,Z705⟩,⟨Z1606,Z5401,Z1606,Z1606⟩,⟨Z2347,Z5850,Z2347,Z2347⟩,⟨(R u126 Z3301 126),Z6898,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R Z7689 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z4826,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1851,(R Z5525 u93 93),Z1851,Z1851⟩,⟨(R u116 Z2640 116),Z6272,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3786,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5222 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u71 Z2022 71),Z5628,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6476,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u75 Z523 75),(R Z4275 u106 106),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5324,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2242,(R Z5775 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2964 121),Z6700,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z780 u14 14),Z4643,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5433 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z5974,Z2431,Z2431⟩,⟨Z3328,(R Z7118 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7747 u28 28),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4847,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1888,(R Z5554 u93 93),Z1888,Z1888⟩,⟨Z2665,(R Z6326 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨Z1198,Z5241,Z1198,Z1198⟩,⟨(R u102 Z2067 102),Z5648,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2854,Z6530,Z2854,Z2854⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4369 u93 93),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R u84 Z1431 84),Z5345,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2258,Z5799,Z2258,Z2258⟩,⟨(R u121 Z3047 121),Z6818,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,Z5452,Z1732,Z1732⟩,⟨Z2463,Z6010,Z2463,Z2463⟩,⟨Z3382,Z7379,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z163,Z3670,Z7808,Z163⟩,⟨(R Z1073 u93 93),Z4883,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1953 102),(R Z5577 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6374,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z5271 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2105,Z5681,Z2105,Z2105⟩,⟨(R u116 Z2910 116),Z6606,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z623 u14 14),Z4421,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5376 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2290 u106 106),Z5825,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3120,Z6864,Z3120,Z3120⟩⟩,⟨⟨(R Z887 u20 20),Z4786,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1789,Z5483,Z1789,Z1789⟩,⟨(R u57 Z2512 57),Z6060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,(R Z7485 u80 80),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,(R Z7594 u28 28),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z4811,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R (R Z5511 u93 93) u106 106),Z1831,Z1831⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6150,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z268 u14 14),Z3743,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1125,(R Z5208 u93 93),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z5614 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2769,Z6434,Z2769,Z2769⟩⟩,⟨⟨Z456,Z4203,Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2220,(R Z5759 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2952 121),Z6658,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4567 u106 106),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1650,(R Z5418 u93 93),Z1650,Z1650⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z5857,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨(R u126 Z3305 126),(R Z6961 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7696 u28 28),Z35⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4831,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1856 116),(R Z5529 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2645 116),Z6292,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3801,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5227 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2036,Z5633,Z2036,Z2036⟩,⟨Z2828,(R Z6494 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u75 Z535 75),Z4307,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1381 75),(R (R Z5330 u93 93) u106 106),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2246,(R Z5780 u106 106),Z2246,Z2246⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z811,Z4661,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5437,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z5982,Z2440,Z2440⟩,⟨Z3351,(R Z7132 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7751 u28 28),(R u65 Z67 65)⟩,⟨Z1032,(R Z4862 u106 106),Z1032,Z1032⟩,⟨Z1897,(R Z5562 u93 93),Z1897,Z1897⟩,⟨(R u116 Z2697 116),(R Z6334 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3858,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,Z5245,Z1206,Z1206⟩,⟨(R u102 Z2071 102),(R Z5665 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2872 u127 127),(R Z6546 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u75 Z580 75),(R Z4387 u93 93),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u84 Z1435 84),Z5349,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2262,Z5804,Z2262,Z2262⟩,⟨(R u121 Z3060 121),Z6835,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z856 65),Z4771,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1744 102),(R Z5467 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2472,Z6018,Z2472,Z2472⟩,⟨Z3388,(R Z7418 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3692,Z7823,(R u84 Z181 84)⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨(R u102 Z1962 102),(R Z5582 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2735,Z6386,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z396 1),Z3983,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5275 u106 106),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2914,Z6616,Z2914,Z2914⟩⟩,⟨⟨(R u78 Z632 78),Z4433,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5380 u106 106),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2294 u106 106),Z5832,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z895,Z4791,Z895,Z895⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u57 Z2522 57),Z6076,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3472,(R Z7523 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z7644 u28 28),(R u1 Z18 1)⟩,⟨Z943,(R Z4817 u93 93),Z943,Z943⟩,⟨(R Z1842 u52 52),(R Z5515 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2602 116),Z6240,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3763,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1129,Z5213,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5619,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2803 126),Z6448,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z469,Z4236,Z469,Z469⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2226,(R Z5765 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z6674,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4572 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z5423 u93 93),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨Z2405,Z5869,Z2405,Z2405⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,Z7714,(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z4835,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1860 116),(R (R Z5544 u93 93) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2649 116),(R Z6304 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3809,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5231 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u38 38),Z5638,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2833 63),Z6508,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4329 u106 106),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1423,(R Z5335 u93 93),Z1423,Z1423⟩,⟨Z2250,(R Z5786 u106 106),Z2250,Z2250⟩,⟨(R u57 Z3022 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4684,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5441,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),(R Z5990 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R Z7759 u28 28),(R u65 Z71 65)⟩,⟨Z1047,(R Z4866 u106 106),Z1047,Z1047⟩,⟨(R u102 Z1902 102),(R Z5567 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6348 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),Z5251,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2081,(R Z5670 u106 106),Z2081,Z2081⟩,⟨(R Z2876 u127 127),(R Z6554 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z588,(R Z4403 u93 93),Z588,Z588⟩,⟨(R u84 Z1440 84),Z5355,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2274,Z5812,Z2274,Z2274⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z871,Z4777,Z871,Z871⟩,⟨(R Z1762 u106 106),(R Z5471 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2497,Z6030,Z2497,Z2497⟩,⟨Z3415,(R (R Z7447 u28 28) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3708,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4896,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5591,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6406,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3999,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5281,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2143 46),Z5695,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u116 Z2923 116),Z6628,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u78 Z684 78),Z4445,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5390,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u46 Z2304 46),Z5839,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3203 126),Z6889,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u84 Z902 84),Z4796,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u67 67),Z5492,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2538 121),Z6086,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3491,(R Z7530 u28 28),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨Z907,(R Z4803 u106 106),Z907,Z907⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u121 Z2548 121),Z6120,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3718,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5194 u93 93),Z1105,Z1105⟩,⟨Z1977,Z5596,Z1977,Z1977⟩,⟨Z2749,Z6420,Z2749,Z2749⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4032,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1271 121),Z5289,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),Z5705,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2945 57),Z6638,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4455,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5398,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2344 u110 110),Z5845,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6895,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7667,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R Z4822 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1848,(R (R Z5522 u93 93) u106 106),Z1848,Z1848⟩,⟨(R Z2635 u52 52),(R Z6256 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3782,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5625,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2813 126),Z6466,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4257 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1339,Z5320,Z1339,Z1339⟩,⟨(R u75 Z2234 75),(R Z5771 u106 106),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u121 Z2961 121),Z6690,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z776,(R Z4583 u106 106),Z776,Z776⟩,⟨(R u1 Z1666 1),(R Z5428 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z5968,Z2423,Z2423⟩,⟨Z3325,Z7023,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7743 u28 28),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4844,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1866,(R (R Z5549 u93 93) u106 106),Z1866,Z1866⟩,⟨Z2657,(R Z6320 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),Z3829,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z5238,Z1191,Z1191⟩,⟨(R u102 Z2058 102),Z5644,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2842 63),Z6520,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z559,Z4357,Z559,Z559⟩,⟨(R u84 Z1428 84),(R Z5342 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2255,Z5794,Z2255,Z2255⟩,⟨(R u57 Z3033 57),(R Z6796 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4712,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z5449,Z1715,Z1715⟩,⟨(R u46 Z2458 46),Z6004,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3376,(R Z7358 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7798,Z141⟩,⟨Z1062,Z4873,Z1062,Z1062⟩,⟨Z1914,(R Z5573 u93 93),Z1914,Z1914⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6360,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3875,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5268 u106 106),Z1222,Z1222⟩,⟨(R u57 Z2099 57),Z5676,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6568 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z618,(R Z4412 u93 93),Z618,Z618⟩,⟨(R u126 Z1541 126),(R Z5373 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2286,Z5820,Z2286,Z2286⟩,⟨Z3107,Z6858,Z3107,Z3107⟩⟩,⟨⟨Z884,Z4782,Z884,Z884⟩,⟨Z1782,Z5478,Z1782,Z1782⟩,⟨(R (R Z2506 u80 80) u110 110),Z6050,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3445,(R Z7464 u80 80),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,(R Z7591 u28 28),(R u1 Z11 1)⟩,⟨Z917,Z4807,Z917,Z917⟩,⟨Z1825,Z5504,Z1825,Z1825⟩,⟨Z2560,(R Z6130 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3726,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z5201,Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z5611 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,Z6428,Z2764,Z2764⟩⟩,⟨⟨Z443,Z4191,Z443,Z443⟩,⟨Z1288,Z5294,Z1288,Z1288⟩,⟨(R Z2213 u11 11),(R Z5756 u106 106),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u121 Z2949 121),Z6652,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4477,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u31 Z1614 31),Z5405,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5853,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 Z3302 126),Z6900,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4828 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1852 116),(R Z5526 u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2642 116),Z6276,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3787,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5223 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5629,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6480,Z2825,Z2825⟩⟩,⟨⟨(R u75 Z525 75),Z4283,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u75 Z1370 75),Z5325,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2243,(R Z5776 u106 106),Z2243,Z2243⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6708,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z782 u14 14),Z4644,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1674 1),Z5434,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2432,Z5976,Z2432,Z2432⟩,⟨Z3335,Z7124,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7748 u28 28),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4859 u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1893 u38 38),(R Z5559 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2694 116),(R Z6328 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3835,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,Z5242,Z1202,Z1202⟩,⟨(R u102 Z2068 102),Z5650,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2855,Z6532,Z2855,Z2855⟩⟩,⟨⟨(R u75 Z574 75),(R Z4371 u93 93),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1432,Z5346,Z1432,Z1432⟩,⟨Z2259,Z5800,Z2259,Z2259⟩,⟨(R u121 Z3048 121),(R Z6829 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4768,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u38 38),(R Z5464 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u46 Z2465 46),Z6012,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3384,Z7384,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3689,Z7812,(R Z164 u20 20)⟩,⟨(R Z1074 u93 93),Z4884,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1954 102),(R Z5578 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6376,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R Z386 u80 80),Z3883,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1226 84),(R Z5272 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2121 121),Z5683,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2911 116),Z6610,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z625,Z4423,Z625,Z625⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5377 u106 106),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2291 u106 106),Z5826,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6865,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u84 Z891 84),Z4787,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1790,Z5484,Z1790,Z1790⟩,⟨(R u57 Z2515 57),(R Z6062 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z4813 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,(R Z5512 u93 93),Z1833,Z1833⟩,⟨(R (R Z2585 u54 54) u58 58),Z6152,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3752,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1126,Z5209,Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z5615 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2770,Z6436,Z2770,Z2770⟩⟩,⟨⟨Z460,(R Z4213 u106 106),Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),Z5300,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u75 Z2222 75),(R Z5762 u106 106),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z2953 121),Z6660,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4568 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z5419 u93 93),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨(R u126 Z3306 126),(R Z6972 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z7705,(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z4832,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1857,(R Z5530 u93 93),Z1857,Z1857⟩,⟨(R u116 Z2646 116),(R Z6294 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3803,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5228 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5634,Z2047,Z2047⟩,⟨Z2829,(R Z6496 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u75 Z538 75),Z4308,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R Z1389 u95 95),(R Z5332 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2247,(R Z5781 u106 106),Z2247,Z2247⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6720,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z814 1),Z4665,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5438,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u127 127),Z5984,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3352,(R Z7133 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7753 u28 28),(R u65 Z68 65)⟩,⟨Z1038,(R Z4863 u106 106),Z1038,Z1038⟩,⟨(R u102 Z1898 102),(R Z5563 u93 93),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u116 Z2698 116),(R Z6336 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3859,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R Z5248 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2072 102),(R Z5666 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2873 u127 127),(R Z6548 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u75 Z581 75),(R Z4391 u93 93),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u84 Z1437 84),Z5350,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2263,Z5807,Z2263,Z2263⟩,⟨(R Z3069 u127 127),(R Z6840 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z859,Z4772,Z859,Z859⟩,⟨(R u102 Z1750 102),(R Z5468 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2485,Z6020,Z2485,Z2485⟩,⟨Z3390,(R Z7437 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z182,Z3696,Z7829,Z182⟩,⟨Z1079,Z4890,Z1079,Z1079⟩,⟨(R u102 Z1963 102),(R Z5584 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2738,Z6392,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z404 1),(R Z3993 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),Z5278,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5689,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z2916 116),Z6618,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z638,Z4435,Z638,Z638⟩,⟨(R u31 Z1559 31),Z5383,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨(R u126 Z3199 126),(R Z6886 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z897,Z4792,Z897,Z897⟩,⟨Z1805,Z5489,Z1805,Z1805⟩,⟨(R u57 Z2524 57),Z6080,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3475,(R Z7524 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R Z7645 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R Z4818 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u52 52),(R Z5516 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2611,Z6244,Z2611,Z2611⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3775,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5620,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6452,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4240,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z5315,Z1328,Z1328⟩,⟨(R u75 Z2228 75),(R Z5766 u106 106),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z2957 121),Z6676,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4575 u106 106),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z5424 u93 93),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u63 Z2407 63),Z5954,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,Z7719,(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z4836,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1861 116),(R (R Z5545 u93 93) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2651,(R Z6308 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z3823,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1177 u95 95),(R Z5232 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2053 u38 38),Z5639,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z2836 63),Z6512,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4331 u106 106),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1424,(R Z5336 u93 93),Z1424,Z1424⟩,⟨Z2251,Z5790,Z2251,Z2251⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6786 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z825 1),Z4687,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5444 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),(R Z5992 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R Z7760 u28 28),Z87⟩,⟨Z1049,Z4869,Z1049,Z1049⟩,⟨(R u102 Z1903 102),(R Z5568 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6350,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,Z5253,Z1217,Z1217⟩,⟨Z2083,Z5672,Z2083,Z2083⟩,⟨(R Z2877 u127 127),(R Z6556 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z592,(R Z4405 u93 93),Z592,Z592⟩,⟨Z1443,Z5356,Z1443,Z1443⟩,⟨Z2275,Z5814,Z2275,Z2275⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6844 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z873,Z4778,Z873,Z873⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R Z2501 u110 110),Z6032,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3417,(R (R Z7448 u28 28) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3712,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4898,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5592,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6408,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4001,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5282,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2147 46),Z5698,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2924,Z6630,Z2924,Z2924⟩⟩,⟨⟨(R u78 Z686 78),Z4447,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u31 Z1565 31),Z5391,(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨Z2310,Z5840,Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6890,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u84 Z903 84),Z4797,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u67 67),Z5494,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3498,Z7546,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨Z909,Z4804,Z909,Z909⟩,⟨Z1820,Z5500,Z1820,Z1820⟩,⟨(R u121 Z2550 121),Z6124,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z5195,Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R Z5608 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z6422,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),Z4035,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5753 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z6640,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4459,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5399,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R Z2345 u110 110),Z5847,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6896,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,Z7669,(R u65 Z29 65)⟩,⟨Z958,(R Z4823 u93 93),Z958,Z958⟩,⟨Z1849,(R Z5523 u93 93),Z1849,Z1849⟩,⟨(R Z2637 u52 52),Z6264,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3783,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5219,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u71 Z2019 71),Z5626,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6468,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4259 u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,Z5321,Z1340,Z1340⟩,⟨(R u75 Z2235 75),(R Z5772 u106 106),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u121 Z2962 121),Z6692,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z777,Z4611,Z777,Z777⟩,⟨(R u1 Z1668 1),(R Z5429 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2428,(R Z5970 u80 80),Z2428,Z2428⟩,⟨Z3326,(R Z7085 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7744 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z4845,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R Z5551 u93 93),Z1871,Z1871⟩,⟨Z2658,(R Z6322 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z3830,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,Z5239,Z1196,Z1196⟩,⟨(R u102 Z2059 102),Z5645,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2843 63),Z6522,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z561,Z4363,Z561,Z561⟩,⟨(R u84 Z1429 84),Z5343,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,Z5796,Z2256,Z2256⟩,⟨(R u57 Z3034 57),Z6802,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5450,Z1720,Z1720⟩,⟨Z2459,Z6006,Z2459,Z2459⟩,⟨Z3378,Z7373,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3665,Z7799,Z159⟩,⟨(R Z1070 u93 93),Z4874,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1923,(R Z5574 u93 93),Z1923,Z1923⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6362 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R Z5269 u106 106),Z1223,Z1223⟩,⟨(R u57 Z2100 57),Z5677,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6602,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4415 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5374 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2287,Z5821,Z2287,Z2287⟩,⟨(R u116 Z3114 116),Z6859,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z885 u20 20),Z4784,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3446,(R Z7468 u80 80),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z7592 u28 28),(R u1 Z12 1)⟩,⟨Z932,Z4809,Z932,Z932⟩,⟨Z1827,Z5506,Z1827,Z1827⟩,⟨Z2570,(R Z6132 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3727,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,Z5202,Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R Z5612 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2766,Z6430,Z2766,Z2766⟩⟩,⟨⟨Z450,(R Z4197 u93 93),Z450,Z450⟩,⟨Z1296,Z5295,Z1296,Z1296⟩,⟨(R Z2214 u11 11),(R Z5757 u106 106),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u121 Z2950 121),Z6654,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4479,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5409,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5854,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3303 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R Z7692 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z4829,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1853,(R Z5527 u93 93),Z1853,Z1853⟩,⟨(R u116 Z2643 116),Z6280,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5225 u93 93) u106 106),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2024,Z5630,Z2024,Z2024⟩,⟨Z2826,Z6484,Z2826,Z2826⟩⟩,⟨⟨(R u75 Z526 75),Z4291,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u75 Z1375 75),(R Z5327 u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2244,(R Z5777 u106 106),Z2244,Z2244⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6713,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z783,Z4649,Z783,Z783⟩,⟨(R u65 Z1689 65),Z5435,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,Z5978,Z2434,Z2434⟩,⟨Z3337,(R Z7129 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7749 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z4860 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u38 38),(R Z5560 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2695 116),(R Z6330 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3837,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z5243,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2069 102),(R Z5663 u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2863,(R Z6538 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u75 Z575 75),(R Z4375 u93 93),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1433,Z5347,Z1433,Z1433⟩,⟨Z2260,Z5802,Z2260,Z2260⟩,⟨(R u121 Z3058 121),Z6831,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4769,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1737 u38 38),(R Z5465 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u46 Z2467 46),Z6014,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3385,(R (R Z7401 u28 28) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3690,Z7814,(R Z165 u20 20)⟩,⟨(R Z1075 u93 93),Z4885,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1957 102),(R Z5579 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 Z2713 116),Z6380,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨Z1228,(R Z5273 u106 106),Z1228,Z1228⟩,⟨(R u121 Z2123 121),Z5684,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2912,Z6612,Z2912,Z2912⟩⟩,⟨⟨(R u78 Z626 78),(R Z4429 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u31 Z1554 31),(R Z5378 u106 106),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2292 u106 106),Z5828,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6874,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u84 Z892 84),(R Z4789 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,Z5485,Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z6070,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,Z7612,(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R Z4814 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1836,(R Z5513 u93 93),Z1836,Z1836⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6160,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z3754,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5617,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2771,Z6440,Z2771,Z2771⟩⟩,⟨⟨(R Z462 u14 14),(R Z4215 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5304,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u75 Z2224 75),(R Z5763 u106 106),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4569 u106 106),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1654 u95 95),(R (R Z5421 u93 93) u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2402,Z5864,Z2402,Z2402⟩,⟨(R Z3315 u127 127),(R Z6982 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7708,(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4833,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1858 116),(R (R Z5542 u93 93) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2647 116),(R Z6298 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3805,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5229 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5635,Z2048,Z2048⟩,⟨(R u63 Z2830 63),Z6502,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4317,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1421,(R Z5333 u93 93),Z1421,Z1421⟩,⟨Z2248,(R Z5783 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3020 57),(R Z6738 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4675,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5439,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,Z5986,Z2449,Z2449⟩,⟨Z3353,(R Z7136 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R Z7754 u28 28),(R u65 Z69 65)⟩,⟨Z1044,(R Z4864 u106 106),Z1044,Z1044⟩,⟨(R u102 Z1899 102),(R Z5564 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6338 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3860,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5249,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2073,(R Z5668 u106 106),Z2073,Z2073⟩,⟨Z2874,(R Z6550 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u75 Z582 75),(R Z4392 u93 93),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R u84 Z1438 84),(R Z5353 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2264,Z5808,Z2264,Z2264⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z864,(R Z4774 u106 106),Z864,Z864⟩,⟨(R u102 Z1751 102),(R Z5469 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2486,Z6026,Z2486,Z2486⟩,⟨Z3412,(R (R Z7445 u28 28) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3699,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,Z4891,Z1082,Z1082⟩,⟨(R u102 Z1966 102),(R Z5588 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3995 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),Z5279,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),Z5690,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2920,Z6620,Z2920,Z2920⟩⟩,⟨⟨(R Z651 u93 93),Z4437,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5385,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u46 Z2297 46),Z5835,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3200 126),Z6887,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z899,Z4793,Z899,Z899⟩,⟨Z1808,Z5490,Z1808,Z1808⟩,⟨(R u57 Z2525 57),Z6082,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3488,(R Z7526 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7647 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z4819 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,(R Z5517 u93 93),Z1845,Z1845⟩,⟨Z2613,Z6248,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z3776,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1135 7),Z5215,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5621,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2807 126),(R Z6454 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4244,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1336,(R Z5317 u106 106),Z1336,Z1336⟩,⟨(R u75 Z2230 75),(R Z5768 u106 106),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u121 Z2958 121),Z6678,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z764,(R Z4577 u106 106),Z764,Z764⟩,⟨(R Z1658 u80 80),(R Z5425 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u63 Z2413 63),Z5956,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3321,(R Z6997 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,Z7729,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4839 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1862,(R (R Z5546 u93 93) u106 106),Z1862,Z1862⟩,⟨Z2652,(R (R Z6310 u28 28) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z325 71),Z3826,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5233 u93 93),Z1182,Z1182⟩,⟨(R Z2054 u38 38),Z5640,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2837,Z6514,Z2837,Z2837⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4341,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u84 Z1425 84),(R Z5337 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2252,Z5791,Z2252,Z2252⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6788 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z827 1),Z4695,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u127 127),Z5998,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3372,(R Z7354 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,Z4870,Z1050,Z1050⟩,⟨(R u102 Z1905 102),(R Z5569 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2703 116),Z6352,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3864,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),Z5254,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),Z5673,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,(R Z6558 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z598 u80 80),(R Z4407 u93 93),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u31 Z1461 31),Z5358,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2277,Z5817,Z2277,Z2277⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z881,Z4779,Z881,Z881⟩,⟨Z1767,Z5475,Z1767,Z1767⟩,⟨(R (R Z2502 u80 80) u110 110),Z6040,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3437,(R (R Z7449 u28 28) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3713,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4899,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5593,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2745 u61 61),(R Z6410 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4003,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2149 46),Z5699,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2928,Z6632,Z2928,Z2928⟩⟩,⟨⟨(R u78 Z695 78),Z4449,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5394,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨(R u126 Z3206 126),(R Z6891 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u84 Z904 84),(R Z4799 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u67 67),Z5495,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,Z7548,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41497 ok41497)
