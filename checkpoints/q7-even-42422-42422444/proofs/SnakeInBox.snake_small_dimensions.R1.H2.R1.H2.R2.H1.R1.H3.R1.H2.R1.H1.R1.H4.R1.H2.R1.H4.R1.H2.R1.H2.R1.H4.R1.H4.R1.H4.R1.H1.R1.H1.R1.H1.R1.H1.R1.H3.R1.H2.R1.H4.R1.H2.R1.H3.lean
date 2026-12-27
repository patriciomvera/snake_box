import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s28474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641784378) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 864793388808405050) (lf 15101075617) (lf 15101075617)) (node (lf 7315431437) (lf 6125012663782550487052) (lf 7315431437) (lf 7315431437)) (lf 140204310257855)) (node (node (lf 774698310208405636) (lf 1144037459715145824) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 123151745466440) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 972858889278619668) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 14295408787) (lf 1144000075715624988) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 5460866824533992112136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 828759099197227040) (lf 69825364451407) (lf 69825364451407)) (lf 3539285)) (node (node (lf 10478164982626875768844) (lf 105557948629044) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926223028256) (lf 8191102041038283653128) (lf 175926223028256) (lf 175926223028256)) (node (lf 1958095) (lf 7969885249331675054128) (lf 1958095) (lf 1958095)) (lf 9060532235))) (node (node (node (lf 1597575) (lf 105562445103168) (lf 1597575) (lf 1597575)) (node (lf 3691307043) (lf 9371900854828492554298) (lf 3691307043) (lf 3691307043)) (node (lf 14027448523) (lf 828753600296828940) (lf 14027448523) (lf 14027448523)) (lf 3547567)) (node (node (lf 1302663) (lf 954848888547082268) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 116556286312532) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565960) (lf 8191075027137100775446) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3359031)) (node (node (lf 12416376981) (lf 8264979109117012951084) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 6493920521460625080328) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144036915530023070) (lf 8191246169420499304480) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342687)) (node (node (lf 8117414157133615939724) (lf 116555078336564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 891813890416492552) (lf 5033746499) (lf 5033746499)) (node (lf 1007699) (lf 936857586492899398) (lf 1007699) (lf 1007699)) (lf 85771236081692))) (node (node (node (lf 1122437) (lf 139647037456456) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 954868679756546112) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206735) (lf 972854491232108556) (lf 15101206735) (lf 15101206735)) (lf 3293455)) (node (node (lf 5436219409) (lf 7822257242551085383708) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 139646433280086) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 7969930271034297679894) (lf 122610245001371) (lf 122610245001371)) (lf 3408193)) (node (node (lf 14564139145) (lf 8265096202707324796972) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 7969669054559328321544) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 891803990382641190) (lf 123710025179297) (lf 123710025179297)) (lf 3359091)) (node (node (lf 12819112095) (lf 139646433280052) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 999873890375729160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147479) (lf 909835981346619460) (lf 8121147479) (lf 8121147479)) (lf 9060286516))) (node (node (node (lf 79174032212100) (lf 9328967766) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786292748) (lf 981890278728876096) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 7674566191972782178324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326235)) (node (node (lf 10134659219) (lf 954848888681562140) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 792710508083281932) (lf 34638307581975) (lf 34638307581975)) (node (lf 761885) (lf 101165405077530) (lf 761885) (lf 761885)) (lf 3195211)) (node (node (lf 120409073868947) (lf 100060390408244) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 7010483398720960593928) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400238163494748198) (lf 7674737340853250474026) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441021)) (node (node (lf 10625756967207516225552) (lf 1144014369366540342) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 5903624713299868942348) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007675) (lf 8781587036667273412678) (lf 1007675) (lf 1007675)) (lf 837769590141796363)))) (node (node (node (node (lf 286731) (lf 1008908577555300359) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 9371810782835944980538) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285399777292) (lf 7305604284502109274124) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 140204243140798)) (node (node (lf 253969) (lf 139646433280011) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1008926169741606984) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 8191246162823429537812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3309867)) (node (node (lf 954848892909928580) (lf 954857684640104492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 6272523563778688778248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 855785095008075808) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490135)) (node (node (lf 121506840682651) (lf 1008911876090232884) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 7453250292487068925960) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114718415) (lf 8781650074967428808752) (lf 17114718415) (lf 17114718415)) (lf 819740903148535836))) (node (node (node (lf 1335443) (lf 105562176946240) (lf 1335443) (lf 1335443)) (node (lf 6912663591) (lf 102262635151418) (lf 6912663591) (lf 6912663591)) (node (lf 13893198023) (lf 8191102043237306908684) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 1695903) (lf 85768752496668) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 1008922872817385556) (lf 4362477613) (lf 4362477613)) (node (lf 52233044189211) (lf 8191102048734865047574) (lf 52233044189211) (lf 52233044189211)) (lf 3359035)) (node (node (lf 14563942551) (lf 7822284272944942678060) (lf 14563942551) (lf 14563942551)) (node (lf 855787295844221098) (lf 7674512142180183867400) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 828755801064947750) (lf 53332689952801) (lf 53332689952801)) (lf 3490145)) (node (node (lf 2214846491) (lf 123151745466420) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1071957875511640072) (lf 14161600707) (lf 14161600707)) (node (lf 679987) (lf 972888582535184458) (lf 679987) (lf 679987)) (lf 837764092583575563))) (node (node (node (lf 1105927) (lf 1008922874092453972) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 105561169920064) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 8191029990041315360788) (lf 5839167571) (lf 5839167571)) (lf 3227925)) (node (node (lf 14026940557) (lf 837755299443458076) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 9371954915616207143002) (lf 3959840787) (lf 3959840787)) (node (lf 990912328639266970) (lf 7010483408616565243930) (lf 990912328639266970) (lf 990912328639266970)) (lf 3547567)) (node (node (lf 972878684649324680) (lf 94564845797420) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956087) (lf 828747002958528520) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890896033) (lf 7674737338654227218470) (lf 123709890896033) (lf 123709890896033)) (lf 3375481)) (node (node (lf 14966579355) (lf 8043618185729653817398) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 8191246156226359771144) (lf 113263053914246) (lf 113263053914246)) (node (lf 8523800631) (lf 1071965570347876420) (lf 8523800631) (lf 8523800631)) (lf 5771788299))) (node (node (node (lf 352267) (lf 139647037456470) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 1008911877701107776) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530389) (lf 747678906567671828) (lf 119311307530389) (lf 119311307530389)) (lf 3473693)) (node (node (lf 10403111059) (lf 981870486714236956) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 999876090942701580) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 8191210137324945391642) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 8043618171440365453450) (lf 1008906378532012084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866551) (lf 7674566185375712411656) (lf 140200551866551) (lf 140200551866551)) (node (lf 1949866) (lf 101166881472560) (lf 1949866) (lf 1949866)) (lf 3359103)) (node (node (lf 123705863954589) (lf 100063611895862) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 828743704692031500) (lf 1663051) (lf 1663051)) (lf 893021) (lf 954863182198259723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641915450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1008908577555415098) (lf 1400995) (lf 1400995)) (node (lf 6376005711) (lf 8781343810401557757964) (lf 6376005711) (lf 6376005711)) (lf 3195139)) (node (node (lf 647215) (lf 774704902646890524) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 123152148201544) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 5903651740395191353366) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 10256777031044682629126) (lf 94566053478444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 7305541231908302716936) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 972878685319921696) (lf 140202833862863) (lf 140202833862863)) (lf 3359067)) (node (node (lf 121506572230797) (lf 5771952180) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 792708305771692040) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040730801) (lf 936853188446388286) (lf 16040730801) (lf 16040730801)) (lf 85770967253020))) (node (node (node (lf 872488965) (lf 116557292929096) (lf 872488965) (lf 872488965)) (node (lf 100066766635142) (lf 981886981401952314) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714439) (lf 855785093665898508) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 1140957193) (lf 7084369465202851627036) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1008926169741606998) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357895706) (lf 999900282413105174) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506491)) (node (node (lf 10805747849) (lf 954857684640268332) (lf 10805747849) (lf 10805747849)) (node (lf 855786745484361882) (lf 5682272789415183171592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 891813892429758502) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424615)) (node (node (lf 2080595991) (lf 1008926169741606964) (lf 2080595991) (lf 2080595991)) (node (lf 5704851525) (lf 7674701293364533772296) (lf 5704851525) (lf 5704851525)) (node (lf 1728691) (lf 1071975470918910040) (lf 1728691) (lf 1728691)) (lf 94564845453323))) (node (node (node (lf 581639) (lf 116556286296075) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 954868680964603968) (lf 12550758563) (lf 12550758563)) (node (lf 14295916739) (lf 7305604288900155785236) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 11879587985) (lf 864776898415689756) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1144037459111116896) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 7969714100451206758426) (lf 6241869909) (lf 6241869909)) (lf 3227975)) (node (node (lf 50031738724379) (lf 981879284820557868) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 7674539163777948139528) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1013431976714698912) (lf 7969930279830390702118) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473785)) (node (node (lf 8191210140627843104918) (lf 864791188845625398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 7969930263337716285448) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114783927) (lf 999913472794427460) (lf 17114783927) (lf 17114783927)) (lf 123151745187851))) (node (node (node (lf 1400971) (lf 119855828107354) (lf 1400971) (lf 1400971)) (node (lf 12685025453) (lf 1144019866925072448) (lf 12685025453) (lf 12685025453)) (node (lf 118761551708308) (lf 792714902841458708) (lf 118761551708308) (lf 118761551708308)) (lf 3211553)) (node (node (lf 14161240211) (lf 1144000075715493916) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 101166210834470) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 7674737332057157451802) (lf 1826911) (lf 1826911)) (lf 3260753)) (node (node (lf 18143888236557) (lf 102259413696564) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 6494001586253917896712) (lf 140200551833759) (lf 140200551833759)) (node (lf 892973) (lf 999900284157935664) (lf 892973) (lf 892973)) (lf 3506559)) (node (node (lf 10805813393) (lf 1008906378935009334) (lf 10805813393) (lf 10805813393)) (node (lf 14698504387) (lf 7453151215494289850380) (lf 14698504387) (lf 14698504387)) (lf 2089087) (lf 1008906381149601846)))) (node (node (node (node (lf 1335429) (lf 1144016568389681163) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 954865381355978810) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 7305631306099873546252) (lf 7449731147) (lf 7449731147)) (lf 3285391)) (node (node (lf 1302673) (lf 819740897712701468) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 139646433280072) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 828750302432985110) (lf 53332287332425) (lf 53332287332425)) (lf 3424565)) (node (node (lf 12282224791) (lf 819749698234925100) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 5534689829625983565832) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 972865486348386336) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139)) (node (node (lf 121506572181645) (lf 8053653556) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194036617376) (lf 7969786148149640167432) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1007735) (lf 114361557975108) (lf 1007735) (lf 1007735)) (lf 85770967498780))) (node (node (node (lf 4630618117) (lf 123154362794056) (lf 4630618117) (lf 4630618117)) (node (lf 19864616998) (lf 9371954898024021098554) (lf 19864616998) (lf 19864616998)) (node (lf 53331750412361) (lf 999900281742016524) (lf 53331750412361) (lf 53331750412361)) (lf 3162383)) (node (node (lf 3288473609) (lf 819740902141902876) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 123152148201558) (lf 12953460881) (lf 12953460881)) (node (lf 121510733439179) (lf 1071939182068793366) (lf 121510733439179) (lf 121510733439179)) (lf 3277119)) (node (node (lf 14564139157) (lf 94566053642284) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 828744803935240200) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 999900283486847014) (lf 123710025212121) (lf 123710025212121)) (lf 3285391)) (node (node (lf 6375596055) (lf 123152148201524) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 891787497708224520) (lf 47833655337027) (lf 47833655337027)) (node (lf 958517) (lf 7674737351848366751806) (lf 958517) (lf 958517)) (lf 102263641554996))) (node (node (node (lf 1630343) (lf 123154362794070) (lf 1630343) (lf 1630343)) (node (lf 59926672416811) (lf 1008911876090413120) (lf 59926672416811) (lf 59926672416811)) (node (lf 981901281160872082) (lf 6125039689778361270292) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195163)) (node (node (lf 1204243) (lf 981870486714122268) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 891787501265010696) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 794717) (lf 8781397861293667696666) (lf 794717) (lf 794717)) (lf 3408201)) (node (node (lf 102815008792731) (lf 94566053888044) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 6125039683181291503624) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808365639) (lf 7969786166841337839658) (lf 61029808365639) (lf 61029808365639)) (lf 3219847)) (node (node (lf 53330676293649) (lf 100061330079798) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964745) (lf 8781623031379431981064) (lf 48933166964745) (lf 48933166964745)) (node (lf 1693419988264583256) (lf 7674755370644922777670) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9060679732))) (node (node (node (lf 80999653353768227677749252) (lf 123152148201483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 116555078336584) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775720983) (lf 891813891221798932) (lf 52232775720983) (lf 52232775720983)) (lf 3326241)) (node (node (lf 46732801122309) (lf 1008892085283848220) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 114357464334404) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 747685503637438496) (lf 69825498701911) (lf 69825498701911)) (lf 3391829)) (node (node (lf 85837127537679366701088780) (lf 1008908577555300404) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9371806279240076607646) (lf 7305658325498614562824) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1648378493358686254) (lf 936845484885573680) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 105562176487435)) (node (node (lf 123705863938193) (lf 1144014369366786102) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730061) (lf 8781316788803793485836) (lf 5033730061) (lf 5033730061)) (lf 14093884496544902398014) (lf 100063611633675))))) (node (node (node (node (node (lf 155653) (lf 102260353220619) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 8043645209526441345082) (lf 123708011454609) (lf 123708011454609)) (node (lf 12249124504285802479684) (lf 6272586616372495335436) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 140203773386943)) (node (node (lf 774704907479523466) (lf 9060679782) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449485359) (lf 6845808712) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 999880487445495828) (lf 52232641372183) (lf 52232641372183)) (lf 3457321)) (node (node (lf 10537312389) (lf 1144000075715772444) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 5534653800828964536328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 792721499911225376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359063)) (node (node (lf 88521223397525) (lf 954868679756480564) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 6494019600652427411464) (lf 175926222913568) (lf 175926222913568)) (node (lf 1958063) (lf 8191246178216592326704) (lf 1958063) (lf 1958063)) (lf 774704900767711243))) (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 6912532515) (lf 981886979388653626) (lf 6912532515) (lf 6912532515)) (node (lf 14027448519) (lf 747674508521160716) (lf 14027448519) (lf 14027448519)) (lf 3383707)) (node (node (lf 1433735) (lf 85767678754844) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 8265123246295321624660) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 828753600967917590) (lf 15101272277) (lf 15101272277)) (lf 3408183)) (node (node (lf 14563860629) (lf 837764096744439852) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276715) (lf 828743704423596040) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 8781541979780278698016) (lf 1843297) (lf 1843297)) (lf 3375457)) (node (node (lf 8117414155484147122316) (lf 116556286296116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570617411) (lf 936849886690279432) (lf 5570617411) (lf 5570617411)) (node (lf 1007667) (lf 972886383511928902) (lf 1007667) (lf 1007667)) (lf 1144000076319801372))) (node (node (node (lf 10000375941) (lf 116557292945492) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 105558888218688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206673) (lf 7674737324360576057356) (lf 15101206673) (lf 15101206673)) (lf 3326223)) (node (node (lf 9731940489) (lf 837755298369716252) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 139646433427542) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 8191327228716233981974) (lf 120410684874907) (lf 120410684874907)) (lf 3440961)) (node (node (lf 828750302433935496) (lf 954857687056285740) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356244535) (lf 8191029983444245594120) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 936839987327434790) (lf 123710025113761) (lf 123710025113761)) (lf 3391859)) (node (node (lf 14966595743) (lf 139646433427508) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 1071931485487398920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147447) (lf 936857579513495620) (lf 8121147447) (lf 8121147447)) (lf 116557292929076))) (node (node (node (lf 1138699) (lf 9060679766) (lf 1138699) (lf 1138699)) (node (lf 1351139264859291660) (lf 981890279936835648) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102762974726246480931749908) (lf 7969714097152671875092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3375389)) (node (node (lf 10403094675) (lf 8265096193911231774748) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 101164466003980) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 999900282681540634) (lf 15101305051) (lf 15101305051)) (lf 3342667)) (node (node (lf 6862900449933387776138) (lf 954863182198259764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 720650711733633032) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400242012120989734) (lf 8781541985277836836906) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473789)) (node (node (lf 10625756967207516209168) (lf 8265096208204882935862) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12101460473106039095364) (lf 6124985642184786214924) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1007725) (lf 8191327255104513048646) (lf 1007725) (lf 1007725)) (lf 864791188308672523)))) (node (node (node (node (lf 548875) (lf 1008908580172857402) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 954865381221662778) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 140203706269886)) (node (node (lf 385041) (lf 139647037456504) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 119853613269064) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 7674755343157132083220) (lf 1777753) (lf 1777753)) (lf 3326251)) (node (node (lf 1237015) (lf 94563771777068) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 6493884492663606050824) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 101165807730720) (lf 123710025195727) (lf 123710025195727)) (lf 3178841)) (node (node (lf 86322065875085) (lf 105559961894964) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 7674611221371986198536) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114718383) (lf 104465953226814) (lf 17114718383) (lf 17114718383)) (lf 819740897712504843))) (node (node (node (lf 1597587) (lf 105561169854475) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1144016568389910586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 792710504794947596) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 1695919) (lf 85769960456220) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 9371954912317672259668) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 7969786155846221561878) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 12416376969) (lf 864785692227010604) (lf 12416376969) (lf 12416376969)) (node (lf 855787295844221082) (lf 7969660047360073564168) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555735073) (lf 828759099599880230) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 2214846487) (lf 6845808692) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 855758700554993672) (lf 14161633475) (lf 14161633475)) (node (lf 111830139851395718072385586) (lf 972891881070067792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 864785690750451723))) (node (node (node (lf 73735) (lf 116557293076564) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 1144019866924679232) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 6125012668180596998164) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 10805715081) (lf 837755300651417628) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 119854821326938) (lf 12550856883) (lf 12550856883)) (node (lf 999919527894007962) (lf 720660607338283034) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195205)) (node (node (lf 972878685320429704) (lf 94566053756972) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 69823350956079) (lf 693629113969360904) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709622460577) (lf 7969885243834116915238) (lf 123709622460577) (lf 123709622460577)) (lf 3408249)) (node (node (lf 12819095703) (lf 8264979114614571089974) (lf 12819095703) (lf 12819095703)) (node (lf 13356253318) (lf 8781541966586139164680) (lf 13356253318) (lf 13356253318)) (node (lf 7986798679) (lf 936859778536783940) (lf 7986798679) (lf 7986798679)) (lf 119855827861556))) (node (node (node (lf 614411) (lf 139646433148939) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9371954901322555981888) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 7305658332095684329492) (lf 121510599237781) (lf 121510599237781)) (lf 3490077)) (node (node (lf 12013723795) (lf 1008892084881113116) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 765696607303057434) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 891797393312874522) (lf 15101304989) (lf 15101304989)) (lf 3490125)) (node (node (lf 8043618172539877081226) (lf 100062403674164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 7969714090555602108424) (lf 140200551866543) (lf 140200551866543)) (node (lf 15973564586) (lf 891813893100847152) (lf 15973564586) (lf 15973564586)) (lf 3383707)) (node (node (lf 12953329823) (lf 8265123229802647207990) (lf 12953329823) (lf 12953329823)) (node (lf 12175256455500754599946) (lf 7010429357724455305228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1711434936395595868) (lf 100064618528822)))) (node (node (node (node (lf 1106053) (lf 102261426962443) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 102261427077178) (lf 1466531) (lf 1466531)) (node (lf 7449747535) (lf 6125039685380314759180) (lf 7449747535) (lf 7449747535)) (lf 3219847)) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 123153356161096) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 7010456384819777716246) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 10256777044239291965446) (lf 1144008871808237612) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909034) (lf 7453115184498247565320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 7969849211738563002400) (lf 140202833862815) (lf 140202833862815)) (lf 3391835)) (node (node (lf 103914654638221) (lf 119852807815220) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118384) (lf 7305703361494888349704) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1712305) (lf 972881985465417790) (lf 1712305) (lf 1712305)) (lf 954848891969896476))) (node (node (node (lf 1409359877) (lf 9060401224) (lf 1409359877) (lf 1409359877)) (node (lf 100067236438150) (lf 9371927876426256826426) (lf 100067236438150) (lf 100067236438150)) (node (lf 16040845519) (lf 101164465553420) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 2214731789) (lf 819740898920677404) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 119853613269078) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584816600607743361050) (lf 891795194289618966) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522875)) (node (node (lf 12416458901) (lf 94563771940908) (lf 12416458901) (lf 12416458901)) (node (lf 12953559227) (lf 5903633718300100444168) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600452128) (lf 909828290939273254) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457383)) (node (node (lf 4228112411) (lf 119853613269044) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692805) (lf 7969849198544423469064) (lf 46734143692805) (lf 46734143692805)) (node (lf 16510501042) (lf 891817184522174526) (lf 16510501042) (lf 16510501042)) (lf 94566053412875))) (node (node (node (lf 1122439) (lf 116557561659476) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 954868682172563520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 7674539170375017906196) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 14027071633) (lf 9371810766343270563868) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 139646433427558) (lf 12550824083) (lf 12550824083)) (node (lf 761947) (lf 8191075029336124031002) (lf 761947) (lf 761947)) (lf 3260743)) (node (node (lf 85231410240267290920763402) (lf 9371927868729675431980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 7969687068957837836296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1013431976446263456) (lf 8191327237512327004198) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506553)) (node (node (lf 1318945) (lf 7822284278442500816950) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8191291192222633558024) (lf 40136939708425) (lf 40136939708425)) (node (lf 17047675062) (lf 1071971067906097220) (lf 17047675062) (lf 17047675062)) (lf 123154631229492))) (node (node (node (lf 1663115) (lf 119854821228555) (lf 1663115) (lf 1663115)) (node (lf 11879686285) (lf 116554004594760) (lf 11879686285) (lf 11879686285)) (node (lf 120960574963860) (lf 7305703368091958116372) (lf 120960574963860) (lf 120960574963860)) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 8265123215508996046876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 972868787232243750) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 8191246166121964421146) (lf 53332690034775) (lf 53332690034775)) (lf 3293521)) (node (node (lf 51129505521691) (lf 954865381221548084) (lf 51129505521691) (lf 51129505521691)) (node (lf 7084410014100092207262) (lf 828753600028393480) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1957999) (lf 1071957878195994672) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 12953329821) (lf 1008906380142968886) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 7674512144379207122956) (lf 981897982089117834) (lf 981897982089117834)) (lf 69826438225983) (lf 100064618659894)))) (node (node (node (node (lf 1597573) (lf 105562176553024) (lf 1597573) (lf 1597573)) (node (lf 1417379) (lf 8043735281518988918842) (lf 1417379) (lf 1417379)) (node (lf 6375989319) (lf 7674566187574735667212) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 1433745) (lf 837755296490618908) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 139646433427528) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 7010483406417541988374) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 819742003734659206) (lf 837764093523214380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 5682263782215928414216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621479582) (lf 1071944679626932256) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3539291)) (node (node (lf 6936696433977169445004) (lf 139646433034292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869298094524989600) (lf 8781442887394336833544) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 974947) (lf 118759604551748) (lf 974947) (lf 974947)) (lf 85768752300043))) (node (node (node (lf 4630683653) (lf 9060532296) (lf 4630683653) (lf 4630683653)) (node (lf 19864535048) (lf 102262635282490) (lf 19864535048) (lf 19864535048)) (node (lf 6510223433) (lf 7305766414088694906892) (lf 6510223433) (lf 6510223433)) (lf 3211535)) (node (node (lf 5435957257) (lf 9371765730346996776988) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 123153356161110) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510733373595) (lf 7674737329858134196246) (lf 121510733373595) (lf 121510733373595)) (lf 3309887)) (node (node (lf 12416458889) (lf 1144008871808401452) (lf 12416458889) (lf 12416458889)) (node (lf 12953559197) (lf 675614715459846152) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212113) (lf 1071957877524906022) (lf 123710025212113) (lf 123710025212113)) (lf 3309935)) (node (node (lf 6375858207) (lf 123153356161076) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 909801896486141960) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023543) (lf 7969885257028256448574) (lf 2023543) (lf 2023543)) (lf 102258474123275))) (node (node (node (lf 1122313) (lf 123154631229526) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 105561170034752) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 828750302298767380) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 1543675923) (lf 1008892084880998428) (lf 1543675923) (lf 1543675923)) (node (lf 169332575739924) (lf 720652914045222924) (lf 169332575739924) (lf 169332575739924)) (node (lf 6510321693) (lf 828759098794573850) (lf 6510321693) (lf 6510321693)) (lf 3424585)) (node (node (lf 120407194837147) (lf 1144008871808647212) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117051) (lf 6272613635771236352008) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808365607) (lf 972878685991010346) (lf 61029808365607) (lf 61029808365607)) (lf 3375485)) (node (node (lf 10625612834976808796176) (lf 981884780365283382) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 8781650052977196253192) (lf 48933703852101) (lf 48933703852101)) (node (lf 206716307144792) (lf 8191264204709729747014) (lf 206716307144792) (lf 206716307144792)) (lf 8053489675))) (node (node (node (lf 95118293082253) (lf 123154362990688) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 116556286296136) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 936849887495585812) (lf 48934106488855) (lf 48934106488855)) (lf 3211559)) (node (node (lf 10182836931262867980292) (lf 1008892086491807772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 972886379418288198) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 7305658338692754096160) (lf 69825498701903) (lf 69825498701903)) (lf 3424597)) (node (node (lf 10478164982626875818004) (lf 102261426962484) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 7453232278088559411208) (lf 1581121) (lf 1581121)) (node (lf 13503584176538181550126) (lf 972874282441408560) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 116557292929035)) (node (node (lf 123708011454621) (lf 1144014369366933558) (lf 123708011454621) (lf 123708011454621)) (node (lf 7315529797) (lf 5682272791614206427148) (lf 7315529797) (lf 7315529797)) (lf 14093884496544365527102) (lf 864793387331960843))))) (node (node (node (node (node (lf 548869) (lf 981886982408585274) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 8265006138411358617658) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12249052440094292082700) (lf 828747003226963980) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 140204243271902)) (node (node (lf 774704907278172292) (lf 8053899275) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 8053768264) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 7674737328758622568468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162411)) (node (node (lf 14295474325) (lf 819749693805723692) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 5682227753418909384712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664121374) (lf 7305703374689027883040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408215)) (node (node (lf 88521223397517) (lf 105558888153140) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421881) (lf 765686708007419912) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114718415) (lf 7969930285327948841008) (lf 17114718415) (lf 17114718415)) (lf 85770967089180))) (node (node (node (lf 1335435) (lf 105562176798784) (lf 1335435) (lf 1335435)) (node (lf 3691372583) (lf 1008908577555529786) (lf 3691372583) (lf 3691372583)) (node (lf 14966989007) (lf 7305658327697637818380) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 1695879) (lf 981870486713958428) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 981901275053113428) (lf 1450033) (lf 1450033)) (node (lf 15034163412) (lf 7305658333195195957270) (lf 15034163412) (lf 15034163412)) (lf 3424567)) (node (node (lf 10805764233) (lf 9371783753541599313964) (lf 10805764233) (lf 10805764233)) (node (lf 105015911211163) (lf 666607516205088776) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 7969930276531855818784) (lf 53332690018385) (lf 53332690018385)) (lf 3408225)) (node (node (lf 8117414157133615890572) (lf 1144030862041055284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6644359235) (lf 972878683709308936) (lf 6644359235) (lf 6644359235)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091)) (lf 94561490010123))) (node (node (node (lf 1155205) (lf 116557561380948) (lf 1155205) (lf 1155205)) (node (lf 10994466657705893576714) (lf 981890277923422272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329751184) (lf 8191246158425383026700) (lf 123159329751184) (lf 123159329751184)) (lf 3178773)) (node (node (lf 10805715085) (lf 8043618171436002656284) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1008926170144309338) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253867210) (lf 6125039693076896153626) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506497)) (node (node (lf 972865490509791368) (lf 9371900847131911159852) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356244527) (lf 8781325793804024987656) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890961617) (lf 972868784883269670) (lf 123709890961617) (lf 123709890961617)) (lf 3424627)) (node (node (lf 10671579287) (lf 837769591081353270) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 7674737322161552801800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800679) (lf 972886377069330500) (lf 8523800679) (lf 8523800679)) (lf 116553870114827))) (node (node (node (lf 106507) (lf 8053768203) (lf 106507) (lf 106507)) (node (lf 1351139265060642828) (lf 9371927879724791709760) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 102762974726248130400518164) (lf 8781370836397368541204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3391773)) (node (node (lf 12013707411) (lf 954848890963263516) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 936825696159399948) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 7305766421785276301338) (lf 14832853205) (lf 14832853205)) (lf 3391821)) (node (node (lf 8043492070650799079562) (lf 100061329932340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 7305631303900850290696) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040681643) (lf 8191327239711350259754) (lf 16040681643) (lf 16040681643)) (lf 3506557)) (node (node (lf 10805829789) (lf 954863184614424630) (lf 10805829789) (lf 10805829789)) (node (lf 12101460469257547055112) (lf 6272559594774731063308) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1007709) (lf 8191291228506517274698) (lf 1007709) (lf 1007709)) (lf 100064618414134)))) (node (node (node (node (lf 286739) (lf 1008908577555300363) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 102260353335354) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 7674539165976971395084) (lf 5436465227) (lf 5436465227)) (lf 3162371)) (node (node (lf 647185) (lf 139646433427467) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 119854821228616) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 7969930269934786052116) (lf 53332287348821) (lf 53332287348821)) (lf 3391789)) (node (node (lf 47832447049751) (lf 981879282806980652) (lf 47832447049751) (lf 47832447049751)) (node (lf 12886417590) (lf 828739306377019400) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862875) (lf 891813892027105312) (lf 140202833862875) (lf 140202833862875)) (lf 3227993)) (node (node (lf 103914386186389) (lf 105561169854516) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 828759097586614280) (lf 106115557171377) (lf 106115557171377)) (node (lf 1958097) (lf 891817192172601406) (lf 1958097) (lf 1958097)) (lf 837755301658050588))) (node (node (node (lf 1597603) (lf 1144019867529101376) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 8265123232001670463546) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 7305703363693911605260) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 7600842271574581133446) (lf 1144000075715215388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 116556286443604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961290) (lf 8191147084731138834454) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440955)) (node (node (lf 14563860617) (lf 864785694508711980) (lf 14563860617) (lf 14563860617)) (node (lf 855787295844155546) (lf 8191020976244990836744) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 855785095410728998) (lf 53332287299617) (lf 53332287299617)) (lf 3539297)) (node (node (lf 4228128799) (lf 8053768244) (lf 4228128799) (lf 4228128799)) (node (lf 115462278529219) (lf 7305766411889671651336) (lf 115462278529219) (lf 115462278529219)) (node (lf 2023635) (lf 999913478834339920) (lf 2023635) (lf 2023635)) (lf 954857684640038923))) (node (node (node (lf 188423) (lf 116555078336523) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 954868679890862144) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 828747003763834900) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 11879456905) (lf 9371783744745506291740) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1144034160576233562) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 7305631313796454940698) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 972878685320413320) (lf 1144008871808516140) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823350956063) (lf 7305604282303086018568) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 8191246172719034187814) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424633)) (node (node (lf 14966579351) (lf 837769594302578742) (lf 14966579351) (lf 14966579351)) (node (lf 13826056326) (lf 7674755336560062316552) (lf 13826056326) (lf 13826056326)) (node (lf 7986798647) (lf 972888576092618820) (lf 7986798647) (lf 7986798647)) (lf 119852807651339))) (node (node (node (lf 1155211) (lf 119855827959898) (lf 1155211) (lf 1155211)) (node (lf 12684992683) (lf 105561170165824) (lf 12684992683) (lf 12684992683)) (node (lf 120960776315090) (lf 7969741118750436147220) (lf 120960776315090) (lf 120960776315090)) (lf 3522845)) (node (node (lf 14161207443) (lf 85768752775196) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 909811795379175450) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 936833390257668122) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 1286173) (lf 100063611633716) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 8191075019440519381000) (lf 140200551866527) (lf 140200551866527)) (node (lf 1654954) (lf 936849889374634032) (lf 1654954) (lf 1654954)) (lf 3408255)) (node (node (lf 15100813471) (lf 981884782378696758) (lf 15100813471) (lf 15100813471)) (node (lf 13893198019) (lf 666609715228344332) (lf 13893198019) (lf 13893198019)) (lf 1810621) (lf 981884783385329718)))) (node (node (node (node (lf 1138821) (lf 102262634921995) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 102262635036730) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 828750301761896460) (lf 5302214727) (lf 5302214727)) (lf 3227907)) (node (node (lf 1187979) (lf 8043555121041219354652) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1144037459110920264) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 6125039690877872898070) (lf 66526963769431) (lf 66526963769431)) (lf 3375413)) (node (node (lf 84023517546408279781031942) (lf 819749695013699628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 7674476113383164837896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612319) (lf 891800691847757856) (lf 140202699612319) (lf 140202699612319)) (lf 3440987)) (node (node (lf 121506840682637) (lf 123151745351732) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 7453277314084833198088) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15973613744) (lf 999903583229689918) (lf 15973613744) (lf 15973613744)) (lf 85770967367708))) (node (node (node (lf 4630585349) (lf 119855827861576) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1008908577958264890) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 891813890684928012) (lf 1712209) (lf 1712209)) (lf 3260685)) (node (node (lf 3288473613) (lf 819740899860201500) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 119854821228630) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825607806998102042) (lf 936831191234412566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162431)) (node (node (lf 12416360585) (lf 981879282807144492) (lf 12416360585) (lf 12416360585)) (node (lf 12685107373) (lf 6124994647185017716744) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738332016672) (lf 936849888703545382) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244399)) (node (node (lf 6375596059) (lf 119854821228596) (lf 6375596059) (lf 6375596059)) (node (lf 11953868501719538221060) (lf 8191210127429340741640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 991349) (lf 936853181466968126) (lf 991349) (lf 991349)) (lf 100064618266676))) (node (node (node (lf 1237127) (lf 1144030862645379156) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 9371900858127027437632) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 7969687075554907602964) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 14027202705) (lf 954848888547246108) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 720650715424620552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 828753601236353050) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 85232590831888008332066826) (lf 1008900882584829996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 8191047997842755108872) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013430876934635680) (lf 8781650069469870669862) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3539321)) (node (node (lf 53328528777233) (lf 864791192066850870) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852103) (lf 8781587002582412951560) (lf 48933703852103) (lf 48933703852103)) (node (lf 1693419988264583256) (lf 999917870841004100) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9060532276))) (node (node (node (lf 1155085) (lf 1144034161180262490) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 981901273039798344) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960776315028) (lf 7969786154746709934100) (lf 120960776315028) (lf 120960776315028)) (lf 3277089)) (node (node (lf 1220629) (lf 981870488727535644) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 972881981371777086) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 8191327230915257237530) (lf 53332690034767) (lf 53332690034767)) (lf 3342673)) (node (node (lf 15944730714125) (lf 102260353220660) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751483038) (lf 7010510420318724866056) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69826438291535) (lf 7969849220534656024624) (lf 69826438291535) (lf 69826438291535)) (lf 85770966892555)) (node (node (lf 15100813469) (lf 9371954895824997842998) (lf 15100813469) (lf 15100813469)) (node (lf 5436432453) (lf 7969660049559096819724) (lf 5436432453) (lf 5436432453)) (lf 14093884496544902529118) (lf 100062403674123)))) (node (node (node (node (lf 1204359) (lf 105562176667712) (lf 1204359) (lf 1204359)) (node (lf 1417349) (lf 8265096210403906191418) (lf 1417349) (lf 1417349)) (node (lf 7449731143) (lf 7969714092754625363980) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 1695889) (lf 864776894657495068) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1008922871206690900) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 7674566193072293806102) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 10805764245) (lf 7822257251347178405932) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 5903624711100845686792) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 7674737335355692335136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277151)) (node (node (lf 8117288054694580748428) (lf 116554004594740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 855785093397463048) (lf 1597507) (lf 1597507)) (node (lf 974931) (lf 122058139484228) (lf 974931) (lf 974931)) (lf 85770967646236))) (node (node (node (lf 9463472261) (lf 6845693963) (lf 9463472261) (lf 9463472261)) (node (lf 19864616968) (lf 1144016568390041658) (lf 19864616968) (lf 19864616968)) (node (lf 6510223377) (lf 891789696731480076) (lf 6510223377) (lf 6510223377)) (lf 3244303)) (node (node (lf 3288604689) (lf 7084387479601361141788) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1144037459110920278) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 8191246163922941165590) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 14563942537) (lf 954857684774584364) (lf 14563942537) (lf 14563942537)) (node (lf 12684992669) (lf 7305586267904576503816) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212065) (lf 7969849215037097885734) (lf 123710025212065) (lf 123710025212065)) (lf 3342703)) (node (node (lf 10805829787) (lf 1144037459110920244) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 936823494653018120) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523817079) (lf 7969930293024530235454) (lf 8523817079) (lf 8523817079)) (lf 105562176487476))) (node (node (node (lf 4899086345) (lf 9060532310) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458380) (lf 1144019866924793920) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933972254741) (lf 720657308803399700) (lf 48933972254741) (lf 48933972254741)) (lf 3277083)) (node (node (lf 1812111379) (lf 85769960620060) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 720652914447876108) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 8781442897289941483546) (lf 761941) (lf 761941)) (lf 3457353)) (node (node (lf 120407060603027) (lf 1144008871808794668) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 6493974564656153624584) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 999900283755282474) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 10625756950164884652048) (lf 1008906378532159542) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 5534689831825006821388) (lf 44535120437257) (lf 44535120437257)) (node (lf 1040507) (lf 7969930297422576746566) (lf 1040507) (lf 1040507)) (lf 139647037456436))) (node (node (node (lf 6346382602072256233604) (lf 123153356161035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 1144030862041055304) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 891794094777991188) (lf 52232641470535) (lf 52232641470535)) (lf 3227943)) (node (node (lf 10182981046450943836164) (lf 9371954881531346681884) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 999907976779907142) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909938767) (lf 8191102054232423186464) (lf 52232909938767) (lf 52232909938767)) (lf 3473749)) (node (node (lf 10478164982626875817996) (lf 102262634922036) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 7674593206973476683784) (lf 35738356162593) (lf 35738356162593)) (node (lf 13503584176538181550126) (lf 999895880608284720) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060401163)) (node (node (lf 12953329809) (lf 864793387868880954) (lf 12953329809) (lf 12953329809)) (node (lf 5436383245) (lf 675616914483101708) (lf 5436383245) (lf 5436383245)) (lf 140204310388959) (lf 102263641669690))))) (node (node (node (node (node (lf 155659) (lf 981886979388424203) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 864793391090106426) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802479628) (lf 693631312992616460) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 140204243271870)) (node (node (lf 139275) (lf 9329115238) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 139646433149000) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 7969885233938512265236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195179)) (node (node (lf 14295408773) (lf 94562832252972) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 5903588682303826657288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424395685918) (lf 7969786161343779700768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424599)) (node (node (lf 103914654638235) (lf 981890277923356724) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421857) (lf 7305676339897124077576) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114718383) (lf 8191327243009885143088) (lf 17114718383) (lf 17114718383)) (lf 85765396856843))) (node (node (node (lf 1597579) (lf 105559961894923) (lf 1597579) (lf 1597579)) (node (lf 6912598055) (lf 102261427191866) (lf 6912598055) (lf 6912598055)) (node (lf 16040730831) (lf 7969741114352389636108) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 1433759) (lf 1008892084880834588) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 1008922871609426004) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 7969741119849947774998) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 12416458903) (lf 864785691287486508) (lf 12416458903) (lf 12416458903)) (node (lf 102816351084699) (lf 7305577260705321746440) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 8191327234213792120864) (lf 53332690018337) (lf 53332690018337)) (lf 3440993)) (node (node (lf 1302559) (lf 119852807929908) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 999900281473581064) (lf 13624729795) (lf 13624729795)) (node (lf 811059) (lf 1071965575314260038) (lf 811059) (lf 811059)) (lf 819749693805658123))) (node (node (node (lf 1220741) (lf 1008922873824018516) (lf 1220741) (lf 1220741)) (node (lf 10994520702000933650442) (lf 1008911876090298432) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 8191327223218675843084) (lf 1728595) (lf 1728595)) (lf 3195157)) (node (node (lf 11879456909) (lf 8264979100320919928860) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1008926171352268890) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867162) (lf 828750302701420570) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881)) (node (node (lf 972878685320429716) (lf 1008900880974135340) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823350956091) (lf 5903651732698609958920) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890961569) (lf 999890383050145830) (lf 123709890961569) (lf 123709890961569)) (lf 3252619)) (node (node (lf 12819095707) (lf 837769592020877366) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 7969885227341442498568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800663) (lf 999907975236206660) (lf 8523800663) (lf 8523800663)) (lf 9060401204))) (node (node (node (lf 221195) (lf 9329115222) (lf 221195) (lf 221195)) (node (lf 11879686315) (lf 1008911876493148224) (lf 11879686315) (lf 11879686315)) (node (lf 121510599237843) (lf 828753600833699860) (lf 121510599237843) (lf 121510599237843)) (lf 3440925)) (node (node (lf 14161191059) (lf 9371900838335818137628) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 972854493581082636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853149) (lf 7969849208440028119066) (lf 14832853149) (lf 14832853149)) (lf 3440973)) (node (node (lf 8043618172539944263818) (lf 981884780365135924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 7453205256490795139080) (lf 105015911309471) (lf 105015911309471)) (node (lf 1949898) (lf 855785096081817648) (lf 1949898) (lf 1949898)) (lf 3539325)) (node (node (lf 106113677910173) (lf 100062403936310) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101460473106039095304) (lf 6493920523659648335884) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 958573) (lf 8191327260602071187536) (lf 958573) (lf 958573)) (lf 954863185621057590)))) (node (node (node (node (lf 548883) (lf 1008908580441292858) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 981886979388538938) (lf 1368227) (lf 1368227)) (node (lf 5436465223) (lf 7969687071156861091852) (lf 5436465223) (lf 5436465223)) (lf 3187075)) (node (node (lf 647199) (lf 6862963500321660567580) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1144034160575987784) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 8191327227616722354196) (lf 48934106603593) (lf 48934106603593)) (lf 3457325)) (node (node (lf 10256632915856606773254) (lf 1008900880973856812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 630578719186059272) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 936849888300892192) (lf 123710025195679) (lf 123710025195679)) (lf 3277145)) (node (node (lf 103914386186381) (lf 1144019866924613684) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 7010555456314998652936) (lf 106115557105825) (lf 106115557105825)) (node (lf 1958065) (lf 909831590682116158) (lf 1958065) (lf 1958065)) (lf 837755296490422283))) (node (node (node (lf 7158066364012550996100) (lf 116553870278663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 981886980193992762) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972615) (lf 7969786150348663422988) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 1187857) (lf 6863008536317934354460) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1144030862041350228) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961242) (lf 101165136642070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473723)) (node (node (lf 14564139159) (lf 9371810775139363586092) (lf 14564139159) (lf 14564139159)) (node (lf 846779546229620890) (lf 8781316786604770230280) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517712) (lf 101166210383910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359079)) (node (node (lf 6375612447) (lf 139646433148980) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 7453340364479616499720) (lf 46734143692867) (lf 46734143692867)) (node (lf 2023603) (lf 999917876880851032) (lf 2023603) (lf 2023603)) (lf 981879282806915083))) (node (node (node (lf 319495) (lf 116557293224020) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 8265096213702441074752) (lf 12550791339) (lf 12550791339)) (node (lf 14698586323) (lf 693635711039127572) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 14026940553) (lf 864776896133988380) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 123153356210272) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 7674566195271317061658) (lf 6510321755) (lf 6510321755)) (lf 3211591)) (node (node (lf 1269787) (lf 8265123224305089069100) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 7453178234893030866952) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764448) (lf 7969903258232626429990) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3449251)) (node (node (lf 14966841503) (lf 9371783759039157452854) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 8781559980984648679432) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986667575) (lf 972891874627551300) (lf 7986667575) (lf 7986667575)) (lf 123151745187847))) (node (node (node (lf 1269899) (lf 119853613269003) (lf 1269899) (lf 1269899)) (node (lf 11611234445) (lf 1144019866924924992) (lf 11611234445) (lf 11611234445)) (node (lf 990910679573217428) (lf 8191102047635353419796) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178785)) (node (node (lf 12013756563) (lf 85769960734748) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 101166210785318) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008927827197329564) (lf 999883785980379162) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244369)) (node (node (lf 18143888236565) (lf 864793387331960884) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 8781370829800298774536) (lf 140200551833775) (lf 140200551833775)) (node (lf 15973564586) (lf 972878686393663536) (lf 15973564586) (lf 15973564586)) (lf 3441023)) (node (node (lf 123708011454623) (lf 9371927874227233570870) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698537163) (lf 7305577262904345001996) (lf 14698537163) (lf 14698537163)) (lf 1802428) (lf 981884780365135883)))) (node (node (node (node (lf 1204357) (lf 1144016568994218042) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1144016568389795898) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 720652910756888588) (lf 6375989323) (lf 6375989323)) (lf 3252619)) (node (node (lf 1187975) (lf 774704905868115996) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8053899336) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 6493974572352735019030) (lf 66526426882121) (lf 66526426882121)) (lf 3391797)) (node (node (lf 12282159251) (lf 8043600165833586163756) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 7969624018563054534664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621479630) (lf 936836688792551456) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3473755)) (node (node (lf 103914386137229) (lf 6845694004) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305052832) (lf 7674638242969750470664) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 958547) (lf 108863999754308) (lf 958547) (lf 958547)) (lf 1008892087498440732))) (node (node (node (lf 1409392645) (lf 119856096297032) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 1008908579166224442) (lf 3288653833) (lf 3288653833)) (node (lf 5436465225) (lf 972878683977744396) (lf 5436465225) (lf 5436465225)) (lf 3293453)) (node (node (lf 2214731785) (lf 8264961085922410414108) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 1144034160575987798) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350219) (lf 999881586957123606) (lf 122610379350219) (lf 122610379350219)) (lf 3244351)) (node (node (lf 14563844233) (lf 1008900880974020652) (lf 14563844233) (lf 14563844233)) (node (lf 12685107357) (lf 6493929528659879837704) (lf 12685107357) (lf 12685107357)) (node (lf 12986944727638820388896) (lf 972878685722574886) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260783)) (node (node (lf 4228112407) (lf 1144034160575987764) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 8781505937789120135176) (lf 1630279) (lf 1630279)) (node (lf 958549) (lf 972881979022803006) (lf 958549) (lf 958549)) (lf 100059182432267))) (node (node (node (lf 1368199) (lf 119855827861590) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 981890277923536960) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 8781343814799604269076) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 7674638256168252833928) (lf 85767678918684) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169332575739954) (lf 891787500862357512) (lf 169332575739954) (lf 169332575739954)) (node (lf 6510321749) (lf 7305658335394219212826) (lf 6510321749) (lf 6510321749)) (lf 3342663)) (node (node (lf 85232590957989897410068490) (lf 9371954890327439704108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 8781343808202534502408) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024035) (lf 828759099868315690) (lf 6913024035) (lf 6913024035)) (lf 3187075)) (node (node (lf 53330676293661) (lf 954863182198407222) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 8191327221019652587528) (lf 44535120453641) (lf 44535120453641)) (node (lf 206716307161204) (lf 1071975465952673860) (lf 206716307161204) (lf 206716307161204)) (lf 6845530123))) (node (node (node (lf 3020136461) (lf 123154362843232) (lf 3020136461) (lf 3020136461)) (node (lf 12684992653) (lf 1008922871206674504) (lf 12684992653) (lf 12684992653)) (node (lf 52232775721031) (lf 101165002424340) (lf 52232775721031) (lf 52232775721031)) (lf 3293473)) (node (node (lf 46732801187861) (lf 9371927859933582409756) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 114357061681220) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701915) (lf 828753601639006240) (lf 69825498701915) (lf 69825498701915)) (lf 3375445)) (node (node (lf 18143888187405) (lf 981886979388424244) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 747672309497905160) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69826438291503) (lf 891809487940780080) (lf 69826438291503) (lf 69826438291503)) (lf 102263641554955)) (node (node (lf 106113677893777) (lf 100063612026934) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436432397) (lf 8191020978444014092300) (lf 5436432397) (lf 5436432397)) (lf 14093884496544902529086) (lf 100064618807350)))) (node (node (node (node (lf 1335431) (lf 105558888153099) (lf 1335431) (lf 1335431)) (node (lf 11544051844) (lf 954865383637680186) (lf 11544051844) (lf 11544051844)) (node (lf 7449862223) (lf 8781370831999322030092) (lf 7449862223) (lf 7449862223)) (lf 3449251)) (node (node (lf 1433739) (lf 85766739230748) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 116555078352980) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 7969714098252183502870) (lf 66526963769417) (lf 66526963769417)) (lf 3522869)) (node (node (lf 10134659209) (lf 837764094462738476) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648939) (lf 6124985639985762959368) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144037465621381278) (lf 7969885240535582031904) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 1008922871206674484) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 101164197117960) (lf 4765294659) (lf 4765294659)) (node (lf 974899) (lf 130854232637508) (lf 974899) (lf 974899)) (lf 85769960259595))) (node (node (node (lf 10000343173) (lf 9060679752) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1144016568390189114) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 936825693676273676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260687)) (node (node (lf 5436088337) (lf 837755297430192156) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 8053899350) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 8781541974282720559126) (lf 122610245066907) (lf 122610245066907)) (lf 3375425)) (node (node (lf 14564139169) (lf 8043735273822407524396) (lf 14564139169) (lf 14564139169)) (node (lf 864795044787617948) (lf 7674521149379438624776) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179345) (lf 8191210143922015158310) (lf 123710025179345) (lf 123710025179345)) (lf 3482023)) (node (node (lf 10805829783) (lf 8053899316) (lf 10805829783) (lf 10805829783)) (node (lf 56630687948871) (lf 972852292208853000) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147495) (lf 8191327250706466537534) (lf 8121147495) (lf 8121147495)) (lf 105557411659787))) (node (node (node (lf 9740205138888510980100) (lf 6845808651) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351139265060642858) (lf 8265123235300205346880) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 102762974726248130400632900) (lf 7305631310497920057364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293467)) (node (node (lf 1812127763) (lf 1144000075715379228) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 747674512212148236) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 855785094605422618) (lf 6241820701) (lf 6241820701)) (lf 3162443)) (node (node (lf 120409073885339) (lf 837769590141796404) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117047) (lf 828750301493461000) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219142) (lf 7969849217236121141290) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479)) (node (node (lf 10625756967207516225564) (lf 100063611781174) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933166948361) (lf 5682263784414951669772) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007707) (lf 8191291226307494019142) (lf 1007707) (lf 1007707)) (lf 139646432870411))) (node (node (node (lf 702640716170477700) (lf 123154631426144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 119852807929928) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 936830091722784788) (lf 52232641470487) (lf 52232641470487)) (lf 3260711)) (node (node (lf 10537312403) (lf 85769960865820) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1071975466825269336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 7969759139746015428640) (lf 69825364451415) (lf 69825364451415)) (lf 3490133)) (node (node (lf 10478164980977407000588) (lf 1144016568389681204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 7969741112153366380552) (lf 175926223028272) (lf 175926223028272)) (node (lf 2089199) (lf 7674737344151785357360) (lf 2089199) (lf 2089199)) (lf 123154362793995)) (node (node (lf 15100813457) (lf 7822284280641524072506) (lf 15100813457) (lf 15100813457)) (node (lf 7315529741) (lf 7305586270103599759372) (lf 7315529741) (lf 7315529741)) (lf 140204310388927) (lf 954865381221548043))))))
set_option maxRecDepth 524288 in
private def p28474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c7144e1d8082387279fc0cf1d4937c602b8df09e7b095410f4f3b80ce03740b781529e73098c347c69b033b1cfc347419b833a17b40cd4ef5807a030c70d4ed783663b9476b81da9dcb06cc02782e11dc938962a18e248a030df4156435389fa3ad408a85010ca61aec1a944fd89fe13f477a83529e6f070c29046b78c9e1ada79ac5410386147a799c57f0c151aee38f86ba9e6317b41c946e38d7a1b8a32bc7570cad3cbe06d810e9e5b01bc0e48f288d0f026404e85208c7f1a1c12340938c7e024a779c04f1de53cae06a842301593ca606a88bd884a02b2457c8af069222f2793c1f307353c961be81da9e4701a475a4f2185c2186278fc6cd0c493c0e025806b0c3a3c0a78ec6590d9d3c6e02b83cc9e333b5c0f04f1787420faa78ac0d51e251b863ac86e09e2701c414880ac9e230adc0564f0f8be61422747c0931d1e044270cce19087d3c3602b829301593c260d980671e113bfe0258efe9e1710cc2904f0981be0b8475a4f078e3e1cec2bd4f03881a012c1d08f029e0b012c781c3d707853c062a584449dff001402f46438c86024a77ec04b0221385e2948e168c7318e40494ef59dea024a3a1c75f0e8616aa77dc2b5072d3be629184449def14a421f4ef58c7e1ae639c86b88c2f024c30b81e09de7037c0d8806906220b840a98ee51de3193c32d4e9b8022024c74d86108d131c7c34446d78d7a1b5a777c04504de3bb6108821e8c7718ec0494e9d8622024c74e81529c2f024c21f8e170c713bae019804b016e05bc02f864701f53ba615a8278845b083c1164ebd808e3af2773c04b016201e402f86290c653b9606f810e84870c441214ee3899e113427984ae9d17015c7454ee1852a0dd276fc06904853b2e2da8eca9dbb0aa41c14edb868e0dfa355c75f0d553b6602580b70356076c0878ed78c9e19ca76ac48b0a9d18de344871f0c6d3ab603680c704e63ab2769c74d0d853b462eb8ecf8bd61d2c3af875c8d071cfc3414e8b85263a2a766ce430a613b2e2de85d69d931db4389c75f0e251d363a7874c8c83190404946f98ebe1be273ac5b905820b62354ce750d5117e62e384f90bf13b1e16082d69d8b071c1bc47698ed61da473e46478c8e1d643134ec38b6a0b0418a86a90ed61d242eb4ec1884e02b275fc4330a393af6107821e9d6716e41608eb29d770914343c0931d361a1a342c7570d093ae6104855d045519f63a3867c9d6f19cc314c7470c513ad602680931d1e0452759c2d71cce0c52758c76b0d513abe2dc82d71cf6175a040c06d010118c63ac86308c47188c2fc4ead808a01f2755c7590d0d187636b80930c3a190a31ec63d01251b463a386d09d530e8424183c69d4f037c30c4ea58082386a751c073084202b2750ce8f0125186630c80928c9f1d1c3274e8f8c9e1d1c31e46198c3218fa349c0930c820ab430dc61b0d25192e3ab864a8c1f0134307465d81263a3c312422d853e015c176822c8ca31ce432e46198c321944087407f80da01fa74fc1b1021d19663ac86588d9b1d5c3664e9d8cb23a6e3ac863a9d330e2c1ba4e978cde077230bce8f0cdd059e03781668c27026415d460f81be024c31c863b0c7a183c30986170cde196432781dd02aa13cc088467f8ca21ce433f4e958c961d5c3124e938ce23a463ac86468d03186c340416b80de03a40b54e8f8eae18e2746c09901360de2745c20f04593a262de85f71d0f37fc2ea4e85803600b410f46238ed2188c3adc75b0bd53806037816a8d4f16f470046218c421a9a733ce670d51085e10b85b29d0713647314e818b7e175273fc15102f539f62de8e6a9cb339643544e7b8e961a5e3af86968c3f1d3430f86c306fd39e606982049cef172c1de84849cdf17ac2998e6f0eb939d631186be9ce717242fc46a18ed61a82738c52f0df239be3af87249cdb075c1c04e6b8bba17e234cc6990702187c3614e698ed2399e3b586949ccb0b64716c5eb1c5a1a62731c43b0a5d398615f822905c9397e33386fb8e9e1bea388c7110ed6198a72ec6f71cb71dac3884e598ed61d2272bc0d10575395622185548e8b16ac38a874f0e89394e24286f70e071dac3814e518cce393e3a786989c9b0e5c158c2b9056202b2725c33b0bdd392614d82529c8f1754722c52f1c871d343a787269c8317241a482e49c7f16dc247844908bd38f61098211065d38ee108826d04a538e61ad832a9c2b0e9c70a4e37866a0cba71ac099013a146235ac7570d6938ce19c85ee879301641e44e318da638be39c86509c5b1d3c3b04e2b842616ca714c05908520f22713c433015938962128e229893323c624847b1911388e0e185189c4313dc2994e1f812e02841024e1d80a603340304e1b80a6018270cc6cd1c2f1d5c3764e1580e610a41f94e138a9217ba28dc53b0bdd145e28d80a90a2d384602980cf00c1383e21183c89c1b17ac1bf875d0ebe1b02705c33d0bdd38262568e078bd61c443b5875a9c0b177c269857104be380e2f5868f0e7e1d8a700c5d70bee37fe3a48dfd8ed61da26fdc0f102c937e62da849f0bb517662da85c30bb137de2288453005d37d62da85d90b3e0b5a6f9c5e1058e0d0c1894df1842a0a6411a4def899e177c279844d095937a6249843b1bd137b66f68495092e291a6f6ca43093e29626f5ca5b14d2124c52445d58b6a17526f4c3bd07c5) (ReplayFast.packedGroup 6 0x15c43d8459780ce01940348597099a136c3cd85ef067a0cdc3eb87b110260b0418c8feb0d5d165e2cb8fe7104e3f944098fcb0bdd3fb62f585990ba93f2e03280691f960cd433487b11fd706741314fe59fca178403380691fd93f9e03380691fce204c2f087d70b723faa7f6c7d71fd71d6c7f4c2c11d620c627f3cfc11fb53f962dc87d69fc717bc19b88129fc309341944fdf80ce01a419b8fdd862e204a2cbc06700d601942cb879b09da139c426886f1f761c5c3748fdc8b2f165c4138fc90cd21ba403580651fbb101c21d883c8b2f3f042cb88131fb70d6c7eb4fd9856a16522cbc5e11f82019c0348597062e0d047ebc57f0c0d165e033806b0d621acc38c85eb0b6e165c42684b309ca21ba7eac8131fa71f5c7e8c2c106313f3e76785d49f9b3efc33346018c020caa7e4c06700ca3f1a7e0c85f110a12542e887f500ce01ac03280691f82209c2ec874b0cca1aac3898df31bde204c4378fcb0bde13342738fc89f970cdc7e584db0f353f2e0338065066e3f263cd8fc783ae05f27e0c85f110a12542e885bb0b5e019c7e0886f1f8b3b8c7df87149f831fd442f8fc110260ccc71c85ef02be1334272879b109a11242ea874b0df2118407b87d69f83019c03482c71f820c627e1c1d307293f063568fbf8e9a17527dec425088602b27ddc44b09653b1614d83251d893ee603680c501593ede00b821e9ed7076c7b58078917b070c06988bc9f6b013424187631c620452317c037009a02cc7d987570c9618ba7d9c17700f13ec6140837d06a13ebe27581a49f5b00d41e983c31f573c7c02f4fa99f4e36041ef8d769f4f0f4c1ec8d7a9f4b005c03f4fa3838a03a40b14fa1897e37ea7cfc0791ed607727cec1b705c2043a6f2c4a70a31376e212851e9bb3376c208841b1bb1376e6f2840f1bb53e6e13a85ee9f3313b42f74f978ba218127cac3a90b653a7603482871d3918fe0348287062218fa7c9c19500fd0e3e1c785ee9f23112c2564f8f882218e27c6c055039602b27c5c38d0bdd3e261f0805f0c5a1bd421f4f87808602027c2c5890c093a5e3258e969ef70dd41bb83371ef53e0e05584449f03004c03f4f7f808601fa7bac0c7008a3dd27bec3771ef70b2c1974f7986b202b27bbc295039e3ca27bac27301013dce0e78e269ee30e7c1e04f6f8b0202b27b6c0e102353dae31886709c4f0a8c7134f69885e0f327b3c42f07913d9632b81549dfb02f40bb80371df93d8e16083129dfb095c77e4f618c8a19bc07d81db1ebf0b5c34b86c106fd3d7629681dc9eb719fc1154f59884611127abc2770bdd3d5616e830c9ea7044432586449ea3120c08a4f4f8c723a5a7a6c45d01f93d2e0888ef102a93d2600f821e9e8f0c3c1b94f45808a01fa7a1c03d00fd3cbe02280c504ee064c03e4f2b8c060a8c1bb4f17818a0202787c1990bdd3c2621284449e0b0114064807e8c6b037c0d486330c5e18d432786570cea043c0a981db05ba0c3c1bd83729e0703240404efd80f218dc1224ef78bd63bae36383809dcf064c0ca85ee9d8705b403f4eb98ec21ca42974eb381a61112375c6eb0ec13aa622583078762117a17fc2ff0b5e0c1a1a9c1bb06a513f60dd84fc8c1f06d430746238bba188a744c5c31d8539ce20a8f02848701a41214ded88223bda6f5c06b1e2d1dae20f8f0e8ecf0a2c784476580a23ae23b1c4171d511d7e06e8eea8ebb019477346a78bba1a9a3accded1bd51d5e0d58f2e80c30164030474f80b23caa3a3c1ab1df91cfe2078f048e7b1784759473b808e087a39cc5dd1d111cc62ee8e7280bf012c02f44b58bbe12d2258c5df096112b62ef84ac82a7019c0a9424580d209120aac06702a9055e0338156878701441e1407980ca01e21e0c05107810f1e02883c6878b01441e2422b809e08aa08ac04d02290446026811082270134089410f809a043a16cc5b905b10b6e2dc82da88cb16dc23244638b6e118a230c5b708c10b5e2dc82d6848f01a412343eb80d60faa2ebc5b50bad17d62ee85f48627178418944b38bbe12ca257c5df095d0c662f08318862f178418b43158bc20c522edc5b50bb5117e2db845e8bef17742fb45fb8bba17ea395c74f0e611c1e3a787068db71d3c36d46a58e9e1a92386c75f0eb91b963af86e48d1b1d7c34646658ebe1992008c74700211b7e3a3870c8c931d1c32446398eae18e2306c7570c191b263ab86de8d8f1b2436346b38d921aca34fc6c90d3d19b6364866c8e531cac39447198e561c62384c72b0e111bfe39586fe8dd71cac375466b8e5619aa399c73f0e651ba639f86e88dbb1cfc36e45ab8ed616aa397c76b0e5d1af635e873c8e431af439046f58d7a1bd238fc71f0e751c7639c871c8e1f1ce438746758e7219d2308c7590c211b2e3ac86ca8bd71d9c2f547618eca17aa3aec75d0bd51d063b185ea8c2b1d842f545ab8e8216aa008c6150021184630880108c1b18340084f41862206cc14383509d3f037c0268e9e9e7706a479d4f1b88463c6a763c5b91d8d3b8e2ef8ee28bf317742fc4e4980e2392271dc0711c75383e02c8e0e87e701cc1f9408580da021211ac057046908c602b8230845f015c117423380ae08ca129c07104a5046e02a811a80fb01b403e408380da020a6fdc06f1bf50596037816482c701bc0b1416980de05a21e5c05907950f3602c83cc9c53)) (q (ReplayFast.packedGroup 6 0x8a46964889889212342304885889212342fc84610df61dba43cc4e908d921be071816290bf113c236484d89ce17ba41ec29d1c75209e336817e8faf1bfc3b0417982f222123d8c4cf0a611abe272844f08dd12d627f84b483f3113c23941e9868e0c5a0bcc1e90e961c4c0bc88791d121aac0fc84e1104d07e60f4874b03f21c4c0bc88791d1217ba0fcc6ab03f222242da85dd0f621abc386417983d21d2c389817910be21343eb83b110791f5e0bc81e90e961b94389885f109a135c03580650fad217e0fc888900ce01ac26c8fd51fba21bc409c4e508e51f5e41e843b08091e6e27c84950a6107a60fc88890b7a20f42ea849710bd05e60bc81e909ba21320f4c179020a13843cd417981ea019c032817910f207a40bf879b0fae165c4098fc90d5a393c73a459789d6142a0f4c1e910de03d4033806b0cce198c72d8e4f096616a42cb41e983d205e443c80f503f222242da85dd0ec219ac0fc88890b6a177403380650eb605fc758879b1f923f4c4094fdf89223b567df846083d305e443c84e301ea019c03281e9088e113c426885f0922118437b87011d6219b40bf88278f363f247f141e982f221e427180f503d2131c2f780f500ce01940c6879b02fe198c7588fe683d3138c0fc88890b7a019c03484f103d21db47358ed510260d1c41385ef1fbe1f5c7f486629dab07e444484f10b7a07a43b68e6b068217d42b9806700ca3f4c3cd817f0cce198c7278eb11daa3fdc26085669fef0cac7f3c7b10d5d3f4e271850b866e17ba0f4c50b0a1e138c03380650cca1a5c355817f0f363f24409815f03d13f2603380691fa507a63c08063066e3b54195832f053602b40f481a100f61aba76ac2bd0b2d1cb61a0832a82f305e47e4884c84c3139c396417984c207e44448179089e3f54437885f0e2613dc24a87250a5d05e607a806700d601940bc81050f3605fc33386630e9a396c76a848b0a4e12c47f3472d82be131a0bcc26101ea019c032872d02f204143cd472d83f22224336872d0a6e38842458fe790de1394236426184c203d40fc88890b7a019c03585d50e961d2433286970e2637f47fb84b11cd63f9c43783410f361f5c73a8813066e057c19582bd05b13fde7e4884d0e263f5434b866501ea07e4444806700ca13c427b852910de05e427284c70f36057c3eb8e7510253f9e07a806700ca05fa7efc06700ca0cec0bf879a9fbb13dc2584fd580ce01ac223844f096621ba7e4c0f509363f24230844910bd3f260fc88890b7a3efe37f8fbd8ea61752788c6fb08c13b560fc88891c0f16f42ea47f585360dd22cbc2d90fad0e1e26d8fc884c3125442f41f98b2e21e4130886f09c614340fc871b0d66019c03483871e6615fc2638341062e204c19285688f63019c03483351fa909862bf826084d30abc78842618b2e21e476a851303f2177c3c0806309a609842f788850b6a381c2b887b10ad209241348fbd0b2909862cb887910be144428981f90e2e067438a874d0f02018c032806909d214ec4268595054a1fd43038295015a0adc3d8857104c11fd62e887f5110a12442ec4ed583f21c542cb88791daa13a4426857f0c0a16ec42f888509223efa76ac57f03f21c6c359866d0e2a1d342cb887900ce0194302860b0ba20d042f787f5110a3f7c3cd84d502fa17640e98ed49f830cd42f741f98b2e21e47ee81f9070f16b47e041f980ce01ac0fc884d1f760e1c4374fbb89a23eea1c3c3870f36165c43c8fdd1d121e0403184c702b63fdc7f386049fef161c2c280ad03d21b9e2218550870f07e4426806b00ca137c1c38435107a0ec420286e70df638fc42f4ff38b0e02b21c3c59710f23a247ee81f9109a137c03380650aa215340e9848b02fa0e1c33386090e9a17443fa85d911093f062bf8604870f0d042cb88791d123f740fc884d09be3f0443784c700ce019403485ef02fa0c7433188131d620c5a0fcc59710f23f747448ff30c120d042f781f90aa215340e983870916209c42f88851feb17042ea8ff19da60e020fcc1f90f36165c43c8fdd1fe618142c285870c123a243c08063088602b40e384e1098e3f0443741f98b2e21e47ee8ff30c0a16142c3860906823a243c0806303d2154422188850bde02b47ef83711fe21fd20f4c1f903d202b27f9c8850ba21fd442f859710f23f747448ff30f363fdc7fc8ff5107a1b9c24b874d0bb13fe6251854c9fef165c43c8e891fba17bc2f48fc110de131c2e885710f6215fc79985691c660cd40e3824906e53fd60358065086a13842034ff39fe217bc19d83371fbe209c1a188129fe31ab43a685d909163fbe082846e9fcf22142e885bb0b2e21e47ee8e890afe3ccc2f7856906820cec19b829b1fbe0dcc35681e90e9a3b542ea4fdd80ce01ac278850d10de217c22684b49f9703dc0bf4fc180ce01ac259844d10bd3a26033806b099a138c2748fee8b2f165c2f48fcb1f821ac438c8fdd0f3619ac0338fc9104e178c7f3834106b60d7c40987f50fae3a244424fdd80ce01ac27684e71fdd3f062cb8fc100ce01a42b887b10afe181c2b48341049a3f727f7c86f1f7621327f5c34107013f9e7e08fd69f973f9c4098fcb0f36165c2f4806700d23fac3d88e330fae209c1608fc906323ac43314feb8ae2165a7f3cfc10bde15fc2b4831b0c0d3f9612685689f97165c2f7833d0d5f) (ReplayFast.packedGroup 6 0x375c09c83cf00a62e7a6ebcb211b3a014c6eb50ef979a0fe458a50ed82be43ae165832aa1cb36748758b20a1431744850509d8b36157a820c4d1208136767ea8b211b3a0f4c1ee805921ca14fc84e50e580b204e48724d9d9faa2c8402c8d9d0a7e04e48608d989a1f343c1eb8d0ca17b34541eb8d16a13b04e46d24d7d8b2635f26cec1391b393f563e18fd521393e068728d2f0b263e027d3c2371f4d42768768b21217a016402b8139218243946988593213943b659090bd21d701640298139174142f602c805321d642f45e350eb814a025c02c90bd1b8a0f7487550bd8f8642f443d50c585c236e285ec49710b1320e02c80571a9642f46a44b2180b22c8464190c51909439e81185ee99072c840298059164e015c6358b238b2608dc6394b2196462c8484c83d307ae31fa590cb2307a60f5c6418c7f00aa014c29f8543028908360298057163e0a3413f8b2f0b1e2c82105c20d041616aa1d2c55d051a18f436883c7001e0e941d18eb505c60b7c2ea85ab0e912cb659583d516512c8e0298b2d00aa2c6459187c321ce2c7409f8b2b07aa11ec594854310b1439e0298b2d00aa074c0a290e70a7e43a68628b28a1cf1f0c7eac859077a21da3e1c0a5012e014c291843b0f863f542228b28a1bb1b4c3688e2f0c7a001c0884fd58a46029404b87c3088a3f52414c79d03ae20a27eac43b00a63f5486e8bd09fab014c21d8dd782722e8a3e1d0e90f8604e487347c3887643b41ec8dd71faa176c3a587530d2e1ca429784cd099e0b6c3e5885f0f851b86370867a9baf43b41ec83d30876220c8778dcf0b1a375a877c3d9014a025c02b855d088a3542876d0dd0876016402b8ddd1a96164c6c0c2371b0143ae2228ddca1d310ec052809700b243a42228c84a1d310ec1e9909918fd439e02c843b213243966d090e387a636627c0c2371ad1333604b8f809833438c66681751831438e0bb816f181143862de85f4a1bf09d415d50dd893e124c431461d8c3a0f1a86dc3471cf9406e0d8901aa1b31d2c86bc69705ad43565838b1d160205c458d4b07a1aa2c1c0ba8b46a1ab05dc0b78b04a1a70a3413f8ba90b1e2e32868d0c11741433e37c872509ae14c2854c337215143362248e76a1970ce415a839aa19320c407b8790a15f42bc41850c580b24314863c3d707ba31f2862c05900a6430e59383cf164943061eb83dd1b2d42fe224845e9ebf0afc7af4fad873e3eb285ec05900ae014c1ea83e116f142ee2468499106542e602c805317b215745e347e7909608a43f350b78b26361a3f8c7f1045221da85ac05900aa014c5eb8b4308f62f22859c85d04521faa858c22b0cfe0452857c79101ee1f02856c37f21571b1c3b950a989ce057c0cf50a784ce0aea852c333072d428e81e8e74a143015c02a836905960c2284fc05900a62e8484ec2371ad5426e02b805506be0bfa84cc0a5212f025c2225095814a008425d83f2a12718ac36983d71dfe0f027d8c1ad1f61424616583350655423e1cf83d10781423600d8021004e00b46fb8470a11710c41e450898ba2181a843c283016a18f2842c4ab02ad420e034806717160c945a850818362037c08a507f8982385283ec285045541ee076811aa0f3129c0b6830f02a2059c5a850778362037c0b78f4a8d17091434586bd0af141268248578a0eb053c18a4fc986663f22839c05500a608040a2402580ae08bc01280aca0e31c6425747118e2205f2837c3330bdd41b62ce859f207d41ae0e08ff8910b135c4424f879f0e067a41ec56d107a159a834c2490ad1419e26784f7095941961a483809b4f128c3574d9f9b3e2ea41e98da6a08f16e4823506396e634bc1e98d30a0c3185482fce4f05ad41762788532a0b70fd469750598e06121a82bcffb0a614156100839aa0a71bfc22f505186763e6262dc5190c15313662d8c4d02e22fa2827c2d90d3e1d542ea504d857e0b62825c4e30bdd412638f8640904f209c2f550479c5a3b1a822c74b20871a5c76350418896118281dc07300de139481d503f88c20b6481ec69f0e0140ee22784c8a0730054012821e9dd33ba4719502b8c42175a774c5ed00da01c47744cdfa056337a81bc6ab0d4540b634f902c8c4318843aa503580e601c42b6503383e60e52606c17702de3032788cf110c291f5e3eb845ea06317b41cd502f8afe1652816c7550bad30760ba8c1ca05730c40b88d08a0530a6410ac215045d169614990248b37166c2d28484a04f1a5c16d4219843216ca812c20f045d408e781833d00fd408606883910575407e20c83a10aba0f1a80ec55d0789406e06f8e8ea03302d405e8b06a02f149c2968bd284d7031c1358080a02b071c1928162a02717142fb501181a2403e0e080aca01b0344805c1c30159402621883cca00f0a4413390058422094a3b4c7690e91400e7fc80ad00de0cba800c3f707ea2fb27d5cfab07813ffe76484ae8adf0fcc2b74ffd81a603145f94637841201e431b8ede82a706c406f81529ff71ca43b04f4d80763d327fcc071053602b2323c3df08ba191c02f4ff781b6037c5ef46478c8e03f2747c04d1d1d3bc606d81750362054c77881109fd30714074811a9d4306ac75081129fcf071c192829b06e53f8e1928e489fab135c29787250e4e1be43a684610b3a17527e9ce4f0d853f261aa82cb06513f0e1a08fc29d13))) (q (q (ReplayFast.packedGroup 6 0x1914324864b0c663e740888bad011206ac192807916ca2e1c12a825720422e4a171c48b0d5e210a16fc05300b20b7c5e282e321f62f1a21bc03702ea03f2171c20d00a601645d087f105be128c09f805300b22d940298059178a02fc02a8b3d0356036c02b8b791772012421b83b10ef6212c11382290c310b7e106805300b2015459e87f1164e2d9421a852300ae2de456c8ad701ea164c2c68b9317962c8c16f82e318e2122c29f83e717921b6436e847f0e861d442ad85d5110531c65938b3980a601540a24b2780a6016402a8b3d0a86152c5e48479178d2c8e029805900aa2cf404b8049002606ac05e87570c9e19cc58cc1dd02da05dc03f8b108fe3029404b844500a601645e2820d1742015459e8b19178e04fc5b28b230a52104405f81ab01b6015c5bc877f009221dc3f882dd044e1862591c05900a62c645e3820d01ea02940508bc90a321294409c44f10252c66249849710f508360528097041a1114591805900a62c645d08b9f079e2e8a58ccb2316312c9602c805316432d8c5b483cf16c92c666398b18963b0f3c5be47c3962a0f3c58743c797220f3c5cb420d96462c8402c8053041a0f1c3e18b6502662c9a3e1c0530f862c940998b628f87014c3e1854b02722c723e1c3cf00a62c640998b68878f08345918b2100b2014c5d08b9f16be0f3c2a58ba2841b31c45918b210f86016402981af041a2e845cf841b079e0e7c5d18545078e2ce48738b0c9673014c02480650166434c32143c780a601645d080551672120c20d86d7078e15742c68ba8841b2c8c590805900a6083409c8b26841b2c84591820d0a8a04e458c4d9780aa014c59d8b3f879e2cfa106cb2316421f0c10685ee9633014c874420d80aa014c106813916310836241841b035e31f42f680530092004c00f81391602083410f8065016638cc049830d1c5e0b740894c7d8026007c13b821e98e32c8c590805700a62dcc09c8b1e96472c8402c805718e22c8c698813918d52c8e6388b2100b231f46cb8545164631e42f78f9b003a004c25181089f37004c00f8f81867a087a591c05902722c8a6cbc0a5212e31f663e83dd18e22c8402c8da10272321263ecc71164201646cb813918f931c659083d307ae31c409c8dd787ae0f4c02c80571f0131c602b8c7f18d2164c11b8c70990f015402981af03722cca641c0a3012e3e2c7cd82ba9903061403f4c7382722c82597c33702c92cb634f82da96572cac5d083df1b2d2cae1ec83d1173d2c86597801d00262c8427584e9165a04245954bd98b821752596c01d0026042402c8053165a2c9c1ef8c7c965b0f641e88b24964342645904b2b80b2014c5958c8707a63202590c7c309e201645ec8b2d18e604cc64191031641320e2788c730266014c6418d9d87b24392641cd9d07a631d61eb8dce98e704cc2a94b2f8f8613c480b8b2f17b22cb46398c75190615340998d9c990731d4278805307aa11dc2a6885902663f5263ac05900a613c402a8bc5178e2cf429284790a9a2162639c05918e6320c63a83e11b0308dc6bf4c7580b236046414c7380ae0f641eb8d51046e3612597c7c318e6405c5978fa721320f646eb90f7046e31d26ebc4f100ae375c6364c738f863e9c84c84f100b2015c6398dd718d531ce3e190171f4e4264278805921fe375c63950ff846e2cba73dc5d71cf60b627d3cb2f202e015c7d38d37213f08dc6b74fa780b2015c1ec909f1a612cbe3e1805900a62cbc5d08ba508ee015c0298b7300b22e842c68fa717512cbe84c87c3165e43de2788dd6965f1f0c02c805500a62c9c58c848300a6015c58f8059164e16347d38b2ea02f43fc2c98b2d80b22cb480b8c8707c2321280bc3d907ae3232596c05900a62cb45934fd58a4e2da27d3c55d10b92f6602c8bd91f4e0f641eb8daa9f4f368c1f08da09b3b01540298b6b17a22d04294848310b12c86278805900aa014c5b28bc7202e2cf423c88588f872c847ea8d9d0f8643dc7d383d707a60f6488390ff8bde007c87f51079baa14ec6e74fa79b3a1f0c87b83d907a6015c7d38d44a1ef36743e1805921ee440e881910587be0f846e1510380b244066ee83dd1b8943fe138873aa1ef1f0c6ce805921ee015c6a582370b263ea287bc7c307be367487b805900ae43f611b8d40a1ef164c02c8fa8a16f42dc6f347c39b3a016402987c321ee2f1c5e290fb87b62ee287bc05321ee43e65e883cf177d43de02990e587aa0f445de4bd980b2014c5d08ba507aa2e8a3e1cfd51642367487287c317b142e619a816297b32f6429d805900a642e48738b1107a22c3a85ccbd900b2015c02990b921e72de41e88b76a1732f642a1805900a6164c2c690f321722ee42ae8bc2a173016402983d121722e4a879c54300b2014c2c9858d21e62e4487ac3d1172543ce03a806500b20154029804904fe406485c8bb916762d8c5e1847b0356107474790dd001e0f1a85cc05300ea406402c8055003e0f4401c8b3d16ca06ac85c8f9f04aa1cea85cc0a100b2014c00e801302da05c40848b4d1f4221e25ecc5430a76016402b805500a601245e38b4116fe2dac0d590e7162e019405985930b1a2e6485c8bd904fe107482450e7812e004c87350f1a05a4132872c05900a62f5c5e483d11781375e099854e9b3b3f5459080531b3a375c29f8139174d375e5908d9d21ca) (ReplayFast.packedGroup 6 0x36c0248b530372106c241843716721df440e86550e42176c28185070eaa1b1c1c0838306920d2c1a380b906a52d4e07d83d707b2015c6a98237216d2ce6241886290bb029404b844501f60b8c1eb83d907a6373a171c0fb16a611ec1718859093e218a171c0fb16a611ec43180fb16a60f5442e820d08f603d424e82e301ea028404b805500a600740098857028a07d43ca816520f22d44778807f162921761068b5301f611ec07a805700aa2ce40e990990a92150c839881d10c61274421846f0b5a16c442e838106820c2430487eb069221a242ec6c30e9a175c2df885c967303d459c4b53841a03d402a8053028a03ec02990f901f60834052809716a61112362c3830a6e1ca43624b5381b6028404b8053003a004c291854317ae06e420d8483086e19540fa87210f2a140c253816516a605d403f8b169647014c5b28b23174603ec5cfc3cf173d2d966eb80fa9647358c05280971e02014c10680f50eff01540a4443783720b7e241811081f7029404b805905be03ec21b877f21823c046d0477f841a015421b805301ea0522254c4a902a918de0dc810e886f03ec16f843700b2015c09f8fa90c6e08dc6a5463780b2015c1ef90fc886f164c09f8059086d18d61f98566886f441488040fb85be016407d84371a0a01642c98d1507ba347221bc2df01f6016402b823719f503ee21b80fb05be016402b8c3b05be016402b83dd21fa01646bb40fb9ac603ec21d82df07ba309410680b7009218d40d5863707120774339864f1eaa1d5a31bc20d05be03ec1ee8b65164631f431a80db035602dc02c80490b1e36cc6e485ef05160b8420984eb0c3210ec3bf463580b2015465940fb96460a946128b65086e0b7c106805900ae01540248da11a9232ec06d80fb0c6a0dec1c490c51db118d602c863519e2015c02c8d49014200742c785ef1bc2139c1468e01061e18da31ac05500b232ec0a9830f0c692c8e1528c25086e0b7c10680b701ea016402b805500a601240a1814516462ffc6a48cbb19e203ec0a9830f0c6a0dec1c48ed71b7118d6019805500b232ec02b8d49016e028c0508097057609cc80382551886358403c8ef30c6a36e207dc1ab01b602dc019865b0cae192432780fb1f3a1d5c15f8f6097ff122c3ba82df041a02dc02483dd185a148c2518bff0f261e543ce81af082211242e081dd0baa19cc33787490c9e18e438184890eae089463e4b238eea0b7c10680b7009231c41ee8c7d164630b42918bff035e10447a74c7d80b2015c6a04b23803a01641458c7d202a163c5914c7d80b236ca638c01d0142058c187805900ae352431b828b050a36e480a8d608c6f016402b8d49016e00cc009801f043e09541398267188618dc6b04c25886e0b7c106805902da05dc6128c431d5a016402b8c3b9b023522612c20d02da0b7c1ee817700b2333461e4b65886e0b7c1068059012e004c6128b6502da05bc63883dd187601fc60c4c7180b2310c5c38cf096cb2d9421b85ed0aaa15442788f9b17fd30ee02c8b871879309621b85ed16ca1544278855505be083407a80a1003a01d40bb8bff066e066c70084c118760f7402c83f71b812ffe24584a30f261e543ce84490b8212143848fbc96cb10dc16f820d0066309403a817716ca2ffc21d805700b2352411b8ad704e235fa612c4371ac6309410680f500b231f40cd8c19188630b621d8796984b0b7c02c8057170e31c46128edf046e30b27a4c0a301420c741b94edf8bda028c04b8f8b04e20aea6b1c20d01ea31ce02a8053028531c61068177170e2d9416f8033014200745ff843b1876058c19a8ad69877015c02c8d490146025c19e833b046e0aec6bf4bff835602dc5e5cad91f3d2d96106805900aa32ec5ff843b16c92e1e0508097003a004c0c790b900f92d960bb8f9b0f2d10de21b81ab00aa01640d78cbd041a014c07a90990a7e051221bc0a5012e10dc22240118c9e036c3ab822100212c9e7aa862e96470a341428d6288ff028c04b90de886f083421b847f00a603d402a814516331514873447f85be083405b80330ce218c423f8fb315b3095456bc0131e911fc605180971f160aea23fc05900ae309411b8593185910de29182df041a02dc05180a1012e016400e81dd03c205b40bb837b086e30640b1847f066a0c7461d837d057630b223fc0a102da007402c820d086e30648258164886f05b466642df80b2014c106805517422cf406d82df086e2f1c23f8b650356044432786730fe22b5c5e28545163202cc56c4b198a8a148c029805900aa2cf40d581dd02ee2b668738b1095af148c029805900aa2cf40d580db0222193c3398097002602fc58c47f180a6016402a8b3d041a2e8416f847f16ca06ac06d81110c9e19cc84c8bc5017e10ec0ee816d02ee2c440298059012e004c03e82550fe21dec5c347f1817e014c02c8055167a06ac06d81110c9e19cc3268eab00ae2de4050801d00d20a141048e8f1dbe10e418781dd02c605bc5a6477b812e004c137807c8c6701a410486108ab717c41bb447f80b2014c21b813f178d10de0298059086e11745dc443780a6016407a82e3086e2c4404b801300fe014c02c8055086e2c4424580f51dce051221bc05300b2015459e80db08fe2d340d88f53086d11fe01b805300b2015459e80db00ae2de405180a1003a0594700816d01fa)) (q (ReplayFast.packedGroup 6 0x5dc5e543c78c66015402980110f2e0f1c3bd8b0300aa014c008863301f6152c29f8b43190e106c599820d006e02cc0bb805300aa015c59a80490b262cdc13f863b0c622b6403c463381f600441ddc0551b2e0f4c1eb8cb4874b0f3c5e9438d89a2112c22f43538e961344225877c863b3a1c2fa42e39ff614da110c53f1bc9028e2608164802308841718b23041a03ec0528097071a0d4c0518445027e1e0418e801101b614fc25183bb0f2e025c009902307490eee0d5805700a62ddc5c88bc104fe02f4241841b1d1d0e96052802107e60e143c98f4909860bc417485b2863b036c04b805700a6004c5ac8b5d04fe1f0c84c853f16da06e420d84831d1e408c80c401181b6014c024831d073e0044048808f011a10741dd863310ba0e942c68b6e90bb014c2c68b9a8c67014c2c68bb6874b029404b837d07490c7606d80a5012e015c029804916ee2d8c5c88bab04fe06ac05e837d10b9028e07d82e304420d4c3c0838d164604fc10680db00ae014c02480a3063a10541d0801116ee2d8c5c88bab04fe06ac05e8f208023036c02b8053009200ec0088b5916ba2d8413f81b71f3a0b8430c864d203218cc7778b5a802300ec06d805700a601240d58011171e2dc47ce82e10516193430c863301662e0c7778b0a802306ac01d80db014a025c02b8053009202f40088b7506fa0a0442ec3bb074b3be40f04011817a06ac024827f002218f218ec05700a601245b38b7b172a2ebc0d580bd04fe0b8430c841d0b1a2f3a051c0fb05c608841a98781071a2c8c09f820d01b6028c02b80530092007c18e8b6716f62eec5ca81ab073e00ec05e827f074a19643188633171221747f18253169e0c3c0b7815290bb09541378fb316251f5618d8e3a863b2c8c07d82e304420d4c1c6820d012e004c20a87d520461e0409f80db014a025c02b8053088a14fc251831d16ee2e445e0827f09062d8c3f8c1ab017a3a3a18ec0a1003a004c00f8793063a3e040b1479381ea014c583819b07621e4a3eac2e306a61f0e0528097088a1e5e2a285ee8f031e040528097163211123c0c77b00ce01ac0328053160a2c4c84a85ee8ef7019c032806901460284029801d003e0f1c5828b090642094c19e8162878f025c009902286a7088407d80530ef60d4c03280670f862e1c5a883cf16950d4e3bd80fb04420d4c029838d078e09fc1718b23027e2c9405e81ab041a036c02483a50f2e2ef43c0839f007618ca3c0c053171609b456b477b81f608841a98053071a0f1c13f82e3164604fc59280bd0356083406d80490f2e2ef41cf803b0f021f541dd83a503b618cc0b6817717161dec3e147d580a601a4033877917162d441858595072e15fc762478186a609fc05e80a30142014c00e837b06fa2ec43c0806b00ce420c5e68b511c020dcc1ba84c10afe0bc4302478180a62ef401d839f03560d4c06d8049074a3a443198b8b0f020ec407e43a58c9a0e9431d479781f608841a98053071a0f1c13f82e3164604fc59280bd0356083406d809700260f3c21d87d506f60df45d5879703ba05b40bb807f0f851f5613f80bd0356014c024801f03c219cc33b83bb0c9e186c03480671f3a0ab45c28b4b175609547f147978356036c02980490ce60eec327806900ce1d5c5c28b4b05ba3f9a3c0c053003a05b40b7901516a10eee339866f0c9e18e41d2c3bb02210e3611082e3164604fc07d820d0b262c941c683a48ab705dc23fc0b31ed50e3602985ed071a11fc3f887970f850ee62bd83890ab50e9607d80530442164c2c783b9074a17ba1dccbd5079e2f0a1d2c0fb0442083459182e30b260d4c09f8b250356014c15280db009210742ae828d0f02220c1d28bbd017e10ec7478877090614e45e043a5851a157420e839f0076004439a857b1d961d44341823c86a7015c0298b1d16ed08861a980fb07a60b8c591813f00ae33e4110859306a603ec1e982e3164604fc11b8d0286a7088407d83d3041a0b8c052809706a608dc22280b701b6148c29f83a50356036c1dc864f0ce607740bb859318550e9629181ab016e025c00983a5077310dc6be4353835602dc11080fb07a6083417180db00ae426429f8353077210dc6a343b98a4602dc04b8013074b193c3398ec303b90d4e171853f0a4606ac10680db01f6015c6118d4702ee3a5c21b422181f60f5c1e9820d05c62c8c09f805706a60e941108d4307a60f5c64182371af108861e983d7187e0f5c1e980571a8605dc03280b700660124009801f044219343188f3d00f108860d580b70066036c3ab8747044a08841dc83bb1d351e5e12a8b26874b0f4c02c90bc86a7083407d8b2305c60d4c1e9813f00b20e9485e477d8df2117a1d2c2e3099a0e9427684a4874b0b8c07d83d307ae2bdc57c80571a8606ac05b848b041a025c024801300fe30fc03281770f2e1e742ed87530e5214bc20d8483046e0e946bc858f1ba50d4e1eb83d3027e02940508021003a0d4c27184eb0a7205941f98d171ba233b46e58483095641da1a9c4a307a60f5c1a9877d1af2028c04b85ef05760cf43ea885d01ee1e541de879890bb210c1de884a8fab1f1c1de87d48efb3e2c6bc435387ae0f4c02b82371a850b8e07d82e307b20f4c1eb8dcf041a03d402a805306a60512283c17702de303a1a9c20d01ea2174839854303a6148c07d82e307b2) (ReplayFast.packedGroup 6 0x3f3e7f6869f05ae168c2cf8fce9e733ce416b4c838b52167c641509f9556127c53e5099857e170c1724ef39de6293a84ac5bf13813c06154837e97372e6c4cc89bb0932268a5cdd09517363c0284ac995093a267a779c49f1481329e52e8a4b1cee29ba53bc5d1061929ce53b8bcf14e64252268c4d1194d29de53b8ef3213129de54e8aa9092e29da84cca93091e2aea84bcd37213e2e9284acaa1092629ea4fcc5bd0b8616fc4fc4723892a2642258c4cf0a5e1c8c25850938856147a4d3c9a7136e13cc4d749a789f213dc4d34dbd8a523612689cd131b7a14a46df508785a20b4c0174e658b7239927f6c7551fd942162d1859f1cfd03f607e8e9303b9420e1ad8608a0fb16f48275079892a127c5434ea7809a3a9a83bc1f7072d41ce27c8a56a0db0af416b5023a15a17da80ec4ff21c14066715821ea02f0afc2fb90d70ed93d862ef8f60a02b1b041c14e7383ae40440c04ddf891a39ca382c6970e09374624287070e2930fe61f85990b46413a5e9cdd11bbe0f4c5e94cab81ea122c65585daa02316e4333866d1c9e17ac2d182d897ab136c5ea4ffba04e1db27f5c44d09593f8e1a485f89fbf27b4531834915993f7627f84f715753f567ea8ac709aa23ea7eac4cf09b623d259ac4ed16693ef67de88a709aa26c27dec4cf09b6229261fc5b5187d3ed62df85c115813ece2da8fce9f4f02a40b24c3f9cfe18542cf8c3e925f01dc4974fa189f2296a7cfc2cb06ca0ca27cdc4e109b223ea7cbc4d909c2229a7c9c4e5089e3e2e02384728e5b13dc38a876f16ce39f40a7872c9c1b0aa4706461f854a187c2eb4f81854a16527bec2a5192d39167228e069b9337242ea46d58e3e1b527aac69f1ea93dae1d8843b0452350a7b0c44b0fad3d562cf82d69c73059471c832c9ea72fbc2418bf69e9308fc7e44f4389f217d279ec3bd092e17543a887330abd3cae0e98fea9e4316fc4b54f01892a267277ec49d0936236a638cc7111113bce248849d15011f5e2db87d69baf375c2ec4ef1808a0212775c2bf05ad3b7e22484609db30eac2d94b2d965a17aa485c4f91215102603b84089daf035415d4ecf86660b2c1aa832a9d8708042a74ea18576325a74ece0304c53a5e24d8e9581ee2f0a743c4dd09c213644714cd189c22392470c49511c12f0e8368bc298cb0d246684c5798ae31940b88bf8992f108464b4e7f8b723f3a739c4f9219e222272fc4f920ad39766de8dbb079e36da72cceeb0ee538e60b28f7c9c4f12444754e2185960d9c1944ded9c6e0ca40e381649bcb0c340a14de19d96375e15f90d89ba7019c0328179205215746004dcb9cbe22226e4c74b0e2637ba6e0c1d71a4d365e65585d49b03171c27f86229afb0044420483f802220fa40dc011103535b60e383749ac70d041724d61868239aa6a3c5a905ad345e2e483490bed34560f280ac8ee31dc42fa4d039cce3d8a680c3471d9639647b14c4398861dba67cce690bed33c60e280e902c92f0e2ea874b0d2e1be45e14ceda1b2176a668c699209930ae2ee8c2a999b075c0c04cad9ada34042948d7094e7125424f8a729957409c3a54ca788963eec72e845e8e47396c3914c97885a165263ec44918f92c0e581814a992b3f44646ce671d8d1da63b485d4990f13e42984c839f7e117a63ec5c11fbd31c6380869f2099310e3a68eca987f393c16c4c3b8b6a16dc4d14c2d837a02b2615c70d0e963b2a612c04d1d41308e18582fe983b0d1c39e4c0f8bba1c343a58e068f8300443e0479180221e425ffc465207a0b6a5fec01110612f560eb817a979f126424d848d15092f360de82049797318c6468529191d2f0e23085a905b12ede2db80f7104d2ebe76785da9737126424d899885c7075c1714b9581663e7a5c7c1b31d3918fe0d9863e971702ec8494b8980ca421a5c3c0b703b92e160dc8fb4970709f477e4b7b817639ca43bc5c110ed211e036884696eb06d48424b71883a40725b6c295202112d622684b496cf133c7ee4243850e090a5b2c0bf1bd92d8e20a8dea8ed706ec3b5476585121d923b1c0510ec51d76018875c8d4f16d43534b61899e3882319c1c90c65028e0e480a296bb0d243984b5b839e3caa444c4d711112d66064902296a703147c94757809a1d5a5a8c3331c711f5614d87d4969f07247d04b4b898e16c41974b4180ce01a47e84b3988660a740564b37889e2cd60828472964f0c941cb4b258bba1d02591c2cb06012c76259844d0f912c661af90889617083c1184b0987e615b2583c5b106092c1674a805e96073db40a64af98192020a57bc433039e180c28e4ad9841241f2441c047021121de24884490911141e2838c1d19a12176274846e90b3172c2e085c715a5211e02980c31c4d1f0e0618f428f27113c263478189aa39fa18ec5bd06391df61bc837706660cba3bdc3751f2e0dca319c42b09821472202c4eb1c150f1e0e5837687770a4c117420d841a211c24a8842841b126c248885881f713642024011841a004407d805500ae0eec1ec8ca707ae33042c9823719550eee02a805316820f4459d420d841a004407d90990775083600880fb041a18cc1e387970a7e152c02b80550ef61df40d78ca90b2608dc656477d80aa015c3be477b8a96015402b877b0efb32542c98237192d1dee1e9877b012e0154009902317f91dee05b80330a46)))) (q (q (q (ReplayFast.packedGroup 6 0x36262ed8df50e961a5c76389a513360ec48a84d559b12355411b8bdaa037120c80d5167947e0d0c4fd495fa2ba257a6bacd75225601148a79134a2cb0d1c1c047178e2e067412e51639e0224428b0cf011fa63b1a8afc74b0eaa1a5c363837f22ba3b1c1548924a2bb0aa4489514f810244fe04e83f2a26b159c2b68211229d35d68958e849a7b34f46ba8237176537fe1f8856697af2f5c6c382371aa536fe6938dbf06fa361a6d5c5bd1d9637fc6d54353a27e0d4a87ec5291afe0df46da8bb107a636e26bfcb971af20f4c6bf4cad995a0df487e4d0f9a1e2d7a6d8cd931b5e17cc6d8415b82b6131a895c26f2239267627c899d1b9e26427b0c6a719da44d20f2c5711ec105660ac836703ca074608c81d09ff70c241a081c1028a03d47fd85f693ab44ac4ea4bff93862ffc55749c5868e27124c5ca3709f228a207dc98b1d8e03ec5024fb38ae209926f4c9a5071a26da354c3471e021aa418b498b931226044c28de9131522068a7856689fb22041a3834b10122894516880d09f9329e2b88fb294d729ac653515b9d8e27fa8acc49f1415455e4cf8ec714390c1618280ed0b6545560409153813602641ba5151934a26f44cd89af09ae38fa8a7c56d229b160c129514989461552689c3471a250b361669148a29724e44aa8499128544060e6814a92af25744a2893b129a256c2ea8449220239da4a9c95712a613cc4a6511da23a15a28a4c2cf005d451e150822ea263269c4ca51218bea17ec2e28a3b068e29b207dc4f9141a10ec07d4d7189b244825d3cd39174e08dc6b849d5940e0d3c4ea5121887614da535ca6b14ba13cc532511f888a1652440c4f709f2269c55a8d01144521a6440887509e621a2874c44d09fe39da6d5c5f7228e17d250cc33d1f32286250dcaa3143629a26d4cc371b520fdc6d54df58e021bfc34f87531bea26f46fc899a943344742b2823f078e0cf42c685ef099a13ac8a4826f1431355e6e789a49433355c53985731b9a286488f914522523bce6ae8a689433381c39c874b0d2e28641a38ec71c41286618e8ef321d228626abd1251aae452c84fd1312242427a8a5cdcd200645026abc2c11aad44968928a38a2930cf42f784eb094945168a28a1ea23f26ec4da84f7223d451e68b8347139613dc4e450138bf6404c56584f7159d45161d88a14a28725cc1d88970a2832a6c1d88aaea27f292c1d88a54a00733b4801913d8762266a89dc2c119d944e651091379d8e269289ac34712f144ce2d883009de7283c27f8a0c948f291c5248a53093229a2523cef3093a126c523513195362abc24c8ad0a243127424d8a949437286c890435394e229bc52a8a6506a63a02897cd931ade0df4688512d868e0c4a533d07314cd44ae1a483471399286e53184f714d1286650c84ff143539c64f689e513be39c44f946a58d4a1dba072c0e501ce16ca0f8c1f11c3534560f88d149aaf355c4db51299d8e0d1c681512793fa280c73889fea24b285c6e78a20939f3bac4e7480b868e202c27c8800a24741147654e699cd2345a720c2291c81447610d84050ada10b403983c7067a160c2c785ef04f2139c2768191032a066403d8ef507e6008401583ab015a44747c68cb4a23b145c88e512194c6294c7388a48a23f447c8908c431332268c73889b4a243266c4db8e711349447e4dd831d137944760e8811905aa42562e985b29b5b13dc5528dcf151935765248dcf14a5338e6ca8da51b5a34e46718d5d1ae2014420780c10c7f082431f4a67948e297c5338a5909fe0ef46d24dcf8876373a710c9891302261c4c184f71ce1355e55189bd133626944d38e7099b7115c2634cb38bae3b2c7da4b4b8bae3b2c84a497b86863d7a4afcd571a56359c66d831112f608a44af43c7867a09342b48cb3078e057c2738b4b065a0a8c30181cf1ef50f1e659824d0ad215b4216833d07e638842bf858f0b060c347e08279032206540cc8ef5065a0f1c0a14dcf876212646e7511b89d617ba621cc4321c1400e67689a48d0b1a143374e218042093419e82cb1c420ca41b290030b1e01ec13c5119839632d27bcc3490e7132d62528144996732d4126856d0ad210b403983f30042093419e8cb306ae0cb40ac858301590d5e1ab8f78996b139c7194cb3867a01ec1598278927b24f424e8491126524f649e849712612cee65a8b3b07ae32ca88bc15f099144562e28abea227026c04c8376a1cb40f41c6475ba1ca1d6a888c36b0b0e181a887c2b10735443627f8946a21716a425747698b7a1da2884c14f1f89441e24a849b1279416682c87489f8b12547e251058bf22ad2881c23f04bd4406381874888c740f4231450381261c742814fff8b8e113427f8fff1cd541b6836832aa1ff0af41954e699cd23baa87ec5291b2141ce27b9072a0bf16a482f50fb9fa60b6287cc42b0a31119607a8464a1ef3e541e450e9876237366e78dcd07ee3102442c95d110a252a7e2c5c11f89439e05484449d2302ac14e8c5a8d9f3a4436750e59cb612ba738c3b108761264738838ca127424c26450df8b8a2a0a86bc09d0a3d434e386876d0be9433e2e08fbf1c7d43161d88e3ea1730afc7324aa389ba2a8a256c4f109591bf624c83b10876117c20186e90df942de0a7819aa15b0ec41c64f17833e3c5c0d14fed87621342551c4d909a62a8a2cec59d0fad) (ReplayFast.packedGroup 6 0x44ba6e7c31d0bb61d246fe85bd0bee0cdc3a58697030e12946d683471bea3d841548d069b5736ac10885689b9b34540cd4dbd82b217ba6d6d1251b5a3b1c5024dad89f244947638a009aeb30ec64b409f812a027c15d4cdb82ba336a675c0ab19d532d6776856898770564191490585220a5c2b443238bde0cdc65a41e58522094a0acc4ed09d629cc1918159031212c427584ed09ce13342f68d7503a61c140f28eb30b2a15cc5528a1b120a0d048758c3a920b3964809432389ce0c8c1a9ccb515490c8e0ac818909d613b427384cd0bda12c4191824f1cae1c1418085670ae6176c3aa86c703a60d4c4828383070245741a090ff19d924162ed87550d8e3de439c834106560af41658ced1dba24121a9c5db0e961a5c1a98e210e720d0483641e5a28207926d5c5950ad2111404d82529b530264873415982b235d42738aa482b313ac2768a731aea13ac2738705060213b42b3858d02b201ec2528da882b3139c6ba87050602159c2c68d7509d6139c191824f1b561c1403d851702b20c8c0388bd70026010406b80ac9b5712c41864d079b7a341a309c0a70c2535d625884e706460a4415d809d1aea3bb20f2c95d155e07945664d7580360fcc687c58f0acd33ae04e82ba89630cec88d833b1f320cec25885ee954b44d43828300896307cc25847058b02134664b8566896301ec2588aa506760ad413c839705360d0486584e7099a0c2c76283790336026405481cf027211147ec856514e615cc6e68ceb0e0a45046d684d1188d33ae4fc86a70baa1dbc3a54ce3813602ac88f4cb5a00e32b62c78568994f071c7004aa589ce2a940818bd79dda0c8a552c4e7096201ec0cd893f1c02026475281c5196924fe0148fb689630f1c258472d988e3754268c3fd1bcd12c653984cd09ce0cec03d89af064608fc7768047033640a40a78325064e0e541cb830b054a164c2c7856707d218cc2588ceb13f217543a5871309a226dc6eb89ee89a33eec702894489630c2c39684d1127e13dc25884a5188e0ff46ea44d195522b1c0cc84d0927f2a345658aa51ed627b2396c5dd0b7a381c3a5874d0e262f5c39684a5194e24fc6e7893497af329c5eb4a6b992e0fca533ca671422127450e4a678936456251ec5b5181d257e055825288eb036c08843238ad215b42c083019d0a0fca0cccaa907622a4a0c8c323212903ee20b8dd880f701ec07d906f03223b3c0ca819909da0cec88d8ef51dde0cbc1968359196a0b4c08d407b81f60cec7cc80fb0676446c07d833b1e1e03ec19d8ef51c96139c0ca830100f60ad41cb847521960c2c88c83788edf1a5c37c876f1d8e37a489e89a48edf28845198ea9142d1c1655489bb15262b1c51b83b121ca3b1a23ac0ab054611147ec43ab87560fca180ceef008a087c016914f0ad903ee38280fa83270cdc7cc40fb81f60414022819303ea03ec2768473089e3d5c78185510d0e02020c9c1931f3203ea0c9c0fb09da3bd40c7819703260cf42398475088e16b42d8844f08a2122c28b83cb008a087c777820f107a15a41f485730b1a163c18083410ede257c5688a9b12ba2b4c5388acd15860aa41de84f31b05257e809876d0ee61a5c38986c712be298c8338a6892bf458c51e8ec720ce28c23b7c5db0e721d248af870314d50c0628b848b0ede338c180895f139e2b4454d8a71195a343a4e7cfdd156a13e4563495f8a2e176c3a587490d2e1c0c4e7895f14d5273e6d58a6692bf257c76389ce8edf1dbc1864ceb95362abc7f68acc9877286c5518fdf069227cc27b8e7097af253c7dd8940947b3c044aa46998d320b5a515c4dd178503ee07d8705878e0cdc022821f1c7a06442f740fba25603ec2758705091607d42aa80451e0527fe2b985688e0b44ac022821f005a1c124d7c5b91875216642c911492af16e42f587d70d3e3b1c8a2476f825e0c22382c0fb09d644ac4ab911b008a3c0c797855109e2087c0148eef08b238ac2b485bb0ae61dbc4d785d5159a2b4c4e18aaf147e2a6c3828ac28edf0c743b78a63149226345038a6d14a6296c382c44b1d8e1c1473b4957808a3c0c10f80291dde13ac77a80752236063c0cb8f2f0aa215542788f670a1e27fc0a1811b147a16ec17e85690ae6163c5158957135e175453882a9228235a251ec20f042601148aa830093ff13c4022821f041e084c7778075061a04bc4ff8e2b0b760bc42b485730b1e28ac4ab89af0baa2b4c54d8a7115860aa41de91411aed28ae18e876f149226345038a6d14a6296c496857107620b041de8f391b660c44675476f8bea1db43b78697143e3b1c4d149af8e961d2434b870314563b1c4d789a5138243344cd4a2b947a288450b90cd14551dbe3b6876f0ee61a5c38386c717ae0d1c763916297af28a451d90cd142927fe2d6915506111b9627c8984831706140c5814c81f735d4895913514e60114040809b204a454c06380c501323c0c1f78e2907d2139c77a80751dde15a42b985ef031e147c2638447094a362469e90fd17ae449407d8e071de503ee3a587510d2e1b9436e80fb1d8e27fc1d889fca24b26744c450fd894a36fc1a3898b210b3b2c3538755068e1b1c6fa8f6109f243f45064f619d961d2c34b86a7068e455c7b089790ae2137484250fda1fa3b726fac92109f2247a6c4c4a5224a36244ae8ad1155e2a6c2b884d90df9)) (q (ReplayFast.packedGroup 6 0xb9e3e0883f0b7617443f387eb057e42cc81582e68fcf17443e08839107e12543f387f3057e43645ec47e7907220fc24a87c10b761f9c2ea87490d4236b415f822905cd36b62dd84950ba217543a4870309120ef43f247e7907213cc2e884f100b2015c02a844908fa32946d68cdb0fcd36b602c805500ae32942e882290fd9336e2d68cda9b570b1c1724d758ae60c726b2c55d063935763b482e120b22f6269ec05505c232c2635c4f90fb921a619d884c81f30164029805716f204e409f8c6b19f603dc07c80b703b63adc02f4857907221a427c84f710ad344e0088cf899b7139466d84c699f320cc27c88409117222c27c886299b7028400e906f0bde0cec0b14c8380b2015c69884831a713106241800298770b1c1a182e4981f15fc2b34bff8e961be485f4839802220e25ebc3351fc12e2e185909a90f712dc2b3484f841a213c246887a81f713c407d4b3789ce445a423c1cf108d2a962738cda90bf139442f4619809a1862307c0670c1d29ae02690dc8e8f0f7401a805e80072e2c1eb8e2f0e8e003c0018faa948f2cb412dc25b204e405250dce4f05b528662698614940703dc73a49ff89ba43120a9c65902a5257e7288e7490bb128c42e495b9fe2175a2c2c5851fe5255e2888f84929b0a5c806492586c60d84056491f89463b0a484d0fb22c921660eb84db0a611dbe27b873089630bc42d94323818602020f8c34712e1040e2de885880f7073c1ba402788421112010c02109da2422010c90900f6040c19e876f04f201c4010883f0962133427384eb03e2092448f8705143200ac68a85951b52380428e819b01ea249450d84a514e60c8c0134925a13e45045ff49099c16040a3b7c10304ce447227ed16714e10086081833d0bde040c25884cd09ce13ac01081f1094a145c539876f004f447450c90070b2a36c46d487f4804313ac27384cd03e21dbc765874b0d2e00845cd8ec714cd008625884cd09ce13ac0f8876f124a00840138909094a0c8e27584e70a2e12c418682dd020644741248a19064608fc8149007192e165468a8da9088a3cfc3fa80af1a7a13f46df49459b5214723b7d09f0ede1d2c2ed4925820607c4258891f89ce4474191900714d524265238e211c0e1d2c34b8ec7140a280c27b912688cb267c1c689b0864728642b341f1878e040a0acc4f91d7104861a38cf91d8d040e0f8812102b201ec2cb848b064607d42aa913508ca16340818cb48dfb160c482859488cb153c260819a86470c8c552425f8b7e40b20f8c1f104be048424581050d5d097e539812083e336b41a94199858235d2090c1f10332048488d833702b212c4191825f2282119480189130582249212fd1351c52097c538895d15362b4c1548d77077a2b0a12fc25f08cb26bc23285e10bb61d2c34b8571175e137489b446592fe28842b884dd1f9d097e4a2895b12761374740874b0df238fc4a64199833207c60908159166e446c19b83528333048488d8337135e148c0ac84b100f605b41a9846503e2451412f86fd068e45840cc89a28dfb294c1d88a4884bf250c1d8893883e33b2c3aa86c70dfa247c12f81f12285097e12f8908923f247c4c183b11301247e765874b0d2e247c48446fd9d961d2c34b8bd70762241c763891a88cb26bc19b8465135e177437e8c8312ae268c4be83470ae2137470646fd92862444491892d09ba3b1c4af869d088e414a232c3370a4605b476587550d8e11944ff89091882097e2f48ecb0eaa1b1c3a586970d1a3b1c16b82c305523b74780826504be06b41a58c0e88cb3b2c3a586f9066e2f5c61d84650df9255e2ee8957068e45824abca1f0ae2137430a905f12ad320e4d7898d14a6281c160857109ba4182620c1f109ba25ca607c0b3048e1a140ee49ff9c0e1d2c34b8909123e13744c1491f89ba456a484c571181d1bf670387550d8e1d2c37c86ab066e1bf448484dd1906117c224891f22ca35d40e990b69213242448e8d01068e08fc4ff8738987713745ebc9092276247237ec929124e137471f892a82431bf4090499d8bc225fa4afc34722523074763823f029e1a542b484c71bfa15cc27885fa910b08444af46fd82b236f419b86fc8e5b15c430a46fd966e0d4a375c23f1ec51aa611f89fe880701bc038832e83e30d1c7804199876226620c3c4dd09b22aa2090c1f102b204845688a9b155e25744d791410ae2061c1f48c3a830f10ec26b86fd08061684375412183e212c40ac807b064636b40cc80f5226a011c75e8bd71dda087c2b482130ae616342c185ef030e129409084f122421db43b986970d8e0b6c4be898d068e458a090c0f5098e16b442c86a91bb20c34090813506121cb47bd8ffb133a26ea354c923128625544968347110906666d68159064607c441f84b100f644d403985ef0e0a36ac2c685830aca37340c3c14f0c66061c6b684a51b9e1aa46208199228a344c6ae4c419af6095c62046a99aca1aa44c54dd99ab635bc12b8c369b9f248c4aa8d1312591aa664a86a9131936b60ac850a9b13074c0cd4d75868e0c520f8c15903e230ee2f78337107907c62ed874b0df230ec0ac83e91aea07c42f783371b5616346c4900319da45426c4c5a91b1107c66ba8e290962176c3a48dfd0e961a5c61d807b0b7a36f419b8dab0ae6163418e85f70682373c2528dad210a01040f8819b026a) (ReplayFast.packedGroup 6 0x39d481e888880931f040248011107501260a98049107e36c407c848b014a028428f8839027204fc6be84f91aea004402b805500a613e418e820d195233f45c0820b18dd083602c80550aba1fcc6908cbd1912082e05b875700662c120a9c049107e36c4245883917b21d246fe80110b8216d405280a10a3e016402a82bf1afa177427c85f9063a20ec0a982e10aba32f20a9c05900ae01546a68ca90ab212042d540f9891620e45ec87491bfa004405280a10a3e054c07c884082a7122c41c801110822f643a48dfd0022015c02a85f906820bfc3f240f980ae13e407c85f88093012405280a10a3e20e402c805700aa35f42ee883f0b6a16f43cc8e070e9237f46d884f90bf2378c6a98cc3189236f414584811aca036c0db810f04163d6a024cd7d014a028428f883900ae0074009801f009204240b6815309f242d44278d53002208dc6c3821f04aa09cc3ae8c4682a7012407a87c7108620e426b90bb1786218a024c0491b6103e669e8d388093012442b80a50142147c07c815310e20294050851f041a20e42e380f5020a09843fb904d0d2a37f472d85f51bde0b162b9884a841b016402a820d1961098605280a10a3e20e4099830b10520d2c693420d9b5e11ec6d2415381f2171c41c80f5092a365a07cc5c71072015c3ec87cb092a11346a98d5d0f6a03e4082878481f31f2c41c80a1003a05b40b28cf502a21ee47678152809320e405280a10a3e016402b8055089e139426387e701f2171c02487d9092a378c6a98cc3090235743da8dcd0f0a308c0a9ce1f1b821ef2024c049107220fc2e3844f09ca131c0a780f50142016402b8055003a12546f18d53198612046ae815302da08340b1830f209e1da4162828b036e3e7435b835082a7015c22784e5098e028402a801d1b9a058c3c482cb19b60c2207cc44f107203d402487c710c603e43ca834502a60b0483e40f98b7a113c3e384e5098e053c07a80a100ae015400e816d02c641bc40e81d717aa319407c86630fd60af46fe8d61061108367e68bd481f3242416c83450d3a19ac5ea40499072012417380f882a7122c6e6820c81f3012407c85ad107209840a9882884c303e4024848b00aa014c1308e1f029629dc1a5c86310720294050805900aa222c28f8ca108f63482130c0490b5a054e0a9886283b342ac8b241538916373442741438b5e16b40af8261066e1802024c83f01f2206c0a98839009213cc6d840498092054c0ec81430b7617543a586971dd61fb20a1c5d110ad01260ec815301f220e402484cd09ca139c70f801d002604242dd85d50e961a5c02a805306963a5c0a1884309f229dc42a434b803a004c08484f100aa014c0a1879509f20d34186404982a607642dd80f900920d2c15f904f01ea0b740e9805500a637921a5c83900220d2a024c1531072076407c84d900910d362e8834d0f450d2e67c85d10fc90d163ca8261100101262dd88390baa1d5436383830ea61ca429b80c100920e0414081bb082216b4278874b0cca1aac1a286390c4a131c0a7801100a614bc70f834b1f8e2f5401b83ff00be2b5473f452f8b7617543aa86c707020d042788f330b7617543aa86c707021d2c34b85ad09e20984405834c86970d042788f330f4613e43ca4345870e1dd20ecc15309e220e42d681d90f6a17643a587550d561b1c1a287dd0f8e13cc3e5834b06823cca21ec5af0b5a131c2f6832a86970d2c13084e70f72131c1639074869739b43c24345907213e43e341d98ba231ac3e34153907203e42dd80a5014201242ea874b0ea61a5c35587291b6214d416e85d10a3e054c3de8779104a20b43b4831d0ae60a3c2ba8569047e13642978531087a06b404986750d72076c1a88e7502de3f420a9c5d10b7617543aa86c700ae014c6e7834b02a60dfc1528ba705e234fc11b8bb482a717442dd85d50ea61ca442c87a303b20b743a487030e961a5c1a68875089a3f1424381b11d3e3764326834502a50d362d682611d8e205a1a5c5bb0baa07643a9872910b20b740088013003e1da418e834d068e0d2c2b98dd9100a37a46f3878c9bd316b413087fc900b004c00f88051bcf3f9410f4dd98baa1d4c39487490e061d2c38984cf089a3f146f7852f090e019c2068ea69b9f16ec2ea87530e5221642d785ad0fba1e143b4834706821ee419b8261065644243e545358b7617543a5869700221f0477587e483b31d5436387530e52076429a80c107052f6e19b832a90970fa42b340f98f32212c07c883f1afa1da41a08bda8f331e6441f4dcd89da3fba6dec05700aa354c1708cc299b70d043b44c838d5636b2611c0a100aa014c00e830b10da0d540b181f3020a050a5edc5d310db015c02a8c22909703e43e0883f10721e642dd85d10baa1d4c39484d90a5e375c21d87e49023054477147f380b2014c5e4855d17b51e6641c82e7892a36c207cc7c1107220fc17387e71b6216ec24a85d50e961a5c27984f101f221b43cc8ec710211e662e887f30b5a41bc13084e50f32212c3bbc0f7209903e600885bb0ba212542ea874b090613cc0dc84f101f21ddc66d88308eef004441a40f98df2125444480f701f2320a3bac775168209843bb4c838fda21a43c440f980220dec02c8057190608a407c8d4a990708a46414db1802220ca6d6c2c10629344e272906e85cf0b9c3f3cd131071))) (q (q (ReplayFast.packedGroup 6 0x3c7a089c11317de3d5c5f982df9c52072e8008bf082273d5c5f98f1917c6013c0d3811317ba072c0e281cd037e2fac5ef8bf717c20a2c03380bf05be2c041eb8e16800b017c00283c285bf044c5ee812d05bd1d9e1e78f7085bf3d5c5f9811317ba06fc5f081cd17ee14a45fa855307aa11dc54041139eae2fcc2078f1917c6069c16f8be1017e044c2418bf7039e07245f58bdf1fee0a2c1708efa878b38641e241139eae2fcc16f8be1081e02fc0018b010226361a16fcf5717e6103c78c8be31b7a06f40e181c116022f7c5fb8beb0176120c3b341139eae2fcc2078f1917c611ec0898be11b7a06f40e08b0117be2fac05d876682273d5c5f980bf1a7a3c645f1811305be3d427aecca116013d6e20d8f5b17dd3d5e7ab8f3f16013d6e20f841717f22fc41d3908a9eaf3c645f182371e393d461708bea9e7315945f84f2f817a02e478fcbe11b7a2c0216fc1a70396071c0e78bdd1fee0b7c5fb4f1d8b262f9a78cc0a720493c5638e86d29e07164c5f94efb80ce1862779cbed17e20fd45f94ec38b222f9a75cc47b021e2fd40d5813f17c134f669e86f50ca93aa60db804d05c2002431e8eb50cfa00341154009800e00248584e9f84f60a4c14a8be317d608241708e99845619fc8404e8186fa18e433786410d760b741798fb11e822f741878bdf0c32076c06c8e589cff06ac0d68bdd05f22faa738c52303c139b61c48b5a9c2f104470b4c83839e180c2b28c830a41033602980cd015939660b68162850306b414086389c5701a4143863c823304647288e2b1ca7049c5f44e51825e2fa208cc12d023138de13f828517ce3c545f24119824a38dc08c8bf29c6f103c2068d7d9afa2fba715c40b029a0bdc175811917e6103c87b8bee8233046406a80cf17ce2c040a68e2185e6387e11b8be28233046402a8ca11602053417982f705d62f8c70f8bef1f2a383a70fc40b082a10745f88bf900e602b414b8e05846e2f9a6fac3a71c1d37a65f482f317c5379e2c78bf8842b09ec13e827f17ca08545f14de587aa361a6f1c3d707aa2c0409e8bf49bb30bcc5f4468b85121a2a6e7c2ed17d1370616e8be51fce2f7a6dec13b17d136ae11b8b011aeb35d479f8bf29aeb0a342ae841d018208dc5808be9028204ec5fa8be11a7a35d43794d8797ea05045f44d7d9c522fc26bdd02917c935d638f85789acb04ac0978b0107b22fd26b0c12717c206a47f48bde9abb006c7084ca182562fa263ac31b067a3922237c46f1b9a21ba5e8cbd118ea2efa5e8c3cf07a62f42626c7eb189932761be8cfe93ab32742928ca089fb275427e41db816e076a6a9ca5311a203dc4c6415b89ce056a645cd5319160fe45f94d5387fa0fd45f84d3f8862451c01683c8822706ac23d81129a7b103c29683d5087d348606d8618982701a46094cfd81763e22362c4db0d8933a67478a6b19b7003c1e04ccb8a923aca663c1ed0a9d32c60778162938b0d244e242638ae2098a654c44d0909216e2ee85e1142d21262e390de8f03075c3c04845908a124424d885a908b211424a8848992701dc07b8180991311242488460900b141c402481d903a2d7260cc4f31d71304e143861888070ccc2014909858224223fbc17518250b8e60c87f6812b136c1714015812a005470d4c838a3e138c2644c6f82e20772635c07100de0ccc19647638ec63c745ba4c65805a00ac16a4c6398c628b426d88c498c7135426788c6964f0cd4593827898b3136427088c682c300ac12682d31fca15b471b842d02c20fca62ad0290ad1314626d870c989713047114c498b8640b47754c238afe422260bc6cd0e15305678f8480980f09347e44c0581761d1a600c8fb01ee2aa25eac44303fe15525e1c0e301452ed619e8f98975f0d041894ba782a21cf25c3c3dd1af52536219894c970308a46d54b69836206a40da8ca0960b012c5824b33817202f40608b68960b01340288b3c95ab06c40d48b3294ef18041af9089073207f42c248f989ca17ba445c4f721c121d62e084f31c8d03f606d81ab01f921c627184eb02c921562f68278864700f419147eda17e112472947eb90aa1fac3f6486381c6039c2634857835206bc0d68ce890ab05dc3f6482d82ee05bc60048298b5a44ca412c423079920768559064902f1534069854e9017202c0ba816f182d202e603817719951fde3fb8bee8fe71fcc5f1480597ea31540b88c629003313c0b88c5c8fef317c0b88c508fe7312c0b88c588fdb30540b78c048fd705d466346918082406217ac6750d21085e119822f05ea085a03cc03100f11f9e06f81108fbb037c0aa47d98676068210cc21904a51f2e25381648f8f086472447bd89d217ba3dcc1ad19251ed623d84a08f6300c402f47a389d245223ccc2c706291e56034806718051e4e0d58f19021d1e3605f8f5c8f1322dc11488f88dab1b542bc4785883e15f23bcc4e30a1a131a3bac2a104651d7664b8eb28db303dc26f8bc28d7313cc3d846b789b6415a323c42b07e518060f5835d073117d619c8efa8b5716d42708bae8ac7070474c4535837211e423a45318836423a297c40f08f6423a240c41507420f021a8c527035e2e1a1a6c0e901450d2e0198646868b06e47a842e7819e14fc78442738192108403f801b07e5098664186c0841b15fc2b4420b89ca1e4a0a9c2290ac503e637c86d8814b) (ReplayFast.packedGroup 6 0x2fac16e8be700c208845fc814f024e2fbc0158017003a008c089841b082a2fdc5f886030aca091e1bc90870ef9055e5f380611e5e03a45f182fd024e2fbc00e80230226102c20780ad17e6033c15940619e5e08845fc80e917c600145ee81b1024e2fbc06c811301560a8c14e8beb17ca0b84188806105fa055c20d84a717ee162c290422181d22f8c0028bdd024e2fbc1dc822117ce3cbc6ba851f16020b841238bea84430ee4055812717de03a45f1855d000a2f740d880d902260a4414a8be517d6082474f831105c23a6423d87650a3e2fdc5fa867b1a7a19645f9822102ad0ee60938bef01d22f8c2ae800517ba036400e8023022616241dc80af1a7a3cbc2bd80ad17e62f9c170842508422fac5f48bf717e20e247a387628773049c5f780e917c60ee42ffcdab17cd0ee60028bdd01d22f8c28f8be905c22fac0938bef083a06c40458067009a190438f85890aba044c1dc451f824e147c5f74589824e2fbc20e80e917c615740028bdd0362019c04580d905ba18642bdc12717de00145ee80d9003a008c08980af1a7a02b45f9842508422fdc5c28bf081d300a407483bb9e5e0eec5f340e98af600a407482fc8af7049c5f7841d1ea22fe228fc41d05fb00145ee8067036203640458618859f108c5f942b3846e2c02123c2951c09090e0028bdd003a008c0898f7701aa2fac78682e117c5049e01583ca81db19fc56c40eb9d6a03a616e823080c3197c35d868904120b8412182a91e810016002806117f20a5c5f382a117c608dc7ae406181da00140308be705262f8c02780e917be03ac033808b16ea18ec6508be9160202dc09340ed81d22f7c002806117ce0a545f5829117ca0c441498be30412022c123406180c22f8c0148be905e608c2030c0050136005c11b8dab160201845f740eb800a02ac0748bdf003a008c0d481b317c22fac6de8b6d053e2c0470f8be6800b0acc015800507922fba002c023003a044c15980ad015e00145f5858917c6013c0748bdf00ce022c0758bf90aba36ac20e8be716da2f840d48be90c820bbc1c4871f0af6444a075c0eb17ca16342b28ef281d703a407580ed022600145f5823f0b6617fc17e877c85670acc2c48be31a7a14145f98bf908462fbc6d58f1c856700145f582b317d20bbc6b042b3881616245f1804f01d22f7c033808b0c82190c38f86e305662fe428f8429059d147e0748bdf00ce022c205858917c6013c32186e30566159a167cbef0aba15e2159c40b086210cc2168bef17ee0b3c5f840058b122f8c02780e917be019c04581b3000a1414159840b086210cc216864317de2fdc5f886e3059f12ac6f542479d56091a159c023003a044c05680050a0a03a45ef858917c600ac15982cf0a3e2fc2167c02b000a0b3c8458bef0a0a03a45ef8067011606cc2c48be3009e03ac0768023003a044c05682b30c861b8c1d0811307d6129c2d985fd0a410b3e002850501d22f7c033808b036616245f1804f0056008c00e8113015a0acc32186e317ee18fc5f884ab059d18fe5ef851f809e159431f8be48567147c5fb841b0565147e089908b17de103c5f984430afe147a282c01d0046044c0578d3d015a109c5f9400581d22f7c0d9858917c6022c06c801d0046044c5fc8005015e34f40568bf3084610942108bef17ee2fc42ae85f309561dac23b8bf50a0a1cdc3c245059a7a2fcc2128bf708422fc4255808d0ca21c740aa850503aa04a45f0476ba03e3c543b5400597f203a45ef8067011606cc2c48be3009e2dd4320871f005600145fb8c410aba0f2c5f74c418be6022c3c2400596ea00ac7b38bef17d216245f1855d009e03a45ef8067011606cc31e86290da204ac6b2800516012dd620e84191af916266ec85888117022c13d8661805208ba2c4c02904690c165ba8bf081230f5c6f28b0081172f8c1428be505162fac0458325060a0a345fc811301222fdc2b1c6031906115c290409197c60a145f2828d17f215945f8828b17d6022c1928bdf061e024406c802b09562dd433086e3059f0fac1d082b3a1162fba045cbe304fe2f9c089802304f60c140668b0105162fac00e8b6d17c202b471b8bf3050a2f941468bf90122022c01580291c920acc1b987f5059e180c7b08bf701da422c5ee8c4117dd0c1600e8be31c6e2fcc13f8be705162fac1468bf9011609ec06c811308662fdc2c48f6b06f2158c1ba82dd059e2f841bd83890a520c1417e879317b93dae1468bf9085a2fc42188bef074210cc5fb828517ca0a2c5f5809101b20c3c1928bdf09562dd433086e307d51626146858917f138de1468bf90226109c71b4f618bfe16ca7abc1bb1ac20bbc5f5437786ee15ee2f8857a9d330a34241855d1d313d4615090249a7f06dc0268d3d1eae1894314864b021e001c7a88bf91a7e2fbc2078d7b9c5635ea7abcd3d1df53d46209828f0c793b065f581b717ba06b4093c12717c10f0e2ae83c2878b0a5c76042f9816e017a144c289037606e40d78beb17ba2f841eb841d05f234f40948bf508ee14941e242f98aba2f8c17c8e8a85130a242ae8eff8b4a2f8a144c069051210740288d3d0c861b5c31c862507ae3bfc39f4a6b94d60f026aec3a71de5322e7b383a717da322c6ae8f669e3f044c13d8283019a2f9a340c68115b13c6631e86291df71d1c5f64e199bce2f9a69ec0bb017e)) (q (ReplayFast.packedGroup 6 0x2c0402682ce802b0a0c31e400b9e7e02445fc800b17de3574845400b802a2f9c10a8ca117ba3cfc5f98dbd17c234f46c3840f03560f5423d8061001633a2030c3d500c1005600a808b17f202460488be881173cfc5f981130116072a048c01517da32845ee814117ea024423d847917de322c5fb40919e7e2fcc5fa83db1b7a2f8429684131a7a32845ee81ab1502154c6458bef20020e7c5358bf108563c7a045c42d052e0332030c1ab08f629aa026c04d0852072a026c04d02260092011cbe900c22f9c149828700d239fc05b82dd00ae044c179802317ba2fcc0458c2518263fdc0378f2d0e9e3d4a045c0d50226102c81a8f0c80c30a1c0348e7f016e0b74025811317d23a04030809100be022c5f64091806a2fb2030c37d0c4a018435a830f1f61022e1e980879eb62fbc7b48bf680c3000c08986250c561ad433a8f4103b639645ef404d9d1603545f98be900470b7417982ed17ba34fc5f5401d883a0a0c797801d17ca01a40778bf507b208b45858beb05e62f7423d81b719d1007681480ee801303541e24005960200140048ec2800b40d40898005052e3ca2004c0571c3d00165808be7046e3d445f140038056049c5f7806117be000c205841b082a2fdc0488bf08007000c5fc80eb17c600245fb801d004600145f08dbd129a3814580400581d2000c5fc815700122fdc043804d000a2f7404580d903563a3a001c00917ee03a4043804d00c22f7c0938bef000a2f7404580d9003a008c08980f117ce3cb45f9810d17c206ac0018b01019a10ac5f8806b1d1d0436074800917ee00740308bdf01e22f9c7968bf3009a03ac5f1808b024e2fbc2ae8de30daa2dc2078c12717de03ac077cdab17c503a602680eb17c6049c5f7800517ba022c07780e917f215747548beb052a17fa077c0ab009a03ac5f1800917ee049c5f7800517ba03640448d3d1e5e2fcc5f38243052e0a4408a8bf917ca194c2ae868081d301340758be3000a2f7404580d905460a745f58be5036e0b84791404d81d62f8c0048bf7024e2fbc0028bdd022611ec5fa804d1a7a3cbc0438bf317ce02ac29f8243052e0a4428c8bf917ca157456c86e1042d01360938bef000a2f7423d8bf501d62f8c0048bf700c22f7c06c801d004601340d581b7021a2f845f58dbd0a8203c458080ef17f22fc42ae83a101d222f45f9873f0da638bc75c8be881d3150404d80ab1e6a388c1b0815d179901360758be3024e2fbc1238beb009a0a541518be71b562fe2026c04d02ae08845fc404d800a2f740758be304622fa416e824717d6049c5f7847b17ea00245fb804d0116044c32186bd045203a45f38e6d07120ddc5fc40e9846e03a2118c00517ba022c06c8230848f00145ee80eb17c6022c06c82e1046308c45fc81570c3108c60028bdd0116036430c8221824e2fbc0758be30aba05e2075c00917ee198414c8be500d2022c1498be71e5e00145ee804d053e2fac0db86430dc6085c31c866f0156044c0758be106fa06dc7388518842f01845ef812717de129c2608b6317e103ae330829917ca01a4045829317ce3cbc0028bdd009a0a7c5f581b70c861b8c055800917ee01845ef812717de03ac23d8bf50a8203bc7118bf1094e2d8a075c66105262f9c797800517ba0a7c5f581b705322f94034808b01b200a407540f18866180c79a40ef8856312a076c42b012313041f94087803a008c08980af1a7a02b42128bf2801300245f18087053e01845ef80f101de00a411a82fb0b65021e0048be300520eec5f58091024e2fbc06c800517ba021c1a2864f00122f8c0dc848300c22f7c077804d011600a475a8e2b17ca0a640ab823517f20c0c2e885f310d502460938bef01b200145ee8087068a193c0048be3037201346bd806117be03c47978be70526085a043c00917c60b740148230801308845f3812717de091c5fc855d01da00145ee81b9090601845ef808b02260244034808700122f9475482dd17d62fa41c4832506e503b60938bef000a2f7406c8291052a2f945f582e101da0d12048c22117ce024469e8f02848f08845f3800517ba06e40938bef0906022c06c82970a0a091a110c00517ba06e40938bef0906022c06c8f2f04422fe4123c1571d1d08860938dab17dd055e034806b1e722f92048c00517ba022c0dc812717de120c06c8e8e80c3024403040e982822c02048c22117f203a45f1800517ba06c4033812717de022c06c801d0046044c14b8505012202b406a8bf3081e2fa480d861917ee0b741708e6d17d502461108bf9000a2f740d88067024e2fbc026808b081610b421984270c862fc45fb8bf30dae0242030c22117f200145ee81b100ce049c5f7804d01162f9c79782fd0c861b5c030842d0866109c5f88bf717e602461d0848301220f02030cbe71e5e00145ee81b10116019c02682fd0c861c840748be302ae2fa41708beb05ba01841108bf9029e00ac00b801d0046044c1c28bf7060a091c0938bef000a2f7424181b1005617c428484a709560fcc5f84305824e2fbc0028bdd0226053c1108bf917ce01840ab82dd01d22f8c1708beb17d20e145fb84831e5e06c40458067009a0bf432187210c76196406c83050be214242558f38860b044c1bc8565061e0c121c2c023003a00ac00b860316b60de41c290870ac60cba17ec00517ba03a45f1815705c2) (ReplayFast.packedGroup 6 0xfc228c4a308d900fe227846908a207e42f68747026200fc72a8e1a8e8f0cf419a88dd079603c4144883c83f30cf447f81f9067a22ac19a88cb1cea1a7439488fb11de3e6c46e84931cc613e4481826d041907e619e88ef0e8e03d42f681f88e8f23ec47a8fd5089a13cc46e84931cee1c1c3938e628e87257c3c0473fa09a399c3624737938a285a16fc34705bd1cbe0658ea48e4316fc2eb471d868e1b8a130c26107011bce2b68569085a0fca375c10902891b8e1c08ed31d950426015801b02111b8637082da8d7b1af433942df82a2135416f46e192fe233407b8a208dbf0d3c45746bd8c9e16221a7c6bd11a60d3c45846d5a1464102362c3430f311af61a38343117514ce0eb9164850f0a2c1438d2887ff05bc8b2418183020ffc29946bb859e1322083c9cf159904060808107005d162e0d4858a848f00d412346b58b8e3d0a347c33b20ed12a60da84a88c7f029c31f468b89be3f2a340c4db1f8d19fe20787668cf702c43d8453188ee14c2300c30b0c01040e2f881028cc301943ca416b838a05aa32fc5b91f9d194e2e08f3c8c87137c5db463f86c23a4231dc5bd1f69186626f8e968c0729fc54784f9151117fe2da85b91369166e0628c8082271304089458b816631ba2c4c1b10fcd01e612b80788af70cdc19e81e48ac716b458340f181e236745e840f181e2158c1ef83db1789158e6e183e1177103c60788dc48a3f43446d0429f853e08ca284c1d70d8912fe2d885ad210612fc5a845058b9a2e0227dcecd17b10bde1de82f685430cec15044c583ae20720a9c5cf077a054a255c4d502a21d6a242c5b5185510e6274891e8863171c22484850e121dc2078c0f11bb9043619c810c885f295407b88d2881b01dc2708e0304c90f1619b884c877715c462843b980d23aea1c8c54b1d650e2649f8882862334a41888d2c870b16dc78842f385e618221bbc5b51da10dce2f082c70e850d468228e068697127c7034345892a2f62182c3470bf10ac61588006860706ac0ee42fd899e124c60c42fb893e10e427d8e4485ef172c381872f21390bce1ca8393129a181a176c5cb0b36158216fce7d0eda1aac389910b06290b3e0b1816903921312159cbbd07ee2eea150c30b20650a662bf8b18811b128438586df0d9a19cc1e0808f011a0772149c41b0a4e11dc1e08c1709410a461a1834f14950a2621083f2848f0f7c1a88eb705f1090e3c68e931e9908d606e834a84630684021819e8347011c02281a2845b0cd41268161078e37b2110c33911f1085e2b88950842b273c56841db8b063dba0e5c33d033d052602380410291055e5978328824f17042df8ab2823301cc215900a822b0ccc1ca4113839243e2087d1470ad1043615a839281e32f441ee8bc681df0cec199816281d7255c5ea80ac812315c403b84e11d39022e12e868f05ad021e75886ea80c3122c6e640259c5a3baa011c0df1e950076126856c802b0a8c807400b817a0052003c33b072d001605f8f8e8007000c0308be304fe0a3470c40038006021c005840f083a106c5f98bf9000a2fda001c02300062f8c6e7801d013608ca001c02300062f7400e80af00162c04025823717ce2fa406a80d107122fcc5f081ab000e18e43128024800f000c5ee801d01a22f840d5806900ce37040034025803a02bc0058efb1601008e0018bdd003a02bc0058b0100962fac0db808b17ce03545f9802517c60b84011402581162f9c0128e8a811700940058b01046e022c1078be28117007404d800b160208dc11a8be2804b00945f18061803a026c812402585ba000c5ee8beb036e0074057800b1602012c11b8be701aa2fcc011cf19000f007406a8bf300062f74057800b1602001c0878e2f17da18ac3a340038006044c08d8de9004a008c5f34025804a2fbc0018113023604640308be3011615746f3408b803a02bc0058b011f5a2fb2030c0030226376408d40259ca2000c089811b003a002c580802517e63ff406a814d1c422f9a026c49509362932012c04d004a2f9a026c00b0006044c08d801d013a03440a682f705d643da012c00b086a00741528e5301ad0076012801d17c6008e00582b2803b009481282a11f02007478d8bee803b2c2c0058b01204a0a845fc829917ca0a7c5f5802500462f845f4813f003900960058b0117ce018478e8bf3004a2f8c149804c804b3c745f98be700c2016408980eb004a104c2068bf917e20a5c03980ac804b2f9c6f38be7004a022c5f282851e3a2fcc69e800b1602012c048808b17ca08245f48be7004a023c76082950712163c15d8bf904aa1a2a075c08b17ca0a140058b0117d23c745f98d3d17ce0184012804b081610bc2188bf717f202447ab81b917b9024603490488117002c5808be91e3a2fcc69e8be700c2016402581131e26022c217842908620e441c48bed17ee2fc45fc8be117d60f74035828d035a385a030c59317e6072c030811300e60244074c2b515ae0ac2048c58f0ad2022e14890a680c32fbc01280610b1e2fe477f82550816099c5f282090d150186012858f17f2164c5f98ceb1dfe002c58083d708160a345f4839107122f845f581ad16f62fc42158bf716ca17cc78386f2804b3c0c2c78bf9004a2f8c2ae82df17dd0096781902917ca044c2c78bf9052600940308bef00162c041448bf7085615b2030c2930016))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c2c286068fcb0d6c63580070d1e079c2c2870518b50046008881c8dbf004436f47c18022253222bc01108ad115600884548ecf00443b3410180220402234c01108d10bce00882f28233004408c42b180220ac2075c01101d5076e00881da8f23004475140098022002200ac01100291dfe0088a768ed300444924585802216123a7c0111a290d5e0088356859b004416647358022443a361c011210d1ae6008906a8cbf0044789461f80223fe2134c01104d117f60088fb88bcb004445e457d80223dca056c011015900be008802e8adf00446fb44738afe3f92237c6ff1911055e2bf850d02ae3ccc2d685d1041a3f9c3bc445186be0a821e1c34322c10c561a0831486db03dc4418002803f177400f85a30b322a6c159c5d70e961a5c16b899a810b02140218472803f0acc00f846f07860db453943c3856617942cc85dd08a215fc1068567094a38a457f8afb083a40a4579828d0aba15f454b8a8314f21cd42ea86d10e960f0c37c839f217d114600f846f06db138c286857f0c16083418d85ee85670acc409801e86d71394227845085670dac00f84e5089e11bc15984c9064215b2159c01108de007c81d82b286d723e400f42b387e20404128820c82af1434302401f8bbe15fc0ab8a890bfa29142f2861f0d861c9c2b782a50b2a10d400f834106fa4174799401f8c3e1b0c2ef8157151217f4522846f0702075c46c819314ea007c2528bcf15e9007e00885df08de064c53a857f0c3e1b0c2b782a50b2a055c54485fd148a17941b5836d151a126c00f80f50ace3a8c2b480c90565187e2ef85990e9a175c546456f8bbe15fc0ab8a890bfa2914237837f07060d040eb8fd71e6623642d786d917b5055e2bf865f0b5e11bc30f80a701560dac127856f0056055a30fc0110d72177c41b861f0c16144c056865f08de3f9449a8a8b0ba2276c2cb820d0f2a23646f880c7045201dc56f461f80221ae42ef846f0bfa291454688370b32187a35cc46f1fca17f404e82bb0e09197e237911112ae177c54680110bbe17f4522883708de16642bf8fd70c3f0d041b680ad0c3e1e522fec46f06b63f5c008865f0bfa1444289846f06b631ac19985af0e9e093c05682031c9917f632f846f0d7216bc2fe8b510db3044c2b346b99fb611ba32fc46f06b63cca237c5e108de25c22ecc50d0a9d11be2f08a1508de17842f285e308b61764533865e8bb317842f285df141e216c2f1850d09c6176407b88bf03ea153c245865e8bb317842f28c7d141911be2ef85e1141e216c2f285e31416139422785d9187e122c5068495142214343bc8cc708dd17662ef85e1141e282c248c44f09ca03d423942b386820c946c4838083c7177c7044055864a059a029c2b3161d01261e98d42803f16642d08ed4802711241c24011907e0044009849117fa01243e086d90f220cec88d40118026012402a8053107236c442784a500220d145fe874b09ae112437c846101ea05140f990ae802736c400f84e90025007e0248839092a004400f87e510da2e2c1a0884119f21da200fc839068a1d2c34b8eeb0f81004e009801f043e38cc02441df83c602240ef456387a6347227dc4050101067e2bf8fd883370cdc876414b894e0fca050c19f16b2066a02bc5731fc9012602b8ad70f82004441f883b0e421d2c34b82db1d8e1ff48508335004243243de8048812f177c50c4059892a13ea02bc30d00ae31cc07a883f00aa014c3e0805917fa052c2458a2a80b3206c02b883f012e20e4639801100b20154029814b020a122c3c8883309b6075c27d8c990906343204bc05500a6128c0a5405780aa015c05082ff0682025c0e9881b107e004441984911fe9028604b883f00221f942488dd70f81025e0e9883f002202843f288430efe122c25185d9107220cc04b8753089e1ca435c88348143015c02a8563012e128c43c40978142025c418484381ea20fc2e190f10f8120c659a82048923124424e8497108512464198491106128862738e0a93ab0d247444327972243d45cc42198b660c9c10c477f80a61dfa4d3c2c7058225a24a8c5d112a1257e1a1862197021884390495186d23f5a4a3d107128e12444a048fd91fa05d40b88c6091fb000c0b78c1a91d723cc47584ff11f925360378c2c923f269c3b289b088b3138c274845891ab01940358c0a9177019c75348b1897a10ac1d548af9a360ff460f447f807211fa435c90311ea13fc477484d82a23ffa40ecdf708e50ed622e803b07691f9e27887e70a4e27523f3ccc10a52327a22bc5b308ab115c22a802e8217042c0d58b690372334a3dcc37d0d251ec606f87928f4315540e1854c8f3b00742168fe48f3307fc06b4795888616523c2c77b0c151e062ee85e1147d092e56a8b4703562cc20dbc24b0ad106ce0d981b1035606dc66441b38f0206a40d98c9a8f031ee46484771866a093413c476b8b72137c07b8b2c82af055c19840f388ae03ca36fc07116710d3e36f834f11991d9e2f68f31073607f400a4765937a13fc4d4476389ee13cc543475ba08a17523a7c35b06660ca23a3c4e109ba2352258c4dd19a111a616684b0834b066c0d284e7194d07e6034827d0c7903e62478e3f01f20f8a01fc33d11ba0cf401f88e511de27fc380869f11560cd476388ca807f0cf43ce87a10bda00fc239821d043637da01fc1f90bda) (ReplayFast.packedGroup 6 0x2b8a5a7c74b0eaa1a5c35586c707fd206e11f8d008dcf029c14d8b788d77113c35d42cf969e0b3a037c06f0dcd03ae40d80ea95230264548406180c229ca388c4d50e212f6e27185548fef0ad43fb446f89be11ba41bc4df106d22ee0d888ba97b3127474a4bd58ae2238a3cec01d0f3a0fca08ac30b02292f4624f8e8286af07cc00340e9866603a41ab8392957b1274867459d89ba12741d8859c820304044094ab3957a29745438a1911e116762da8ab30e9617542cc859c95671be45594bcf82a207a25e0c33b06163c9a54acfc91d9e40a45e747d9a0f22f0454a41fb83f613ac19d87d8979f33c417f4bc7861641525e2c20106160e625e0c49715792ef675981fd03b616525ddc57109092ee6163831888cb267c4ca83b108c92ede1a085f488c703dc23187768747106c1d14bb384be3baa36cc35b06661b62101c20303b52ec61a08f62935332c44e747239352127c39149a99352125c4ca41ff83da07fc0ed484d8b262414426483583ae20d21b3c5d306cd2ace559870c881313842044bad89c6131a5d5c1e519592e8e2c680f08fdb0ec43f64b9f9e0a21525ccc427084a182a5cbc57f00e12e4e1d883bd1879068e0d18f169723026c157829b129921ee2bf887b1e65173e2e789e90b9627da2e7c5cd0b9e2afa5c6c07712952e2e6f8820c8d6f075c35b4b878236051259fc8fb11ca12344774b079afe2cfc5834b8585462dda5c0c4e111fd2dfe054816690170eb40174801901620040014b7d994e38040e4860a96f730bc58b8237184d2de60ed8568875b11541d64b779ada01ec2634b75805e0fc42b640718ad201c46ff802e9643137450e45638bba177c566432f964242f41ee856286530ca40e3832e968732dc5a183d319792d1665c8cbf07a62d125b8cd911b160f3c6c6485396ea2dc442942cf81460b3a5bacdb317560f646db4b03a2022c0a5b8c3df07a22eb25b7ce5d16de36d41ea8db296df0f441ed8db890cf2d7c4338d0a96db346c69183d316dd2da606b80ac966b177486943ad87e20eb258cca7b0e7229f243fcad3159e13e455f486787a6343235dc02b09ca0fc435d485397660f4c6dd4845908a214c43f848d10cd085628b8214939f424c26342159b5e041e4e78215020e13cc5614b15966a2c521f0cb1916d20f7c1f08d7896d32e5c1ed8b9096332c645cc4b6380ee3eca59dcb6316760f4c1ee8db896c736d45d583d71b652cf617190d507a6202c0018b3d02e2313a5add0c718fe0f4c6424b47883610445e24b3f87ba0f5c6bb4b29a1862ca259ecc5d07a6317a0d2c1a5072d2cee5d683cf17612ce671490090acd2ae659d8ab9167e2cf2595c4e91c651876595861c966b2cd45be83df1a852cd61f083db16ed2cc66a58d45079e3542597cb510ba50e965e083a517912c665c38d84962b2dfc6a283dd1aa1185e05986168ec71d8c5bf47379ad635a41e98b8c8093012439b4b139f5208dc3b1cd4507a6352a39bcb1316f9180e39b86030ec62a52589cb77079e2de2024c04907ba0f5c6a0404980923522588cb0f162a0f3c5884b0797220f3c5c94b01816e078255cc3dd07a632ea28fc51f1572438c5d1461d8c3a366a55cd0c1173d18765d283d31b4503e61d880f888fb136426984e111e50e8e02883a308fa18721ffc19907fe39d241ac49f1ae2390c6fc460f883e183a2ecc4e30bb11dd677a8b728c27127c24b8ab8819b20d444f409f8c26027c6758e57019a2c0a119ce8b04661dd46714a7794ee26f23bfc30b0efd257e2df895e80f302c403c44cf892a133a02ac1c700a9235603388d4948f16e452344ab8bc212aa17ec5df05f90a0605e8280800b06bc002494789c2324a471c5e1208d23864a3914a8cc3374c330482d91c6126c47043f79b22363c1fb8c308fef0ce44a647f38fe620b43fb8cc495ff170c7904ad98b7e2b6257dc4d909ba267a57ac4d909ba278a579c4e109ba239a56fc1d71db92b662e085c313cd1a3e15a868e95af031413c4ad589c2237a2fbc5bd0bed2ace2d0845e88df280c07b846f0d392a4619a8279080a3d12545cd5f193a3562079c11701fe03ca544c5dd081929fe2718a7e9503040442e4a7f8a1e154253cc44308823e3253bc979068e262253acc4719ea05c4693410fa052043a535c2670ad128ae117914720d1238e71388e29433075c6b849d18ae222424e2c571120d255e6d48e78929b3d1413c46098ba20dc4304492581ea210246cc3471b012106420819a917b08fc0484875805a094a438c1e707291f667c387d890db17b435d451d8132027428e485b8132435a1b3c44f0b650bbe0a282ef02990d961b283670159213e45f81d714211b9e05688710dcd213672b85549087038c0b448419e5642a2206c571081904561aa8114907f1354426483b9d8e3f4c76d483986d2066a079c15d01e50bce1af82f2906f112407b903e80b3075c27c8058906b136c4ca483389c2134c46c47378c0613dc27f8a8085231cdc4e88737052227f239bc737068627144f046b789e61ada36cc57f1fae3ccc2d786d9065520c62fa857f1e6638947ec481da06e0c4a40dc513198d09860a882608e231c4425942f38ba20c2c17947fd89c2136446d405380a643bc1fa83fd162518262898608899f133c43a4261868209823f2ca91092a2a0a347c35b18d6001c34787e503ce)) (q (ReplayFast.packedGroup 6 0xb7e59d80f1160e04fc16f42f794c629c45248a5b09fe0e9215bc2b716762c1c16fc37d065d0ade54d83ed1331085639787c3042a0bac0a081350aa642340838a731b7e2fe210ac2ff023e04b4846855314e60852159d091057a095471482b3056e0b7c39787c308160bfc08f812d211a2f4c525855314e6247c475912f05ed102e0a081350aa61694846891f105a33b217bc203085d0b7e15e851f00922cec0788b07009e0a2c0dd848b027e176c19782370e960df45a386970d260b5c3df42b39c5218ec2ca85730aca310c159872f0f8621542a887d90bae1d2c3a487530d2e1ca416b8ab305220bdc4e041ed9c5201cc7a28ea503da25342b285948523264c4cd898112e20b7c44f41eda12217b4136859516f215cc14881ed020e0e9454d899914920fb650a8103024107b60f6855085230af431d829105670e9462182b2865701cc0458171043a0fb416642e38b7e2a62148c291056f18ec2eb874b0d2e0b5c4c9899109fe266a148c2bd0a3e03c42458139027e176c59e874b0d2e0b5c45288ad09fe228a0b8c08b1d0a0a241f98171085a0274055859506160aea0b8c09d00e602a45bc80ab0292008417f8cf1200a18dc875408b8292008471480730b5e0adc0b88e851de20a241f980ab013a02a4205842d1d4a2de411f8eed200a011c31b832b057a0a44045851f122a241c6f0893a811738a428f883309fa3df42b88077090a022c4cd4291861e27e4010830d0b2a41bc81084cd05c60a4459d42e389fa20043f988fd05c6435460280bb1f5a18942ae865707fa304462b8f3b115d13f64e8848511bd0a4602480f1167a122c09785d515721d2c170869705ae22620b8c171061a27543ce4171829216bc0108e29021a13f47528f450d6e29ac60c8291069e147c83187370c3a2ff411b842107222d7c0b88b4894d7163c53544fd821a0524010809b013202741f9802b097a31942e98ed8897b0cd41268e38856f052471484bd013a0fcc74282b713aa0434581858d1e7e3f9427e8c18960704340108b030f861adc27e8d8b1b220ff46184b038a3e277c54d8a49069230624eac30d03fa17d225ec1490b5e008471480731d4a3d144ea8e8505120fcc05580a9085a2de411f8eed200a011c31b832b057a12f42ca82a520422c0c1eb8049117208a447f44bd8ac612f2581c9391332237403b808a897b147c49c89990b7212f24eacea5029216bc714879d061a2c0c28f89df153629244ea8a9696073a940a480211e8a164c2c68421088a1dc42b490691c7613f470987970a36362c5ce8d951a12337c1238d928f3b052401087f7056a0ce42fa8565192e16547098eb28c6f027405583331d4116be01081658b5e18dc015816502d202647a286b7866a3f94126858f04f118de1f9879d16fd16be742893f1f4e0fca0f8c1f11301145606d86368a1b20b459f43318822082210fc6c30661034627184c101a215420a4c20d042215fc6178fd71e6610ac2e885af00e60524817821f061a14346068eb30db217d4802450d8a76143471986b6843f40bc7eb820d0ba237c42bf8f33043e14fc2a18b02843f36a428c8dff020212945399096829308441339007127e3a1410f81a10c8e3e4c05185150a1a12945a8811b061a0522617cf3f1c3a165260ccb9d1ace08dc69648818bea0ce456b457b959608a44f641a1842206847248c75004217bc2bf835b0ace139c742828907e633ac81741a1834215fc01041a19102084460c84e7004217bc305857b205e06847844c198042159c35b860a910313ac10880210bde165c3ea833b1d0a22048a6860b02ae191a0d0c09b200a06840af832518323ccc01041a18136401419b80c901a616340d084e70ace3a141444c2d892a3722596c5b9165930ae3a587490e2637f44454c258c961b34241841b19b610da60fcd191a3e0f4c5b54c1b9db2412c1f94c199c6a3c2260bced907e5304e5e9834e981b026c7c14c0b8ade11c21ebd0d511fa0f5c1714bfd986a2c341e98c329727012c0288ba094df107c20e8da494bb34c420d8d38949731ec63b83cf18f11fd63fa8ee104f124be46e828512710ee652a8a6f14ba234c525892f17250a16154840c8413082414283b897a7200417183cf11fb23f466788fd181a314a2d2c801100a0f44171422fa05208bc2d2809b12990e961d28bd287170ce41c58ad6840713dc10143a5874a0f5c1ee8dc697f3330c6938c4714ea3754085847e97ef08742b74ad795ae25325faca97091e2ab23f6c3bd0fd91f1e27484a30ade11b235bce850c8d12f604888dc86e3177c35b43698ba215fc7eb820d0c0a159c1b883690f8e10ac25e851897e740145bc4bf18ba23f5c10683691c912fbe249857108760562107c20f021d2fb61f78566935316c44d44beb955a03dc47f4be9928603dc44b4be789e212aa5f2c4f90b8e177472f8fc30c452f8e2ee8e5e96ab33cc67783d316a921c60818e6a86bb0cec1ae887082b317740ac4be185962f5a5efc4d909ba25020aec5d102b91f9627287e497bb0b2c1b48bd685fb2a5c17e8ace8fcb113c4e742fd95962afc21d82fc8c27184c3f24a79a19607f43fb46e788861b9c53c437586ea01ec6634b2389ba293a0aec369164503fe00b815d01fe3c5a068c0d10f812b8e38287689117222c1629066840713e447441ef83de080a56ecadd027e) (ReplayFast.packedGroup 6 0x2b3c0528abe82f7021c47f81fb13ee000c3bb869d0cd61a5475880f7067217dc163815102f507ce4088abe810f26fc00181f3176e000c0728ad320a22ab419c911b159e28845658a97076212641c6820d010e1bda072c5f10041025e1a0823f1101000e4df8097000617742f08ad30db228ea04bc5b912b2025c47f857100062b3c26d8e2d03f63bac4fb4003937e025c47f895903f60ae483784e91de22fac03b800311060b4c0718b2f01c90ae615c8acb157e113404b88ff137e16e44ac8a3b1de215c403b831517ce10e218acacb11fe28ec0a8844d09aa26fc5568beb0d16000c33386631086220c37d8e5b01c24104257847917f50ae61b58aad03f627dc4df82bf012e23fc55f8bf5106d0a862b885b90c29025e4ac89bf0b7215c40fd89f71dd6393c04b8869159507ee0748a3b062a26fc160845115a607cc185833b110e0a841ae839b06820ad439a82b905ae1cf434a814f1cb6076c8288bed0ace2ab40fd818715960fa456784f71f210c560748a3b137e16e418a89590ae22e042f08e2d01d228ec76389be862b03a451d89bf0582221c19c82b506161dfc5e38a79021a2b4c567823f06820c4c35987730bf22afa0bdc31502f517de26d84d5159e412c565417b82f605fc0e980770bea25622d7c0b71e9d154e2a9903503fd12b645c80f713c9014e11b8052885f00cc67e4403829605521cac4a70a2d0d5616e8d9919c2342c65780bf0f610ac65f4891083ef07f43e04189856207dc05640e986160ccc2f782cb08063b3c1aa8f31072a0ae40de818903b603a42b383ef15290ffe2f58f5506ed0b366818e748567172417286a50e6107660ec830484bb264412e8a43059a0acc14c89d8872f17341a086208657275408642cd95060b345068ec70d3e1d543908a84859b2a1412e8a4320de1334166893317762a1a166c25d14860acc4ec82cd180e2832166ca8722462a12159cc491509097612e8a870afe15a411f825d150e2a0c54282b3141a0b04390895f0e9627643558baf21110ace542856915063f941288bf11766276212eca830be20acc50682cd0ae615a47f2823f12662a1401088d70e420aa43a587550d1a1a5c363825d05b605dc76e42cd8566283473489d9059617c41668341150a008446b84e1090a15c45eb8932859b1a9c54242b390920a46090857304bf15a411f912883e301cc1f8810083db17d42c9858d072e15a471d8211014e1cec0b18b3c821f1b1c34f86b307fd02460a4802100e6043c0488999133616f40f6889f09c2007c4e283768123043c0a480210b7207c412f82cb11ba007c5eb8939125e02447a48a4884bf07c40a48a971536043c03989df16160afc1148eeb01161a6c34a86830d4208e472082a514920fbc8378333072e138c10ac1eb177907c62dc810f003e052401082e30e961a5c10a822f05b6083c07a817110261d1c27e870d01ee07c2117c1490042086c19a822f20960594848808a842b0524171874b021e008403987fd042a13f40f6c21d04360cd45eb822f0d860fc40f64215829200843fe86970b72043c00f870d05ae0b6c15e80f501ee2f5c1078171102607c62b88930821f007c0a4802100e60fa408781f1117e284c50a84e10b7e1c841bb874b0ae21a5c48d82db043a086c07a80f71416204c3e382cc83e3043c0a4802100e607c4763869f0eaa0b8c76386970d821a546fe85b9003e0fb454d8a49152e23744978c1d068e14cc2e2821d0436053c7358a9308aa13c45d641f1821e05240f8814900422374270825f0402238c2b88939056a1d7410a425f8292008446e84e10bea2f5449c41f1a2462a6412f82ea821f052401089991336227c2708485138a29ac08783390bea17bc10a8c971995043e0a4899b1332008444f84e112e212144e2821b021e3b2c3aa86c70e9237f44c081f10e3a436c29985f703a613c44ca8573052215a461784e3047e3bbc0a4808b02e200840b2909105c61d2c34b82eb0d560acc4c9898112e22f3c44f42b38292022c171874b0e261a5c010883302e2059484883e9059a0b5c76382b30b5212b450742eb93363b1c50b42cd8d2e1c4c16b8ec70b5228445079067142d0ace0a48021011605c40b28a6b03a2110c06b41d183a20a462f7855104da16342b441d1992e01cc42a824903a107b60458171029200840b29091043a38a403982cd065629ac0f6858d1e0a3cfc2b49069047e09b42f78ccb0bea0acc148844303a307440564291999610d415e844509de0bac217829105ae1a7c3aa82e38bae3b2c1714291a2620a42217c42f211a2cf424585db0e961a5c35582d7113a22b4896889a885f133407a846b10a618ec73d891f0e46391c53b42eb815e0b741f6842f167a11ac429861d020e0bac5aa8a751aaa2d0c14788bb083a371c1ef8bc8885f22ac48188cb22522342159c51b128907b60b8832b14d601cc045821d059a0af40a4802102ca08540f682b30b290ade16f8bd311a10ace2788215212238a42b985650566310c27885170d0e14847a288550f42122c25185db0e961a5c37c82d722720a4485689b6856715cc84885170d0e148479b8f451d4a25340e682b710aa00fc17f8a490f4204e45e94215910215947ec41eda122095471481ed015e0acc10a43ed87da292210ac21505ee0fb4205c2df0a3d0fb65468a9b1332237450a81511839))) (q (q (ReplayFast.packedGroup 6 0x3560118ca301c205b401881c50306063467b83fd07f234d46998791023e2dcc1238d39098238041278f9f1ed9008e011847b02f634c2011c10502da048c36980d51a620fe46998e15094e095c66a81b10045095e70a8105031a412a091c16d020a148c71786750b120c0c66a818319ed03561cf83d10072148c29785310782120469a8d39011e107469985431a7633dc5ca85911a56095c06a4111824634da007c6cd0c960f04007811084b32dcc000cb65035e02fc37786f1000218a433a867b160230841538ead1a55071e0188258832f3dfc6104105832e00c412f8137020a04240918ca3038e383c698906304ba120c7848d38838f065c0188f7f1a5e071c69a41979a5e09f469a8197038d09f613e8197832e3c3a13ecd2f184200c41fc8da9181a1e44699425f9a6e041453941f9823e2dca082cd2f03f234d4018810504b33dfc0e341fb87f230820fcc0311b5230342228791084e159a0f9c3d90263305433d40c78b2234aa062c25504ae068469440c3826233da04dc129194500c60188d3504be026c0fd8d2f01862dcc69881f3015e00d402f862d0c521bd40188d35018a33dc0638d2b081e01440f980af07ea10fc69985230226335403381a9001607e412c41fb9ed2026e0fd8099013602740188d351a7214a467b85fd04bf097c61041fb83f6308401882699a6a097e1fe8d2e83f734e412f81fb1a65097e0188d35082207cc057843f018a33dc0618b73006234d40f980af0002031c695828304fa096606a8d3a83f700c4002d05b1a69000602586ef0dda18a4002800100bd07ce69780311a6a0f745b980c3038f0ff4610419987ea34ca0c3c12d1945040e0518cd481ab159469440318062163469d40cf87f234ba03ccc250246328a018c0cf16e603246108031015e061c831805f030e34c420e81031a7203546958283019e2dcc02580c9184201940698cf7015e189403c8639035233520c3cd2f019205ec610410381a633dc0d780c91842033c5b9841f01aa34ac697804b171218a4081906302f738a4087c3f91a65040e33d8b7280f3189c31886251a5e03546958283019e2dcc02580c9184201940698cf7015e040c14086391a5a06ac65183f91a6613041a6816b02da01e41928d288207107420c8d3120fe34ca075cafb01d605ec57a40eb81d6061c08782a915463a1c2f48eeb12f63d7c34d81030682067419b815f22060cb20bdc187021e2a8c743817b0e961d5434b86c705b63b1c07a88410205061e74384cd1c9505ee0c385d70b82137426c8a9c821f1364591410389b22c82075cbdf1d0e13347054097891e4332001c9bf01d6025c51d824d041a086c10e8ad301d6025c51d800314da221c7f28573049a05847348b7513ee0b2c1164087810e03ae0758b8101d623fc4ac8103155a26fc5f5810f0ae21daa087c00314da03ac47f85dd0bbe178c2d085a315a62b2c80882d90d3a1bfc230848b021e074c0eb85d9159d043e075894711fd040e4df85b912b203ac47f800314da0aa40818edd03a6075c56784a3021e2b4c2ec8acb0bbe1032087c00314da03ac47f8959055226fc2dc8a88820725640018a6d055203ac47f86c10d1a2d8a075c09714760f144df85b901d60f1c4ac857105f903ae27580970a1628ea04bc09715a626fc160800314da0b5c34a857f041a3ac411f8f631be60d0484489f6812f17c4010800314da0d1c2f089bf0b7223fc0878773012e39d448486950d2e075c75886c1159e3d8c6d68edb02e617ac12c808712b1025e2f880f517d62afc438887f09fe369c5654087800629b4043834101d6025c569834902f5025e2bf809681d7025c043800314da28ec1a3857f15a5025e0438341000629b47f28a3b06860d1c4fb908915a5021e0758aad010e3f9451d89bf0206101447f40878afe2b4c20281990006021c151857314da071c1528096838f0cd4825800302c2093454884bc833310140758aad11fe26fc0818a3a81d7021c001888709d23f0451d89bf033215cc151840511fe071c34a8e7501ea128c42e83750b5a03aa0ccc4e91f8228ec4df840511fe2e0455f81991596113c44381b70d762a020ccc151089a36b43588719109612ca043c087080a066455684e91f8226fc51d88ff0ae6071c34a8e7501ea2afc80484a31b4e2174565844708a613540a881691b5a339467386b108ee41c20e3cdfd1d6236b40a781511596082c227877909e217ec5694199952e101447f89bf020628ec19a84df20962b2c22583b108c605ee5f089f6820703dc26f845b14061a7437f8abf17ea3b7a04bc1032045021e0438ad31fca28ec04b89be810f182c2898086812f000c12f8a6c810f021c3ca85950882221c83480ac810f3f9451d800314da0a940438ad31db61b0434b86ab012e2b2c20288ff02a206644df4097880a26fc73a80f51b4e2faa043c2af1fca28ec0018a6d110e10144df88ff010e09a4304851313ee182c30281c70b5a2eb456581510e7e03d442e8bea810f02a428887848007021c51d80031fca021c51d80970ae626fc0fd89f706b62b4c2e48341202d025e00185f5056a07ac0fe80970b2a221c0ed40978006021c51d858d1fc9021e043800311fe0ce44df817b155a1ef447c8acf1596054404b86b10e3207ca04bc2b51fa2025c6d6417b810e000c4df833911fe03dc0bd8acb2096) (ReplayFast.packedGroup 6 0x8c63380db0135022609e800a810710dc24186550dae3dc203ac00b1c521084050400b9a5e01d40b68089074e10a40468cd5001634e40da802318ce037469b8f4d0c8a195c201407580ea3084041803d006201fa044c0751842020c01e803100fe002c69c8d371a62008c633808d19aa03740b680d48107002c69c807518420fa45b9811f01723dd4695400b8856008c633808d19aa037403a8c211a6e00c4697800b01060204191816d00362dcc7a6823507e6191404484a71ec9002e03a8c21008a34bc03a8c21006201fc0b6800b19ee0654705400b8046319c69b808d19aa03747a686490352090c69a800b039a038a046c075184200c40478d39011a05b47d280a2811b023469a8d37011e34e42608d2f0046319c0588ca301b63d3432286cd0a5e0412058c08f1a7201d4610834d031601d4610808f1a7213040b581c900e600c41918fe50b0a3c2a047c08d1a6a01d46108d370a4a02c4047818519ee06bc05f81dd0cf21bd408e8b64811f01d461083e9011a34d43e1808e816301d461083e9011a34d4047816d0f85023e5b980bb023d023603a8c2107d200c40478d39016212ec046816d0f862be45b9811f017202dc6958cf7071e09d47098bcc811b02c4261803100ea30840478d391a6e02340ad81bd0f8633dc5b982471a5d023605884bb006201d46108791011a01fc57c80171f82058a046c0b1006201d4610808f1a7234dc03983e9030a2a9467b81af011a02d45b980b7023d02d613d803d064600bc12a8249040e06dc69482450d0a040a046c5270046319c1ce83a71a5e34c422e83d108ee0232058c03100ea30840478d39084234dc0118c6704e638541f981851a5e34c41ce8cf708ba0f44149408f80e613040e480ed04e600ac00d818f1c0202047f2851b0b0a3afa03acd370046319c0188075006e023c67b80b302ee02d41348d39016233540e487911a5e11740888ca301fa148c089411189820d340b58337049e3ebc10686328163023c67b80b51a72008c633817704d234dc07181cd00161924088400b8ce6002a047cd370046319c0478b730162048c66a817501cd048e04783e9024634e42608e2504d1023e04783a71c1e09a2047cd2f1a6234dc0928ca307a20ff4698839f0046319c0e98aef15e211ec0c18187211e023c23a864d0d960ed20c3c45d0da61c3c25084d9080239ba0c1c5351c6214c20bdc4c1014600ac32340b58046319c69b80b3035e05dc293826903ba19cc69786d10169048e5b980b1023f047c69940b58a6202d208fcb731a6e008c63380331a5e0f7c02f86250d9a14c4070411d87aa03867148d30814300241c88cf680b710841c840099a62108401880a100b62dcc17384451a720024610803d010210143e1405b814234c40118c670062016c05b80e10c4a18ac33a811d02da05dc610827315f213048318d39184a328c0e28fa31fd21e4412683351f3d04762108031088a148c29f81dd035e34e2070c0b70046319c019805b0239028669881d30046319c0508b73006602dc07086730c520476831805e81c3074c69880a116e602dc0118c6719aa06a40b7842100623be40ee40a199aa1084011803105ce111469c854501c2308401e80a100fd04460118c6702de037469b8f4d1a5d002e01887910842008c633865b1e76002c695865f052a0c42005c02318ce03740d4865b02aa129c0188791020634ec00581059c2a34c2005c1a900ce014420e800a82070a5c1518d2b002a34b2073c2351a5d038e0e980230916051a05acdf51a61005605e8f248013108429180730062038c67b854b037a1f0413d8009037634b414d80150ad1002669b8065084201cc01880e7016a34ac004865f0ad1039e20d80510c7a1b442988d2e81c7019420d80510046319c01881af016605dc7a781dd04f619cc3c8864f038a328c241847481c3008c633803700ca106c028852301ba06d40ba80e11a6e152c67b80b30b162e547a7867104aa09ec32c81551e76129c1878241051221d469440e18046319c06e80d59a5e14c43678f4c818b11dc24181871a6d01e60118c67039a070c0e48ca319ee33540b783028087066469a4023804634bc06280431a62108c1e480431a6201e40118105075221e408440c5838e34d2061c3f51a6900d601a82f8808734bc03c8d370046041429183d10086116c274846d01ce030c651847b0f6a1c2c366864b184a12042c48d39020634ca061c105008601e442f8d2f1a6e0f440118523006204746788cf719aa047c5b98035016e017c31586750b16065a021cd2f004600c47bf8c21021e00c40118f7f1842010c69a83b700f234dc0828523018a328c23d80c314ba150c67b80d51786335206ac6bd0b15031603c8d371a5e0f44011811f16e619ec31286cd0a6234e41a680e08187008c03c8d371a5e0f4423d8f710da638bc2c48cd501c6220a03ccd2f018630840878e2900f1030e01880231efd01e603c8d350087010c69740799a5e04142a58cf70a7e34e409b8b73016e34c41e9803500be01e43124043838e008e0828023184200c402184fa8047008c69740399a760a0c6954023804602c405980c316e5008e08280231a6e0354651803902da148c1fe8d350a9633dc0d58b950b26031469540d58222008e0118ca301aa07e4070ccd5020a148c1ef867b0c5619d42c5811d19ed)) (q (ReplayFast.packedGroup 6 0x1b9c441814481073a140b281d10115020627484e309d601f438283cd0afe16342a98521039a05140848ba30c6901f6687807d056a3a142c78c55010215a400c801703ca03a4199906f209611640b8835b032101f603e80818b1e15a45358eec80fb343c71480810106165c00b89050a46164c2c78c550ad230bc7f28ef11cae33ac15d807d015e138c82580d1109a154418d831f116202442d98f8b0ba6220c16e83d70a3e2cec024832f025e06b40ee8ab90ce6193c772875716b62c6a041cd0f02ae01f42398cea810300645358baa80fb0fcc5358e8480f30d64852407599d61c12039c301226901b60eb892880c329c456881d71205017e2e384f9089212342ee85b71cbe004c0ac8761166a188c0d680bf0e12104c1478d21090d016e2618dfa80af054434083f91f75014600e821b043a05841f8802e8097112c61540438452000201ec8ef077a237201acba9046e35ca011c121058244a460e883b068e15d434c81a905560822007caa9001e008a018c3390bde17d40fe81eb0b0a182c7ec84251995003e5548031149e003c50e80350ae600e42bf8aaa80730d1c3534035955200c4527800f143a00d4555899f0ad208fc763869521123ac45d84035801e28742b4881b133d003e007894117ba2f84555834100ae1a9a018c03115520a645558ecb0e96410c4cf403181d22872007caa9001e008e4f1899f17662a9a00ac5b90049003e2b88aa9001e2874075848512a22aaa007caa9133e2a9c2df90450bad002e2738fc080132ffc1a24005839203b40ed85668003005469a800500120f2400d8d2f000234cc01883f900163082004cd2f000a00046998423018500160028cf7001e04940028cf716e6002469883d9007234da004c023001200046998d31000a33dc0988ee71841008e004800519ee003c0008d331a6200c40928b73025234dc0f98f45184100260028cf7001e06fc6988001004600c401a803d1a6e11dc69c8009040a005469a84251c4a376c35788450a1a1da4021811702ba0bcc414886c8087001467b81bf0046319c018811b1fd2005c66a817500fe3082004cd31007a34dc23b8d39000a33dc2a18008807b001467b80398252003a01ac00519ee003c0948d311a6e11dc69c803516e6001467b81f51a6234dc1ec800519ee003c0df804320f6003c0028cf7037e20a401c8c2100da00f4004404380c234da01ecddb06de179201cc00519ee00046998d3107421054134867b1c4a189425386c907d500d60028cf7024a003e0118c671946036c0008d331a6210540028cf70062005469a8d2f07f230840079063010600d469c400f8046319c06d80011a6610540028cf7007a1f0c2cd813d02da335469b81b107a211ec7a6800f0c8900d62a18f08802b000482d8d32800b34bc0008d33000a030a005cf5900fe2d6488d40058016008c6338d2f007600046998005082e06bc0358035184200e400a8b73009618f4314805f104a418a01cc0b70ee900d66978001021d00560008d33019e010a005c5930b1a00e2002cd39000234cc00284151ed234c2002cd2f006a34ec0058d37000a0f448048d30800b00d469d805b1a5a06b40058d371a720004699806b0046319c018800516e600cc05b8073050e1b7c0e48cd502de039a002c0351a76016c696800b1a72074c011803100ea001400a82870dbe07340a3400580160004699800500a234c469b802318ce383c697908d08ba20ba03ac0bf017a01e200acd39006a34ec219805b1a5a06b40058d37000234cc035802318ce00c432086390c3619bc03a8c2100da00f400a816d02de01f466a8255039202b414b85011a5500560d680011a6601ac31c866f002a1e3403ccd2b0b2234d203ac1ad0046319c0bb8269002a031a01ac0351a5d01ce025865d05f100d602d8d2d051e06b40058d37000234cc035803516e63bd40fd403580960f7c05b865d0069016e00581d3004605346978d39000234cc02d8d3b108e07ea02dcd39039e00c402d84250c3e00042b9856a80b7002c69b802318ce34d4296805b085e2dca02dc26900873bd4610400b9a7200c40048425088a34bc0008d330a7e030a004cd2f0086000671480011842016c67b82690012002a000c05b19ee34bc03a8d35017e0004214842b1a6234e404783cf035e14a40ee816d0f860962000c0e10002002c0398b730f860c8c19e80790a7217ba03cc07316e60c8c12a87c302da00f403a8d35081e0144000805b19ee02fc0118c67022633540e5806701ba06a42738519039e34b45c78d290aca09ac69d8d2b051e1ee2039c0751a6a103c697839f00a2023400084f100b633dc05f802318ce00ec1f48aef15e230147d686250d9a195c33f85cb00e6148c295811319aa019c06e81a902de1d7c0aa8f3b0c1a3fac22682c10aae1d12039c0751a6a34bc602862b0cea103c028800100b633dc05f80730046319c0188079015a09ec04d8cd5098203b4290802b003616145be8fe50101026e03381a902de16ba000c05b19ee01d469a80bf1a5e34e40d78529011e07740b687c316e60f74000408f81c234bc3398629180a2dcc3688d39018a19fa046cd2f079e0382044c7c3080a0c8a02dc00b00b634d4070800b0136103c005808d1a5e02245b98c050c4a192c31480bb009600c421b8d390a82044c08c8cd504f6019c0d8863c811b) (ReplayFast.packedGroup 6 0x125c512406f877a2892022ceeb12f100f601e88dc80772e344774037806e00ec587401b92e225cc4ff8974803312b44b64017974604fc28f400d8b8a172c5614005a06a01f4382800d008a01040028079002e1bf453f8b68802f01e4002904b094e01ec03e807f0c7616d40068021041e0104023804500de005c00c8705079a40d42918435088616342b485670faa024400d848b0a7e01cc09785d5160a1d2c3a886dd010e0dec1998bc504a607b42e982d5014e09ec2d980ef088e06cc0468089168a2db40ef86710cb21f7466e8b57046e3362044c1b30112022c2ac83bd116a0dcc461408b99ae0f9c6a68cfb194a02dc307408981121574045408d919222a4891890081170f9c11b8d048113077c33b871f011215e42ae83e70b5e08a43c54089883e10746c1823707cd021e19f830d06420c7c21e830880e70e6419f832110ce418c5c98d9f17fa2cf442b828d14de01940598f4e8037138c2a78145029a143c056811b049e0c2c19f4005801a01f400d8705206a0fcc2b381ff001a006c03e870507e6159c2c6857300de01fc03d8021041e01040238045079a40d406b81db00e600142a884cd09d2021c58380530091021e051825c800b163406b8573004240d427880050afa310c043893b15aa0282043cb07065e2f4c59d837d11a501fe006807b004201f40208047008a01bc00d8705079a40d403c80870b1a035c0ed8a7f07e601cc89a807f0a3e0c341b28089000a0ada044c0210aa20bdc274840b0169021e03c800d00fa021c03d80210082011c022806f0036005c38283cd0ad2159c2ca83f3086a412c7c987d5016a00f459e832103da0cfa01ec4b111ca23bc01e80f880f7003400d807d0e0a08342bf856707e605243ea904a80f301f43828079041a40bc2bf84430a861ae4305407980de01f43829035004201e4221858d0a96150c2a48e130ad2331c10080ad049e0cfa03cc07d206a022a037c21d001b01f438283cd001a02247088e1b185e1bf481780990196008403780790d6e023434384e320962f6c7198141026e04b403d820f107a292c17f817b0fd60d3c5b8408d8042154c2a88141026e04b42f684e310aa40c43fa81670aca40a417f8c1307ed01be006807d1c36032c70887a3205e008461780890e0a0f34058806f0c7615cc0468eed0712138c5ed856d0aa2122c0bd84f1063a2f4c57988f112021fb4473406f8162003403e8e1b019638443d1902f0042026437e80890e0a0f34291893f110601bc34384e320962f6c0a0812d01720b3c19f837b07322f4c1bc88e507620d5205cc07d001a386c0658e11205e01bc3438bdb0282138c3d18021127e220c04380b101121c141e6906f1dda292c2b682b11aa605ec1548c4d007a35aa037c00d00fa386c0658e110f4640bc010893f1106021c617857301321bf404487050aa61544037848b0282138c62688e511de240c01e886b086102c6006807d1c36032c70887a3205e008404480b1016b24e446e807714f624fc1b68998816301f40068e11205e097470d80cb0f4600843a38c2f0ae6028e05180a1814213f2051c93b127a0c7427884ff0aa2138c49a40a185c61d342da801f01031384396407f803e24e446e8a4900ee0aa4570892e801b01fc006808101223bb42b6408180fe01f4040902f00423bc42ca8705206a02840ff855109c60232050c7990af9020603f858d196901fe006807d0e0a40d42028079088616342b4856701221ae437387d520961ef43cb86eb07e501e6202807d04ba40d42ca902f0ae6020403f81ef0bea2cac1a0807901361a9c46f8a1714fa11bc4cd409b91ba28544cc8ba7151901e603e8595206a07bc2fa8341165615cc817840504ba1c141168079057a14842a9848b1632026c39c88dd106e266204dc8df106e266a03fc08100fa16542b9902f080a0974041801d0ee208b4117807f0596444a041c3ed05c61d2c3a486971bfa0bac80e8a450072283a040c21b00fa40bc37e903509c6412c02884551c6620f45bb8090801b01f4040800d0a8a151c29c84e30bda1c141e68b07065e0e9459981af01060232047c1390a3d02367428eed161101ce382807900e5020e03e8705079a2c1c107804904fe148c12a808306f60232041c25500fa083c38283cd00922c1c291851f02720c3409782dd157208dc59480db0c5e1e4c58882df04de0bc41748c1b0ad90036040848b00fa1c141e685230bde020c29f85410dfa40bc010820f160e01241978b3304fe003412a8fc1067220f403d851f02f604bc16f81b3011b078417a82ac801b01f438283cd160e083c024827f009e2ccc197902f004216542b984f1206a148c77880d70afa076c59d81a70392143c0e6837d157208dc1708b1100ca02343d1861703c21e4c1dc8673001a037c18e867d04562d341df8a5a811b41bc0b89134810740d4041858d03fe1542041c5ef0ad209b4776408180fa020404185490a7a154c2ca4083810201f438290350bde023440b854d0b1a15a404787c10106131c1088454810716342b380830ad1023e046854d0b1a41a465a408d810201f481a8543011707fc2ca408180fa02042aa858d0ad2110c2a78705206a022c28780ad20d23bb2045c58d0ace15a42f7808387e609b4742408180fa1c1427584e309d202042b485670b2a1e54814827307e614ec0158083206a)))) (q (q (q (ReplayFast.packedGroup 6 0x19c035806909ce057c0708aed15d60fbc2b2824f04a21d3c07f823100e103862b88255057e399407a81a281bb15c400a40db8692019c0358b671d921dba06bc7fb16821efa06ac00500c6019c03580d510e603744288fbb0e2a393c07088150666036c17980d70fb5036e06d888c81c301ac03380d510e603744288fbb0e361acc06fcb410fb5037606a887300ce01ac03290510f3e0374388844d10c9037643e80d510e601ac0e980dd1bde219206ec7db0e2a1c6c72786b31682205408a80d681b7035443e87db10e6019c0358b670e2a1c6c72786b31682205407480d79dd61fe206ac0d510d21e7a06ac7db10fa136c06a888d0bba019c03285b901b603742f586430cda035a06ec5710f65036e06d822110a1036e03380650d16198c7588b410142205206ac06700ca21f43ed80d5102a2d04358866b10d21e7c26d868b01af05fc248885081ab0ccc1ad84bf10ca03543cf815f166e050c19685650c0d03563ed806700ca23e442880f71b961a2a068cc8d1681033e6f783e90039032e27c8bd0800f001c0c440c7870e1e1a062c2b515ae432a061c2b51101001e0f38006817f177400a40b791d613e405b40bd8452353205cc0b9008502ee3b190f307be0f646a040b9853e3a2c1c940b789e623da036c00f00da224a05acec7008902ce6d6816f1ce902c6249815881533ea419340a389b61c0437f86f90cda1d843928180814340d4028409d8b8230b201bc571081100ce0198036801b16fc006409795b2173a016c02d0759024e19d81a4811b0b2c028822c811716d41ff408793c200144ee802113be22cc76586190e961d244eb86970e2637f416b805d0b52222c4ed405380a6021c044800313e6173411482bf06820b9435186971dd5021e02989f3000608a40438b0b15260ad477480890bea0d5c09f8133027623ec04580f7001e086c5fb8470811731b458f83df18d1014e029808d0b7e0224045832b0682025c0498c4913b9022e029808d0b7e02240458341012e0084049868f13ba0e5c0224097916e1e2481590988117014c58582b5021a17d41ab813f026604ec3c483390bde236c774821d0436302c58a800f004e2d4c77e8d4f184e0fe46a24053856a014c7ec808b0e0a1112045c089056a0ce4064832b04f2312404585f1049a3a32029c089011a15cc029832b06821a9c04585bf205608a484c408b868227744fa808b06b608840228ba713d5014e2c6816d0b7e2c2c15a83391e8a3a942f7809718922774029848b08d61d6c8048045002e2c9c1eb405397462c541f08e2900a5025e007808b01ee43c44ee4093856a0ce404485ef09da0d5c010800f06b612743ad8044811b022462489f0811703ac5ec800e811326ec4dc85bf011201f4046807b043608744b48229010e2c2c4ca87d3011617d4195813f026604ec58a8c0b1eb22e6c3b1408d937601f403d83390bde13b451087231f7e1192045c07d011201ec4dc896904522c2c4ca82b50672022c13c894d1dea3c1404e83cd0091022e1a0896900f608fc1268045134e2074282408980f601f415a87d30616432c3828214810f043414f800080fb26e44c4807b04aa1f3c03e89bd0b8a26ec5a5874b0e921d543558dfd0d421b1c04389691a2e2d742b98575011201148b28edb1be630ec0d780bd0411021e04585e900fa26ec5a587550d8e1d246fe874b0df21aac4de85c5131201ec04386a71cfa256c1bf85730aea15dc05e8569049a01140d784f1137626f44c487cf0fa208fc89683170592053c046816f02a226c4281820b1912003a046c7d1035e1f3c04986510eca0552045c07d13762d2c3aa86c70e9237f43a586ab0b6a26f42ee89890f9e1f4404386a71cfa15cc2ba8577011201148b28edb0e1a06bc05e80930ca215a411f912d062e0b240b984a881133f9403d408780f60d045f08a7680fb26ec2df85d70e961aac03e85d10afe08344a88fd70ace181411f8045068222c4189807f857a16ca03ecb8b00f901ee4dd807980f201ec2bf820d0db2159c0a48361200901ee03c807b137208344a88df100fb25a4186804280f701ec4dc85bf121e01142f08f970ae20dda03dc0790342083203cc90f137a16f42ee85b50042229c040874d0bad01ce89a8e8507e602ac04e80a917e501be2bf820d0ace08fc5d8814880bb217c6558812808b28dc0228a67142228d42df85d50e921c0c3a887330d061d2c37c80eb001e20244068a2519120ef404b8e3f10ee0ebc1d980db0372017406d8809101a1454326861112f20b0c676405d877a08a40a9823b04721584141841f00ba155c74d4045942228dc0398045146a16fc2ea87510d0601bc11e805d0472089c4bc87490e061d2c34b82d705b6169c2d485bf05ba203451283bd1cee01e4329406f80f625e451b8a1100e628d42df85d50ea21ccc3a58697176a0b5c2d385a300de231c51b8a1100e628d42df85d50ea21b7451285ab077a0f9c1fd83e480f725e451b8a1100e6011451a8921127e01ec15282a9140a28dc5088073008a28d42df85d50e921c0c407860117821dfc0b18a39144a1f948748a2c80df08dc037856080f716fc2ea874b0d2e0b5c2d485a705b61d2438187510e661a0c16e880d047208f4113805d144a0ef473b855f00f3122420f81b91a41011651b80731396170c2ea874b0d2e0112039ca371422) (ReplayFast.packedGroup 6 0x3444b68999045202ea068c2cd139a28a46388a1e818f08840028a730532025c6cb80050532014c11080970bae1d24350874b0df229cc1a0801b018e0344444850512c5038e15a8b9e80d73ba4018805f8682001414c80531c66133415a902f086a025c2eb87490d42017c391806b1c8d017e04b85d70e921a843a586971d8e038c267805f1cc2271a071c9c91cc228ba035c0d109e601aa068c05f12ea14144b240c7944222a411080eb1342022404587530e521d2435087510dba1d2c37c896b15fe265c21d8bd1076235c41f1845f03a607540d785a901a217d41128d6281832ed403a405f9356000c02f8c4913cd017e00189ab00be2184045874b0d2e3b1c0468a2680bf252400189ab00be0304045874b0d2e3b1c0c98a26818315c447684e10b72095403a8ac10bba0ffa02fca9f0ae2137402f404d818210440634043809a274c528830d1616010a026c04d00ea0134529808b0e961a5c4c18bdd22b50136002800f14aa038c5298a510e421d4c3948a53000a003c0268e831481038e27c8a4c81bf39942d48384813f40ec0804075800a083404f80750db23bb48028f930c7d01d604f8c0f1d0a083403a8eed1f260fca04fc0ab181e0834002809f0db20844724814881570014252409f800a29cc106800506d237c418680010156241404f40ab8afe35bc61782371749029e05380ab06c2161c62d40db925224ac4ff892681af022c3a585b50e1a12142ef8066811700142ed85d70b7e184a02fc08b0b32168c757400b8016017a068c00b0745033e00587f0818f002c320408180161a4a03fc90705d6448c48d407d8aba35aa03cc94b00f211cc5144079800a2aec4a58003135a01fc55a807d00f21d0c52d407f935a15fc607806f036e1ab47278a0303e22a8203cc9ad01ee2a84002894b094e000c03e807914b501f655a89ad10620d041af835b13d228a40a88505206e36b203cc9ad176a23bc55d81d708e6303c5148261029101c64f989e90926277a035c967136614144bb4067951e2b3403385db0e961a5c0358eeb136d01ae56680670bb61d2c34b89b71d8e28cc4f787530e5203a45328021000a23dc50c8ac880cf2adc2498005159101962b384b70bdd018e2ee828480a322ac03b8910801701c4005874b01ad002e071800b00ca018c0288665000a020403880790326031a005c06500c60144389866501020dec033807d018e002c3e480cf0f99019e19a87bc80cb0194031c07f0d562d0403880510e261a5c031806700d603b43d482d71dd60af43f08803043a086c2b785b30ba2206425a805d100d01fe02887130d2e1a3403f82db05ae03d42d4881301ce019c03580d10f5d01fe34b806985ae0af4050822c80cb1aac040806700d21eec0f486c5062e1f7c3db8341184501463aa86c701f2014403580670e263eec35586970d1a1994040806501ce1ebc3d28eeb16821a2c16d87a70f5224943c140518d561a5c332807f00a23bac5a080ef078e1f82028c7130d56020403180690f6e036c6f980510f7501fe06f87130d560204031806700d2036c10e821b011a11543dd81e90fbe0c642e8807e81bf03e403386ab0d2e19940328b410d160b5c15e8063043a086c04680df0f1e03cc5cb802081f31aac34b868d00c6039c3d687c51dd62d043f4808d0ffd020604080e380e2035e39081788103020406b40df8e261aac033806b01b6037c5a080e281bf1c4c35587ff1682036a040c08101d2037c050874b0e2641bc26680f900ce01ac58e87cc81f31c4c34b806700d63bac3f78d470965038600284ee81bf037c837806700ca01a477880f91d0a038437984bb1805038607c80df1de2038483785651be238a407e8ec5097605c207ec06700ca30243308c1081f3037c77880e10ace15b446a85830b023b142c781f7214903be03380650f161a2c3f440e1800a1b6206fc0050db20082040c74b0e261994033806b00ca03840408005008a1eec0778339053220645b3880710d223e406f40ef8f5203b634680e780ca01a413140818e960384002829900e21d2c3558b410112178438986650e9a16d4033806b00ca01a43ef8b670f9a21a43c384db02fa0c5c0e983410bea02043d240df81be1ffa071cfbb100d036e033806b01b50386355806700d203843db8bb90f7503863558b410d2e3bac3f040df8d161e3a06dc7c51f761f3206bc0d7000a208a06bc07101ae1d2c06d8495103d036e2ed807081af0194034868d0d2e1aac06b82630f55035e03187bf01ae3bac04687e281ab13cc6f7844d0b960ef42498dd080e3035441580710f3e019c002887d070e198c72d80df01b621ca06fc0710f3e0354415800510fa0e1c3318eb101be2054334819d00ca01a405082630f6501c6002807081a3134c259407190fa1f6c068887301c21c6c359807116822052038c071078e1eca070c06701b73b8c43240d189ce05b403887b3007e17ba038c7db10fa036c43980d5105601c43fc806700d6019403480d1102a25444468b6705521c5a06dc06700d21f6c06d8c951029036e3ed85b901aa20ac03887f910fa20e40cd888d068215c426c85dd1c1901c63ed887d00e21ecc068881501aa20ac005887301b611cc446407181aa20ac03883c3102901c643e84d9066e16e4033806b0ae201c443985df0ec21c647dd8f9910a101c612a833700c6)) (q (ReplayFast.packedGroup 6 0x19c36386e307060d045f082a9121900c601888a5136a075c013871d00cd00c61608ec70d2e1b040188ec70d2e1b0434a8dfd004e019c1a891650a4e436a018c8f503ae14cc34c806706820d0c0188fd68067009c03340318ba227b2012c007004a03a41a94025806200940028fd513da001c10b80750ac60052012c0310056019c0038c49000a11f44f58025122d00c64da80051f7a0224003890d0056019c012c025093e007a012c5711479007e01285b5003e022c3a68031004e001401087fd0e5900c60138021000a0094018808b0e961a5c00889371276224426d807f01d2249c02c825c80630094013803300623124008890680630094013802104aa009c01980051892266c06689c5090900964cc8025005b009c0104025805a277c46e80051526136c00889390b72007c2b88024805b23740028a9309b616e40088939005a29240188bd5142900c60088939003e22f47e4402d802224e403a8a9b11ba16e4031402b800e01d2004ca7301d600ac89d80451182230c45f83b1001100ae075889f1142228c1d88abc804f004403a4023816e23ac10188f08037323c6938c470c5e330a008c00700220f1c0508fe50d6e058423985831e8a026425e40118022001c002801b041a303c2bf814904ce092464b902f1b5211143bd80651c69006e00d8007000a00840118003004e00ac50a8a07119628fc01687250e4e1a5c38382d70b5228a44c584931ced00b60eb843b14322d8424584991462217c50f402b9d8e1a74394802b149229c43ac8fa11d0500ae763869d0e5200ac4818a9b1432124c561402b8b8a0a42013c0210046001c00d88ab131a25f44e181d703b226b2011c005000e008400d8023004e32cc3aa86c70ea61ca43a48dfd005626044c786e517a100ae015899b0a66227a015c49f143222b418288a2804f25bc44d883512e1008e65987530e521d2c34b8ec7004627f450080cb1411008e62c802304ba285c427879a8047127c5e88a19118613e4466401b800e00140448045002e1a5434f8eb10eaa01bc65982c1000629a4568912d0b8a1aa40904011843628ac81a8007043a001412a85ed066a0cf4138883d04da2ce410685690ae61634008802d1016027c22a8b8501b21294539809116de03c4598828b0e5e3a94027809910b626a44e7886308ae3e8c2dd801b000600fc1118027011229a4022802315a1009e5e58d53151636fc0eb82451a0e06ec69286890099006e075808b0e961d243a986970df237f43948017004e006c6ab808b0e9237f435a80391309009e00e831d0d6a0bec6b887e7019e341a00bc0b50111004613685690b1a15cc1068b3904e21c1419a883d067a17b410d9035000e087400283f30756005c013801108da04dc0474027867a0cd4015816904ee1294539810901e21cbc402803f004e0c7410188ea804f022c3a587130df21a5c332806722720074044898f12fe22b424d80570719007676386e0802f020c12e4007803a0ad400b8595000e3ba419c85ef06161d9a00ec2b5002e16042ca4017856a163426880051d66432c2c680070062001475985f505e20ba460b8566800f087410d80070042001401883391dd217bc00b810d0bea04fc0998048802f005c7ec803d000e001412685671d1a009a00bc01d000e008401883391dd2001410d8017028204d410e85ef0093302c2774017803a014c003803d0aca16348148021000a00c480482b506f609540248ba3160e005c027812f166609fc2fa8ab900aa2bdc08583a501f6020200ec007007a159414e810d2196070400e837880a73ba402985f5065607ac0ed40538ae60d040038033004200f4018824d01361a9c624899a807b00140298031000e0ad419c837b04aa09e477a8b0b00423d14440838b1e0a02bc28e8e8d068216542b6822d0ae60fa471482bd007a00cc12e860300be000c54d82290565017e621809d00cd00f62b98b0700920cbc1d2827f009e041c0d780810d4e13d40334033810e2582018ca21067200c45c880071dd200cc06287f7043a086c04c8455014215b41bc83f108d100ce019803d067217bc15a8ee90b021d9a01ec30b00663ba410e821b08aa001c0188ec514420ce45c8803d0aca132a01ec1cf01420de2019c0051fb236a401990cb14420ce42f780311722001c77480a11bfe159c1bc84b9043a11a2019c0051fb2034c0138566806304341858a21018617d415a8ee9065607ac38282490159001e719800710f6001c1ad8032800f3ba4018835b00d60ad48178ee9000e0ad40028e3320a2000c018836302ce0d0414c8b0b00a609544128f05181e1c1479f83e91996026c01e8b3d00f211ac06a857b017500f647a80d511dd001e15a8005007a1a3c003805f06ad001e15a902f000a029c15a8ee901262e6400340939dd200141b188250d1e05b414c8e33056a0dec12a8b0b181e15fc3828ae3015630bc89f8ccb019229cc0158b7d0236024c07a809716262a3453d8a150daa266204bcbbf162e092c23f8b6a80bf00cc02f403d81c238ca019cee905322c2c00280531c66133415a837b04aa0884510819f086a303c2bf870515c602ac25d8c2f1996032404b8a73018e00cc283803d0bae391c3a987290a6e06bc2ad8b7a807b00f400140c7833e38cc1108a2101c615fc61780ab047e209414c8b0b0682001402980c70006) (ReplayFast.packedGroup 6 0x1a40078072802b0024005802701a20c2c00c800f8bba00140758009000e015400a80c90126112402f400b805a00cc00789af004e0154005802d001e0024199800701d2019c05c800280670014075400f81061374004800f01260ccc013805d135e0154002808917362f92007c0830012001c01e802700ba26bc02a8021226a00cc1f48b250dd2011401b400b815217ac34f8052801300b4004802700de177402189af00aa027c05387610dfe00e444480050121002601689af004e015404f8011001e00140048063008e002c59685dd0b46006c027848d106d002e04f89af004e015406885dd0e1a1db40054047804e01d405580b51bbe012a005c09f008e00ac0278fe30015018e013805d006600f42ee8c5100c5006e2ee806a8013022401380690bba027c02a800914e6037a007c011013e26bc03f801b00ca0014007406580aa009c03285dd0e1a018e3608ade80ab0044002857100f6009c03a807f0bc6179c05b802d011a02ac031804b18e2222427c8055014603a405a4063802215c405b802d0156001403d807f00c60294025404781ee011a029cec700a60b6a04ed0b90139035e03b808e817f02fc0324067813e006401380670bba015450d82a081a3034403240d38bbe02a4061906e803b034c00e402980520b4471e821106521f2a067c04900f5017e04184dd016e2e6c067405380a603dc02f402f805e09442b4856d01ab10b40a540d380ee0152068c05d01ee013a067c0450fad00960a78024819b16e4019805103ae2b6a065c42102950286050806909e601aa064c0830102037403f40c789f2031442c401f87ce007a062c493003d009626480248187139401240c189b63332005c4d7001502de00880b68177009c0108032816f15c401e409f800a027a05ac08d03ae01e2058c3bd003d02be024808e815b02c400f404783ae011a004c0091801014600480508033002400c4071801201c201dc009007502ae00482b080c3002403040038012000a054c0090f01029e0048d52814300247ee409f80123e6a04ec00913d1026e0048a28812f002455d4093801226b2048c00914d1023e00488fa811b002444b408b80122632043c00912f9020e00489a2810300244f2407f8012250a03dc00912a901e6004892c80eb00244ae4073801227ca037c00914e101b60048a3e80d70024561406980122b42033c00913f501960048aae80c70024491405f8012287a02ec00913850156004891880a70024465404f8012240a025c009129500f6004891080670024455402b801223ba00ec0091171006e00488e4802f113c0124009805a00440048027000a32cc3a9872900f6007c24f80171226242c7414017803e0024013800519661d4c394874b00f63e5c5dd849f115a15c42ce8a1901ae01544d28d13131d002600485b501161d2c3a6869705ae168c002801701d61cb200bc08b0e961a5c16d80f510260014004808b0e961a5c16b85a30e9a16d423e872c8013006c0028033001200ac04580e90e961a5c76382db002e0074025891c80670014019401b800a006c01980ea80370014624802719661d2c3a886970df21a0c16b82db0b52167c161803301ea3a1400f80090796238425280db00363bb4020803f181a3b5c4ab80a905de307c1be88528037036c2528e8511c20f2c00f80f5004e083c77885690b1a163c5d1803d16261cbc752804f047a02bc42d80530256006c02e895b19fe34940dd833080bb0c1c03640539ab630dc5c18d1080673a141e5805d003e009c74286f300a6145c776804100660e9202dc0f500b3204c012404b81ee012c44788690049015e105802480ab16d438684851339014e012895309ee4432026cadd15cd011e0238a471ce5012621d801e808f17a412d8ccd1436199a022c3b1003d00fe078801e807b2cc401e8d4307a2352201ec3d507b6350201cc82114b616d44c2802d119e0024045874b0d2e3b1c16b8a010b46001452c83bb011a24aa011c0c10041002681a8023004e0084002801f00223a141e580090de613bc03980331dda41bc02080388013008c01380111d0a0f2c49f802107120014252803d0046009c2e98005094a004474283cb00423bc41c49035003e160c5d180410e5e386c3488eed013216c42b6805b0b4a1df410f8008807b007c2b485671dda0fbc02080f11b523acc5c34039861a147a011c01f002201d40108e850796008c023873b1dda084c1b386f280473bc4742903500ea001440986f300e63bb41278041006603c428f830d027e41bc2e9851708ce0e9410c83d7004500ce2c682890acd00c628f801e804b00cc0728005004a00c452f8a63004a261c0138067003e127c703874b0e921a5c38182d714ae41cc2d48e7714c100c60198031158e007c09380390baa125c5584039806202244798ac7003e1d2c3a48755169e1a5c38186c7008a0b5c03485a70b52253c5588ac5092e194c73b85f31e0100c60138039006228c47ea801f007a009c03388f503ae00fc1c086bf1bfa441201fc027004a0d047ef8be1042d00f603388f503ae17fc55a849317c500e6018802700ce00e44628c6303ae007c24f834b0ea61ca46438a228073009c03380390bfe007c1a5874b0ea61a5c3948069093e11f450c889517de23a201cc8a503ae00c44bb803912ce009c033891f098900e604589510eaa))) (q (q (ReplayFast.packedGroup 4 0x13fc2e3800e800f001c0048013004e0014035805d0142008c22685b90956013a009c02700d9001e26980070136021c2e3844d09fe16e4007cb35058a078a003c5df00120d1c00780930b72001c011802a801f0d1c41f88d90b7202ea006c0490159001e2f586b30c2a393c0598ef68003001c0018009001a3a1475e83cb00463bc40078139026e000401880150b26163401a823700f9003e013800500120034011873b001e084474283cb003600fc752809910b621bc02b80130ad9006e0138005001200340118ef10e76003c74283cb000636a46ed886f00ae028400e830b003500760508395003900565868015174100760018233003a311c614822900e1007601d801d016202f200dcda518720056058803a801b00b404f80270012034c00280031d0a40e449f83cb00b202841ca801501d241bc0178ef10ba6010400d803f0916003405b809300ba0224028804915d2056200dc58d0196159a006c0090142027c006848b08ce16cc15e82d70d2a393c38180190542012a00cc0b11951005600480591d0a44d4009c0d5029622142b4400f866641bc01480c2801701ec27c804a801300b4004800b002a0c2c00280eb004e015400780190026020c05f80808033006c04e809280272224246870100261a7c2ee85a305ae0172007c005004e) (ReplayFast.packedGroup 3 0x1c940098019011e01dc02c840701ea0fa401288268033027c2ee85eb0cda0024056803b0056016c0604015819e15c42dc85dd005a027c3868725002600b404f85b90bd61b1c3a0819d165a0aa476e826502ee02ba009c04b011a031c03d4007800e009c01080050142003c2b8804b011a01ec2e380c7018a000c39387070031003e013857100e9001e0038013004e177c00280a1005a003c0498097005616e40eb80491cdd003e003802d001e004c00a8027000a02841ca800500062ce477880b115fa311400680d6802b009c002805d00d2013c2dc80c506e1004e266850b013d003e013804b007a01d422685b909a6)) (q (ReplayFast.packedGroup 2 0x174007807500d601a4030804f0b7203140248077009a0252001c007005a00240618017010a027c0008003016e024c044805100920034066895715c9000e003802d0b72005400c85710096023403d800b0026031439385090db61c1c395800301620bb411b801e8033177404f8009002e030c3a0870d0dd2) (ReplayFast.packedGroup 1 0x880010006022c2dc8079001200e42b8802700de00140118091013e0032001c0050012001c0618017005a021401380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28474 : (runProg 6 (evenMask 217) (s28474,get4 s28474 0) p28474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h76 h84 h90 h98 h100 h102 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s28474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4386 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R Z5512 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1943 38),Z6919,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3256⟩,⟨⟨(R Z296 u102 102),Z4670,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z7148 u98 98),Z2204,Z2204⟩,Z3505⟩,⟨⟨(R u76 Z470 76),(R Z5050 u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z6713,Z1389,Z1389⟩,⟨Z2415,(R Z7434 u28 28),Z2415,Z2415⟩,Z3715⟩,⟨⟨(R Z678 u30 30),(R (R Z5340 u90 90) u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6815,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7714,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4436 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z919 20),Z5550,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2007 71),(R Z6961 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3339⟩,⟨⟨(R u71 Z327 71),(R Z4942 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5759 u107 107) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u12 12),Z7199,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3572⟩,⟨⟨(R u76 Z575 76),Z5228,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1481,Z6737,Z1481,Z1481⟩,⟨(R Z2453 u107 107),Z7471,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3757⟩,⟨⟨Z702,(R (R Z5377 u90 90) u115 115),Z702,Z702⟩,⟨(R u1 Z1672 1),(R Z6841 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2943 57),(R Z7749 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4510 u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1025,(R Z5588 u100 100),Z1025,Z1025⟩,⟨(R u120 Z2064 120),(R Z7012 u98 98),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3388⟩,⟨⟨(R u7 Z344 7),Z4969,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5810 u107 107) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z7283,Z2336,Z2336⟩,Z3615⟩,⟨⟨(R u76 Z592 76),Z5270,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1553,Z6760,Z1553,Z1553⟩,⟨Z2487,(R Z7605 u98 98),Z2487,Z2487⟩,Z3833⟩,⟨⟨(R u71 Z739 71),(R (R Z5411 u90 90) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R Z6860 u98 98),Z1787,Z1787⟩,⟨(R u57 Z3021 57),(R Z7797 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4604 u107 107) u115 115),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1100 u30 30),(R Z5627 u115 115),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2159,Z7077,Z2159,Z2159⟩,Z3449⟩,⟨⟨(R u65 Z415 65),(R Z5012 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6057,Z1358,Z1358⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z7354 u28 28) u98 98),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3663⟩,⟨⟨Z644,(R (R Z5315 u90 90) u100 100),Z644,Z644⟩,⟨Z1588,Z6784,Z1588,Z1588⟩,⟨(R Z2637 u52 52),Z7668,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3876⟩,⟨⟨(R Z783 u12 12),(R Z5453 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,Z6886,Z1836,Z1836⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7826,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4393,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5520,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1949 38),Z6925,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z4707 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5680 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,Z7155,Z2213,Z2213⟩,Z3524⟩,⟨⟨(R Z491 u90 90),(R Z5198 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1393,Z6719,Z1393,Z1393⟩,⟨Z2427,(R Z7444 u28 28),Z2427,Z2427⟩,Z3722⟩,⟨⟨Z682,(R Z5345 u90 90),Z682,Z682⟩,⟨Z1637,Z6823,Z1637,Z1637⟩,⟨(R u117 Z2865 117),Z7731,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4462 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R (R Z5557 u107 107) u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2016 71),Z6968,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨(R u71 Z331 71),(R (R Z4947 u90 90) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),(R Z5772 u124 124),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2299,Z7224,Z2299,Z2299⟩,Z3589⟩,⟨⟨(R u76 Z579 76),Z5237,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1495 u125 125),Z6743,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R Z7568 u28 28),Z2463,Z2463⟩,Z3762⟩,⟨⟨(R u7 Z707 7),(R (R Z5383 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z6847 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2947 57),(R Z7755 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4199⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨(R u117 Z1053 117),(R (R Z5596 u100 100) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),Z7050,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3415⟩,⟨⟨(R u71 Z364 71),(R Z4974 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),Z5822,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2346 u125 125),Z7298,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3620⟩,⟨⟨(R u76 Z596 76),(R (R Z5280 u107 107) u115 115),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1560,(R Z6769 u28 28),Z1560,Z1560⟩,⟨Z2495,Z7613,Z2495,Z2495⟩,Z3858⟩,⟨⟨(R u71 Z746 71),Z5423,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6866,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3031 57),(R Z7802 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z5636 u124 124),Z1104,Z1104⟩,⟨Z2166,(R Z7099 u98 98),Z2166,Z2166⟩,Z3455⟩,⟨⟨(R u65 Z424 65),(R Z5021 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z6089,Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z7367,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨Z650,(R Z5320 u90 90),Z650,Z650⟩,⟨Z1592,Z6788,Z1592,Z1592⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z7689 u28 28) u98 98),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3880⟩,⟨⟨Z788,(R (R Z5479 u107 107) u124 124),Z788,Z788⟩,⟨Z1871,(R Z6891 u28 28),Z1871,Z1871⟩,(R u62 Z3191 62),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4402 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5525 u100 100),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1986 7),Z6931,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319⟩,⟨⟨(R u7 Z316 7),(R Z4925 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5688 u100 100) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z7173,Z2245,Z2245⟩,Z3548⟩,⟨⟨(R Z515 u12 12),(R (R Z5206 u90 90) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,Z6724,Z1461,Z1461⟩,⟨Z2435,(R Z7449 u28 28),Z2435,Z2435⟩,Z3733⟩,⟨⟨Z687,(R (R (R Z5354 u90 90) u100 100) u107 107),Z687,Z687⟩,⟨Z1649,(R Z6831 u98 98),Z1649,Z1649⟩,⟨(R u120 Z2914 120),(R Z7736 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5564 u124 124),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u71 Z2022 71),(R Z6992 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),Z4953,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R Z5789 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2319,(R Z7254 u28 28),Z2319,Z2319⟩,Z3595⟩,⟨⟨(R u76 Z583 76),(R Z5248 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1499 u125 125),Z6748,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2477 u64 64),(R Z7590 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3787⟩,⟨⟨(R u7 Z716 7),(R Z5390 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1723 38),Z6851,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2963 121),(R Z7765 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4583 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5612 u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),Z7061,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨(R u71 Z368 71),(R Z4989 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5852 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),Z7303,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3645⟩,⟨⟨Z609,(R Z5290 u124 124),Z609,Z609⟩,⟨Z1574,Z6774,Z1574,Z1574⟩,⟨(R Z2504 u128 128),Z7623,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3862⟩,⟨⟨Z754,(R Z5431 u100 100),Z754,Z754⟩,⟨Z1820,Z6874,Z1820,Z1820⟩,⟨(R u121 Z3057 121),(R Z7809 u98 98),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1113 82),(R Z5652 u124 124),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7120 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3470⟩,⟨⟨(R u65 Z431 65),(R Z5028 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z6411 u28 28),Z1374,Z1374⟩,⟨Z2401,Z7378,Z2401,Z2401⟩,Z3692⟩,⟨⟨Z654,(R (R Z5328 u90 90) u100 100),Z654,Z654⟩,⟨Z1598,Z6807,Z1598,Z1598⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7694 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3885⟩,⟨⟨(R u76 Z795 76),(R Z5489 u115 115),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u117 Z1914 117),Z6895,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3211,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4419,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5542 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6939,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3324⟩,⟨⟨(R u71 Z320 71),(R Z4937 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5701 u100 100) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z7192 u28 28),Z2253,Z2253⟩,Z3566⟩,⟨⟨(R u76 Z525 76),(R Z5220 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1472 u30 30),Z6731,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u107 107),(R Z7464 u98 98),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3739⟩,⟨⟨Z696,(R (R (R Z5361 u90 90) u100 100) u124 124),Z696,Z696⟩,⟨(R Z1657 u128 128),Z6835,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2938 57),(R (R Z7743 u28 28) u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4102 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4486 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),Z5571,(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z2035,(R Z6998 u28 28),Z2035,Z2035⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R Z4964 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1228 120),(R (R Z5797 u107 107) u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2326,(R Z7271 u98 98),Z2326,Z2326⟩,Z3610⟩,⟨⟨(R u76 Z588 76),(R (R Z5256 u100 100) u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),(R Z6754 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,(R Z7594 u28 28),Z2481,Z2481⟩,Z3823⟩,⟨⟨(R u7 Z723 7),(R (R Z5398 u90 90) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z6856 u98 98),Z1767,Z1767⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7777,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,(R Z5618 u107 107),Z1080,Z1080⟩,⟨(R Z2131 u107 107),Z7069,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3443⟩,⟨⟨Z387,(R Z4994 u100 100),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),Z6003,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7331,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3653⟩,⟨⟨Z628,(R (R Z5305 u115 115) u124 124),Z628,Z628⟩,⟨Z1582,Z6780,Z1582,Z1582⟩,⟨Z2625,Z7639,Z2625,Z2625⟩,Z3868⟩,⟨⟨Z778,(R (R Z5445 u100 100) u107 107),Z778,Z778⟩,⟨Z1827,Z6880,Z1827,Z1827⟩,⟨(R (R Z3094 u28 28) u64 64),Z7818,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z4655 u115 115),Z268,Z268⟩,⟨(R Z1126 u118 118),(R (R Z5667 u100 100) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2196,(R Z7130 u28 28),Z2196,Z2196⟩,Z3475⟩,⟨⟨Z460,(R Z5037 u115 115),Z460,Z460⟩,⟨Z1384,(R Z6611 u98 98),Z1384,Z1384⟩,⟨Z2407,(R Z7415 u98 98),Z2407,Z2407⟩,Z3708⟩,⟨⟨Z674,(R Z5333 u90 90),Z674,Z674⟩,⟨Z1605,Z6811,Z1605,Z1605⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7707 u98 98),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3923⟩,⟨⟨Z799,(R Z5502 u115 115),Z799,Z799⟩,⟨(R u38 Z1931 38),Z6900,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3234 u64 64),(R Z4363 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4387 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z5513,Z804,Z804⟩,⟨(R u38 Z1945 38),Z6920,(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z3257⟩,⟨⟨(R Z297 u102 102),(R (R Z4702 u115 115) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z7149 u98 98),Z2207,Z2207⟩,Z3512⟩,⟨⟨(R u76 Z477 76),(R Z5056 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,Z6714,Z1390,Z1390⟩,⟨Z2423,(R Z7436 u98 98),Z2423,Z2423⟩,Z3716⟩,⟨⟨Z679,(R Z5342 u90 90),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6818,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7715,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z921 20),(R Z5551 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2010 71),(R Z6963 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341⟩,⟨⟨(R u71 Z328 71),(R (R Z4943 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5761,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2281 76),(R Z7217 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3574⟩,⟨⟨(R u76 Z576 76),(R Z5233 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1484,(R Z6738 u28 28),Z1484,Z1484⟩,⟨Z2454,Z7473,Z2454,Z2454⟩,Z3758⟩,⟨⟨Z703,(R (R Z5380 u90 90) u124 124),Z703,Z703⟩,⟨(R u1 Z1674 1),(R Z6843 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2944 57),(R Z7750 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4554 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R (R Z5589 u100 100) u107 107),Z1044,Z1044⟩,⟨(R u120 Z2076 120),Z7017,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3390⟩,⟨⟨(R u71 Z361 71),(R Z4970 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R (R Z5816 u107 107) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,Z7287,Z2339,Z2339⟩,Z3616⟩,⟨⟨(R u76 Z593 76),(R Z5275 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1554,Z6761,Z1554,Z1554⟩,⟨Z2489,(R Z7607 u98 98),Z2489,Z2489⟩,Z3835⟩,⟨⟨(R u71 Z740 71),(R (R Z5417 u90 90) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R Z6862 u98 98),Z1788,Z1788⟩,⟨(R u57 Z3022 57),(R Z7798 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4614 u107 107) u124 124),Z194,Z194⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5630 u124 124),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2161,Z7078,Z2161,Z2161⟩,Z3451⟩,⟨⟨(R u65 Z418 65),Z5014,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R Z6063 u28 28),Z1361,Z1361⟩,⟨(R u126 Z2377 126),(R Z7359 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3670⟩,⟨⟨Z646,(R Z5317 u90 90),Z646,Z646⟩,⟨Z1589,(R Z6785 u98 98),Z1589,Z1589⟩,⟨(R Z2638 u52 52),Z7672,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3877⟩,⟨⟨(R Z784 u12 12),Z5466,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1839 u52 52),Z6888,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z3181 62),Z7827,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4394,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R Z5522 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z305 7),(R Z4730 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5682 u100 100) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z7158,Z2242,Z2242⟩,Z3525⟩,⟨⟨Z493,(R (R Z5199 u90 90) u107 107),Z493,Z493⟩,⟨(R u76 Z1426 76),Z6720,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R (R Z7445 u28 28) u98 98),Z2429,Z2429⟩,Z3725⟩,⟨⟨Z683,(R (R Z5347 u90 90) u115 115),Z683,Z683⟩,⟨Z1640,Z6824,Z1640,Z1640⟩,⟨(R u117 Z2866 117),(R (R Z7733 u28 28) u98 98),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4463 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5558 u107 107),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z6984 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨(R u71 Z332 71),(R (R Z4950 u90 90) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1199 20),Z5773,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2310,Z7244,Z2310,Z2310⟩,Z3591⟩,⟨⟨(R u76 Z580 76),(R Z5238 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1496 u125 125),Z6744,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2469,(R Z7578 u28 28),Z2469,Z2469⟩,Z3763⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z6848 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2948 57),(R Z7759 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4570 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5597 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),Z7055,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),(R Z4977 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R (R Z5830 u115 115) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u125 125),(R Z7299 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3633⟩,⟨⟨(R u76 Z597 76),(R (R Z5283 u107 107) u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1562,(R Z6771 u98 98),Z1562,Z1562⟩,⟨Z2498,Z7614,Z2498,Z2498⟩,Z3859⟩,⟨⟨(R u71 Z748 71),Z5424,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6868,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z3032 57),(R Z7803 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4619 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5637,Z1105,Z1105⟩,⟨Z2175,Z7100,Z2175,Z2175⟩,Z3456⟩,⟨⟨(R u65 Z427 65),(R Z5022 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z6247,Z1370,Z1370⟩,⟨(R u126 Z2390 126),(R Z7370 u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3677⟩,⟨⟨Z651,(R (R Z5322 u90 90) u115 115),Z651,Z651⟩,⟨Z1594,Z6789,Z1594,Z1594⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7690 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3881⟩,⟨⟨(R u76 Z790 76),Z5481,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1897 u53 53),Z6892,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4403 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z5527 u100 100) u115 115),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1987 7),Z6933,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3320⟩,⟨⟨(R u7 Z317 7),Z4927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5691 u100 100) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z7179,Z2247,Z2247⟩,Z3550⟩,⟨⟨(R Z518 u12 12),(R Z5207 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1469 u30 30),Z6725,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,Z7457,Z2437,Z2437⟩,Z3735⟩,⟨⟨Z692,(R (R Z5355 u90 90) u100 100),Z692,Z692⟩,⟨(R Z1654 u128 128),Z6832,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7737 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4478 u100 100) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u115 115),Z5565,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u71 Z2023 71),(R (R Z6993 u28 28) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u7 Z336 7),(R Z4954 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5791 u107 107) u115 115),Z1222,Z1222⟩,⟨Z2320,(R Z7265 u98 98),Z2320,Z2320⟩,Z3596⟩,⟨⟨(R u76 Z584 76),(R (R Z5249 u100 100) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1530 126),Z6749,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2478 u64 64),(R Z7591 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3789⟩,⟨⟨(R u7 Z719 7),(R (R Z5392 u90 90) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1727,Z6852,Z1727,Z1727⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7769 u98 98),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4584 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z5615 u124 124),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z7063,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨(R u71 Z369 71),Z4990,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R Z5868 u115 115) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7304,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3647⟩,⟨⟨Z620,Z5291,Z620,Z620⟩,⟨Z1579,Z6775,Z1579,Z1579⟩,⟨(R Z2505 u128 128),Z7627,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3863⟩,⟨⟨Z758,Z5433,Z758,Z758⟩,⟨Z1822,Z6875,Z1822,Z1822⟩,⟨(R (R (R Z3069 u107 107) u115 115) u124 124),(R Z7811 u98 98),(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z3069 u107 107) u115 115) u124 124)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4643 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1114 82),(R (R Z5663 u100 100) u107 107),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2187 u98 98) u122 122),Z7121,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3471⟩,⟨⟨Z436,Z5029,Z436,Z436⟩,⟨Z1375,Z6435,Z1375,Z1375⟩,⟨Z2402,Z7380,Z2402,Z2402⟩,Z3694⟩,⟨⟨Z656,(R Z5330 u90 90),Z656,Z656⟩,⟨Z1600,(R Z6808 u28 28),Z1600,Z1600⟩,⟨Z2825,(R Z7696 u28 28),Z2825,Z2825⟩,Z3886⟩,⟨⟨(R u76 Z796 76),(R Z5492 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1919 u102 102),Z6896,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3231,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4422 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 (R u82 Z897 82) 114),Z5543,(R u114 (R u82 Z897 82) 114),(R u114 (R u82 Z897 82) 114)⟩,⟨(R u7 Z1995 7),Z6941,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u71 Z321 71),(R Z4938 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5707 u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z7193,Z2254,Z2254⟩,Z3568⟩,⟨⟨(R Z545 u107 107),(R Z5223 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1475,Z6732,Z1475,Z1475⟩,⟨(R Z2450 u107 107),(R Z7467 u98 98),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3741⟩,⟨⟨Z699,(R (R Z5362 u90 90) u100 100),Z699,Z699⟩,⟨(R Z1658 u128 128),Z6838,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2939 57),(R (R Z7744 u28 28) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4103 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4494 u100 100) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R Z5579 u115 115) u124 124),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨(R u38 Z2041 38),Z7002,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3384⟩,⟨⟨(R u7 Z341 7),Z4965,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R (R Z5800 u107 107) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2330,Z7273,Z2330,Z2330⟩,Z3611⟩,⟨⟨(R u76 Z589 76),(R Z5257 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1542 126),(R Z6756 u98 98),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2482,(R Z7596 u28 28),Z2482,Z2482⟩,Z3824⟩,⟨⟨(R u7 Z725 7),(R (R Z5401 u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R Z6857 u98 98),Z1770,Z1770⟩,⟨Z3018,Z7778,Z3018,Z3018⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4596 u107 107),Z141,Z141⟩,⟨Z1092,(R (R Z5623 u107 107) u124 124),Z1092,Z1092⟩,⟨Z2136,(R Z7072 u28 28),Z2136,Z2136⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R Z4995 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),Z6041,(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z7343 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3654⟩,⟨⟨Z629,(R Z5306 u115 115),Z629,Z629⟩,⟨Z1583,Z6781,Z1583,Z1583⟩,⟨Z2626,(R Z7648 u28 28),Z2626,Z2626⟩,Z3873⟩,⟨⟨(R Z779 u12 12),(R Z5446 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1829,Z6882,Z1829,Z1829⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7820,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4666 u124 124),Z287,Z287⟩,⟨Z1129,(R (R Z5670 u100 100) u124 124),Z1129,Z1129⟩,⟨Z2198,(R Z7132 u28 28),Z2198,Z2198⟩,Z3500⟩,⟨⟨(R Z461 u12 12),(R Z5040 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1385,Z6639,Z1385,Z1385⟩,⟨Z2409,Z7416,Z2409,Z2409⟩,Z3710⟩,⟨⟨(R Z675 u30 30),(R (R Z5335 u90 90) u115 115),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1606,Z6812,Z1606,Z1606⟩,⟨(R Z2850 u56 56),(R Z7708 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3935⟩,⟨⟨Z800,(R Z5508 u124 124),Z800,Z800⟩,⟨(R u38 Z1936 38),Z6901,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z3235 u64 64),Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4390,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z808,Z5514,Z808,Z808⟩,⟨(R u38 Z1946 38),(R Z6922 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z298 u102 102),(R (R Z4703 u115 115) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z7153,Z2210,Z2210⟩,Z3517⟩,⟨⟨(R u76 Z479 76),(R Z5193 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1391,Z6715,Z1391,Z1391⟩,⟨Z2425,Z7437,Z2425,Z2425⟩,Z3718⟩,⟨⟨Z680,(R (R Z5343 u90 90) u107 107),Z680,Z680⟩,⟨Z1633,(R Z6821 u98 98),Z1633,Z1633⟩,⟨(R u120 Z2859 120),Z7723,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4450 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z922 20),(R Z5552 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2012 71),Z6964,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),(R Z4944 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5766 u124 124),Z1182,Z1182⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7220,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3575⟩,⟨⟨(R u76 Z577 76),Z5234,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1487,(R Z6740 u98 98),Z1487,Z1487⟩,⟨Z2459,Z7479,Z2459,Z2459⟩,Z3759⟩,⟨⟨Z704,(R Z5381 u90 90),Z704,Z704⟩,⟨(R u1 Z1675 1),(R Z6844 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4556 u107 107),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1046 u53 53),(R Z5590 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7019,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3412⟩,⟨⟨(R u71 Z362 71),Z4971,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5818 u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u125 125),Z7294,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3618⟩,⟨⟨(R u76 Z594 76),Z5276,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1555,Z6763,Z1555,Z1555⟩,⟨Z2491,(R Z7608 u98 98),Z2491,Z2491⟩,Z3837⟩,⟨⟨(R u71 Z742 71),(R Z5419 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z6864,Z1790,Z1790⟩,⟨(R u57 Z3029 57),(R Z7799 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4615 u107 107) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5631,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2162,Z7081,Z2162,Z2162⟩,Z3452⟩,⟨⟨(R u65 Z421 65),(R Z5019 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6081,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),Z7363,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3672⟩,⟨⟨Z647,(R (R Z5318 u90 90) u107 107),Z647,Z647⟩,⟨Z1590,Z6786,Z1590,Z1590⟩,⟨(R u117 Z2761 117),Z7682,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3878⟩,⟨⟨(R u76 Z785 76),(R Z5471 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1842 u52 52),Z6889,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z3182 62),Z7834,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4395,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R (R Z5523 u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z6927,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317⟩,⟨⟨(R u7 Z306 7),(R Z4731 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z5685 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z7163,Z2243,Z2243⟩,Z3528⟩,⟨⟨Z512,(R Z5200 u90 90),Z512,Z512⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6721 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2430,(R Z7446 u28 28),Z2430,Z2430⟩,Z3727⟩,⟨⟨Z684,(R (R Z5350 u90 90) u124 124),Z684,Z684⟩,⟨Z1643,(R Z6829 u28 28),Z1643,Z1643⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7734 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4466,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5559,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z6985,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨(R u71 Z333 71),(R Z4951 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R (R Z5781 u115 115) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2316,Z7245,Z2316,Z2316⟩,Z3593⟩,⟨⟨(R u76 Z581 76),(R Z5245 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1497 u125 125),Z6745,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,(R Z7588 u28 28),Z2472,Z2472⟩,Z3764⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1706 u98 98) u113 113),Z6849,(R (R Z1706 u98 98) u113 113),(R (R Z1706 u98 98) u113 113)⟩,⟨(R u121 Z2956 121),(R Z7760 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4571 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5608 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),(R Z7058 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R u71 Z366 71),Z4978,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5837 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,Z7300,Z2348,Z2348⟩,Z3642⟩,⟨⟨(R u76 Z598 76),(R Z5284 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1563,Z6772,Z1563,Z1563⟩,⟨(R Z2501 u128 128),Z7615,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3860⟩,⟨⟨(R u71 Z749 71),(R Z5429 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6869,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z3033 57),(R Z7804 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4630 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1107 82),(R (R Z5645 u115 115) u124 124),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z2183 u98 98) u122 122),Z7103,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3458⟩,⟨⟨(R u65 Z428 65),(R (R Z5024 u107 107) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z6271,Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R Z7372 u98 98),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨Z652,(R (R Z5325 u90 90) u124 124),Z652,Z652⟩,⟨Z1595,Z6790,Z1595,Z1595⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7692 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3882⟩,⟨⟨(R u76 Z791 76),(R Z5486 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u117 Z1909 117),(R Z6893 u98 98),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 Z3209 126),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4415 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z5530 u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z6936 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3321⟩,⟨⟨(R u71 Z318 71),Z4929,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5692 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z7189,Z2248,Z2248⟩,Z3563⟩,⟨⟨Z519,(R Z5210 u100 100),Z519,Z519⟩,⟨(R Z1470 u30 30),Z6726,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2443,(R Z7461 u98 98),Z2443,Z2443⟩,Z3737⟩,⟨⟨Z693,(R (R Z5356 u90 90) u100 100),Z693,Z693⟩,⟨(R Z1655 u128 128),Z6833,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7738 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4482 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u115 115),(R Z5567 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2030,(R Z6994 u28 28),Z2030,Z2030⟩,Z3376⟩,⟨⟨(R u7 Z337 7),(R Z4957 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R (R Z5794 u107 107) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2321,(R Z7267 u98 98),Z2321,Z2321⟩,Z3606⟩,⟨⟨(R u76 Z586 76),(R Z5250 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1535 126),Z6751,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2479 u64 64),(R Z7592 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3821⟩,⟨⟨(R u7 Z720 7),(R (R Z5395 u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u50 50),Z6853,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7771 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4586,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5616,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z7064,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨(R u71 Z370 71),(R Z4992 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),Z5971,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2358 62),(R Z7322 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3649⟩,⟨⟨Z621,(R Z5296 u124 124),Z621,Z621⟩,⟨Z1580,Z6776,Z1580,Z1580⟩,⟨(R Z2506 u128 128),Z7631,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3864⟩,⟨⟨Z773,(R Z5441 u124 124),Z773,Z773⟩,⟨Z1823,Z6877,Z1823,Z1823⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7812 u98 98),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4294 u90 90) u115 115)⟩⟩,⟨⟨⟨Z247,Z4646,Z247,Z247⟩,⟨Z1116,(R Z5664 u100 100),Z1116,Z1116⟩,⟨(R (R Z2188 u98 98) u122 122),Z7124,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3472⟩,⟨⟨Z440,(R Z5034 u124 124),Z440,Z440⟩,⟨Z1376,Z6587,Z1376,Z1376⟩,⟨Z2403,Z7392,Z2403,Z2403⟩,Z3696⟩,⟨⟨Z657,(R (R Z5331 u90 90) u107 107),Z657,Z657⟩,⟨Z1603,Z6809,Z1603,Z1603⟩,⟨Z2842,Z7701,Z2842,Z2842⟩,Z3899⟩,⟨⟨(R u76 Z797 76),Z5493,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u38 Z1925 38),Z6897,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z3232 u64 64),(R Z4351 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4434 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 (R u82 Z909 82) 114),Z5544,(R u114 (R u82 Z909 82) 114),(R u114 (R u82 Z909 82) 114)⟩,⟨(R u7 Z1996 7),Z6942,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨(R u71 Z322 71),(R Z4939 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5754 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z7197,Z2256,Z2256⟩,Z3569⟩,⟨⟨(R u76 Z573 76),Z5225,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,Z6733,Z1476,Z1476⟩,⟨Z2451,Z7469,Z2451,Z2451⟩,Z3754⟩,⟨⟨Z700,(R (R Z5373 u90 90) u107 107),Z700,Z700⟩,⟨Z1659,(R Z6839 u28 28),Z1659,Z1659⟩,⟨(R u57 Z2940 57),(R (R Z7745 u28 28) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4495 u100 100) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R Z5580 u115 115),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R u38 Z2045 38),(R Z7009 u98 98),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3385⟩,⟨⟨(R u7 Z342 7),Z4966,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5801 u107 107),Z1235,Z1235⟩,⟨Z2332,Z7275,Z2332,Z2332⟩,Z3613⟩,⟨⟨(R u76 Z590 76),(R Z5268 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1546 126),Z6757,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2484,Z7601,Z2484,Z2484⟩,Z3825⟩,⟨⟨(R u71 Z733 71),(R Z5402 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R Z6858 u98 98),Z1773,Z1773⟩,⟨(R u57 Z3019 57),Z7787,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4602 u107 107) u115 115),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5624 u107 107),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z2151,(R Z7074 u98 98),Z2151,Z2151⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R Z5000 u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z6043,Z1341,Z1341⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7352,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3656⟩,⟨⟨Z632,(R Z5312 u124 124),Z632,Z632⟩,⟨Z1585,Z6782,Z1585,Z1585⟩,⟨Z2632,(R Z7649 u28 28),Z2632,Z2632⟩,Z3874⟩,⟨⟨(R Z780 u12 12),(R Z5447 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7823,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨Z294,(R Z4667 u124 124),Z294,Z294⟩,⟨(R u7 Z1132 7),(R Z5671 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,(R Z7145 u98 98),Z2200,Z2200⟩,Z3501⟩,⟨⟨(R Z462 u12 12),Z5041,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,Z6641,Z1386,Z1386⟩,⟨Z2412,Z7420,Z2412,Z2412⟩,Z3712⟩,⟨⟨(R Z676 u30 30),(R (R Z5338 u90 90) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1614,Z6813,Z1614,Z1614⟩,⟨(R Z2851 u53 53),(R Z7709 u98 98),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z5509 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1937 38),(R Z6909 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3254,(R Z4374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4391,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5519 u124 124),Z811,Z811⟩,⟨(R u38 Z1948 38),(R Z6924 u98 98),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z302 7),(R (R Z4704 u115 115) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R (R Z5679 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z7154,Z2212,Z2212⟩,Z3519⟩,⟨⟨(R u76 Z481 76),(R (R Z5196 u90 90) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1392,Z6716,Z1392,Z1392⟩,⟨Z2426,Z7440,Z2426,Z2426⟩,Z3719⟩,⟨⟨Z681,(R Z5344 u90 90),Z681,Z681⟩,⟨Z1635,Z6822,Z1635,Z1635⟩,⟨(R u120 Z2860 120),Z7727,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4451 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z924 20),(R (R Z5554 u107 107) u115 115),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2013 71),Z6967,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨(R u71 Z330 71),(R Z4945 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),(R Z5769 u115 115),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2295,Z7223,Z2295,Z2295⟩,Z3579⟩,⟨⟨(R u76 Z578 76),(R Z5235 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1490,Z6741,Z1490,Z1490⟩,⟨Z2461,Z7483,Z2461,Z2461⟩,Z3760⟩,⟨⟨Z705,(R (R Z5382 u90 90) u107 107),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z6845 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2946 57),(R Z7753 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4562,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1049 u53 53),(R Z5591 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,Z7031,Z2083,Z2083⟩,Z3413⟩,⟨⟨(R u71 Z363 71),Z4972,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5821 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u125 125),(R Z7297 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3619⟩,⟨⟨(R u76 Z595 76),(R Z5278 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1557,Z6764,Z1557,Z1557⟩,⟨Z2493,(R Z7609 u98 98),Z2493,Z2493⟩,Z3854⟩,⟨⟨(R u71 Z745 71),(R Z5422 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z6865,Z1791,Z1791⟩,⟨(R u57 Z3030 57),(R Z7800 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4616 u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1103 82),(R Z5633 u115 115),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2163,(R Z7097 u28 28),Z2163,Z2163⟩,Z3454⟩,⟨⟨(R u65 Z422 65),Z5020,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z6087,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2384 126),Z7366,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3674⟩,⟨⟨Z649,(R Z5319 u90 90),Z649,Z649⟩,⟨Z1591,Z6787,Z1591,Z1591⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7688 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3879⟩,⟨⟨Z787,(R (R Z5476 u107 107) u115 115),Z787,Z787⟩,⟨(R Z1843 u52 52),Z6890,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u62 Z3188 62),Z7843,(R u62 Z3188 62),(R u62 Z3188 62)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4396,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5524 u100 100),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1984 7),Z6928,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318⟩,⟨⟨(R u7 Z315 7),Z4923,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5686 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,Z7167,Z2244,Z2244⟩,Z3531⟩,⟨⟨(R Z514 u12 12),(R Z5201 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,(R Z6723 u98 98),Z1447,Z1447⟩,⟨Z2431,(R Z7448 u28 28),Z2431,Z2431⟩,Z3729⟩,⟨⟨Z686,(R Z5351 u90 90),Z686,Z686⟩,⟨Z1646,Z6830,Z1646,Z1646⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7735 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4473 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5561 u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u71 Z2021 71),Z6988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨Z334,Z4952,Z334,Z334⟩,⟨(R u120 Z1212 120),(R Z5788 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2318,(R (R Z7249 u28 28) u98 98),Z2318,Z2318⟩,Z3594⟩,⟨⟨(R u76 Z582 76),Z5246,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1498 u125 125),Z6747,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2475 u64 64),(R (R Z7589 u28 28) u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3784⟩,⟨⟨(R u7 Z714 7),(R (R Z5389 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,Z6850,Z1714,Z1714⟩,⟨(R u121 Z2957 121),(R Z7763 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4582 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),Z5610,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2115 121),(R Z7060 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨(R u71 Z367 71),(R Z4982 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z5845 u115 115) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z7302,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3644⟩,⟨⟨Z599,Z5285,Z599,Z599⟩,⟨Z1566,Z6773,Z1566,Z1566⟩,⟨(R Z2503 u128 128),Z7619,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3861⟩,⟨⟨(R u71 Z751 71),Z5430,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6873,Z1819,Z1819⟩,⟨(R u57 Z3034 57),(R Z7808 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4631 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1108 82),(R Z5646 u115 115),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2185 u122 122),Z7104,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3469⟩,⟨⟨(R u65 Z430 65),(R (R Z5027 u107 107) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z6409 u28 28),Z1373,Z1373⟩,⟨(R Z2396 u102 102),(R Z7374 u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3691⟩,⟨⟨Z653,(R Z5327 u90 90),Z653,Z653⟩,⟨Z1597,Z6792,Z1597,Z1597⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7693 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3883⟩,⟨⟨Z794,Z5487,Z794,Z794⟩,⟨(R u117 Z1911 117),Z6894,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z4339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5531 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z6938 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3322⟩,⟨⟨(R u71 Z319 71),(R Z4935 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z7191,Z2250,Z2250⟩,Z3564⟩,⟨⟨(R u76 Z522 76),Z5214,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1471 u30 30),Z6727,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2448 u107 107),(R Z7463 u98 98),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3738⟩,⟨⟨Z695,(R (R (R Z5358 u90 90) u100 100) u115 115),Z695,Z695⟩,⟨(R Z1656 u128 128),Z6834,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2936 57),(R (R Z7741 u28 28) u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4484 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R Z5570 u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z2031 38),(R Z6997 u28 28),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3378⟩,⟨⟨(R u7 Z339 7),Z4959,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1224 120),(R Z5795 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2323,(R Z7269 u98 98),Z2323,Z2323⟩,Z3609⟩,⟨⟨(R u76 Z587 76),(R Z5251 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1536 126),Z6753,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2480 u64 64),(R Z7593 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3822⟩,⟨⟨(R u7 Z722 7),(R Z5396 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z6855,Z1765,Z1765⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7772 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5617 u107 107),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z7067,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨Z386,(R (R Z4993 u100 100) u107 107),Z386,Z386⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),Z6001,(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R u62 Z2360 62),Z7325,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3651⟩,⟨⟨Z625,Z5297,Z625,Z625⟩,⟨Z1581,Z6778,Z1581,Z1581⟩,⟨(R u57 Z2522 57),(R Z7633 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3866⟩,⟨⟨Z774,(R Z5444 u100 100),Z774,Z774⟩,⟨Z1825,Z6878,Z1825,Z1825⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7814 u98 98),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4295 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4654 u115 115),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u82 Z1119 82),(R Z5665 u100 100),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2194,(R (R Z7129 u28 28) u98 98),Z2194,Z2194⟩,Z3473⟩,⟨⟨Z459,Z5035,Z459,Z459⟩,⟨Z1377,(R Z6609 u98 98),Z1377,Z1377⟩,⟨Z2404,(R Z7413 u28 28),Z2404,Z2404⟩,Z3707⟩,⟨⟨Z663,(R Z5332 u90 90),Z663,Z663⟩,⟨Z1604,(R Z6810 u98 98),Z1604,Z1604⟩,⟨Z2843,(R Z7705 u98 98),Z2843,Z2843⟩,Z3919⟩,⟨⟨Z798,(R (R Z5501 u115 115) u124 124),Z798,Z798⟩,⟨(R u38 Z1928 38),Z6898,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3233 u64 64),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4435 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R Z5549 u124 124),(R (R (R u82 Z911 82) u84 84) u90 90),(R (R (R u82 Z911 82) u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6945,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3333⟩,⟨⟨(R u71 Z325 71),(R (R Z4940 u90 90) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5756 u107 107) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z7198,Z2259,Z2259⟩,Z3570⟩,⟨⟨(R u76 Z574 76),(R Z5226 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1478,Z6735,Z1478,Z1478⟩,⟨(R Z2452 u107 107),Z7470,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3756⟩,⟨⟨Z701,(R Z5375 u90 90),Z701,Z701⟩,⟨(R u1 Z1663 1),(R (R Z6840 u28 28) u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2941 57),(R (R Z7747 u28 28) u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4506 u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5586 u124 124),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R Z7011 u98 98),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3386⟩,⟨⟨(R u7 Z343 7),(R Z4967 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,Z7277,Z2334,Z2334⟩,Z3614⟩,⟨⟨(R u76 Z591 76),Z5269,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1547 u90 90),Z6759,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2485,Z7602,Z2485,Z2485⟩,Z3830⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1782,(R Z6859 u98 98),Z1782,Z1782⟩,⟨(R u57 Z3020 57),Z7791,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4603 u107 107) u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5625,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2157,Z7075,Z2157,Z2157⟩,Z3447⟩,⟨⟨(R u1 Z398 1),(R Z5001 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z6051,Z1355,Z1355⟩,⟨(R u62 Z2367 62),(R Z7353 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3661⟩,⟨⟨Z635,(R Z5313 u90 90),Z635,Z635⟩,⟨Z1586,(R Z6783 u28 28),Z1586,Z1586⟩,⟨(R Z2634 u52 52),Z7656,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3875⟩,⟨⟨(R Z781 u12 12),(R (R Z5452 u100 100) u124 124),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1833,Z6885,Z1833,Z1833⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7824,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4668 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,(R Z7147 u98 98),Z2202,Z2202⟩,Z3503⟩,⟨⟨(R u76 Z467 76),(R (R Z5049 u115 115) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,Z6699,Z1388,Z1388⟩,⟨Z2413,Z7430,Z2413,Z2413⟩,Z3713⟩,⟨⟨(R Z677 u30 30),(R Z5339 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6814,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7713,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3947⟩,⟨⟨(R u76 Z802 76),Z5511,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u38 Z1940 38),Z6910,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3255,Z4383⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28474 ok28474)
