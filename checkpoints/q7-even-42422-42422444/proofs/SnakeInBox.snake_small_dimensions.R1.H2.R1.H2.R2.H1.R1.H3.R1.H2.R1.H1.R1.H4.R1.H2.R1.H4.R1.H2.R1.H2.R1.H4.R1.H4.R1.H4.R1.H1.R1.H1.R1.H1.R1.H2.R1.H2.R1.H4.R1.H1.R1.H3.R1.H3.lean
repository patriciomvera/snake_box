import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s22230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026930675263766600) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 9150611986836148224064) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 828755800259641370) (lf 44535120453701) (lf 44535120453701)) (lf 7986798647)) (node (node (lf 1663115) (lf 1026906483658653724) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 134703462531080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 999907981276201030) (lf 16040714439) (lf 16040714439)) (lf 3178785)) (node (node (lf 10403111059) (lf 981894675969933352) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 1071947978161569800) (lf 97318457409680) (lf 97318457409680)) (lf 52232909840411) (lf 3359083)) (node (node (lf 1946378253) (lf 1008918473160097844) (lf 1946378253) (lf 1946378253)) (node (lf 175926223028272) (lf 5903633724897170210836) (lf 175926223028272) (lf 175926223028272)) (lf 1099004218327990436) (lf 105562176487464))) (node (node (node (lf 1597573) (lf 1008926172627337306) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9150593976835685220424) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 7674638256163890004000) (lf 58829979623499) (lf 58829979623499)) (lf 2105593)) (node (node (lf 253969) (lf 9150449837458353291292) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 675621309442588680) (lf 97318390292621) (lf 97318390292621)) (lf 1008921229322158224) (lf 3375405)) (node (node (lf 702645114753925252) (lf 1117012562409111592) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11437512784544503578646) (lf 891820483057057800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 696397) (lf 3383707)) (node (node (lf 1302559) (lf 136347495776308) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 6493974571253223391252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 843877) (lf 136348770959400))) (node (node (node (lf 4630585349) (lf 1117018061242564708) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 9150621000632472748108) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 7674611236765148987428) (lf 44535388872717) (lf 44535388872717)) (lf 3178761)) (node (node (lf 1302663) (lf 8265123215508996046876) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 738672804676943880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1827027) (lf 3359035)) (node (node (lf 18143619768341) (lf 7527172396562072010796) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184537) (lf 7231790286609372577804) (lf 136902151184537) (lf 136902151184537)) (lf 1827035) (lf 900803497686532120)) (node (node (lf 12819095707) (lf 1008906379203444790) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 7674737328758622568468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8120770601) (lf 116557561364532))) (node (node (node (lf 1630343) (lf 1035911484024504344) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 8486511200076538052698) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 8781541983078813581350) (lf 6376005711) (lf 6376005711)) (lf 3293455)) (node (node (lf 5436088337) (lf 125351036878888) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 747685501624123400) (lf 11745452199) (lf 11745452199)) (lf 1843353) (lf 3211591)) (node (node (lf 50031738740763) (lf 9150620983040286703660) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 6051252709085342334988) (lf 35738356244535) (lf 35738356244535)) (lf 17248821409) (lf 900805696709787676)) (node (node (lf 106113677910173) (lf 1117012562409111610) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 8191246163922941165590) (lf 125907840311429) (lf 125907840311429)) (lf 7449747505) (lf 119856096297018)))) (node (node (node (node (lf 548871) (lf 1117002667811340360) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 8265060189303468556360) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 936849887898239002) (lf 44535120453641) (lf 44535120453641)) (lf 2105581)) (node (node (lf 80999653353768227677749252) (lf 9150359765465805717532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 666609712007053320) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465225) (lf 7674737351848366751806) (lf 5436465225) (lf 5436465225)) (lf 3195173)) (node (node (lf 14161240211) (lf 1117002666804314152) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 101166881308680) (lf 3959857203) (lf 3959857203)) (lf 122060489244874) (lf 3539307)) (node (node (lf 86322065875085) (lf 1026937269984591924) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421857) (lf 7305586274501646270484) (lf 106115691421857) (lf 106115691421857)) (lf 7449927751) (lf 112159514787880))) (node (node (node (lf 1597575) (lf 119856096428122) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 9150620998433449492552) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 7305793446681575456800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018049)) (node (node (lf 385055) (lf 8265042150715703230492) (lf 385055) (lf 385055)) (node (lf 103915728511141) (lf 747678904554258440) (lf 103915728511141) (lf 103915728511141)) (lf 14295916739) (lf 3522861)) (node (node (lf 954848892909928580) (lf 1117015860944044072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 999907975236206600) (lf 105015777091735) (lf 105015777091735)) (lf 12913153249393756454942) (lf 136348770959367)) (node (node (lf 6375612447) (lf 8265006136212335362102) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 7453205263087864905748) (lf 4765294659) (lf 4765294659)) (lf 8121016393) (lf 900814492802809900))) (node (node (node (lf 11074117765) (lf 1117019160754192486) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 8486484175180238897236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 7453277329477995986980) (lf 130305886871749) (lf 130305886871749)) (lf 3293449)) (node (node (lf 1695903) (lf 9150593952646429409308) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 855766396733407240) (lf 4228259887) (lf 4228259887)) (lf 1826967) (lf 3522875)) (node (node (lf 1261021641035644936) (lf 9150503889449974857772) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1116998273120780440) (lf 8191020978444014092300) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1826975) (lf 1008889888475185176)) (node (node (lf 14966841503) (lf 954873077803057210) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 7010456384819777716246) (lf 46734412161093) (lf 46734412161093)) (lf 1630361895557480490) (lf 126452897726516))) (node (node (node (lf 79791760533807327459983364) (lf 7822320290746845429784) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670245) (lf 9150621008329054142554) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 7305703380186586021930) (lf 7449731147) (lf 7449731147)) (lf 3162391)) (node (node (lf 14026940557) (lf 900819985864507432) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 891800691847462920) (lf 16040452263) (lf 16040452263)) (lf 15101239497) (lf 3342663)) (node (node (lf 120407194837147) (lf 123151745237044) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 7305631306099873546252) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15504023779) (lf 1008892087766876188)) (node (node (lf 88521223381137) (lf 1117019159478976570) (lf 88521223381137) (lf 88521223381137)) (node (lf 8412670170696942895236) (lf 6493974574551758274586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811059) (lf 9329000506)))) (node (node (node (node (lf 286739) (lf 1035940073810214988) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8265096218100487585864) (lf 11476967587) (lf 11476967587)) (node (lf 4899512329) (lf 7674737332057157451802) (lf 4899512329) (lf 4899512329)) (lf 140753864851644)) (node (node (lf 95118293082253) (lf 1116978477548339228) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 738667307118723080) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 8191291226307494019142) (lf 123709085573325) (lf 123709085573325)) (lf 3260711)) (node (node (lf 46731190542357) (lf 981901273039798312) (lf 46731190542357) (lf 46731190542357)) (node (lf 100067571941522) (lf 104465953177608) (lf 100067571941522) (lf 100067571941522)) (lf 999919527894007962) (lf 3252619)) (node (node (lf 103914654638229) (lf 1008926169741606964) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197744801) (lf 6272586620770541846548) (lf 141300197744801) (lf 141300197744801)) (lf 131407143526599) (lf 123154362794024))) (node (node (node (lf 1335443) (lf 1035951066443415563) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 8412670172889455689804) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 6272640672762163413028) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195139)) (node (node (lf 1187979) (lf 8043699236229295472668) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 855765297221763080) (lf 130304007577741) (lf 130304007577741)) (lf 1728659) (lf 3391797)) (node (node (lf 10256524826167014998022) (lf 954857684640104492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 100617327796375) (lf 5682263784414951669772) (lf 100617327796375) (lf 100617327796375)) (lf 123710025195727) (lf 83572212170776)) (node (node (lf 4228112407) (lf 8265042165009354391606) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 6272640663966070390804) (lf 13624713411) (lf 13624713411)) (lf 827465) (lf 1026915282369413164))) (node (node (node (lf 13221798021) (lf 83566776352792) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 8486511196778003169364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323533) (lf 8781415882289246978086) (lf 130306155323533) (lf 130306155323533)) (lf 3244301)) (node (node (lf 1140957193) (lf 94561892663336) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 936831191234035720) (lf 7449468971) (lf 7449468971)) (lf 14966907031) (lf 3350935)) (node (node (lf 12416393367) (lf 8486457131592242069548) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814629402) (lf 6051225687487578062860) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6510223393) (lf 85771235426332)) (node (node (lf 35736342732825) (lf 954875276826345530) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 7305631311597431685142) (lf 125907840311491) (lf 125907840311491)) (lf 130307430383788) (lf 900819990092513334))) (node (node (node (lf 1138699) (lf 9150593950447406153752) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 9150621011627589025888) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8781541985277836836906) (lf 14027448523) (lf 14027448523)) (lf 3293463)) (node (node (lf 936845490254913676) (lf 1035927976698888232) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3288703017) (lf 792723697592205320) (lf 3288703017) (lf 3288703017)) (lf 16711852185) (lf 3293515)) (node (node (lf 8043492070650799079562) (lf 1008911876090232884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575607) (lf 6272640659568023879692) (lf 12953575607) (lf 12953575607)) (lf 15504007331) (lf 85771235967004)) (node (node (lf 123705863938193) (lf 8265060184905422045248) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736542807803314182) (lf 7674566195271317061658) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1859763) (lf 1026926277217255488)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8412697192288196706376) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 7305658338692754096160) (lf 14027399367) (lf 14027399367)) (lf 17181819070)) (node (node (lf 112711552966797) (lf 1116978477548388380) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 101164465094664) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1008921229322191048) (lf 3162411)) (node (node (lf 86321931657363) (lf 116555346772008) (lf 86321931657363) (lf 86321931657363)) (node (lf 169328347742228) (lf 122058139484168) (lf 169328347742228) (lf 169328347742228)) (lf 745501) (lf 3539321)) (node (node (lf 846764701413228692) (lf 123152416636980) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288670369) (lf 7674539170375017906196) (lf 106115288670369) (lf 106115288670369)) (lf 130857387704518) (lf 126450682626059))) (node (node (node (lf 1089541) (lf 1117015862219309152) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 9150566957436944203852) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 7674593222366639472676) (lf 1679437) (lf 1679437)) (lf 3482023)) (node (node (lf 1695889) (lf 8265096193911231774748) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 936830091722391560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916741) (lf 3522869)) (node (node (lf 12282159251) (lf 954857684640153644) (lf 12282159251) (lf 12282159251)) (node (lf 855785096552431766) (lf 6272559594774731063308) (lf 855785096552431766) (lf 855785096552431766)) (lf 1843423) (lf 83572212318232)) (node (node (lf 10805829783) (lf 8265060179407863906358) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 909828289731313684) (lf 14161600707) (lf 14161600707)) (lf 6778593321) (lf 105562444922932))) (node (node (node (lf 319495) (lf 1026904284635398168) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 9150611997831264501844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027648652) (lf 936849888703545382) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3162383)) (node (node (lf 2214731785) (lf 112155286732840) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 101165404733448) (lf 11879702699) (lf 11879702699)) (lf 2040021) (lf 3506497)) (node (node (lf 828750302635278484) (lf 8412724198492798189612) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559197) (lf 828747003226963980) (lf 12953559197) (lf 12953559197)) (lf 15101321377) (lf 819740903416971292)) (node (node (lf 87045020344130017658339344) (lf 1008922871206674490) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 936849887629803542) (lf 117111478853765) (lf 117111478853765)) (lf 16040911023) (lf 100064887128118))) (node (node (node (lf 614411) (lf 85765799608348) (lf 614411) (lf 614411)) (node (lf 58827831861283) (lf 1117019159479009382) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 891820490707484740) (lf 13893198023) (lf 13893198023)) (lf 3195163)) (node (node (lf 1812127763) (lf 954868679756480552) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 792724797103849480) (lf 106114751783085) (lf 106114751783085)) (lf 16711753881) (lf 3342687)) (node (node (lf 1286173) (lf 1026930672914726964) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 882806691430170636) (lf 12819292319) (lf 12819292319)) (lf 1603336999258325028) (lf 9328558120)) (node (node (lf 123708011454609) (lf 9150539929242110165056) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503777987) (lf 7305649328194964455450) (lf 15503777987) (lf 15503777987)) (lf 2007269) (lf 918844284206678088))))) (node (node (node (node (node (lf 155653) (lf 1026930675532202056) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 9150620994035402981440) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899528773) (lf 7305676349792728727578) (lf 4899528773) (lf 4899528773)) (lf 2039929)) (node (node (lf 1155085) (lf 1035913683047612444) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 1103463281961631756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 936859785516154954) (lf 16040845519) (lf 16040845519)) (lf 3211553)) (node (node (lf 12013723795) (lf 1008916274136809512) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 792726996127137800) (lf 105564995960976) (lf 105564995960976)) (lf 122610245066955) (lf 3391851)) (node (node (lf 18143888187405) (lf 1117004865827602484) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 6124994653782087483412) (lf 175926223028256) (lf 175926223028256)) (lf 9003074083391570215076) (lf 105562444922920))) (node (node (node (lf 1138823) (lf 1026940570868416602) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 8486529204579442917448) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 8781442900588476366880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105569)) (node (node (lf 385041) (lf 7527172387765978988572) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 693635708220506120) (lf 95119232770189) (lf 95119232770189)) (lf 1008921229187940496) (lf 3391789)) (node (node (lf 7822122132367603810436) (lf 1026943867054456872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091763) (lf 936856480001851400) (lf 105015777091763) (lf 105015777091763)) (lf 696349) (lf 9060024331)) (node (node (lf 2214846491) (lf 954863182198292534) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 828750302298767380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 991335) (lf 94567328546860))) (node (node (node (lf 1409392645) (lf 126450951569419) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 1117004865827848268) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 828759099465662500) (lf 114912724082885) (lf 114912724082885)) (lf 3211529)) (node (node (lf 1433735) (lf 9150566931048665137180) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 747680004065902600) (lf 1433647) (lf 1433647)) (lf 1728711) (lf 3391803)) (node (node (lf 13745439023113) (lf 9150485875051465343020) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897432) (lf 7305577262904345001996) (lf 105565532897432) (lf 105565532897432)) (lf 14967070879) (lf 954846692946640920)) (node (node (lf 14966579355) (lf 9150620988537844842550) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8191246162823429537812) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 119856096297012))) (node (node (node (lf 22541666230281) (lf 1116976278525132824) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670247) (lf 1008926170412744794) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 8781559997477323096102) (lf 7449747535) (lf 7449747535)) (lf 3326223)) (node (node (lf 5436219409) (lf 126450682724392) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 792721498568917000) (lf 12819226795) (lf 12819226795)) (lf 2040009) (lf 3227975)) (node (node (lf 85231410240267290920763402) (lf 954863182198259764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 6272613637970259607564) (lf 35738356244527) (lf 35738356244527)) (lf 1153045214564843680) (lf 954848891969896476)) (node (node (lf 123705863954589) (lf 1026943867054456890) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 6051252716781923729434) (lf 125908377182341) (lf 125908377182341)) (lf 663601) (lf 123154631229498)))) (node (node (node (node (lf 155659) (lf 1117002668079775816) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8412634141893413404744) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 8191210137324945391642) (lf 4899528713) (lf 4899528713)) (lf 2105533)) (node (node (lf 81000833945388945089052676) (lf 954848888547082268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95668988559498) (lf 675616911396012040) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448841) (lf 7674737355146901635140) (lf 5436448841) (lf 5436448841)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 954875276826345512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 855780690384781320) (lf 3959873587) (lf 3959873587)) (lf 122060489244826) (lf 3285391)) (node (node (lf 103914386186389) (lf 1035944469373550644) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691389105) (lf 5903651739295679725588) (lf 106115691389105) (lf 106115691389105)) (lf 7449927719) (lf 116557292929064))) (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1117002666804592712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 7453376406470775062560) (lf 120410416455883) (lf 120410416455883)) (lf 17248821441)) (node (node (lf 647199) (lf 8412616103305648078876) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 765693303332175880) (lf 97318390243469) (lf 97318390243469)) (lf 14295916691) (lf 3244337)) (node (node (lf 954848893111279748) (lf 1035953265466703912) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107859607) (lf 1071965570347876360) (lf 101717107859607) (lf 101717107859607)) (lf 1576312652513787934) (lf 702645113813434392)) (node (node (lf 2080595991) (lf 7527172402059630149686) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7674566191972782178324) (lf 5033730115) (lf 5033730115)) (lf 8121016361) (lf 954857688331354156))) (node (node (node (lf 13221601413) (lf 136348770959466) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 981901274113589332) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 936849888569327652) (lf 112713566560397) (lf 112713566560397)) (lf 3326217)) (node (node (lf 1695919) (lf 9150611967044938924060) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 882787994900283400) (lf 7449485359) (lf 7449485359)) (lf 1630359) (lf 3244351)) (node (node (lf 10268893333) (lf 8043735273822407524396) (lf 10268893333) (lf 10268893333)) (node (lf 136352328261784) (lf 8781316788803793485836) (lf 136352328261784) (lf 136352328261784)) (lf 1843297) (lf 1026904286984699928)) (node (node (lf 8191210140627843104918) (lf 1008916274136809530) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853827) (lf 7305604289999667413014) (lf 117111478853827) (lf 117111478853827)) (lf 15906676941) (lf 126450682724363))) (node (node (node (lf 79791760605864921497911300) (lf 9150503878454858579992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 1117012562409242714) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 7453277332776530870314) (lf 6375989319) (lf 6375989319)) (lf 3211543)) (node (node (lf 11879587985) (lf 918834384642424872) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 936836688792256520) (lf 16040583343) (lf 16040583343)) (lf 16711950549) (lf 3162443)) (node (node (lf 120407060603027) (lf 136347495383092) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 7674566187574735667212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789635) (lf 1026906486276390940)) (node (node (lf 106113677893785) (lf 7527172407557188288576) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 828750302701420570) (lf 1630279) (lf 1630279)) (lf 2007251) (lf 136348770959418)))) (node (node (node (node (lf 548883) (lf 1117004867103031372) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8412670170690432434248) (lf 12013838499) (lf 12013838499)) (node (lf 5436416009) (lf 7305649331493499338784) (lf 5436416009) (lf 5436416009)) (lf 17248936127)) (node (node (lf 112711552868493) (lf 954848888547131420) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 747674506507681800) (lf 24741897609229) (lf 24741897609229)) (lf 123709085573321) (lf 3309863)) (node (node (lf 46732801155093) (lf 1008922871206674472) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856932) (lf 107764488110088) (lf 169328347856932) (lf 169328347856932)) (lf 794715) (lf 3408249)) (node (node (lf 103914654638221) (lf 1117012562409111604) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 828747003763834900) (lf 106115557171377) (lf 106115557171377)) (lf 131407143526567) (lf 123154631229480))) (node (node (node (lf 1597587) (lf 1035951068926492768) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 954875278302806092) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 6494001601647080685604) (lf 981897982156300426) (lf 981897982156300426)) (lf 3252619)) (node (node (lf 1187975) (lf 8265060165114212745244) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 882786895388639240) (lf 103915460010125) (lf 103915460010125)) (lf 14698569923) (lf 3424565)) (node (node (lf 10256632915856673923078) (lf 1008900880973856812) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642742935) (lf 5903624713299868942348) (lf 105015642742935) (lf 105015642742935)) (lf 15101321435) (lf 774702708119928856)) (node (node (lf 6375596055) (lf 8412616117599299239990) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 6494001592850987663380) (lf 14161584323) (lf 14161584323)) (lf 827433) (lf 1035922479140667403))) (node (node (node (lf 1105927) (lf 900803493189976088) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1008922871877861460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 828759099599880230) (lf 130305886822541) (lf 130305886822541)) (lf 3260685)) (node (node (lf 2214731789) (lf 954857684640038952) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 999881586956746760) (lf 4228243495) (lf 4228243495)) (lf 122059885166742) (lf 3375425)) (node (node (lf 101715631349909) (lf 9150539918246993887276) (lf 101715631349909) (lf 101715631349909)) (node (lf 1414164371814563866) (lf 6125012663782550487052) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1585320401457250336) (lf 774704907143184412)) (node (node (lf 53328528777241) (lf 1008918473160097850) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 6272631657866327261206) (lf 125908377182403) (lf 125908377182403)) (lf 1957999) (lf 954863185889493046))) (node (node (node (lf 106507) (lf 9150611964845915668504) (lf 106507) (lf 106507)) (node (lf 58826892337187) (lf 1117015860944126048) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448519) (lf 936849889374634032) (lf 14027448519) (lf 14027448519)) (lf 3326231)) (node (node (lf 1204243) (lf 109955995090984) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 101166075904008) (lf 4362477613) (lf 4362477613)) (lf 16711950537) (lf 3342667)) (node (node (lf 981871590655615114) (lf 918844280247222324) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953575599) (lf 7305658327697637818380) (lf 12953575599) (lf 12953575599)) (lf 1035953273856082082) (lf 1116978478823964700)) (node (node (lf 123708011454621) (lf 8043735284817523802176) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106405347334) (lf 6125057707475405668378) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1728691) (lf 1035933476472012864)))) (node (node (node (node (lf 1138821) (lf 1035944471588290644) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 8486484168583169130568) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 7674593220167616217120) (lf 14027399365) (lf 14027399365)) (lf 17181687998)) (node (node (lf 6346382602072256233604) (lf 7822284264148849655836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 855760899175186440) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8265082710607389065360) (lf 3195179)) (node (node (lf 117108525670547) (lf 1117009263874179112) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 891817184522125320) (lf 1499191) (lf 1499191)) (lf 794709) (lf 3187075)) (node (node (lf 846764701413228684) (lf 1117015860944044084) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695665) (lf 6051252713483388846100) (lf 141300197695665) (lf 141300197695665)) (lf 127008761233574) (lf 126453166161960))) (node (node (node (lf 872488965) (lf 1035953267681312868) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8412724216084984234060) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 6494019616045590200356) (lf 44535388921925) (lf 44535388921925)) (lf 3514795)) (node (node (lf 1302667) (lf 8412670146501176623132) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 999880487445102600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14295916693) (lf 3359031)) (node (node (lf 12282224791) (lf 1008900880973905964) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 6493920523659648335884) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101321423) (lf 864774700399067160)) (node (node (lf 12819112095) (lf 8265096208204882935862) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 936849887495585812) (lf 15235342531) (lf 15235342531)) (lf 991305) (lf 109960223064116))) (node (node (node (lf 581639) (lf 1035911484024356888) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 9150621005030519259220) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 7305793449980110340134) (lf 1695823) (lf 1695823)) (lf 3211535)) (node (node (lf 3288473609) (lf 116553870114856) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 855768595756695560) (lf 11879702695) (lf 11879702695)) (lf 1745049) (lf 3522881)) (node (node (lf 1269787) (lf 8486511174787770613804) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 7010456379322219577356) (lf 12684992669) (lf 12684992669)) (lf 123710025113761) (lf 85771235573788)) (node (node (lf 87046200935750735069642768) (lf 1026937269984591930) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 8191210135125922136086) (lf 125907571875973) (lf 125907571875973)) (lf 131407076245678) (lf 1116992772475125814))) (node (node (node (lf 1155211) (lf 918820090991149084) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 134700106678280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 909834889216999492) (lf 14966972619) (lf 14966972619)) (lf 3244315)) (node (node (lf 10403094675) (lf 1008911876090232872) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 101166210138120) (lf 106114751766673) (lf 106114751766673)) (lf 1117015867118911640) (lf 3490145)) (node (node (lf 18143888236565) (lf 109958276907060) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 909828289194442764) (lf 864796144030826654) (lf 864796144030826654)) (lf 125909316706469) (lf 100064618266664)) (node (node (lf 7084274890716363292816) (lf 8412724209487914467392) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15503843527) (lf 6272640667264605274138) (lf 15503843527) (lf 15503843527)) (lf 2007253) (lf 954873081225707592))))) (node (node (node (node (node (lf 286725) (lf 1035937874518523976) (lf 286725) (lf 286725)) (node (lf 8265006124671490523280) (lf 7822338331533634011208) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 40136939708425) (lf 7305703371390492999706) (lf 40136939708425) (lf 40136939708425)) (lf 25233924214)) (node (node (lf 42333143932933) (lf 7822194192156302082076) (lf 42333143932933) (lf 42333143932933)) (node (lf 783720904639398026) (lf 1103490770692259866) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 999913478834339920) (lf 1712209) (lf 1712209)) (lf 3244321)) (node (node (lf 14161207443) (lf 1026930672914726952) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 855777391849848840) (lf 105564995944592) (lf 105564995944592)) (lf 122610245001371) (lf 3441003)) (node (node (lf 88521223397525) (lf 981901273039798324) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 6493929535256949604372) (lf 175926222913568) (lf 175926222913568)) (lf 1099008066820014244) (lf 109960223064104))) (node (node (node (lf 1204359) (lf 1026940571136852058) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1026930673317609544) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 891813892027105312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105537)) (node (node (lf 647185) (lf 7822320292945868685340) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 720657306387382280) (lf 103915460059277) (lf 103915460059277)) (lf 1745107) (lf 3440941)) (node (node (lf 954848893111279762) (lf 1035951066443415592) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 101717107957927) (lf 999906875724562440) (lf 101717107957927) (lf 101717107957927)) (lf 630813) (lf 112159246352395)) (node (node (lf 2214846487) (lf 1008906378532044854) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 7010483405318030360596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 843849) (lf 94567328596012))) (node (node (node (lf 4630618117) (lf 1117019160485757030) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 8265123246295321624660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323595) (lf 7010555471708161441828) (lf 130306155323595) (lf 130306155323595)) (lf 3227913)) (node (node (lf 1695879) (lf 8412724189696705167388) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 792716001010696200) (lf 3288719403) (lf 3288719403)) (lf 1728663) (lf 3440955)) (node (node (lf 18143619768329) (lf 7822338316140471222316) (lf 18143619768329) (lf 18143619768329)) (node (lf 136352328261814) (lf 7453151215494289850380) (lf 136352328261814) (lf 136352328261814)) (lf 14967070927) (lf 954846693215076376)) (node (node (lf 12819095703) (lf 954868679756480570) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181763) (lf 5903651740395191353366) (lf 42336097181763) (lf 42336097181763)) (lf 1630363545429098538) (lf 123154631229492))) (node (node (node (lf 40134926082057) (lf 7822284261949826400280) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782921) (lf 9150593986731289870426) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 828759099868315690) (lf 5302214727) (lf 5302214727)) (lf 3195157)) (node (node (lf 10805715085) (lf 7113965608) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 101165807435784) (lf 16040452267) (lf 16040452267)) (lf 1646745) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 1008906378532012084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 6493974566855176880140) (lf 35738356244511) (lf 35738356244511)) (lf 7181475939) (lf 954848892238331932)) (node (node (lf 123705863954585) (lf 1117015860944044090) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 6125039693076896153626) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 202317522141232) (lf 125353654517818)))) (node (node (node (node (lf 286731) (lf 981896878281670732) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 9150503904843137646664) (lf 2886000675) (lf 2886000675)) (node (lf 5436416069) (lf 7305793443383040573466) (lf 5436416069) (lf 5436416069)) (lf 2007229)) (node (node (lf 81000834017446539126980612) (lf 981870486713958428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 693631310173929480) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 8191246189211708604484) (lf 6510223437) (lf 6510223437)) (lf 3211559)) (node (node (lf 1220629) (lf 1008918473160097832) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 891809487940616200) (lf 12282388643) (lf 12282388643)) (lf 122060489179290) (lf 3457393)) (node (node (lf 103914386186381) (lf 116555346772020) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389089) (lf 6051225691885624573972) (lf 106115691389089) (lf 106115691389089)) (lf 6912794663) (lf 116557561364520))) (node (node (node (lf 1335435) (lf 1026943869403299936) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 8043735291414593568844) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 7674737335355692335136) (lf 120410282221763) (lf 120410282221763)) (lf 3162371)) (node (node (lf 647215) (lf 9150485866255372320796) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 792714901499052040) (lf 130304007577765) (lf 130304007577765)) (lf 1794259) (lf 3309873)) (node (node (lf 1237015) (lf 1117018059967332392) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 936859778536783880) (lf 105015642841255) (lf 105015642841255)) (lf 1576312102422429726) (lf 702645114081869848)) (node (node (lf 4228112411) (lf 7822320307239519846454) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 6272631656766815633428) (lf 5033746499) (lf 5033746499)) (lf 6912811049) (lf 981879286095626284))) (node (node (node (lf 11074183301) (lf 8043483061248158040088) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9150566961834990714964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 6494019617145101828134) (lf 130306155323589) (lf 130306155323589)) (lf 3178765)) (node (node (lf 7600842271574581133446) (lf 9150620974244193681436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 891795194289242120) (lf 3154468903) (lf 3154468903)) (lf 14967005383) (lf 3277119)) (node (node (lf 101715631349911) (lf 8265096202707324796972) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576050203) (lf 5682272791614206427148) (lf 34638576050203) (lf 34638576050203)) (lf 6510338081) (lf 1035911486239457304)) (node (node (lf 1318945) (lf 1026930672914726970) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 8191048005539336503318) (lf 125907571876035) (lf 125907571876035)) (lf 15906676909) (lf 9329000500))) (node (node (node (lf 79791760605869319544422404) (lf 9150539907251877609496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670217) (lf 1026943867457142880) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 7674638261661448142890) (lf 7449731143) (lf 7449731143)) (lf 3227927)) (node (node (lf 14027071633) (lf 954863182198259752) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 747687700647411720) (lf 1450033) (lf 1450033)) (lf 15101239449) (lf 3195211)) (node (node (lf 120407194820755) (lf 954868679756480564) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 6493992581253686394892) (lf 106115691372719) (lf 106115691372719)) (lf 15369789603) (lf 1035913683047514123)) (node (node (lf 123705863938201) (lf 9150485886046581620800) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027628456416746422278) (lf 7010483408616565243930) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2007219) (lf 900825487650652224)))) (node (node (node (node (lf 548899) (lf 981901276059746388) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 9150539933640156676168) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 6272640670563140157472) (lf 114912455614661) (lf 114912455614661)) (lf 16040845503)) (node (node (lf 112710479093893) (lf 981870486714007580) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 765688905285599240) (lf 26941055082509) (lf 26941055082509)) (lf 123709085556881) (lf 3326247)) (node (node (lf 46732801187861) (lf 1026937269984591912) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856916) (lf 108863999754248) (lf 169328347856916) (lf 169328347856916)) (lf 745557) (lf 3424633)) (node (node (lf 103914386137229) (lf 1026943867054456884) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 7010456383720266088468) (lf 106115557171361) (lf 106115557171361)) (lf 127008828350631) (lf 125353654517800))) (node (node (node (lf 1597603) (lf 123154631311456) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 9150539935839179931724) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 828753601907441700) (lf 981896882577490058) (lf 981896882577490058)) (lf 3318163)) (node (node (lf 1302673) (lf 9150503880653881835548) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 891794094777597960) (lf 130303739076749) (lf 130303739076749)) (lf 14698569875) (lf 3473717)) (node (node (lf 10256632915856606773254) (lf 7822239236948668891180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855785096552530070) (lf 6051198665889813790732) (lf 855785096552530070) (lf 855785096552530070)) (lf 123710025195679) (lf 83572212269080)) (node (node (lf 6375858207) (lf 9150485880549023481910) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 7305658332095684329492) (lf 15235326147) (lf 15235326147)) (lf 8121000009) (lf 1116987274916986924))) (node (node (node (lf 73735) (lf 918817891967893528) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 9150593983432754987092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697804) (lf 7305703377987562766374) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3293453)) (node (node (lf 3288473613) (lf 1008900880973791272) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 720660604922314760) (lf 7449468967) (lf 7449468967)) (lf 1843413) (lf 3408193)) (node (node (lf 12416393365) (lf 8265123224305089069100) (lf 12416393365) (lf 12416393365)) (node (lf 1414162721943142426) (lf 6272586616372495335436) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101321425) (lf 85770967089180)) (node (node (lf 53330676293661) (lf 1117004865827602490) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 6493992586751244533782) (lf 125907840344261) (lf 125907840344261)) (lf 7449960551) (lf 981884783653765174))) (node (node (node (lf 221195) (lf 9150620972045170425880) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 9150621013826612281444) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 7674737344151785357360) (lf 14966989007) (lf 14966989007)) (lf 3490073)) (node (node (lf 1543675923) (lf 116553870164008) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 855774093314916360) (lf 4362477609) (lf 4362477609)) (lf 15101141145) (lf 3277151)) (node (node (lf 981870491076804746) (lf 954873077803057204) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575583) (lf 6494019602851450667020) (lf 12953575583) (lf 12953575583)) (lf 1876069) (lf 94567328481320)) (node (node (lf 123705863905425) (lf 8265096213702441074752) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106338197510) (lf 6272631660065350516762) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 134155586912434) (lf 1035933476740448320)))) (node (node (node (node (lf 1204357) (lf 1035944469373550603) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 9150566955237920948296) (lf 12013887651) (lf 12013887651)) (node (lf 114362699792580) (lf 7305676353091263610912) (lf 114362699792580) (lf 114362699792580)) (lf 140753462083774)) (node (node (lf 7526974222789667537028) (lf 8043645193033766928412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 891789696731021320) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 941365585509941392) (lf 3260715)) (node (node (lf 117108525703317) (lf 1008926169741606952) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 909831583300042760) (lf 34638307581975) (lf 34638307581975)) (lf 794701) (lf 3219847)) (node (node (lf 846763051944411276) (lf 1117018059967332404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197695649) (lf 6125039689778361270292) (lf 141300197695649) (lf 141300197695649)) (lf 130857387475110) (lf 9329000488))) (node (node (node (lf 1409359877) (lf 1035953265466703883) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 1008918473831350348) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 7010528450110397169700) (lf 44535388921869) (lf 44535388921869)) (lf 3547567)) (node (node (lf 1433739) (lf 954848890023739420) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 693636807732150280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295802005) (lf 3408183)) (node (node (lf 6715326495144419672198) (lf 7822284272944942678060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 828743704692031500) (lf 136902151184567) (lf 136902151184567)) (lf 15101321375) (lf 864774700667502616)) (node (node (lf 14966595743) (lf 954863183674900534) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 7305793440084505690132) (lf 14161633475) (lf 14161633475)) (lf 991273) (lf 112159514787892))) (node (node (node (lf 1237127) (lf 9150359763266782461976) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 1117009263874359380) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 7453376409769309945894) (lf 5436465227) (lf 5436465227)) (lf 3244303)) (node (node (lf 5435957257) (lf 119852807651368) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 891797393312530440) (lf 12819243183) (lf 12819243183)) (lf 1843401) (lf 3547567)) (node (node (lf 32437673631771) (lf 9150593961442522431532) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565801250972) (lf 7305604284502109274124) (lf 105565801250972) (lf 105565801250972)) (lf 17248821457) (lf 864776899690758172)) (node (node (lf 87046201075363972919787536) (lf 1117009263874179130) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 7305793441184017317910) (lf 125908377247941) (lf 125908377247941)) (lf 909393) (lf 105562444922938))) (node (node (node (lf 1269899) (lf 954848888546983964) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 134700240912392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 936856486981271620) (lf 16040714443) (lf 16040714443)) (lf 3277083)) (node (node (lf 12013707411) (lf 918844280247222312) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 891803990382395400) (lf 864788446912544912) (lf 864788446912544912)) (lf 1794139) (lf 3514795)) (node (node (lf 18143888236557) (lf 1117002666804314164) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 936849886958714892) (lf 1581121) (lf 1581121)) (lf 1099008066820260036) (lf 100059182333963)) (node (node (lf 8264866511433774596240) (lf 1008911876761583680) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8486430125394151096454) (lf 7305658335394219212826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147495) (lf 981894678989979720))))) (node (node (node (node (node (lf 548869) (lf 1035937874786959432) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8043699260418551283784) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 891813891624452122) (lf 5436416071) (lf 5436416071)) (lf 140754200461496)) (node (node (lf 42334217805837) (lf 8264916049926136627228) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742090) (lf 1103490771094913056) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750412361) (lf 1071971072872398928) (lf 53331750412361) (lf 53331750412361)) (lf 3277089)) (node (node (lf 12013756563) (lf 1035937872303685672) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 891806189405683720) (lf 3691421747) (lf 3691421747)) (lf 120410684874907) (lf 3457387)) (node (node (lf 88521223397517) (lf 1008922871206674484) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421881) (lf 828744804740546580) (lf 106115691421881) (lf 106115691421881)) (lf 1892455) (lf 109960491499560))) (node (node (node (lf 1335431) (lf 1035947767908483083) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 9150611991234194735176) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 936849888300892192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17249018081)) (node (node (lf 253963) (lf 8043681221830785957916) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 738671705165299720) (lf 130303739125901) (lf 130303739125901)) (lf 14698586323) (lf 3457325)) (node (node (lf 954846693886673028) (lf 123152416636968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 936857579513495560) (lf 105015777091751) (lf 105015777091751)) (lf 1826911) (lf 123154362793995)) (node (node (lf 4228128799) (lf 7822284278442500816950) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 7305631310497920057364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 843817) (lf 900814492534374444))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 8412697198885266473044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 7305703376888051138596) (lf 114912724082829) (lf 114912724082829)) (lf 3260681)) (node (node (lf 1433759) (lf 1008892085552283676) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 101165136265224) (lf 3288719399) (lf 3288719399)) (lf 1827015) (lf 3473723)) (node (node (lf 18143619751945) (lf 8265060173910305767468) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475160) (lf 7674512144379207122956) (lf 136351858475160) (lf 136351858475160)) (lf 1827023) (lf 981868290710913048)) (node (node (lf 14966579351) (lf 918844280247222330) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 6051225692985136201750) (lf 46734143692867) (lf 46734143692867)) (lf 1630363545428901930) (lf 125353654517812))) (node (node (node (lf 79790579942186610048679940) (lf 9150449835259330035736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 9150612001129799385178) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 7010555475006696325162) (lf 6375989323) (lf 6375989323)) (lf 3227925)) (node (node (lf 11879456909) (lf 136347495333928) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 882793492458504200) (lf 12819226791) (lf 12819226791)) (lf 2039961) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 116553870164020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 7010483400919983849484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7181492323) (lf 981870490002604060)) (node (node (lf 123708011454623) (lf 1117018059967332410) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 6272613645666841002010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974899) (lf 126450682773515)))) (node (node (node (node (lf 548875) (lf 1035940071326973963) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 8043735289215570313288) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 7453376403172240179226) (lf 44535120437257) (lf 44535120437257)) (lf 1941693)) (node (node (lf 81000834017453136398098442) (lf 1008892084880834588) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 720652908340805640) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 8781560015069509140550) (lf 6510223433) (lf 6510223433)) (lf 3227943)) (node (node (lf 29139004497941) (lf 1117004865827602472) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 936845484885409800) (lf 12282388627) (lf 12282388627)) (lf 120410617757850) (lf 3482023)) (node (node (lf 88521223348365) (lf 1117009263874179124) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 6125012668180596998164) (lf 106115691323553) (lf 106115691323553)) (lf 61029808136231) (lf 119856096297000))) (node (node (node (lf 1597579) (lf 1035951068658057312) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 8265096220299510841420) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 8781587015776552484896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 7822338307344378200092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 101165002031112) (lf 103915728511117) (lf 103915728511117)) (lf 1728707) (lf 3375413)) (node (node (lf 84022336846697872777953286) (lf 1117019159478976552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 5534689831825006821388) (lf 105015642841239) (lf 105015642841239)) (lf 15101321435) (lf 83571943735320)) (node (node (lf 6375596059) (lf 8043681236124437119030) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 6493992585651732906004) (lf 13356277955) (lf 13356277955)) (lf 991333) (lf 1008900883859898412))) (node (node (node (lf 13221666949) (lf 9150287705672744402968) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 8412724220483030745172) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 7305676356389798494246) (lf 114912724033677) (lf 114912724033677)) (lf 3195149)) (node (node (lf 1187857) (lf 1116978477548781596) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 909809593067159560) (lf 4228243499) (lf 4228243499)) (lf 14161600663) (lf 3309887)) (node (node (lf 10805780631) (lf 8412670155297269645356) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629418) (lf 6272568601973985820684) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332689952801) (lf 1116976279532273688)) (node (node (lf 53330676293663) (lf 1117002666804314170) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289283) (lf 828750302432985110) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 136348770959412))) (node (node (node (lf 79791760605869320014209030) (lf 9150566928849641881624) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920688686960707141640) (lf 9150612004428334268512) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449862223) (lf 909828291207708714) (lf 7449862223) (lf 7449862223)) (lf 3277079)) (node (node (lf 14027202705) (lf 1008906378532012072) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605737) (lf 765702099425329160) (lf 35737416605737) (lf 35737416605737)) (lf 14295834777) (lf 3260747)) (node (node (lf 711654513434574986) (lf 981890277923356724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 7010501415318493364236) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363) (lf 1035913685531148316)) (node (node (lf 106113677893777) (lf 7822338327135587500096) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 7305631313796454940698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859795) (lf 981890281211904064)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901276328181844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8265123239698251857992) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 6494001599448057430048) (lf 13490512069) (lf 13490512069)) (lf 17181819102)) (node (node (lf 112711552835717) (lf 1008892084880883740) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 792710503452475400) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 123709085524113) (lf 3457321)) (node (node (lf 83418980732527781374738436) (lf 1035944469373550632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 114361557975048) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 745549) (lf 3449251)) (node (node (lf 720662262378037388) (lf 1035951066443415604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 7305604288900155785236) (lf 106115557105825) (lf 106115557105825)) (lf 131407143297191) (lf 126452897726504))) (node (node (node (lf 7158066364012550996100) (lf 1117015861950873696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 8265123241897275113548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 7010510435711887654948) (lf 981897982089117834) (lf 981897982089117834)) (lf 3350935)) (node (node (lf 1433745) (lf 8043735265026314502172) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 909808493555515400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1744981) (lf 3506485)) (node (node (lf 12282175639) (lf 8264961094718503436332) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 6124985642184786214924) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101321423) (lf 819738704125280280)) (node (node (lf 10805829787) (lf 7822338321638029361206) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 6494019607249497178132) (lf 13624729795) (lf 13624729795)) (lf 8120999977) (lf 9328607284))) (node (node (node (lf 188423) (lf 954846689523728408) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 1026937270387376212) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062962225558880396) (lf 7674638259462424887334) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3326221)) (node (node (lf 5435957261) (lf 109955995041832) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 792718200033984520) (lf 7449600047) (lf 7449600047)) (lf 1745097) (lf 3440961)) (node (node (lf 12416458905) (lf 9150566939844758159404) (lf 12416458905) (lf 12416458905)) (node (lf 12953559213) (lf 6493947545257412608012) (lf 12953559213) (lf 12953559213)) (lf 17248821471) (lf 85771235524636)) (node (node (lf 53330676293657) (lf 981901273039798330) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 7674593214670058078230) (lf 125908377215173) (lf 125908377215173)) (lf 16040911055) (lf 1008906381418037302))) (node (node (node (lf 352267) (lf 1116976278525526040) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1117018059967381604) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 936853188446388286) (lf 16040730831) (lf 16040730831)) (lf 3162395)) (node (node (lf 1812111379) (lf 123151745237032) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 936838887815544840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 16711950489) (lf 3318163)) (node (node (lf 981871590588432522) (lf 1008916274136809524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819292335) (lf 7010528436916257636364) (lf 12819292335) (lf 12819292335)) (lf 6778560549) (lf 9060122664)) (node (node (lf 123708011454617) (lf 954868681233039424) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 6493992588950267789338) (lf 15503794375) (lf 15503794375)) (lf 2040053) (lf 1116998270033264704)))) (node (node (node (node (lf 1335429) (lf 1117009265149542484) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8412724213885960978504) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 7305703374689027883040) (lf 1663051) (lf 1663051)) (lf 15973728446)) (node (node (lf 7527046280383705464964) (lf 8265006121918684200988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 936825693675814920) (lf 97318390292645) (lf 97318390292645)) (lf 1008921229322190992) (lf 3309867)) (node (node (lf 117108525670533) (lf 119853881704488) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 936853181466918920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 794653) (lf 3416479)) (node (node (lf 846764701413179532) (lf 1117019159478976564) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197630113) (lf 6272613642368306118676) (lf 141300197630113) (lf 141300197630113)) (lf 1071983720075411622) (lf 136348502523944))) (node (node (node (lf 2483101701) (lf 125353654567012) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 9150593979034708475980) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 7453250307880231714852) (lf 42336231399437) (lf 42336231399437)) (lf 3383707)) (node (node (lf 1695883) (lf 9150539909450900865052) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 720658405899026440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1098995421161226388) (lf 3522871)) (node (node (lf 1253401) (lf 8265006130714777223212) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 7010429357724455305228) (lf 136901614297241) (lf 136901614297241)) (lf 14967070927) (lf 900803497418096664)) (node (node (lf 10671579287) (lf 9150539923744552026166) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 7453376399873705295892) (lf 15235375299) (lf 15235375299)) (lf 598057) (lf 116557292929076))) (node (node (node (lf 1368199) (lf 1116976278525083672) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 8412724223781565628506) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 7674737338654227218470) (lf 5436465223) (lf 5436465223)) (lf 3260687)) (node (node (lf 3288604689) (lf 123151745187880) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 909811792090447880) (lf 16040468655) (lf 16040468655)) (lf 2040033) (lf 3162439)) (node (node (lf 50031738724379) (lf 9150611975841031946284) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 7674539165976971395084) (lf 1564735) (lf 1564735)) (lf 15101206689) (lf 900805696441352220)) (node (node (lf 88521357631641) (lf 1008926169741606970) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747289221) (lf 7674737329858134196246) (lf 117111747289221) (lf 117111747289221)) (lf 909361) (lf 116557561364538))) (node (node (node (lf 1400971) (lf 1008892084880736284) (lf 1400971) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 16443179016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 936857586492899398) (lf 14966972615) (lf 14966972615)) (lf 3293467)) (node (node (lf 14161191059) (lf 954873077803057192) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 936839987327189000) (lf 105564995961004) (lf 105564995961004)) (lf 6107521051) (lf 3424613)) (node (node (lf 15944730714125) (lf 954875276826345524) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 5682272796012252938260) (lf 35738356162593) (lf 35738356162593)) (lf 1099008066820260004) (lf 9328607272)) (node (node (lf 8265006124671624773784) (lf 9150593972437638709312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646665) (lf 6494019610548032061466) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 1008916276754251848))))))
set_option maxRecDepth 524288 in
private def p22230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c607c805719e132c60268cb09a67017c69944a380fe128a660c07f1981330e2fb8cc2813f01ec04f457f8bf215fa64dc05f1935094602f8250886302042184435810210d212cc05f04b1095602f825484a7017c129425780be095a145c07f05150a1603f8284850701fc141428980fe0a221fec06107f904f602e813c813b01ec04e409b80f6026a2bec5f90af916162fc85848b0317e42c045838bf2160a25fc5fb097d181e2fb860682e301f40b8416f80fa05ba0bac07d02e934e603f8d389927017c6494d8f8c4618426c6c2eb1a4d362e2e586109b1301740dc814d0279361e227849c9b0b1ad4353c70f0d4d342e06d8d0a99b3039403d809d013607ec66c85cf06ae0ae266cc0e500f6027404d81fd03f6173c1598ca88def0b2406f837f05ed1b3e0de855903f91b2e682868f8dee1b3a1b5c2d3035a0d3466c836b0d1e1c4436546f38da21bca33bc71b0ced360e07a8141025d360603e81c31af9328602f81b9065604f232fc07f194102be32f80ae9aff03bc23980cc9afb03bc6aac475019918de31b808c8cdb0b7c181465d80aa02bc02a865d0e2219b46aa812e9af703a40cf4d79875a33b26bbc07719f535d636f86409aaf0eb46ab4cff99fe02ba6b9c0ef1ae11b8637086ed8e3a1bb26b8c07f05b20332219c0810865196602a80af0cb21c6c320806b000a0a1a6b7c0eb03f91b8e05786590cba1c6c38886410dc601a400383ec886f020421b4d6d80be0b6c0664d69835a01d46b44d6b863a1a4a6b4c0f91acf0c7467d4d5381b611946a94d6388ba01541d68d629acb01546b1c40907dd358606d846b0b1a354a6aecd5d015d357e02a840907e5357632e864500d5353e06480b51a9d356e2af84a08cc7198c057413180aa05140984d59816a031c1804d578b8610a26aac31b04a1354e136840b0c67015431941d9828a07626a8c659015d0a1e14382469a9f157c20c84a09a9b01340aa81209a97015412e803f00cd1aae32286aa9a93051406c8261058e1a4a6a3c055008210440344ce3834202d4063836906fa0c0a349c0551a0a1bdc3498245002200146714d0580aa19243388d0499ff33fc1254d4580aa051409946cd8e161b326a1c0b5018e0c0a674c017015e33a4318469f8dee1a7a69ec2111a791ba636886e89a830e2c18146378c6e02ba69fc04905460844118465b8cb602ba69ac07f1a6934f603f829f051133ce1078cf284f70d3413d470d80be1c3269dc07704f51ac638f86b09a730b6414546c38e3e1b0a0ecc05501b206940ec812f1a021a1269bc0eb0605195634f86f70ca934d610b82e1051534ce16d82508d2f1ad438786968e1b0b6c3864d1b8612088c68d4d3185ea0e0238ac7170e29198633080ae9a5f13641a546bd862a1ae635c86dd0e3218121a8c6bd0e3e1b0c1a84d2d86120c52360c30906a118fe1c0863f0d8134ae0f983a49a530c241894cd581ca3352693c4770199349602e81c5065204f2691c3091a351a6638d86989a431c4434746458e221912685c05904c2342a68fc057026134760a281d899f7015c67d4d1b8626346666283509a2f1c843604d1581da157c1014d0b807a019a358c6b10625193e38e864e8d371c7434d4cff99fe1a3a67cc1f3074d1a2e02c8d0a8c6f196438d864c8c6b1ba405786370cc518be34586930c5e18d432086e719f1344e32e80ae8c6702bc32c865d0c5e18cc32086e319f333e40354d11815e0fbc32e8d0f8e221b8a686c6930dee1b9a685c20d048d34260c781fa9a0f0eb41fa4d0580ce000c0974d03810211c40664cfd99fa02ba680c7110cd933fe388865c99fb197c65a812e99f702bc32e86330cda04d2356c6350d5933e600383ee99ab01ec0c78cd48cd31c6c334491f8b86140448f4ce780ae339a67bc057007e03640a28cf580ce335e0578cd70c8133ce173805f064e094233ec70b0cf9337e66f868a99e306ac0974cef8e361a2a33cc71d0cf11b7e38d86de99db02bc32e86330dc60fb2675c0af0cf233a638e865a8ddf19f438586ee82e701f40b94ce781f23396057865d0c6619b4098466f8cde1c2c3484ce3825e019c670c66919bf1c6c32046658e3a199211cc07f047133760be8752996702046594cdb8c6a1a4a381c71f0e050a1e34980af0c6a198211cc2e3050d08ce119801f04713366106824499af1c6c32c4cd5808e026a669c05f05ce1c3610782508c7318e438646bf804200d4118417780fa05da31ec63d0d7d331666286c099a3086410d85f4999f04dc19b4ccd8e3e1ac2369c213006d18fe31f86d29997146c4a74cc987060c84663c6d30d771c8435d4cc58e421aba33ac307062918ee31d86748d671c5c35944a385c20a1224cc4990172128a661c6210c0d33061718284997f1344266810a997b020423c83b7086d32ee3128cb986ae184265bc6e5196b1c2c3374215817e031401b4213842608542fa4cb388f610da658c1530241081624180cc83ff081405a81fe995f11d42504cad81d632ae1cc8302995318ac308442f81020ec4217441588e6018420a83af07f910be2218471085d329e2e785eb194b0d6c3084ca386b21842650c2e5050d0a0e10b8282993f10842e34c9d8bd6173c3084c9b8b2e324a249c493092e033264cc5ff0c09325e25484ab006d32561858361069d324e10b82e104b1122e245848f147d) (ReplayFast.packedGroup 6 0x38e41a84beb8a2a1d925adcb5b17d92d660af807b00fa2fac5ac8183172518f619086050c7a1c62726c02b003604a2725c51f1041392625084549c8f020403e8e45895a143a720c02b0176390409e4cc98bfe0c2c1b08cc89c8701ec03e819a9c8301ec03e814b029e065a71fc1150f6d2d7e0c1817b16bd38f605d802b027a139c3f58e3b8b7a1dfa5cac28d017a02c41804b5b972a060c5ad4e3982f605f459f4e3785c2085c1294e359a8e38ce670812e9c630b6c717421f843a087c2fa4e2f841e094a370c81d06b60272214c465075a0fd437084288c5b0164104862c9c5b03ac1cc82fc9c5711a41d6858f07e938a62c783f29c4f07c421b4e2580f2119c3754e2385a606d46894e2181aa037c5474e1f838205ba70ec1bb0199386e285842e9c3303ac0de80cc9c2f0d240dd8e149bbb37741f64e1589be080a709c4810c2d384607680e5168d383e22f84091aeb35d41f943bb898e0eec30b859107f938361c6831b1c17055c1a14e098a02108a32ac2910ca9381e02681268cab022432a8d3a9bdb165c12c416185ba0dea004c4690b860b4406b843d0116193434c86dd084a109c00480151bda05841404e0580fe0b8c0664e03885e2d12700c0f501f22cc26ffc10702ed339602b8ce49bfb014401b4dfb8c46185a6fcc46d0b120fba413c479104d37de0e082e306f537d626a84dd07c9239e158830581ce027a17fc305016e0bfa470c6b30dad211e15c82b50579210e04c819e907b20f447385b3133920f62de85af11c120c63148610825703ec0b74125825600740924827876e0ff240ec0e9013d203e25384be8fcf0f7425f47cb8dea1a823d9c3dd0b051e66297850a8edb07cc1d145e78ada00da1a9c5f91b150a6e14d8621108e188c418851d0a36203c40e835307ba16bc41e43538536188c4188513104e146c40e84a706a61b1438a86b30c42211c25f810d0f960c562f383148e13047c25f46c98ada15ac01b45e78bce18122e3c4a70a110d4e03a80771be907c6256850a83c707c40f180cc85370a6c418853906a50a66179829886a7210c03a807900ee186c30b835f0ba6171c38486c906a51726175861a8537172403a807300ee147c28d876d103a17ec308835b0f961ecc3f3830906aa1b1c353829b04461e621a9c3530fcd37d63f387cb0d530c241aa45c980f201cc03b851d101e173c2e587b3108620f42b285c90e121aa414d82250f3137ce2b285c89be311f42ed4def80b21b9c6878cdb1a2600341234ded80f211a43754c0b80f603940664bdb803a08c25e6c04d04692f265e481ab17b52f265e68bc90366302a5e6c1b1035a06d45e64bdb835e06b45ed4deb875a102c6f4c3ef1aeb35d40354d55837a03b46aa4de780ae1c5c65b81349bcb060c0444de38bf208d26f0c04101b609b4208806a9bbf010420283ef1bbb35d40344ddb85be376623b85da8a7f14fc6ebc4ad0a1137560df810102dd374e2e784569ba30b74180468381121a0c0ed4dcf83620c740974dcd895a14bc2844dcb81f606dc0c2816e9b7f05bc0b981090a1134260758dbf1a1137260dc838f0405371e2b086109b8b02640cd4dc38b2217d26e0c5730be936fe66a818f008e0ac409585fb072d36f637483ec99bf337c1234dbb85ba0e2c6dc4397873e0e5c3084d0d8412352c66f8244849334341244db981de0c0a6dbc05d038a03326dac55b04050e4e1c986109b67188c29c861a9b6306e41cc814d03f5331e66383809b5f071416e838b06520dea6d6c6250c3136ae16e81c91af908160e482049b1b071402e8d8c9b53076c04586838c9e1a0a6d3c32f0be9081617582049a1b34341f94da586120d3a6d1cd29198a0d3a6d0c313199a1b541c042b5856a0acc3084d839b0619026cfc6eb0cc61904374806b000e0fb26cec0270461366e1bd82eb0c2d36661d483ee9b2f0e341a142bb8902033215bc2bb0c1e0ada6cac54b09f5364e3348cf09b230df41bd4d838cd204c21dac6511a02347a1d9c3b5076617d26bfc06719c233c26b4c6230a72185a6b2c6410cd2347a6b0c6911aaf32d409a4d53828a33c266cc047031e33626a8cd01026935261258d0d07dd341e07c81348cbb017c32e463780e618da143c059050d33fe02c8cfe99ef01e46a94ca1858e3582317c05b0c5d1c860d28cf686d701641b5427b80ee09ea38fc0791aad1c76237852c8e370b4c6b4471788ce341a388c1a51b051c3e0308d7e82630694098470b834a3522383c45f1ac91c06026823080d70154035406780aa019a036c05500d901a602a806880df0154037416380ea058a122c05904890236039808c84fb01dc13e416580ea05920b3c07502cd0fc602d83f087df016c1f7408980e60222212c07908490fb602d83ec87eb016c1fa43f380b60fca124c0590491093602c824c848f0164123424b80b2092a09ac057026904ce02b8132825f015c097442380f2108a213c079084d022e039808a811f01cc047428180ee0a02214c079085109fe03b827e8dff053465046fd8e2e1bfa351c71f0d45199e38886668dd71c6c6a8462d8e3618b236ec71b0dd51b6e36e86da8d931b7436446a98dba1aa237dc6fd0df51be638787068deb1c8438046d18da21be2344c70b0de91a1e3858686802f1c7400b46318e3a1a2200bc631002d18b6316801686cf0d340d682cf06cd)) (q (ReplayFast.packedGroup 6 0x67c07d81768f7f11f41df84308ec7078c2b147558f7e1d5408987628f7f044408787be901b017c129802d01991f8e25285f48fc318ac65c47d986e22f923ebc4ad0a12209c26947d58c1e182469547d3837638123e6c5690af91f0e1ad85cf01320af21e6c3cd07b600da3b8c0870ee21d4c3e187c59092169c3d047c38b7a168c3cd477183d61dc42d785bd0b761e543c385cd0ad215f41eb83d50f1a14843c44771810e1d4c0f587a10b6616fc420880b0b9a15a42be83d707aa207c29088128ea718a430341eb83d61dc43f187a30eb6146429187528f5f337c03547718a36144c3a9c7df17221f820f5c75309be1d4c0f587710f5b20d441547718f4614643b9475383d61d4c3b888391722144c415477183d61d4c41c851b103d1d4e26c8e470ea6206428a88208ea713643a94767810201f42864765859a1baa1a0c02d04a107ae1a081eb0f5a1d943b3851903d61d945c884d510411d9e5c88767010e020403f807d0ee209d460084ff18dd1d960f587ad0eca148c40c8519106a205a3b2c7690eca145441a87668f5b1e8c3eb85ff0f460d6403d807d033a04343e286b98d7234b23d5c6251b1507ae28f87cd0ea62e440f585130ecd07ae5c8807b00fa0d640ce810d0a261f0c0f58c988ea7146c2898e47102d0d061a087ab0f5a148c3a947ad8f46146c3d7434197221eb428c85130ea61e8c3d741eb8e263334696408782960d045bf808703d62bd23b5c1130d7907ae0f5876b0ea6148c3e987aa8ed70d643b547d3972214643d6476b8f461f643d7851b0f5507ae1ab8b4f073607ac5a8876b0eb2148c28c87d317221f523b5c02d0ed507ae5a780bd005a09441cc838b16aa07ac3b5cbc5179a211a0f5cb570b9e1dac0f58e4d1722149428c880c8ed716bc3b54b5786ae01ec00d807f005a08d415f4b55969e0e6c1ab8b518bf2173430841eb904a0c841a681ea969f0d5c5a6c07b00fe0af415b85cd06a12bd61a08e3b16fd211e1ab882980f601f40ce408786822dfc0438e3a8fb301ec03e819d023a0d1a3d1c35900f601f43d147cd8a362f9c3e947c18d6634a23decb9b02fa2cd20f5c07b00fa2d34190408782960d045bf87c103d6021c0fb8346810f0e541ce838d073202f40168251108e1ef43e680868f7b147c3eb4087851a006c016823100f601fc5e987c70bf218442e587bd010e2dc45a7831d16ed1f061a08b7f03d61f0457a87cd105220940af8e4d1722392a3e6c2750f3a1f6411187cc8fb31f642ff86050f9a1c4c6668d2895eb0a3400d802d16aa2e5457a823116a12d5605e828d016201ec03f807d16aa2f1c5fa829506022ffa57ac07b00fa0a4c1478b56908f0a3400d802d046202f4128807b00fe1d643a8875704462d445e9834d16de0a4462247c78f8e088c11487948f8f1de411287c68f7b1e2411187bc8f830d045bf81eb0f821464414c5bd0ea11f061a08b7f03d61f0441a8767105209d44124835810201f4299850c904b01fc5b3882502fa05fc5cf482596ce01ec03f8b3902f62d8a3e0ce4d172216f43a885190f1d1e8e0f9819a8683052c05e801b005a17dc314834104a21f041ac8e4307320e340f98d1b104a1edc3bc883504621e8c42382250f8e1f3413a86110f8a02fc058807f0b961ef424f848d05e231b2423c07f15e920d61cc835900fe20d4423482586820d6472181f3073218a42fb8bf31722184441288350f5a144c3d74835803600b45e285cd0469209600d802d051a08c441a882495eb2d445e9834d186e2bd41308c4497a730f45e9831d186120d6040807f0a261f8c3c9822316a220d427f8275187d20963c788210a3a20342e585b310492fce03d802b003601f45f94d1b80f600ac00d807d0fae2f9c5f9c12703392f9e5c885130fa91f0626c87c09723020403e8be68f830d043a28b910eb2148c3e9474597e61f0439a81150e891f06088810f0f812fce396875702261d925c8c0811722148c28a851b0ece37343b44b9180560d0400d8121017a00b4128814b017602c43b28b9109be07f25c8c78d06821d145c081d309be20625c0cb9d154a2e0418e8261174a0e2c5d04b7f8fd6052c5bf81eb0ee6057c5c84b5180f601fc03e8b5117ea0a445fb4be7894e143a0f5c35900f601f40cd81eb068d2f161ac807b00fe01f415b839903352dfe5bf8bc50f42346c3e74b7f978a1f6c05e802d00fa2f9c12887a116fe088c3e74be7851a2f1e00d802d04612f163ed80bd003600b43da835717ce09443d087cf178a08d42e68bec978b01ec03f807d057e1734420822716ff2fcc18e8bc6969b2d4c18e8b7f178a060c5a64cc98b661e825f3c35700f601fc3d087cf1a46088411382bf0b9a21025f2c6250c352e46723882a96a701ec03e8be5171e060c5a9414b817600ac09e814b1c8e2e44720851917cd2fb61ab807b003601fc0168cbb1bc60afa5f5c6f90d8d2f9e27387729723139c4154b6780f601fc03e8b5517ce060c5c84b5b857a2d6605e80b106051fbe2328dea8c7b15a42fa4351803600b411a432180f601f41a88b5a829738f405d802b027a0c840a8814f0296136c7208b5917d50c8601580bb027a052c2648e471c7a04b43ea83210c4a0c2c31e835f0c3518f62ff863c86a338e45d2817f16cd0c8671e8e410ece1f542ff830b025a02f405d807b06f61fbc1b08cc90642) (q (ReplayFast.packedGroup 6 0x2c5a720c4071ac138f6368852a9ac3018463f80611ac138ee2f984d2847b03e411e4deb81b609841638d6b8dd63394320800300cd343610682868d170b343454abb818a02cc55d4cdf84ba34320c8c1b11ad5054e0a98025003206440904c8182de2b72592c25b16cd2c8e01480190bf617e41f44abb889a127241dc83b157601846408b230aaa2c645948155080637ac5924b23957632045918cde9c73030c05983009647101c2018b231bd22c5a66fcc8110762aec0308b15191b055471c4c8190762aec64684d5080a103c1e1806119be15546d08c8099bf018401280191bbe337a646c83b1576018464685551c760554209840b18fd38ee55d883b1c7313543f94e05805200641f485cb07c937ae25e87f29bd312f46d04c8d80c2009400c840b191a32046f1c4bd1bbf05540934da182aa1fca41dc83b0b7216ec41b4d6188262c5233ac713199a19d25e1c31d19112f065e0806108262ad255dcabb00c22ad45e18413178134ae28a87469787018455d8bc317df155463b472b80c22e5c5d381970e562d0a55dc40b157508f60be823c8e5705f43954abb97de2aea61cc4a115712fbe29c8c7718722ae241dc54b091e2fbc41d8c77157120ee2a58bef091e0ffc06280b300c220ec2508b269a4721142e0879698af1cbc2e0874e90772fbc1ff80c50166128462b45b58ad215fa2d4c5a90b6a20ea62bc48f162e0ffc2dc8c571a37100c5914d0786b20d2a673c2d31ad52fbe6738bef091e0ffc20584110b720314059806118ae12846454ce78816123c1ff80c5016601842508bc0987f03040598c3e99bf31fc65cc40518f92fbe24783ff08162fba63bc3ff17892fbe06280b300c2128463f423d80e600ec04586510c9a191468086eb00ce08f40974b5d96ba2fbc0bf8b6896bb060c0bd8b5c98e719a40974c6f80c201745e88143174d1f9e25287e6855f0abc17e4c6d8b9e026422c4c5782aa12f427d4c3f82ae080a5ebc1ab19cd2b56060802502ed1ac63588712951f2f5c547817f15a92f5e0c1817b15192dbe06080b3027e080c421477797062c522dcc7770b722f5c27184d916dd30f60308407162930e60308c3896df0304059813f040601840128019024e2dbc2098c171836050461cc40715692dbe012813f0032049c06080b304061cec3fd87bb16de1e1261bc015000a37a25b7c11316dd306e030805d080e2b3260bc061080e2ba25ebc5b9182e139c271873e8eef139c3bb85b909c62f5c39f4c1789ce2f5a600c061180210242078bbc9803018455a84011565210e02e8842970710242078c788eef2a9c27187769703173465d4aa7867a1d4a3bbc5b9154e101c20985bf00c204fc01280190eee1364093878b02262ad2553c7d1170204fc02f805d004a006426c87fb0f76049c0898aa717052e0609f805f00ba009400c84d90ea61fec3c287bb024e044c5538aa904da05145d9839917012a9e3dd87850032009c120880517ca200411a822704ca2a9a5ebc48f0e912f3e1838da097470bd41c24b878752377a40ac5131029210e4168843155e017457bc141158d210e02e8ae5105b20b40a28147170d20b65d18143179d1ffe6b0824c8fe7009400c81268fe3050c5ec477b818202cc101835903f91d361ad88428e771ffc39f81d70fd916e627384e30b721e1439d874d09b21ddc3978061004a00643c581270226102c5e0474d8f0a018402f802900322c9c57f84030b1a2c8c26c879717ca0fa239dc4e3178919562c68aa88b73195427384e30e760cf406280b30b721284030805f0032009c3bd823517ca1d345938aff0b1a16fc402474d80be017403287d1100a09045eb826d028a315c1cc8af68b731cfc5e285b88e7703140598c010fe61cec3f884a10e7e16e62dc874b80c2017c205826518bd16e6030805f164e2bfc2c685b90e9a2f943a547f180c2017c0eb87ff00ca2f14593882d15fd1cee06280b30fda1cec03284a100c2017c59387f115fd1fce06080b3040603142508af68fe316342dc87f317ca1fc2416c58d0b7220bc5f2882c98030304059820300c21cbc3c887850f02075c5e28aeb081630b25f9cae104c62b8a5f3c0c301660c0a5cac26504da305a5b7c05f173a09945524af780be2bac1328c1a8ef7017c3bd8c3904ca2bda3bdc05f04be09ac57f465589c6139c06280b300be01742508655172a2fca39bc26104ba310a32ac0c50166017c02e84a1190a2f6462c8b1717e6195463b831d0e6e1dec03287d08cab2c5c02f8c5900c231fc02e8bd90182009430a8c8705aa163c2368655181201d40d58be7071e31cc06d826116de2ffe1438bf5802a0fd25f3c05d17b206ac03a8b1717ce309c06c8ce697e72c5c02f8c5901860304059820306062f9c63982610e5d2f9e02e8bd9162e05146134be580c2017c5e9c5690b352f1e00c802704692f1606280b309412e561b8833896ff191c372840907da001c0344b7799c204ca5b7c2c71bdd2d9e16382868c5f18bc1234b6385aa091a5abc21507f92d5624083fc969f03dc0bf81648cab15040bb465399a209420b1c34d0522194c0b1800300221952329c67f0cfa1a7c329827b000a022257ac50102cd19561628654908f06ac68343bf895e0efc2fa482b859a09320c4c189025520860d881348a7f10ac29f418b831604aa40cc1f9092a158a40bc35b0336) (ReplayFast.packedGroup 6 0x31bc01e864504ca019a152c04500c2026c0c980c1004a0e1c0bc82a5008a064c04d8061070e05e40598019013a104c2088c2d089e30a21c3c06100ba2f4407a810d18de017c60c8d0b0c82190c332864f01b600f41ff8053022e12dc2098c2d070e30a41e483c70116199c5b48c1d1a7e304c31680790e4a111c615438780c200a400c83e50872113c0458b688137026c1c38392881b104c5ef4393832601140a3806100be01742068c5f17be31d407a8392870f0e1c206c41303250e1e1c3809b03260114030805f00ba31fc62f8bdf01ea2f9c1be838b178607621c3c09b008a0304030802502f205ec1c3816f18210e1e0128179018201140c9840f02de0e1a1c9cd831a150e1e0bd8179028e036403080b300be01740298019150a2d745fe8c071796303404e81a50896114c607839b00f211746028d0b058e335a0c6c0c1004a06340b7409b8136069402e806103522fbc5f0409b87fe031405984a1032601140a380d9007a026c34286450b7e019a159c0191b390abe1c982fc83b70304030802502f20a9204dc54b032601140a380d90182018401281db02f2026c152c16f16b90a862ae8610813705ec0bc80c10166009400c809d089e111c04d82a11b9a05c2150c06107fe2a145df409b816605e400c809b02f6051c06c803d0182018402f805d00a6009415282b302de303c5fc8c03181a2ff45e583ab1a9603d433386428327018402283ff018602cc02e8a81162a2b3407a819315d205040d28d1f1a021a14150840d164e0e1c06980df153a2c345df8bbd07260aba1c3c54b00c2017456681a502822a040ed838703062efc54e440d8a96018402e8acd034a03d40a08d1f1a021a1433986d1150203040598025003203840ed838702f2060c0bd8a9d15ba027404d81710b9e13f430885571652118429442a180c201745668045162a064c57481a501ea050468f8d010d0a0ffc5e28b2701c2123c0ed817903062a74070806100ba2b340d280f50282347c65a805f15fa02cc02980190136103458382a1091e12245868727058e02ba206c0e100c2017456681a501ea050468f8d010d0a017c57e80c1004a01dc1668ce5090e10340ed466780ee083400b46578086034c045419380c2017456680f507fe064c32b8bc5164d195e61f806100ba2b341c68b1b0362017c57e8399161a0b1c18e865701c6122467d871b00e62b740c38a9c832701840ab855f00ba2b342ac8b290366064c32b81f30695195e0ab805f00c22bf402e8acd018202cc01286cf03f607f45948399071a157c5868b1b164e038c230871b190118de021817f022d0e56333867a832701845938559165211842b0805f15fa2a041ff80c3018202cc02980290032009c27581531c0a0f943088439072a07ec0bc819306b62a7414280730086035c0458b070eca19321c3c06100ba2b340d280f500be2bf406180c100a618dc0ed86851a021c446e7831b16360e1c1bd4637818201840128179081b05ec64041958bde12fa022c3ff018a02cc02284a103290a9e27d823d894a12fa0cac23d0e5e054e030812997262c842068b26808b1cbc11e883b01860304030805d00a6009c5548129032a29ec32b8b2115d22b3455a81570abe054c0d98b27054e118454e804501ae11046568b0d058e18dc1468291050a2c1a32bc65715ce157c5c946578cae157c3a38aa48caf10042358a7b0a96030c060805315722ed457581550366054c1538a9f195a2c3c71e8073058e035433142a79a1233541538cd8832b04a4397823d00c22c545898ae50802157c58b41299552152c397823d10760ffc03081a9156629fc5578b15162611ac2008b171782195c54c8bbf032a04a232bc657018a02cc029802500e6034c022866305a612745888439011605e40be8e1f15b12f060308b1508d638f2559c72f10760184559874715692efe2ae8bbd0c212ace26a8ab2977b0314059845109392ace11e872f1b42100c5594bb980c2017c2cd4bb580ba2b2c2008ad09727101c68d4ab998022ae253dc025003217ec6ef8a7a971301742018aca95ab0c6c0994aa98e5e017c57d8c8d15511cbe208872e8253009400c812909da048255bc31d0e15054e0a98dc68e5f102c11e80610e5e2a862098c8a8e5f0ffc06280b30942018411e840b18f22ef40aa805f18b601745ee855f18520514132872e8e8f149c030805d09a612ec6d0423d80320ffc014823d07ca12e441d852700c20174269423d8e8e009400c8de304791c5e02e81a903662afa11ec83b047a2b545c48aa1081606cc2a5846b00be014c55c8aa90886163455b87170dca1a242954aa180ba102c5504b8995aa08f41ff840b17110e6e5f3839387360e4a5c4c0c5016630e256ac407047b018411e8bc11bd21d1a395c06100ba17bc269423d8e8e20ec1ff8c771bd201845918abb0aba18442af80c101660174014802500322ad45c48ba7028a08f437083e509da13ac3958d0702dd08f60308ab500ba2e240a280d90366017c5da854b0a4e030402984390886113c5df8b4308ce00ec11e8b971b7e05e46d4423d828a036411e47478e8e35841ff8e41178a13843f947479ac20ffc01480191c820f94221883b018a02cc02e8bb90942157c0ac88431b9a2b543a38501172539066b083ff1c81392e2af8bc49c83031405984d5094135866b08e410816)))) (q (q (ReplayFast.packedGroup 6 0xf0c2bc4a7f8446248a1e1c3c3021a12fa53dca7b14fb22d428e88c894f7149428f8a3e9297129c028804d097d22e64a58513129922de45b85130a3222e245bca450a3e22da511c5231445298e28a851b14c5288e28a851b1181241e128859a915f1454290851b146d211611189148bcf16142bf83e10bcd210e06381fa8d631ac464c483b845220c61838312905720ac41888af0a3a22e2418c51f0a4a28ba415c5210a36148c459481b809202723fdc47108611fc61db847908611ac618386b088b310dc23884588fdb16bc2d88a2a8fc70f7c38447c98c42186a3ddc01710111dee00b87ec8ecb032409e474b818e03243a5475f8066008409346278bee189c30841df83be03323aac6250c2d1d3e6628da48e970a2c01a84368e930f543e6474781da1282397c13d09a51c9e25885f48e4b12c4085471f804208d238ec1b707491c5e2fb88308e23031c10146a98d52331469446758cea32622c1c22f0b051bde1f084588ddf005c3dd46e385b20c0a370c0170ebd1b3e00b87fa8d0b02dc05a828b006205ba0b1c2c902c51a0e23e8e268ccf03745bf466580b2388a32bc0dd1c1d19460d98de68c6f03ac6e440f781ee18da317c1af15e918b62fd87e28b5311b4714427b859e09ea2aec4650e3d155e0da871c8a9b0b7c656452981b63882276c2e91bd912de0758db08947188430c4489886610c425383b1097d121e2c78386890b07cc2b1445d841e0942229c2db04ad113e018801d046911263718001001e377221cc6eb001e0fb2206c5f10b35101e0a28ce68807036c1c343c999c201a21e3c38d1c2d0ed614786f6872711f417285da870f30dc31742b3841a20aa157c54103e10a9e311861a832716c40c942a58b6216942dd8a74850b168c2de89068413064c51385bd1209064e2df85bb125906462d085b10b5e28a20c6ca270b46288a0c1c66f0265054e253850a822f070c09540f58ae200da044c217094501ce0808d24808b0b6c129404383fa1f840fd40298b1e2d8a00bc017081600a402e804318ee01ca021c017081603d42aa855f00ba00a400b804507fe29f455f8ad30e2e045c1508089050a010c545408988d60174059801903221b840c68acb0872111c55e83a9159e03dc0bd850108461bbc0b2404380ba00a407a8a7d002e045c150855f0aaa2b4c38b8abf0a96011406080250086034c0c1840315960224146835b1bca1a0c3aa816f0c9a12e455e86771c362d3c2808ace811300a402e805f1586005c2c6846b14fa022406180b305662b0410482af1589045e1ff8abb171103d6014811700ba01ce60d8ad08053045c0148073008a005c07a81410326054c2af838682a700a40a941db830e02720c9c10d07fe0a9c1ff84d90b722e4c29384850e562ee41e340f58052005c07a83ff178a2e4a07ac0730b76137c3a74029854a0ffc0398089002e011406280b300be0e4c1da81430052136407a819315c22bac2c688450b520f7426a849a83270ffc02f8e4b15fe163469140f582860ffc01480f50b0e076c2068abb03262bac5968465075a135402f8aff187e0e341fa8b1f0dca06c418e8d5683b7031405983c903b6101a206c3ff1646050c0148611018a02cc26a877b080f12845754029805200641f48be5078d0f262ae856115d50f1e02f83c70b1a2bfc7258ae0878f206c08987c8876b0ed426c83b500e61d0c26f851b0e910ed60398c56872701cc022814118ae0e4c2a5854d0b710e4e022814100e61d241ff8073008a050426a8743005200641f4805d0a722f943eb8d2a8413082459242a5880e005a0edc39d187d064e0628029089210c2039c017008a022408b8073080e076c0ab813f01ea017c5968aff15d611941d681a51a3e19cc374858d07e901ce1c983ff0052006403984db07c901ce1ff839316460224224839b0726112c1ff82a5022e005c0c98073080e2a7a0c9c39307fe0a9408b808902ae064c60b8aea83270e4c225843907fe0a9408b813f008a03d400b805f076a2a7c5498a9708be064a1dac1a5027e011407a83b4854b110c15243b583060ed432b4193834a064a06fc1a501bd0a1603a807300ee030c0608025004e0f1c5468a95050a0d6c0b743c780ea01e40598019031a1b842238ade878b0c6c6fb4393822e076c0a9438788062b9a152c0c5016600a400c849b09da0f920edc3ff09c22f120c9c2c701bf037c6724089808a04340448843002e0ffc02e8193158e102472587f0832702240228143021a210c1ff8e4b0325022608b8089032730f458b408980ba045c56381930ce6022457281a518ee152c2aa8bc11631064e1ff8e4b022e011402e8ac701ea2b940d28d1e832303140598d86822f102c00b403d8366347a00bc19300c200f400b83ff018a02cc2098d5b18fd00f61ff80450326005c725803d00c2017c08b814301ea06441c68c3f0ab2104c62f8c751922342c0d98d648323045c030805f08261d2c62f8c7519120b1c06d8190822f018402e840c81370bcc1c2408987fe392a029c411154100f61cc8be6802f064c0228061013630941528c1f002e38e41588061150e0e6a00bc06100ba2f4407a805f18320434637803d07fe014c014801916d201cc06881db070e1944044808b051a10e41598c131a96082432180170cca0f1408b8c29096e0f921c3c06116d2034402f8c19021a) (q (ReplayFast.packedGroup 6 0x150430b4a8591be2654112893294ff2a1453f895898bb111c07484710939316e00a824698af22fc089889098ab21d4089899e98a70c2461ec27506a9140e2fd8ca4877b0ef42818436822f143c08b85089797173435f457f8b9a15fa5b9c483179515262a4861a8013317c6308c5500122dca61cc4c50ca50bde4fd826705ed30de2fd8610986b172c2c240ff81f603fc285424b85a6092a616c58d05a63522243c46d090d19b61cc866c98570b9414548378c02090441b463f992a0d8431f4c298c4a2f1430d4ba7974e31742c48c62974f16342c58c8e972f2e5c5a14b8f971e2cda3efce3f0fbd2e5e5d3817d172d2e3e5c7817d173924ae4958c29125a1684497492b8b7a16bc2d1892a985316cc2d38a7486830d0406649fb807e27ea612c26d00dd2ca65948120983f09845f34b0d99a2094a546c0fd02411aae1ac819a85ef1aac17b49fb84ce019a379c47115191bc60b7801d0de105065c2814115591bc601983e68dbb00d40198b0c8d33085c17082508c9f2a4c0dc81988c9b37bc1f78427801e0054143442587622a72211c61b054e18944fd425785d2095a201c051127d09fe2a08dd684fb0b1c201408f836e05ba046c3ad08ca016c03c81ab0cc6196c379869b0c9e108c69d815f011d00262e182cb08d210f40048291000e0014212827d0d3e1bc2004c43d0522170c16580e308d20024046864d0d321b7413f815f084d307602a8d5c983701fc03d82b70ee90e4623283ad07d90e261c883890c2130660d98134970b051c0a28b84981f303c36a4c1786e20d1a609c0db00d530463238068981f1b0c3604c0d8a361caa603c06100ba3016256854109a51e4602f805d0be20cda395c72b0f2120de1858361063d20be030805f00ba166c2f8833a8e571cac2de88368e5720bc030805f0b72149c395859a905f169c4174c0385ca300610f828a963f165c58f4a238132374a242c62b090922de51188b68f67172c3d945c98c4217225c9c5cd17252fe616b8ce297df015c67e4be78d22191c0338005048d199e0a28667081232d40988013000637725f0c07517ad0be617d82f901992f0e3118bc28b93172430b4bdf8bb218625eecddb0c392f6e02783e497a3043c35e4bcf885614225e5c2df1c312f161ba837301991f5631183730c320b7c3ea4bc38a66158a5e0c07b0102115a5dfc07d0102143a5dec5f306692ee62b583d30af92b162c2857f0ad60f920a0c14702822b125dac35903e6067a37bc6f70a36148450444ab894e12ac0bb411d9052047454c4b938ada08b42bf4711816e1c4257bc1b702ed2b960cf819b01f6381a557c1bb032d0a5e13a8296905b20b45728af7155d238611188e09713148446c4b7f851e0e02593c3d3095212fa3d4c60b033d1cce399877500ca1ea249fc081164d24f649e851b127d27be28e89ee95eb05ac57a4b6984ea0d3a55dc0b515752d8e0df810102792cb60e08176965300c45ed4b27876200da592c00b0dd52aa6171828a826f04dc667833505ce094a470caa911c234a210ac4b502d6085454e850e842b1424285843102d60852591c1690a15096e00b825b0f092bce2c7892e8e6f2c442fa46f58dea171212dc25b15e61cdc61a4b21844634a2588c30d1641096e12d8b1096430c3c01b4b1f85d2094a57ec0591bd52bee57e8a9284b7099c12d8afa963312c418785f4962b026422a4b1198a61cdc5844b0d86220eca224c05b08912bfe09d84d281fb03f407f85f489f313e430341e98172032410141df83d2077a574cae918a609945844afd837a066240bc1e3019a024440b4af5896a142a575c361179d2ba6131826d15f528e626a8a3895cf12cc21847a7802e1e9a570c9610452267a56fc5d31ad12b660f683c6947328e428a8517146928e652685211471264627b8342892b125424880cc8ecb26443b2456f8bea03d62b780f495a70f3c25f49118a362442568c5b312412b3e20f8e44959b29bc28d8a58959717c42cc4ac78dba193252fc51514bd25564aa85151299295e28d8a5695870cfc3034a2d85e628b245cc51b11712b062b285c4948f146c2898a46957f146c2898a0e957b16cc47f498d8a36263215dc06105752aee064849a91d316f44744ab985e60bc447c499188f610ca4c2c9910a36144c4c24ab38a4e16e227cc4f906850f6e1ed858092ff146c28e897e9303261c2908980947f28fc28d8ab2956b12b42fa4ab38a3a28d251fca550a4228fa54ec47b086128be2b48580945b075c1c249919322261a457c8af145e14742898a2c8c7b17e431e46f7940a147450840958b96025437b4a6594ca2a724c8c5151321299628d851514c92a7654e8a5495530bbc1c04aa180f6020405880bf1c911cfe00b873e953b144c52648d78b7616f446b497b8b7625ea4bbc5bb12ed2a6605880bb0406390a3b2ccbd08661d942694a9383320674072820288b3116422b43c1878200da546c3b10861291611183128e93172c3a44a2f948a145c5174a63842608c2463c223106122f6463851b0a3e22f2463ca530a46231a525ca630a36144c5254a6394c6294a545c3b108692a1e3108616944b16bc2dd8a24950b08a411388d495032a0428b8513147d2a06532851d147115c62b885f48dfb299c2898a6e8af315e45328519119115e6289851f11850f0e2f7824f0b3d0c5e35986fd062e) (ReplayFast.packedGroup 6 0x21405f82fd04620d8c5fb8c3b064e0d3462240bf8c16181c19f826d04ca02ec058807b0056006c03e835b024207ec05f82a904ee035439a875703a22e845b2817f17d103561368273003600ac090807b00fa0354205815d03a2043c5d04277817602c40fd801b0056048403d807d0f721d7439e810f171e2e841958b84817f02ec05881fb003600ac090826b00f601f405f87b90eba1cf408787bd171902fe00d802b024209ac03d807d017e1cd43ab81d116c22f8c0bf8b9a817f09ac05f82738e5a01942718760817f006c015812100f601f406a840b017e05762718740817f07440878b9a810b09ac13680bb016200ac00d808506b61f743db8739024207ec3ad81d1021e2e841548b9a810b09ac1368055017a02c4040807b00e2006c03f802d00fa0bf4118836317ee311c5b68c3b18920cac1938465075a034401d8bd5188a1fa40d580f90f4a0b3c1398ce880871dfc2fb808700460214661833f064e188405f87310ef20d7c3c1831b017602c4040807b00e200ac00d807d00860d6c3a8812103f6074408780d5104a2e2c5998ba9173a11940ae80d10b1a0b3467f40438c1e02f405d80b1010201ec00d802d05fa1dd4118835d0682010c1018d1509d613cc22a8ac4817f0d7c05f80bd0162006c03f802d0c220c0c190877504620d045e9879d0f36176c13b43418ef21dfc18487c706261abc68b879d1b490c8603d801b00fe00b42e68157846a0ada042c0870046330c3bf802b00360cfc3bc8085024e2e44275878f0a261e4a042c7310f0602ec058807b00fa02143a88e15032d021605d80b100fe01f40bc81d1021e07ec5c58b9f069a2e92011c0871986008c1908343010a1d4403d807d0c4213e40ab878708160352042c085064305541a1408580f601f470581968047330c043826504da09ac05e80bb06f6008c05f80b1068201ec03e834309e205540ab8197010a1d743ad875915d61d5a042c07b00fa065c042832116a62e3c1a687de86c702f4058801b005a0bf41188180810f2a9c043875283030994136826b1865035e06b81810f4620e43d080bd005a0d8c12985b30b7e210440587490a3a204a1b1c7a10f8a16cc5e9884083031e841b18023017602fc05880bd03010d8e3fb80d70f42212c004826d04ca015405e80b1010201ec038807f005a128c3f584b905fa1ed413a8c4d18d631a45ba8c6704a6102c23283ad01a20d941b185871a2112e605e80b106060d6c25c44a381ae1e84425800904da099403d807f005a1fac251835b16b20adc15e88290b9a2f3225cc07b00fe0af42e68c78894702f4058807f05fa1ed413a8c4d064e319206bc0d70fd506061a0834502cb0c0c57440d78ee61e84425800904d609b463c8165030207ac3da82970d4a1acc06b41eb8bf217343f041818fee1f3c69486af199a345c36a818103d61b04137c35f1b6507ae1a6838083031aa40af87ac82cb1dcc28f883881af34a43e7408580f600ac03f807d17f62dc4618817d02fe30546588bb0808701ec015801b005a01f40cb81eb0e02049c25e85848013010c01680bd04a6059404280d7017e01ec015801b00fa176c3e2826f09ee13cc2758127094600242af8197030216b2251c79b0b7e201a137caa7017e02f42ed826f093f172c251426f805a02f412980bf0162127c004879b0fea20cc40882f5091a2c3a004c00904de2c02251caa104f30f545e0400980fe09dc0408ba700f601f42c5858900122ff213bc2770b161624627427798e21634628426f8b1a2caa0b2c04302ca02120f5c35b1c85060603d807d151e195406a4165817a02c41818aa70f89010e04280d7017a02c42b4859b0476010c17683010606173455385b50f421f3c3f5822104de1a5c694404380fe010c0b2884b0f421fac3da82f104ea2c0a0b2ccc30c420c9c192861b098218f2021c5690bf202ec058807b005601fc03e85cd056e0af42be8bed06b60594661833f064e0c946a680d3008618f425c874515622ab45448aab154a1ec4551416580f601f43d087f70ee60bd454b818115ad052e15e8230810b1dc45ac808481ab2d745cb4085810a02f405d877106f5023603d807f152a0234548828f152d0236148829315e1021606b808100f601c403f807d03d6128c39487db10961fdc0a587eb0ede0d8456d8b0515362c745858ac904ee09d413c80d508ca0eb40d580f9011a02bc67484210cfa02140b244a381ae02f401684a30ad2241a251c52909451dbe03f807d160e2c6c56e45ad8ea21dbc2d6876083d701ec03f81eb0b9a0d5c15e4a9f817a02ec0f5837a907f01ec03f8b39166a0a3c59d4577966a15dc5a047e584ea0bcc61d4529817a02fc2ed40d798f2330c06b85288f6306b40b1c17d02c514a605e80b100f6006c03f802d046a0c0c15b87b115de2c0c3e382690ee9035e19e808681a702ec03d80d3152e14a40718d15153d034e06a80d701a62c3c68a8ae28f6301ec03f82b70f3a16cc41f87b104ea1f923cec79d183609d43bf4c799992210254aca9515de0a545814b1b869a2c6a2f3c5cb0bcd31de01a80330621225e2e5857c832b0f740ca87b2912731dc44b851b112531de28f852313b131d64fa851f113531be45f851b119122ee28f851b117514c61e7842d1ba510ae21585310a11160e2e683e30b05318e073809c98c315b411687b298bf))) (q (ReplayFast.packedGroup 6 0x102c0ae8b4903862cc47008d531c6a19cc65a8b410dd2191c1d98069096a001c38383ef168e1194701425785ee03e45a58a8901b22cfc0d080c9018e0154541875106361c3459a803f04ae094434c80670b0e165c59c864519a22d0c30387ef08d62d141de8b488ea32a2406c81a10ea22cd401f873300cd1d4607c8b4b1512036459f81cb1686102c0ae806f169219040e186690e43354c59842f795122cfc0d080c716760b24141831b0d950a0e5448b3f06fe0b2406c845d166a0bdc146828f05062ce207cc7311512036407c8b3103862d242378753167e068406380c101760154541872104d62cd459e820f08ba0574718831b064a2d0c2ca85f502120ecc5a08d471c6a2c943204721969211bc3a8831b0e1a2cd439087578d3201dc59c4751967e03640d08d050d1e2fe2365c0d906fe09b436583688397031c2cb8e2e82bb03640d080b5018e102c235844905920b3c59d8b39053e0c0207cc75303422a2403a80f916861624236840b0c661974135820f166903e60e6812d02b6072c541815d01f21d4c0638a890cba118c2348b47168a1d441db81a1018e03040048a891506117418d8e351682014420a893f16221654393465d81f201d40d080c70cb91d4e06480b5018e030454480a305a20b5c1658b39167e2cec10b87d3038a07045998b2f1662051469e8751966a00fc1358d7f0e8b0c6c12840d38376072459980d31691058e1688b4b058a2cec1058162843308642c382568433028c3a28b3b0e1a086459a4745858a1cf21b1c0090e822cfc3a2836316711d0616482d70e811d1616282d10e832cec5a580ef08ee35b239ec69916711ce63728cb502651cd62ee8b468e63177c59d465787fe10441fe83af1681190e1a68166849b06c402b831d0c62344c67d8d2100220932318c00b001a1ffa2bbc2c305b60b7459b8b3f041a0c74126866f108d09e65a580b708c611b42378469168e2d0c5a48b4507ee32f42978cae84572cbc1998b3e84172a2410582210b2e2d0c2c380cf017200fc205826b00d61fbc3208643168a09e43188b3b051e08ac2bb85e307622d1c221843084f303bc5a3827908be118c5a18597169509e60778b47007e161c13c8657168509e60758b33019e015403b859716960b4439086eb165e06a413c44cd81de2d1c22f846104f22d0a0b1ca8901d62ccc0778b47019e02dc2668b3702c61cc4129473399c235120b1c0cf151203bc5a380eb1666133459b80b70e662d0c0b182528e6703ac5998a8901de2d1c067866682c7033c54480ef168e03ac59984cd02c62cda398ca8308be11845a1815d1691133603b8145034a0b3412e872119ce11842318b3f099a2d22396c13f028a04f45974729858a0a3c6c882f68e031b7c1a18c9b19262d0c2c386f588160fca379c419168d1b0659e8cf316691a8600980151a3e19bc12346978dca1b9c65a8cdb1a3e195600882468c6f10242aa8b468c6b05e40b7460780ee0b3c68945ad829a2cf22afc2c7059a2cec6b98b388a532cf41958b3687670ecc6fe44f3967a0cac59744f18bc2133630a8b4a8437384454484b704ce00fc25c421984d600fc3f741639506086c10c816289870e6459e44c18bc62cea25cc0dd00d512de2048a8889470cac59e43a980da09941358b3706cb117459a43638d320d0e1938b3c868301dc6864323967237dc598432184c22a22071c0e305aa0984204848685532d04149c4430de509de2218b4081af162c13b80d685232cbc13cc4d1169109de000800d0f5d09ce0cb8b3c84bf099c59a415182a22cf20cbc25f166636240a68101032e2cc459d81af035a2d2459f83c704d3185470882638bc22d2a12fc1a3166205445b1419796c62cc40d181ad16662cfc07584b715b218da0c0c58f075211b41fa409186b602440cf4163898617d20aec4cd19a1052e06c8d1c824713941a540d785aa099432c40d388de1c8205fc9910c0d02f65ca8bf2811b146c28f887c810f041c0b74053810e0604029808703022bc2043c26904d6097c57c405384c62bb2016cc0f0701002601680090b5e16f42dd87950f0e172c13c402d9c8e002401685bd0f1d00b600485170b7a1e22004c053001200bc015801b005a021c2718b56810f02fc058808d003602ec04384e7040601ec03e819700561364093408d89ce136400d802b0246021c05d80b1017e080406b80bd00f601fc016874504e6034c30386090c160c0c0a5808c81a7021c05880bd0606021c1a180bf003600ac091874504e6035c05880bb04020024040807b005a01f404682351c8a132c26184c70c7a0c8c192815d179209dc5518aa5155a034c5588163151109de132826d1765023603d807f056e023439980d5107d09ce05d80b1040201fc4128b9f0e5a1d740eb8768811b01fc03d82b700fa2a8c552808d19ba2a220aec78d0a2a1e3a06bc3f7001103561498291175d02fe26f8052810b0dc46d940718b9e3292029c7c500120fdc40585bf0f41010e14b82750dea1a82011c40b00a5002600480bd0162035c043808500460c0c5a640238086008c04380b1017a0bf4135826d00aa020403d8071003601fc016807d04620d8c6218c4917ee311c5b68c3b04a60cac1938465075a102c068858717aa31141f781ab059e18d2042c04304d609b40118087017a02c400d807f005a01f43058607067e) (q (ReplayFast.packedGroup 6 0x4141998b3f180608fa167c5d70417101c1618025005600c400a80cd05162ce41678b3f04a6082c36044638b2617d2203cb37059a2ce416183c980620a2a1e1c2d51696005423b855e851f118429380731662132c5a18409051e2d1428083910dca0b46344852c851f3494019832900e60a3c59d838b0d062a1c1a4428f85961a0c5a54197836a065c1948b3e850f0c341e185708103118c2368469168e2d0c5a280810e1d090e59981a5063602c459d8015028a03c459e8327167e1d04365423f859e2ce2009c1b10c8a015c06e86071672190436f800b00261bac1698b37151238dc2c385970e0e2d0a0efc1b1028a071439981cb81ba071e2098068838b06c402b80dd0002001c001803f025e2cd43398d011c621ba42c387071686165c5a5846305ae344a0dfc261182506e616f8d26829f053c68a41a18dfe2cf20c1cb3b02bb177c5a540e1863a060c12540d399b60aca00aca8901a600542098b4681a700545a380d308c22d2407080d7898e2d0a069ca8902ba2ccc00a8b4701ba034c59b80d700ea00040058b31037e07045978b3f028a0f246e740d7802a2d1c06e80d701a62cdc0d0826503be19620aec015168e037406b80d3166e06840dc81b703762a245978b311c022cfc03a82d3063a19645f78261167a057459d854d1695037606e8a8881af2a242c380e11686034c59b81a10192071406b83fd104e0ebc5a28b4100f201041328c1c838b034c59b82d3048608fc59f82d1050e072a06bc58701c22d0c0698b370342105c5a0826501ae01045a58c1d00ee01e459c8393168903860698b37051e2cbc0e28b3f05a606840df8b3100ea00545a381b9166603840e38b4900b2117c05786890a9e14aa147c015168e0a3c59980e108be0da63338a88851f00545a3845f01a62cdc0db81bb15122cc459f80dd0e35005600a8a88849332d409842079ab62cca0e4c37d06d100560698b37040e072406c8b3303722cbc0dd8b3f002a353c5a14015863a09942c6840b185a005412441c9840e034c59b8265034207245a1858d081619340efc2d3167e0b440ef828799c201ba0e4c0d3166e09940e48b49040e06841478b4500f20a1c1688b3f0cca348420384cb165d101e169831d048a004467d42d1837607145998145165d0a1e20c828f168a01e40698b3704ca07245a4820703420b446a38d4b00ce2d0459a8005082a161c1438b67059a1dba168c07901a62cdc02c81a1019202d432086470c8a19a433b8e250d0e199416682c7167e06ec0e281c103962ccc5978b3109423804280854b02ce18fc0ee428f88320a3a06bc26505aa035a147c0d3166e09940638a83104e161c1478b4100821044035864119de1a2c59c8cbd095a3002147c0c9016a0a3a103c0d3166e099406480b5014a07245a48467168a081c1ff841116820a3e221849c840f02940e48b4908d62d0c103864108ce2d141db806b0072010420c8b41088637d455d41c981a62cdc0d081c7039206f45978407167d081e67780ad01a62cdc14785870d16091c59c8207018e0a2a147c669014a034c59b81a105a22cfc1478b49038e06f45978407880e2cca168c1bb038a07045998b2f1c0204c2147c467168a106441341e581b62a220efc1a1038a07041688b2e839706ec0e281c116661c8459740d381a6031c5418753167903e61a18b3e81a7072c5a58b2f1512057406980f883972cbc06381df04a21ce418d8a89028a2ccc59e81b7037a06ec5988e0116922cfc0e58c1883bf077c0698b2e83bf083c10b8b390eb202d459981b703762cc459f8b3d069a19b459c8b3516760adc14788d0839719ac339869b0dd2072c103820f042e2cd459c827b051a0a3c7168b3a8397094c58f8587168611ac37a40f9966606ec59f81bd169206dc59880c701f2094439c831b169633c423782d70ce2197434780db039503e659981bb167e06dc59887590192031c06080bb042e2ce41a6885103ca077c47b851f10f1034e544875901b205140698b4b0e72083c59a803f00ce190433480f903421d82168ce011a3d034e544814501b21d640d083bd01a61d740008003007e2fbc59a82cb05a21dbe59d87699a7a2ce23aec1450eb2034c06c81a10eba019c0058e328ebb057402a8759034203640698d7f19ea2cc416b81c1167d1d665448759165e031c59e875b065611723acc0c70ed20c6c544875d02ba05140328b4b16661d6c0db81bd041e38bc7008b49163e161c5a18c1908d61d623b4c0c704a2083c3ad8a888ec3347c0e08e008ebb2a2405a80c704d609b459a8b3d167611741958327165e03e46558b328e73031c1298b1f1686094418d858703422a24205875d169211ac2518b2f0e720fca3aec1c7039206f459780f916651d6e1358b348eb319cc37483f28ea31a24372415d8ea205745994751818e2a0c0a28b2f167a1d4459b8753865630e23a8c3bd028a2cbc2658b4301b2068402a81c5167e0b5c0df8b3100ea344c6908d0f0ea216a41fa806518b51d462c7825682bb06e40ae8b2e877b11b42378b4305ef131c5a4425789962d0a0e5cbf9167505760a28b33167a02d406385df19562cea069c31b018e094434c820f16722cd403b82d101f2034c54440f99512036459f81a1018e030405d8a8301f22d2c17b825704d62cd459e820f08ba38c40e583250636161c2c98b430bea) (ReplayFast.packedGroup 6 0x9b41328b3b1ada2cda13cc25104ca2cda12ac0a5015605342c38029165e082c0798d1f196a2f9c59b823f8b2e0ef45a5416780522cbc012802b002a08fa0a6c033029a0ff40b386f2847f36ac0778b3f1ada0c7459b416785ee03740148b2f036611845448033029a0ff41ff8029165e082c07981671a3e339465a80011821059e082831b00522cbc0a28b3d1666059c59b831d1c1a2cfa0b3c03104a90536082831b00522cbc10580f30062032c05c845b08fe11e4239825916922d145a38b37036601e406e831d167e2cf4672813f078e2a240a28b32820b00a4597820b01e6041422d847f08f211cc5a48b45168e06cc03c80dd19f50416544814d1676059c5a38033020a12c41fe8029165e03cc2638b49036604d465a823f028a2ccc7088d5a847f07942c38029165e082c5418c1f166e118c2cb810716962cc42378be0829b059c5a38033020a0ff4012802b002a0534077870f037209e20b3c2f701ba00cc08283fd0b0e12c40148b2f041603cc54181b308c233ec03a863116622cdc0838462820b059c65a8647151208fc59b81051676105c123cde1168104160188015029a0b6c082423f9512059c65a86470ce2336c1ff820b038e08fc59d80a5029908fe1ff820b04ca0016002806a838f09840df8005800a09120b3c029165e059c0d6c1b305ed059e0148b2f01e604d20a6c029165e015c10580f30066053416d82dd05b22cdc59f8b39036201dc6a88d1301ba2d1c20c83fd0b0e208433782b2829b00a4597820b01e600940158015019a1c3c06780eb168e2a245998145034a04bc5f78cb50002191c0e3410581022d2c2cb8252820700c43a24101841603cc0188cfb01b70c6c12a4063861e1c9202cc67f0d1e1a7c33d8d21041a0c7413d824505de0d9a014c20b01e600cc0808b3100ea036c0d6802916960b7c17582e505d22cec59f8b39166e07941a6805900c62d0c2688b490d062d14317846719d5018e06d802916960ba459b806305ca2ce4106820b05be2cec190858d048d018e06d802916960ba459b805902022cc41758b3f05ca2ce41a682df167607940d680cb00ea082c07980330d1a348433c865d1a2500a606d810516760b6416d8b39166e059c34680290b0e13fc345402982ce1a3406d810516760b6c59b805902022cc416e8b3f05b22ce41a6820d035a01d4105852b0cb6040c5a1858f00522cf454480d900c62ccc0a688608207036c0828b3b02020b7408185d3197e187a0b3c1011662036c0828b3b05ba2cfc16c8b39069a0b6c59b820d035a032c10580f300661a6c33c828102ce170c32c4105820a040c0188a83047e2cdc1688b4308c604e412a42d1847e2cdc0f28a8904da2cf40808b310206041410580310656101c12a423f864207942648b4908de06b402c8101166201d41058d131a1e198466d84cb1686163c0d7cbf5005106b608081a3966206bc24e40db84ae06b45a585110056009400a80db019a033c11f8b3702022cc403a820b0b1e11b41688b33034637bc5ff42d1819e384425b8487151106b60158025002a036c06680cf035a2cfc11f8b3700b204045988075020a082c0198615169206bc2ca8b4508ce140416880ae81b7036c288c23f166e06b459f8a8904c22cf46d78b3a81b70f2459c81011662041406d8b4308fe11e42408b490a222d1448f8b4a81b7199c5a3823f166e036c1e48b3908b601640808b3100ea082c2c98b4b090611f45a48b45035e12dc6bc4593841a116c0808b31041600a42c7869506821ba40d7859316920eb423d8b448ccf036c1e48b3908b602e40d68b3f047e2cdc0808b31041600ac2398d8d08ea2d0c5a58b490b1e06bc1a040db835a2cfc00a80dd168e2a2406d80d916762ccc1c7814e8c9b36ec59e45938e0e2a2224ec4c9169106b60808b3101e600c424e85930cfa06b4241847d0c9a2d2232ec16708ca196627e8643886e2d1227fc265151106b62c9867d02022cc40d680f3006600c432c84ff168a0a2c6598b3909fa190a27fc101166206b42c9867d01e600c41458b39069a13fc0b3465982022cc401981050b2619f4079803116921654326cb450c5e0d342af45958a1610da2c9c49d0a9a040459881ad047e2cdc02c8075020a040c1058033015e164c5a4859508be13445a145958066040c082849d02022cc40d68075041608fc59b80590a9a02bc0158025002a116c2c98b490d2200c45a38d7d16762a2413085db0b0e1a2c2af4593950611842358b431b861bcc5aa454d804a00ac00a80cf01ba033423b8b46893b0404598823f166e009401580151696127406780dd019a2d1c239847508e22d0c5a48b450a0215322afc28b1671153671587510aad12765a58101166206b41af823f166e016403a820b01e600cc018828b167208341a6849d0502170c5a2852b015e19f40b384fd1966187a295c103020211bc2368b49197e2d0a24ec075041603cc34e869b0cfa196c0b3846d08d213f45a18cbd168908fe251823e88c716542fa44079506118c5a5846d0b0e01d420582730c650b3e5a38e1101de2ccc59d8a89028a102c61242c38062094a11fc03104a1082e20382c300620944203820b16960b5c07c420b880e0b0c0798031041611dc240848308fa2d1c5a18b49168a0b3c12c831b096e08fc5978c19196e0e4211fc031080e0b0c16782591506))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc0f28b3b01ba2d1c00a8b2f167a0e64070813f1a2903860f28b3b05b62cdc16e8b3f04ca0b7c5a5858b01420382081c015019e03745a3800903ca2cec0dc8b4b0e1e03345a1847101be0eb45a2410185b6060a07cc6df072103ce0bb8b3081bf102c6fc40db80120054387873081a701145a4846b1686119c5a283b716662a240a2845b083212641fe8445088616445a0857d0822241442985af09ce242202bc0ef037101165998a89028a015c0228b3b02160294056805f166e2cf406180b315060c7466f8b3506020ab41cd40578012005402b82df1af9011602f8045166d015e5998a89167600ac22d8015019a011459b861504862a2401581450505011655b810280570ba41758b37156e2cfa014c033020a2d0c0228b310052116c235846516922d142828436805301145988029165e082c0798025005600540d58b4901a604045a580db0906033402b8b471c2236045998b3b1512051406f4057820a2d0c25b8101169606ac5a480f9151200a4597820b00ae034c0d780db1b3e06c4081c615167d03e60808b4b01f22cdc0d58b49004a00ac0818b3316e62a241308b3a8207034c0d58b49035e04145a1802906d22cba080c1ab1692034c0d78045166204145a18029165e00940808b3b1b022d1c08183691665040e06981ab1692040459d8029165e03e459b81af041604145a1858f020504060828b4301f22cdc2c781ab1692034c0d78029165e082c012802b064201640d28b331aaa2a240718b4681a703e459b8105168600a4597820b0202034c12a8b4b0b1e093459f82dd05c62cec59c83210bc21a2c5a386950dd238ac0c08b45085e2d02069c0cb01f22cdc0d58b49020a2d0c0148b2f01e6028406e81e5168e2cec0b382df05b204d45a58b390ce2163c069425581f22cdc0148b2f041603cc17582e5167e2ce40d8831d1aed040607c8b3703562d240228b3100522cbc10580f30a0a2d1403c810104aa2d2c1758b3f0362359a12ac101008a2cc40d58b490a0a2d1427e80f9166e04145a18029165e082c2c7824d08522cfc2e182e31671040606581ab169200a459780f3014203740f28b471676059c16f82d9026a2d2c59c866b0dda095207cca890202161c0148b2f00ae03e416d8b3b03ca082c1708b3900ee0b9c59f81b11a26343c08286f5168509560228b31020a2d0c27e85050aba2d12080c0f905b62cec0f28029165e0b9c59f81b105c22ce403b810081f309540828b4300522cbc079803115121024161858707e61b9465a82510636208407c425583562d240d78029165e00940158b471aaa2ccc0d28a89028a06ac5a48045166204145a18029165e082c0798ce5089201e42028b451682141421741af804a00ac00a80cf01ba033423a8b46835b01dc69a8b38835700a40828527008a2cc408484d28217193459f4103849a2cfc59e838b1a6d036e01880770abd018e2c7832100b337bc21383f4808b01140318b4b00522cbc03a81051686082c012802b002a0b7c2a68059019a03ac0778a8916662d1c0a2845f17ad01660318b4b00522cbc0d58075020a2d0c02b820b08b611f423b8663168a2d1c3748058808b018c5a58029165e06ac03a81051686015c1058b3b03ca036c33186e9008a11f423b8b45168e01661d684b707d901160148b2f00c62d2c59d8059008a2cdc18e8b3f0c2a2d240f281ab041601d402b80db0cc61b44019852d09fa140432140db80522cbc0228b3700b20c7459f8063169604145a1846b015f18545a44059967601640228b37020a2d0c0148b2f004a00ac00a80af08b6117c0668e1115121c2c59940af96760794081405983ca018c5a58045166e00a459781ab020a2d0c10580f30066032c17582e5167e2ce418e834d00b219740814063808a2cdc0148b2f035604145a1820b0b1e11b403180af1676079406d8a89063a09e459f40af80c604145a18045166e163c0148b2f05b215dc59c4063820a2d0c0228b370b1e00a45978015015e042c0f2806316760c7459f82811679042e0828b4308da011459b858f00522cbc0d5807500ae082c330866319b61ba40858b3b064206ba085c029165e011459b80db167a0c7459f80af002a0a0206dc10502162d0a057c105168611b40228b370b1e00a459781ab00ea082c079831b19f6018e0828b4300522cbc07980250056005406780dd019a2d1c23a8471169219445a24045806202bc03181e5008a2cea031c15b015e018c01880db0205018e0828b43005200c42368b4b05d2018c12c40af806202bc173818386860942085c46d020700a45978075035603cc1058cfa815f056c0828b4300522cbc012802b002a042c174854d015e116c22f80cd168e384416780ef1666190459d8a890cd2354c0a2831b050502be014810502b6042c174854d165e06ac03a8057041602bc65a8103108d042e56585990bde042a0a6c473168d04160148b2f035a00a4597810503062cdc59e831d167e2a2412a814d0b0e0c6c105801504f209ec59d828187160dea13dc20b03ca09540a68587151209841a08b3900522cbc082831d167e0f2413cc2dd05c62cec59c81e504c20d020c1c14d020a0c6c01885971a66060a12aca89020a0c6c0148b2f0062005413c8255028a0ef459e8b33169613b459b831d167e0bac1c6837a84f3116c082831b005600c400a8279016e) (ReplayFast.packedGroup 6 0x11ac36f8005019e2a2402a83f307ea10240078e1103021baa002c0051686132c0028b4300c600ac59c807f01422d1c0028b4300c200f400a80a3019a0b9413140a3807a00145a180a1168e1204131402b81422d1c0158005168600f40518b37058e2a2413081e500aa01dc1a08d130b0e191406c8b41075e037c5aa826281bf2a2401e80a3166e09840508b470c8a03645a08005082e2d0a06cc041081e12e2050c02b000a2d0c030803d01462cdc1638a8904c2079402a801508e6036400480cd05ca2ce403b80a11a260d0432285871bc210545a040a181b200145a1806108e6005400480cd05d60282057c1a51665028659f81b1036a0a42031c4c7165e06cc5a4402b80c62cbc22d80051686018401e8a89002a0ef45a580a1169211842338b47168a1064681802b040d028600280d680c7095c002c06301560012031ca89007a07940518b37058e09842c68182800b018c02e80a108ca11ac5a280051691028601e80a3166e0b1c544826103ca01662c68058800b00145a384751512005468180a107fe101431b82770935028601e80a3166e0b1c544826103ca121c5a582e50b1a2ce4345869519de1ba432083f1000e06fa031c005168e00f40518b37058e2a2413081e5165e2cf4050858700c62d2c004840b030611ac5a480450ab602bc59f8205071a30fa057c261063a092c3488cef196a19044108003037d018e01e80a3166e0b1c0f28062814300f40518b37058e07940508b4b00c711b403140a1965e00145a3803d01462cdc1638a8904c211dc2c6840b053609f467b8ca1168a2d24022855b07262ce43458cef0c8237845a0841b0886126a002c3eb007a028c59b82c7151209840f2801501c60014204845f1696028459c807f05ca033402e8b2f015e1c8c06e40af836202bc59f40a181462cdc544803d04c2038c5a583eb000a028459f82eb01be02bc5978db700fa068a057c1b3015d037e0518b3700ee117c5448409007a0b1c13081e501bb01546cf40a181462cdc106807708be2a24204803d058e09840f280551b3e117c5448409007a028c59b82c704c20284122869519de19040df80071b7902860d880a08147028c17480d99696177c01e40a380be005406c8b471a062d1406e80a31685037606c8b4700be005423980dc814703645a3805f002a028c5a4847501bb002406640a381b22d1c02f803d1512005400480cd08ee2d2c2c482cb19ee028c59e40d9807a0bb4260403d807a2cea051c19703662cba050c31b04e62cba036c1031665016e20484b880af1cb4599403d9512002401e858701e6015c59b81351c62068459a803f00b62d0c2c4840b169601ac23e864101f22d1202dc2db1512053c0a64057807a002400a858b0b1a2d2c5a182df057500f6544805700be2cdc1328797167a015c01e80c31a8100f6544805f166e09940308b4300ba00f45978029002a2cfc41782d30362060c673845f027e1cb459e8b4716660e6468a405780122a2401480151506015c02d826504d62cdc59a8b3d1ada0b6c386820f065633cc22d8325007a0ecc5a0806d16862e1c0858cad166501b623f861e80b7015c5a58009002a06ac02d8b370b3a02846b880cd1672038416e80770d162cfc69084c7077a19945a4405b8356015c5a58009151200a400a8d6d08b60fec5a18acb0816016c5a3847108ea0d8c5a28b49075a037c374864b01461c3459a803f035e01b401e813f0279028e54483ad01be1b94366807908160b6c18d81670c66036401e8b330666028c69b405b9512102c0048029150603740d78b35041e0ecc5a0805b00821ba432584b883570024544801503562cdc09a82db1c622cd40d081af16861c3c0a78b4683432a2401480d9007a068459941af9512102c01f845b1ae906ae02b8b4b00122a2400a82d5014235c40668b3901c21a2c677864103562d0c236818283572a2432b8a8900d601045a083af082e0ff2050c2d500122a2400a80cb08b602840c18b430e1e1cd20c1c40b070d028654480a10079015e0048a89002a015c16f8b47019a0374240847d16862d146b186e719b6175c07987ef007e2cd47188b370d161da2079ca8904ca09ac59b8e311669016e22f84011b3100165a18b37058e016c06e845b0bc22d2c23e8483168a2d2403c83ad096e33b4014801503662cbc54483910dce1ba466d864b00de001409f80f2830306a45994167836606d4115414f829e12042ee8b4a829f041400a880c826b00540828d6c8267052c31a8b3082170514279410588a603ac59980ef168e040e59e831b06560c9c59781df167d03ce18d813c814b01e45a240a383922cfa050c0d9166603745a38015020a053a01ec0f3165e00240f28b3b01ba2d1c00a80e10e1e2d0c20580a50142028c01e8b491afa017c59b84ff0b1a1a8434b83ee807b03cc597800903ca2cec06e8b47002a03843878b4308160294050803d02060fcc02f858d166d00f620586e50dd232d43258133007a0c6c00183a8820b079459d80d909862cca079c0d91666079459d80dd168e005409f84c31a29038654481e516760b7c16d82d916962cdc59c858b04ca1a2c34a86e901c22d0c20585a881c32a240f28b3b05b62cdc13282df1696162c16c8b390d161a4434482dd167e036459980e10b5a00a400a813d09a20c6c5a4855706d613f407940e181b2)) (q (ReplayFast.packedGroup 6 0x2cdc16382d3059a097459d8b3f16722cd459e838b00b100360058b33000202b400280b11512005401e8b3f05921d0459d8b4702060042005c001000a03ac59d82c9167e0b1459c82cb16960b1c59b80ad1512002c3808640801700140758b3b00062d0c00082c9167e0b1c59b821b0d81000e00082c9167e0b1459c82cb16960b1c59b834319350006002800100822d0c005800300aa3842005c05716762a24130800b166d000e0008057000a03c40068b45166601045a18007165e02dc544805b166e000c320866919de003c24b80db01a62d2a007c8270b0e1954098400d800e2cbc23484670019000e599805b166e001c5978a89028a015c00280f11676011400080411686033c033800f00062d0420a85870492307a02dc045000a02dc1b28007165e2a240a280571676011400280cf016e00544fd86490d5a016c59c83b50e522cfa02dc0571676011400080411686326c0ae400b80ae2cec0008a890016097a02bc001000a03bc02b8b46808b000418d8045166e015c0038b2f000a2a245a38e1101de2ccc3858b3a808b0c6c0558007165e00140678a89008a2cd402b8b471c2203bc5998b3b028a2ddc4fd405780822d0c02ac46105ed011600280b700822d0c107823f04a501060038b2f000a117c236846b168e3844006cb4b008a2d22005c20f000a02dc5448253001609b459d400b800a02dc00a80ef01022d1c5a5845f0b2e2d0a000c00b00022cdc006803d86862a24669875a801b000459b800b000e2cbc544800d027e051459e8b33064e365a006c007165e00f4057803d000e2cbc0d98b490016000459b81ad001a2cec1348004807b000459b81ad000e2cbc00280cf1512015467a8003007e2fbc59a831b00ad00060028007165e2a2400081451666384407584c08003002c0038b2f000a033c544803d06fa000432380410d0e2ccc0d2814b0a3e0772000c4ff000a033c544806700c6000402d4041871a2cf201ec03d167613fc005804100b600140038b2f034a2ccc70881b3169213c40054063800a001c59781a5166638440d98b49019e2a2403784b701ad016e01e8b3b000e2cbc57e8a888083001c5978005019e2a2403b8075014e2ce459883c50d2500f627f800b000e2cbc00280cf151203ac59981a50d262cf418d838b001a01dc03a8322801b001c597800501d62ccc0d280cf151201546b5400b800e2cbc00280cf15122cfc0d8800d167603ac5998145001600f459b400b801a2cec0058b3f00232a243868b35007e00140038b2f01d62ccc0a280ef168e06c406780550d322ce43038645039500360058a89001a099c130805b166a083c59b400d800a033c5448055000e2cbc59f81b1001a344c6908d0100822cdc18e806300222082020c00b1512010401f8b3500af083c00280b704a101060058007165e2cfc0d88a8900aa0014067800d0dd6190405b8029002a33d43968b331c2211740358b34801f2a240208056801b002c59f8007165e001405b80b3005201dc03c8001001a2ce45a2800f166a08442018b4100b6015c3208cef00c6117459b4063863a091202dc005016e2a241308251166d015e00280cf151200a400a80d900ce384402b400f8016001c5978b3f1512099c0078b37063a1df2007c7570017001c5978b3f0362001406780b3151200a418d800f166e018c03b807900162ce45a2821700d22d042018b3500b62d1c70880ef16662cec0a2806c80b700a403b8b39042e01e45a280050166100c59a800b00020c6c0038b2f00b62cec03586410cd22082035ca8904ce0014067841300d501b60978ce113f501a6031800b00020c6c0038b2f036200140678a8900da2cec07780eb168e2ccc20781451c6601a2036c06300ea2cc4005831b000e2cbc0028a89005200542f18e1116660dfc31a81d880c70c6c0038b2f036200140678a8900aa1bac68986410d023404036805b00c6091c59d406d800e2cbc0d88005151200a400a8b471c2203bc5998b3b1aa60dfc0994063800e2cbc0d88a89000a033c05980b100522a0c02d8b3b167a0c940318b35007e099c2098c1c80c7083c1d9405b800a2a24075806c801f001c5978b3f036200140678a89001e00f61328ce6801f2a240028007165e0514599813f04760ce459f81b1019e00a400a871b049a0cec59885870be605bc0bb81ef001e131c3eb802b89c60d2a007ca89000a03ac59d82611c22001c0678b4309a6102406e85050149001e00280cf151201540148015000e03bc0758b471666003c36f805b00561cb40858b3d166e0ca42658b3f1686069c1698409087100ae015803d166d016e00284cd000d016614f82fe8057128c01e802b166d00f612b800f0dbe001400380eb166603bc5a380cf1512102422f85a907220fcc5a58b450b0e0e4c59c82cd089206a424e402b801e1b7c002800701de2d1c05b8a89150604142c38653099e2d0c2668d5e801f001c541800f166e13146688d330a52003e3208a8904ca001400380eb166603bc5a380cf1512132c2648b431692102422f81a900de00f409f82d3167a0a3c59f400784ae001c3208b3b00562cdc163858d0992003c5a440078052005400381510279001e59d802b166e0c6c24e82c715120984002846b007a06a45998e11096e016c0e380071b7a1a5201ec005019e0162015c029002a0544251813c801f) (q (ReplayFast.packedGroup 6 0x3252102c1d90c060d2c05fc4e503b202fc19f82018f76005c3c282010b562012100c01717ca04562db8800817f005c27281151012030c059805f0f0a02fc1818052817f005c3e886ef060e1e1400c8027044208d44188be50d5e201435d860104820c7c1af86210f9202fc55941e586b602642e782c083bb0d6c2e6862683b7188c30c4115822a07660ee81e503b2076c3a141d989ca07620f7cc07102907960ec81df89ba30320eec13f03b2009400c81db024e13745b741db89ae07660ee8159004a00640ec86cf03b6049a0ecc1230dde330c3dd801709aa136c39d81df03b21f420eeccc30f76048c0e6801703be07743e841df80be017419c879106be005c030805f07061b5c38a859b0c0a17f440241dd8dde076664c87190db61ac41c2822105da07620edc4e11819056602e8159105a1cfa0ecc05f04b5059626c87f28247048c06180b300be05943c041238ef6138c091417f94fe2a120bdc17b02fe05f45d5417b800205ec5b54193944a1fb453b41818302064c10485b31211072e1f483e50393172c2da41c78eaa0dea0e2c521141906fe64b84be8373188c5ef41b5896a12cc01b41b3809208d20d8c0b5019212820d7c8d50a36234a0b6c16d0a8607c20d6c5250a42229206ac0d5000106ae30c8b730c3506a604c85cf08b1069e0218488834314cc153418d88fa10c20a2c15b031901061ad8145008206442bc8041028a0d6c0d041a586c2331c41b41a3838605ca0d0c4d9116d06462dd814506b606840c8851f09ae144c45341a1808205141ad88b709ae22a428c8a16832f06ec2a44191828a01041ad88b6831b303c1c141858a2e22ca0c1c515118506062d78208822b180c1a2404189c20102022c5391b35010608a84d509ba137c0a28041008a148c137818110da16ec434418183a2043c0c08519149906061c186d50dae333438a8314808b148c4ba85bb131d010626a814506b6010444685151115010626f835b09ba13540a28041117e16ec45240418a961454461884d112a011402086b8822b13540a2835b06ae045426a860b0302148c4f98865138a043c29c861b0612057c696835f1a31060626a896f0a2a25b208ac89d0a2a226a088c11518ae0444087898e822b21b4427811510bd05161ad83570c161504157861b028a05320bac5230a36223a0b8c88b0a3e261a0b3c1671842177c61741678bc6177461141638a46220a0aecc750a46146c44f41519102148c48a414f918a148c5274145895a1834305854118be0abc30d814506ee142423e8dd509a616442ed414d838201da0a5c7bf0a1105162568541055e186c2fa81438382021a09ec7d7099237540f84135895a150415785c71baa04ce3f884d2826317b42f98c00825f151c7094113837a36d2085c0310215028e31180a280cf063c0334069830a01a2085c01d042904161868570820718ac40c4101875e0ee425f40f7969e0e5407b40f981ca076a079c04d0da503c602583b108960f9a06fc77718fd035e06b80df134101ce2a082af0f9201cc3eb40918c4a0242071c6a7053903860ad850e81af035c4cc84d9131903762b487b281af037406b40df8b7a239206ec4dd12f5036e6d9800d1ad1036623e8d6881af137c4d040d38b9610b41e88456819f150c59140bb81d6080a058c335066e0b9c58640918122186a057c51f110902b628e89448157152c45c40a98b6e23ca053c9dd0a362792052c11f097a0f02051c53b0143175c30b409d87aa30d2048c62507460e845b98618810305bc0ba81c30a1101e605b884280ef366c30d407588ce3822037c19b008e0662036c0b101760802035c5c517d60d3a034c0fb036e05c2033c0e5008e0272001c2a50005018e29a8b2280b71b242c0405987be12fa02bc56907b5011602285bd123901166b485fd0b7616f4022891d0b5e01642dd85ff00ae14f4153837909ba26ba02ccbe51045015e2eb85d90b7a16ec004853900ae124c48040578c461d8c26a84dd141e015629188a6808b298426e8a1a808700cc010812080830444089888c807f182430783a0807b2f645dd8143162d00e631583590ed900a61838bd0802b3614189401398de148c28f8a548023173c58a400f8baa159c021400d85d63872005c3590749001e0e08aae800b111c40e80210ff5000e0c8818c8003003418d800f166e001c5978001000a000c3868b3502c61cf2001c00d0636003c59b8007165e2a240058b33028a00040568005019e2cec07882cb058a000c5a58b391686324c10c8587168a2e1c154400d801e2cdc0038b2f1512002c5998145000200140678029001a2cec16282c900062ce459f8b43042e102c61280110c82364c598400d801e2cdc0008007165e00140098b3f001a2ce40b18b35041e0402006c013167e003c59b800d000e2cbc544800b1666051400280cf0052085c0088b311afe00e401f8b35053e08c2009c00501de2d1c0078b37001a001c5978a8900162ccc0a28001015a02a406782d7038a2d2c0338641002631ca008ce1f01223302007cb3d1512002c599800500020b1c59d82d3167e0e2c00682d5169602cc1e18b470826003c30a8613068a2d2427c80bf0a9e240a007c007165e2a240058b33028a0014067800f166a352c3208669000202a456a400f80020b4c59f82c716760e2c1668059167100360008a89001a) (ReplayFast.packedGroup 6 0x1562da85cb0ded00ae2dd8009005602a402a8533020605920e5c5f9145e1b740e58bdb00962ed2161cdb30a72040c0f742bb82b223a2159c51b12ed0ab611081590d6223a2154c52112e50a9646d86b111d90a7e291851b10fd01163118044850717fc183876a84f3180c0c04271801212f408d805a829717bc299814b00c1093e1ad8b50815702ac4aa417587a2225a024c049009a067a0b8c17502e106462de828282b3064426b819109ba09f40c881f50bf200242b4874907ee137458c8bd3049e0564517841d04e21fec13f88ae849b147428985bb140d064613d81f50bf200242b48b1903221294082824d07a609e2126c569145e15f45e5824c850b0f7444b41918b7616f447f81910a36240a0c8c5bb0b7a23fc00481f50c46021405181b904d20a1429c86230bf2172c6c781df032208341ae42738b961f9c61a811b04e50a763158ca2853706d428442918b46245a147c28f1216149443e428f8a46148443d42858a4223f2141c5a311c50a062d1885a84e300cc01086bf0b9a09c213ec5bd0b46249428d891684f716ec142424d8bf2002412642798ad20f8c06042778a6a158a139cbb90bf200242be85ef049909c60048159040a15f2137c81b057909b60ee862c84d70f8c102426986f214f430d42678a26146c52442658a42293a131c4ad019d098640786f102a5097e28d8521121908262fd84a70be903062fd80c10411096e02082be83670ae40d982bc84ab145428d89de849b03cc25f41f58b5e0932006c1f500190936301818109ba095412642598fc6046c01b42578a3613bc48a42558b7a180c0c0851b09ae2452129c51d0a3628c2128c36f018509362de8922849716f448a420b9362146c4d641ad895e082a054c0a9035a2812124c35b1b89091e28f84d51441091631581f30015015602a88a50a46146450741a7834e2a72121c21f0511038620f80e0848309d406b41fb83f6149428f8a0883f722a428e88a2827b150409e40b9817203240fd423f847e090421e843b16f1090663d844116f508fe5be8c83087e31f211dc371153e07ba11acb2d02ee14f415340a18a8e0282013c027033908ae0058c17074d086e596854902ed086629e81d8842f1b741f340038302136400141b986ee06e210aca090a2e285a05ec35b0179001e3d48077000e186a107cb630c9d06fe10680c51af6030a00bc017037d06d600b81b481e7005c07941ab802e06aa06dc01701b5024600b8090814b005c052405b802e016a106c0170ec503d600b80f48417005c2b7400d802e0032104c0170e6d081600b86c88403005c61441f7802e0be20f7c0171789078e00b893e83bf005c24a41dd802e2c420ecc017102d071600b85e682b3005c1e64141802e3862066c0171815031600b81e28187005c0664037802e00da060c017192d02ce299879915ce1432054c5230a42228a022c4ad1b66018c022400380062af4509405f8b22134a015c5230a3622a2001c00302b2146c062400389be000a002cdbf0a19000e05480b30006017c06080050a822854061802a8247173c65d40c3802e202c0914005800a2854015c51b1441001650a80050a4622b2002c0170c4614cc405800513da26d41b0802b128628ac2b28275018500ae3118533194e00aa09fc38104e20bb43e141238206059409184911851048e29987d9027e2f0a060c5af0005017e00180c1000616bc0e240038166284c0a0800300be056208ac5410fb1017e50988030a66048c3ec810302ca148c455835903e6121408a8d8f08a2017c0aa819e82cb005c0518c288007284c00181598a36287a001c017015225e405981411426200c29986230a4622ac0018005854e0ddc1bc84950a7e1d8a001c0170c4614cc1848a27100626cc2ff8003014637ec30d80770bb2070403187630d7a1434653810d000a001a0a0ca130a42282a054c0a91392137c28d89ca827f07dc02f4123802e17ac299842b02062f141534115802e040c242803909222f12054c9cd0152273a05fc28b18560b8c30c40b3817e02cc26f8abf142103162d98902816702cc2d985151201015628a805481870c2c56f806a817f02fc50980c1942a16dc47f40bf8a2a28642d78a1c817b173c04c82be8167145450c40618a6637ea02fc1f116c61f5a015cb2300ed00a630d861706be174c1a785e90b89009e57b819e804b03ac3714017804a137c00b4025802e136401540178402005c26b81df0f150066315835919f1005e05e87bb00521cac03080bd002e1b3c02f813f004e009400c8347024e148c0ac81f30dc100a603080bd002e04fc6ca4017802e02f402f87d119321c4c66680290f4e231c377402980c2005c05e805f0fa2135439585ff018a02cc05f84a10a3a1fe41ee8c6d0dc200a437740bf817a005c08a405f80c2005c05e805f09aa1cac60385130ff9017e09f84fb00be36ca030c0bd0e7e138403080bd09b61cfa05ec4d709ba01863958c0d03dd017e1b8802680bb17ec6c7402b802e018402e85b90a4e138c26986cf095a14543fe4027804e0064015820500be02cc06182fd0462014a015c05f040a030c0598303005602fc0ec812300ba0bd4104834b018202f40b28140818302fc06080b3040607740fd4209840a017c06180b306062f1c029402b83b202fc015873e840b005c3c2820509c61e7a103c36116fe)))) (q (q (ReplayFast.packedGroup 6 0xf8c2c240a98152039218ac5f70c4201c2135c4a70bf6252c531424384d6090a174c3d107c2077215aca5d0a3629ca14ac9290a36246a113c2b5056508961748513122102461ab8090815f02bc4a68523110d03562ba817f0a36089c11280d4844f06bc113827681ab08a446d40018002035414a8bb682bf057c4c94313827606f45de84d28087010c0fd430b8c12183c1d3430594e2147452043039336146c4c742a593f2146c4ff4235854a08d2057c51b015d01fe03f807b05790b9610682e485fb2efc21580c285f315145e742118f8608440f240f381e600d601a871e856b0ad45724211842202fa070c0e11be50ae6020835c830b144c0c241cb8c56072a0d3c47b034d029608d80a484e3047c138429185221fea14dc1e305350a2609c80b0850f188c30b8dd90ac5095e5c884a700c2068429982570a120ddc23e80c484af01840d08bc306ee376211ac2b90469090e2f78257097d08161f183d30409087608d8176835b06b401b85f307f2134a044c23901120a2432f8243043a0a1c267833a81230dc404842f78bf22e02174c9130a2a2472056c0ad0a42146c4a340e381c61ad2011cdc30046107400142e79b72141c00842e58aaa077c1bb82a685c721bc210886a80bf17bc02f861e85c311dc23a861c85bf084c6e040ad815a253216ec30b1879079e13f854103cd0b5e10f80be85ab0dd40b742d39196147c53742d18b92176a095c8cd0a4a290208bc11708622a74064812b0a150aee15d8a7683cf1fc40f342cf8cbe08e430c42cd82e607040e1861a859703545d6428b9c8e0a2a164c1a1041a14cc03083771be20012163c51b13c50b1629089d884cf099c530851514a107460e882c503ae2322162c86703a22282160c84f0a3e21c215fca2b141a108450e41d583aa213a15dc9e704ea257a0c8ca8b084a064424442a994ba0aa44ee41838306293428c88be84c71ed413a87ea83a7122c13141d183a607444ff41d590e2075443342b98a32147c51b42b398020ada156c48f0aa503d607a859e85431d940198434835b1c9c0d6803684c728342468a2083df07bc13141fd816e031c0fe426d8542077c2e840df81be09b465c8b1685570f7424c42a984ea254a0c1c523030509b65c1840116250816102826c854b147428b852511810a7e106853300c2001423e843101660a46019816e830b14640c2428f83ca02f416c8c00851709fc157842d02d600da141c9350a3624da125c24b0a420a0a142c07f00f62d6a141c51b147906564fb851b13f9005e0ca83dd18c208bc00b428180fe01ec15f427d9312146c4ca427b84f6146c29089f084f727bc4fa40558c4601520a4c149148e297a13cc0b7051509de498851b126509ce28e89d084df259c28d896884d3089c418426591de146c47642618ad218b212fc8fb0a3623e2012c1e5004a02f212bc11f02360812129cc6d03c60042125ca330a3a294a03cc079019908d613288b0825f04bc1dd4057906a015a0e2c1750389044e0768112841b188c13441758ad605d20fdc4a915a507d61608d39057d029625d80a4825317cc0948798832303241304163999625620a8c9d70a2627620a4ca47149d01266d6854703dd00ae2d185bd0092056447881590092052401585bd03ea13a43a488ed0a4223aa0a4c5a30b7a01240ac88f102b2012411a81f500561d240fd40498056135c02485bd0b5e00ac0b1814902a1058e01584f502a301242de85af0c06092c41e828310b1052612b89228137146c4914049846a00ac04d87490b7a01240a3c25f122614744854127932e146c4c5409b805601240c8827d07ae049a024c02b09ae00ac27a802b02a21d242b481490bfe16f40ac8603068e012430287190db6058c110857f05fe083446d88d31572215c04d8675028e2c22106c52110aa0a0c46c41638d622e2415241518b7a00ac0a884d7052105460c8828309ea0a02093c6750d62043411084bf0bde160202bc5330146188c6fd85d9041901263a4835903e6006402485b500ae239c0cf86ab01f6049a024cae500920aac182414982a20524274802a82a305442de82910b7a168c0b14151805605443a482528137234c04d88f882a316f42d78150846b135c01541498056135c11a412d825a052211ac02b046a20aa132c5131165098e5ee83a484a716f4147424d88ea071e23b81c6846b08d43a4827c846b16bc0a7407784c6150403b421584a6099451d420b92fe26020fdc1fb137214844dd42079382146c4de41fb8a3a146c4db41e784c612b457a872e8397079c13b414f9176053a046c29f011a244a015c02b04f5042e1ee827281cb09bc15c40a981ca0af2015c0a909aa00aa054c5bb02b2072c0158003015207ec2538003015215a42fd862d18ee042c1888cd1081a1fc413f41cb805613540e541fb849a08520e5c5bb0056000c05481fa8287173c61b41298a66050c15340a98ad20a12011c0230251021e25285090a1e08242a18086805709e42b4802b11ae16ec156857e805700ac2dd85bd11fd015611a81690a6601da015c8d704f200ac2dd8521057617fc358860504421c4c38c85b50d861b6c2e5894113d6081c4e3402b805616ec13c85f900aa0acc14e85cb0551015601585bb04f217e40ac8055053a172c05482210d6214844d540a98bf20a742e581ca80ab015411086b10415) (q (ReplayFast.packedGroup 6 0x9600a8024811b017400a827b028e092c046822f0415022e02e828d01aa05fc28d8334802b00ac00a8303002a082c00983590e2e172c00a808b0a36237c2d98994811726242d988da80cb259428d8962802b004c1ac80150bf2019405386291b160232032c01500ca0ad402e801500ca0bc414a4065802617e41ac805d0c52362c12582f1028d005600a803f807e017405682f10136245201fca5714d900560098359002a1c5c04940158126017411480bd0612034c13a801506be368a00ac05d04ea0194114801505da00fc04586a90d6a056c37c8acf1be5034e2d980d1924e146c48c40bd8b6602be47b851b11e90056184805d0452005414b40ab852e1f04352408b80ba08a419e8d29107601be4d1851b134901960378065044901be009835900de1c5c532406f915e004c05783370291019645785cb0b66052202ec0ab017a2994032808b00de01740578148817b022c03785cf00ca004c091862517da17ac17c80cf03ee0842056c2c713b501be009808b015601bc03281af0b6e0cdc0b140ab8156022c03286290bee004c1ac8d8b02c616cc0d740ab80260c54045c065015a004c1ac808b0c522d4410a85b3028d022e0158a3e80cb0194055808a815f16dc11240ab802600ac51f8011159a00ac049c5b30529022e032802b00df254c28d895c80cb024c0568065127a06bc17a808b05060d840d28d3100de1b54666827704d220c40b182210391022e049893d011609dc0d780ab044203540b180ad0b9616d404ec53f0a820b42039c6210b9616d46618ac3013a01ca055c2f5015a019469486b5199a18e436a8621174634c41af86190ba617942a880090b66169c4ac802d00dd024e0098315012502564d3851b1351024e009835b028e18845a885b30429023604682c513a5023628d8272811702ac0098315115d020e12a815080df256c28d895080cb24e428d893a802705c404680130b66053a009c08d105617e42e580130c2201940ae8357015e224c17888bc80cb17e441585cb002618441be82b8802718840158012805b172c2fb87cd0ad20ba455a402592da146c4b8401180221d341ad8dc501f601f402e8099004a00443a6835b1b8a03ec03e80990bf200b411683d101a6288c1df874b1bfd00b6008874d06b6371407d805d03ca00b40f282d906b600446e2805d0bf20b9c600402d9a8605da012c0bd0f8608b46a180d302ed00460ba801103da127c04c835b0b9a17e45c981c5023206740b58107021206a40fa857b0be9004600885f906b615846c5401180ba127c0f4801102ea10dc0128095172606d406780bb040609e43e1402580ba127c0898af50049004600880ed00590096116802480bb17e4091402d8022288c1ea84a0802f27a40328a03133e00b400b89c306c201bc02e8a710106290428b804514d10176016806f00ca280c00b89c306c2267c2a580830609005e00b88cd0a3e146453882c914d1005e0328a03133e00b4049808306be173c04c835b1092022c52d85fb00ba29c42898a69002e14c425387e3051e077416f409394821484182851714b6095c53440838106043469686af199a345c36a813f1b49020e04c835b0e9a06740e6814480df233428f806f14e100b64cf8065140625840168a7515c234a435a86a705e60a5c53c402d92c2267c0328a0305e6020c52083050a42145c52d8a690a66129c285815b005a0d7c0d0408380ca280c4b082f30b96020c1af808b14b6024c466835d0a3e0174538409380ca280c179808306be022c0858a5a8117146c28a8a71034229a2041c99f00ca280c1c086d50d86369413a8a7880cb019404185cd0bf20d5c04580931199022e03280830b9a17e41ab83371b1e0c12041c0d114ea296c04585b109ba28a2032c065119a020c03288cd00df13542918a5a80cb0194037896080cb0c14538851314d2146c52d8065138629e44f480e1066e29d2070c96104ea267c18384a70aca2b8418b86c50e0a038416e406580ca038c538811509de146c52d4115925e16fc51440e389c201964cf80d114b60194045c51b14e1019607189e91a5a1adc31d808b14d2038c43a852f125e137451487d700ca04b2045c08b01a3034426a892f060a0cdc2d98a7481c7038c53881150a2629a2071cc5509aa296a068c12b13d229e40688961133e0bc449740d1919a0d5c2e7892f0b6629d42fc80938a3e32a453840838a3e29c2037c99f14f227a4184806f0d8a1acc522892e80df0c2413a8c53069e056c1af824503e60d640cc810d0336039c041806f05da18ac0498961013e0d4c53a822901c60c62049c62b049e24aa045c51514b501d629985cf0c4617ac306850b00c2186c0e082eb05fa077c0498685178603ac15e403b8076034403a8ac70115000600082ca867f356438e433786b217e43d542ef8e9e34b2117c2ef045d0bc6178822f84460a5c6c28b208373028c10681b9018508b6117822d006d09766258b1718b231fc643825d15e50cd64a7884513110cce028804b03e90cae69a81b284b309d414b87cb1581005e04c80d3094e005c6308258865308a4184856502b612ac62983170d890c9e2ac808f0a150c8e1df87fa864307a43a3426384c6212a18fce3105790b461688a8682f705ec5f8817b16be2e6218ec5cd03e907165c98037045e0712144c1dd051200da072c5cd045e) (ReplayFast.packedGroup 6 0xcc3f381fb06a20772019c30d061e00bc0f185f1002a010425e819f010e08d200cc1f50b9e01740158018805f0054187830d0be20104252858309aa009c02783d900960ccc26c805d033e064401580810033074c0bd8a7c802b0c3402080150036135426d801900a2012c1998609017e065c15b81ab071e02ea00cc30d002a0064013c041094a173c04b8059009a07d200cc01509aa008425284bf023e045c11a401589aa006426d8711002a006400484db03d212942fd8027061e0c342f886170c36176c6d381ac804f009c2e6830d0262006400484db03d206f4066814102ad009e00c80150a06136c0ff40198012024426c8019061a0c3c0048037008200540a18325073200d401580531252147448740198b9a0024187830d177200da00ac4d50c12010400a81dd00fe0e7c03640158c1201042fd84db00320e5c00a807703fa04c405440158c1217ec00c8389072e1364186802f0116010425284d7006612fc0fd8b27020200541958338802b1824187830d00820cc42648015004e06cc24c82a3185600ac07a81d304b900ce04585fb0c1200641cb830d005e135c1c4830f0be20104252818f1b960af46008d3501960ce43a38253099613240f8843301490066186802f09b6022c304830f0be201042fd81ff006600640c78061018e04ec0de81bb02620ce40d6831e8033136c0ff808b0c12010425281fb020201e400c80f900c3080c05d80b700c100ce18684db03fe182402084a50bf607d414780670066040403c406d823a01b2045c39d09b634ba03ccafb15fe2a4a032c03715320482031c1d103a9018609882bc80170784005405d889a1262019c033030e02e202bc05500ae137c002405780aa152c04d40558056218a022c54b001d00ce0db8032803306ec18940138192004a00ac7670535004e065824c801b004c04d800c8027137c006c02b1211001e015809b1335001600784d7001e272c47b84d90b822792000c4d500560054003801309be006403085d30bb214cc311861b0146001441a84ad0f32070406181df00ba2f0c00680cd02220154193835d047200c400e8353046e0114000852312a5015600a8533095a188c00c80610bb220d430d87990382077c0518bc3019a173c00380050186017434282b90579011644c88a11122233c465888905e608a412c40158032028c29986230166186c003829f000a0532003c01900c2176429986230c36001441a8af500ae001c2f985090f32018c02a81df065e1fc471d40078026006441a80a300ca015c00285331b9a00541728447000d00566e6801900ae004c03085d90a66188c30d80a3106a02cc19181c10c1a06fa009cdcd09c2006400985f90a66188c30d8835002a015c02282e506461fc4196840c808b011400ac019002615a409482090249004e00984e100f20494253801480f3004c022c0050089005629986230c3600140a687988027006403085d9106a083400981df002a13843af87fb1b990056299801900c2176410688350026077c05180b3031606e4074805d01fe17ec253826d002a0aca009c5330c46006430d80a300c220d45e18057001a372c009405d81d603bc5e14019803214cc02e828680eb00ac08840199b9a00646b44033830e01e200cc47d0bb611f441a80b701b5001641a8005003207e406d401980322f0c0028533006602d40818095016500ce00280330115006629982a71b9a20d41b98359000a188c2998375037e2f0c019823b01de00640aa810302961f6403a80af041101d65e1875f0ff5001629987d90c46032c06480051786071c1704005819214cc0f980d9000900ce29988350c460d5c5a880ab011e02b403a850900660324238847d02de2f0c30e8031003a03e41c78aa9089e0ada019c08f106a01d4019408f8a6612b441a8485015605a4053837306ae188c3ec824d037e07dc00c8155031207cc0478346815f31dc218408f8c4617dc275822680eb01d409140338a66188c05580ad0a120d5c218803302de023c05a81cb02ca07ba056c4b505aa186a055c3570a66188c3cc850d0eaa12cc64e818c814f188c12282e103ed009626c8024813b00ac42f84df0056217c04dc4d9001d02561488dbe8127233c4618421116902361718876811708ec6d94083809a2ca203bc4db008501ce2f7857b097d01be49489ff14e625744f2822f13350196062805d8a66018417582a68093183c304830b1ba20e8a01fc0490ea900b626e800e804b137c007401586a203ca009c1530249003e00780150026009418d802b014e020c3108076804b005401f802d004a026c12f403f804a017400782f306c218fc470827501a10096012800f00ba0bcc120863e801f003c032800f00ba01bc01f8265045e081a01fc00f002a0252016c0150329003e0ac800f005a005c2d38294805b0234016800f013900b600782670b4e0892007c00f005a0894041809b149500b600781590012023400a805d007e00b4049403f801e00fc007805d0452056400a85b300e60a9405382b505e602aa039c01500ba0a3431082cf05fe08cc12f80af0fca0342007c1590012023400a805d051a0c0c31082ff04de261401282f301ae0b3c13a800f024e00b404582331875003e0ac830301ae017401282f3130a023413785a1001e09f4110807281370bc402e4093854a029c15a822f0529))) (q (ReplayFast.packedGroup 6 0x5a018c035094a0054017800d008e1612006c015094a00bc0068035094a12fc08d800900b500be01a84a507c61c240004023894a069c09940218a2a013a00ec06700aa019417880568027004c00e84f70001007626a801309be01d2009c10d0042004c31581f306b206640118bb50ac603a426e8c5d0096114404f801d0091008626f84e1021a07cc5da802101ce00ea010c10d176a00c426f87a306b207cc315802f09c20d1c29b80208063137c00981f30c560d641d28301021a066416d803909c213240e1834700620cec1878036809300dc028402f874e00bc07382b10091017e1eb82aa8007102c001403789fa05da00bc50f002d00c629780168047070419f4001804600c4000807080631354011c00f09ae01b409e806b001e01b401180370062002a01bc03701b900c600784d70b62000a015c031062100a6014805e801700ac0054029805600a200cc02b003101be015806e80ef00ac13140738056074a038c02b030501b6015857880d700ac53d406980561f3a033c02b12910196015898280c700ac494406180561e8202fc02b12a50176015895c80b300ac3da40578056275202ac02b121d014e015805300aa29ca029c02b00a6147c46740558056000400b80530a32233a029c02b00a6015c00080170a2a145c02a8a5c80af00ac539800f0a3a01560858a4280a70154029800e80ab00ac00080170a2a2974029c4d7032501466eb8016808f2ca425f401f8a2e013a009c1eb09ba137c0c0400b803e002c00982d2803f005c37e851500a9004e26a800b00a2232a005c00b140213f4000801f001e006c26d895f0032014c516400b8026008c1be854b1082007c005401392be267453b89e705e224b2005c359008e002c3ea853b0431002e24283590a96011c3ec842300261f5400581d880ab135452c405394de005c4f3828d0daa1a8c66686c300a6073c0eb899d1a5a146c53b82bb18a603dc14c4053933a1b6437d86d50d8629bc4f3828d0612003c26b8003055a149c0a9815b05760d52028c52314b1013e0008016801b0034531404d801a0222025c00d0539011e0068d8e808700340384041801a03f201fc00d020900c60068212805f0034308402d89b6020a008c0110005005e012802b002e28e45404017805e005c2d88a66802f00b40858016805b003400b800f0c4601c44ab80311325005e012802b030613542bc40118b4a16ec00b400d8bee17e40c085fb0059000e001809b09be000e015897d0006283428e85171442000450e4003939e01044568003002200fc00640418a46091c50a403f92860bc4515400b8f4618940648375001607dc17d853d040100ee1ac8625045500de000826b001d00a60078db306be14e401b862313f20a3452e82f307021b54361870313ba0aa40144037931e003c04289bf060e35a42e98db306be000452689dd0c4a0a3440f8a5d05522da403586c70ace1be400b8c9f01420b0c51a402f8056009450e802f006e2b4453340378b9a17e401b835b1b1e00445404037830613a42bc402f805e00940158957006324844f082f114d500be01289930b7a2372013c4cb18fd007e0008a6e80330064437801f0a2a21b200fc01910de144c26a88708033015400c8873013a009c00f810d1a5a1abc68b809d10ee0abc00d815b18a6217200fc00110e2203c1ee801e803302740138057094e000416080cf0a82054c43b832900322172002c51d0009009e000800e8047006c007402186da094200fc51d10d5006e26c80198056005425285fb0032136c00d81e70fc60a3c109828a8037006426d817909aa135c00a8041094a006c1a4801f03d20c8401081d30542012c64182bf004612fc63e806900ce0eac6048b7d047e2c5c06f803b098e3212011c4bd041e00f2010c5cf0132115463683cf086d007e00c801f09aa135c0d884990e9a0874124401f80321354540874d097a31b200dc4d705ee060200cc4db09aa135c02080270c4a050c24c8015094a010401386250286135c09a82a10032007c00e8311043617ec26a801b068e074c6048c831776024c029808c803717d431282d70042006c00f8041009e0134023831d056e15cc17d8023007d006600a83470082009c312814309aa135c00a84a50bf60b5c09a82cd0542126400c80310b9a000c10b84bf151a04bc06f401983a612641d38c631812320c00c802f16f900c602081971ade02a2013c4d509ae00541a481ff00c6006400a834909aa07fc0318051004e01f426b84a50bf6173c0218031024200dc04087e7047a084c10f80f104b500c60218b6309aa018c0ff84a50bf600c407d81070fce08f42fa857300b205b4602854104fe164402f829302c2059a02cc1a302e6070402f402789aa135c00f80270031014e087815f12d5014626a82af0af1006624c81d3184d005626b801909b6005426c82f7069500562fd8015094a18f405881390c5a17340208051097e01cc140820480a301042fd8015094a18f4316856d0ad617340728051051207ac14240518bf60054252863d016204e4316856d026e15ac2e6804101ca0a245f68064809709fc0468c82802b17c400a80350b9a15f201ac4d90067135c0c0402f82fa024a00ac30f061a00bc00a807b006e08141e5801989b2060200ac4d5061a0c3c01781e3002a010425284d709b212f40cf80810032) (q (ReplayFast.packedGroup 3 0x145c00e400580a60014004800700ba0bc4031400980a6013c00480110a2e0192008c00504ea004c0278d2d05de1ad41af86f903b6174c64f801c801b000c0074009809e145c033400580ae007c00280568007136401984db09b200341a384d90032135c00484d50fce01cc24c803d162e000c013400989b2005426b801b0236002412180170021006e00a801b005900561388014802f00342528261008200aa00ac4d90001003626c84db006a0054252802f001a13541ee83d307ae017c03980110ad200fc02680c1046201a402c807700c2088c620400d801a13540178035094a00c42e584bf024204e407d8023030a) (ReplayFast.packedGroup 1 0x4a000c000800f0c4600140218021005100160018045000a003402780070016145c2d98054800f188c1278000800b00140378053009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22230 : (runProg 6 (evenMask 217) (s22230,get4 s22230 0) p22230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h68 h84 h90 h93 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4490,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,Z5641,Z808,Z808⟩,⟨Z1819,(R Z7333 u28 28),Z1819,Z1819⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z6002 u68 68),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z7751 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R Z5130 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6817 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2310,Z3801⟩,⟨⟨(R u46 Z661 46),(R Z5366 u90 90),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7038,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2610 u116 116),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4624,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5691,Z864,Z864⟩,⟨Z1879,Z7439,Z1879,Z1879⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z304 7),Z4989,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R Z6731 u68 68),Z1105,Z1105⟩,(R Z2081 u120 120),Z3527⟩,⟨⟨(R Z487 u90 90),(R Z5170 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1364 u28 28),(R Z6856 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 (R u46 Z2365 46) 62),Z3881⟩,⟨⟨Z705,(R (R Z5413 u90 90) u117 117),Z705,Z705⟩,⟨Z1654,Z7071,Z1654,Z1654⟩,(R u56 (R u52 Z2667 52) 56),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z5745,Z926,Z926⟩,⟨Z1937,Z7507,Z1937,Z1937⟩,Z3351⟩,⟨⟨(R u71 Z327 71),Z5029,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,(R Z6750 u68 68),Z1128,Z1128⟩,(R u108 (R u107 Z2216 107) 108),Z3589⟩,⟨⟨Z547,Z5247,Z547,Z547⟩,⟨Z1439,Z6893,Z1439,Z1439⟩,(R u127 (R u107 Z2439 107) 127),Z4004⟩,⟨⟨(R u71 Z745 71),(R Z5490 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z7153,Z1706,Z1706⟩,(R u52 Z2686 52),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4821 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5818,Z976,Z976⟩,⟨(R u7 Z1986 7),Z7617,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3388⟩,⟨⟨(R u7 Z343 7),(R (R Z5082 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z6780 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u107 Z2275 107) 108),Z3644⟩,⟨⟨Z615,Z5305,Z615,Z615⟩,⟨Z1554,Z6932,Z1554,Z1554⟩,(R u108 Z2499 108),Z4076⟩,⟨⟨Z787,(R Z5564 u93 93),Z787,Z787⟩,⟨Z1757,Z7275,Z1757,Z1757⟩,(R u56 Z2888 56),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4506,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z5656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z7357 u28 28),Z1825,Z1825⟩,(R u126 Z3201 126)⟩,⟨⟨Z268,Z4935,Z268,Z268⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6713 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u56 Z2036 56),Z7777,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3489⟩,⟨⟨(R u65 Z431 65),(R Z5136 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z6829 u28 28) u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2342 u110 110) u125 125),Z3809⟩,⟨⟨Z683,(R Z5376 u90 90),Z683,Z683⟩,⟨Z1635,Z7046,Z1635,Z1635⟩,(R u52 Z2619 52),(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4636 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5700,Z882,Z882⟩,⟨Z1897,Z7461,Z1897,Z1897⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z314 7),Z4995,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1113,(R Z6735 u68 68),Z1113,Z1113⟩,(R u121 Z2117 121),Z3534⟩,⟨⟨(R Z491 u90 90),(R Z5176 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1373,(R Z6866 u68 68),Z1373,Z1373⟩,(R Z2423 u43 43),Z3966⟩,⟨⟨(R u7 Z714 7),Z5436,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z7076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2674 52),Z4208⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z5763,Z941,Z941⟩,⟨Z1956,Z7516,Z1956,Z1956⟩,Z3357⟩,⟨⟨(R u71 Z331 71),Z5040,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z6755 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u107 Z2222 107) 108),Z3596⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5266,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1445 u84 84),Z6898,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u127 (R u107 Z2446 107) 127),Z4022⟩,⟨⟨(R u71 Z751 71),(R Z5522 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z7179,Z1723,Z1723⟩,(R (R Z2744 u54 54) u61 61),(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z163,Z4839,Z163,Z163⟩,⟨(R u52 Z983 52),Z5830,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1993 7),Z7636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422⟩,⟨⟨(R u71 Z364 71),(R Z5090 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z6786 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2279 108),Z3651⟩,⟨⟨Z629,(R (R Z5333 u90 90) u93 93),Z629,Z629⟩,⟨(R Z1578 u63 63),Z6939,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2535 121),Z4096⟩,⟨⟨Z795,(R Z5579 u93 93),Z795,Z795⟩,⟨Z1762,Z7296,Z1762,Z1762⟩,(R u57 Z2946 57),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4536,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5665,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1834 52),Z7378,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z287,(R Z4950 u90 90),Z287,Z287⟩,⟨Z1079,(R Z6717 u68 68),Z1079,Z1079⟩,⟨Z2058,Z7824,Z2058,Z2058⟩,Z3503⟩,⟨⟨Z453,(R Z5149 u84 84),Z453,Z453⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z6839 u28 28) u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2347 u125 125),Z3854⟩,⟨⟨Z690,(R Z5390 u90 90),Z690,Z690⟩,⟨Z1642,Z7056,Z1642,Z1642⟩,Z2651,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4655,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5711,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z7489,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3319⟩,⟨⟨(R u71 Z318 71),Z5004,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z6739 u68 68),Z1118,Z1118⟩,(R u121 (R u107 Z2125 107) 121),Z3564⟩,⟨⟨(R Z515 u43 43),(R Z5198 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1381,Z6885,Z1381,Z1381⟩,Z2429,(R Z3980 u84 84)⟩,⟨⟨(R u7 Z722 7),Z5447,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z7095,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u52 Z2678 52) 56),Z4232⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4754 u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z5769,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1966,Z7577,Z1966,Z1966⟩,Z3375⟩,⟨⟨(R u7 Z335 7),(R (R Z5059 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z6759 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2233 107),Z3613⟩,⟨⟨(R u108 Z582 108),Z5272,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6918,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u46 Z2469 46),(R Z4052 u84 84)⟩,⟨⟨Z770,(R Z5532 u93 93),Z770,Z770⟩,⟨Z1744,Z7195,Z1744,Z1744⟩,(R (R Z2821 u117 117) u120 120),Z4322⟩⟩,⟨⟨⟨Z194,Z4887,Z194,Z194⟩,⟨Z1023,Z5845,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z7672,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3428⟩,⟨⟨(R Z386 u68 68),(R Z5097 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u56 Z1195 56),(R Z6795 u68 68),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u108 Z2284 108),Z3668⟩,⟨⟨Z647,(R Z5345 u90 90),Z647,Z647⟩,⟨(R u127 Z1586 127),Z6959,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2548 121),(R Z4108 u117 117)⟩,⟨⟨Z799,Z5601,Z799,Z799⟩,⟨(R Z1789 u43 43),Z7302,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u121 Z2962 121),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5681,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1849 108),Z7416,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z293,(R Z4977 u93 93),Z293,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z6721 u28 28) u68 68),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2077 u120 120),Z3517⟩,⟨⟨Z467,(R (R Z5153 u84 84) u117 117),Z467,Z467⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6845 u28 28) u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2358 46) 62),Z3864⟩,⟨⟨(R Z701 u110 110),(R (R Z5399 u90 90) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1649,Z7063,Z1649,Z1649⟩,(R (R Z2660 u116 116) u123 123),(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z5730,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z7496,Z1924,Z1924⟩,Z3335⟩,⟨⟨(R u71 Z322 71),Z5014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z6743 u68 68),Z1124,Z1124⟩,(R u108 Z2164 108),Z3570⟩,⟨⟨(R u107 Z535 107),(R Z5225 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1392 u123 123),Z6889,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u127 (R u107 Z2433 107) 127),(R Z3996 u93 93)⟩,⟨⟨(R u71 Z736 71),Z5457,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z7131 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2682 52),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5777,Z969,Z969⟩,⟨(R Z1976 u110 110),(R Z7592 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R (R Z5077 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z6769 u28 28) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R u107 Z2271 107) 108),Z3618⟩,⟨⟨(R Z593 u68 68),Z5292,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u126 Z1542 126),(R Z6922 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u108 Z2487 108),Z4064⟩,⟨⟨Z779,(R Z5544 u93 93),Z779,Z779⟩,⟨Z1753,(R Z7252 u28 28),Z1753,Z1753⟩,(R u127 Z2869 127),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4907 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,(R Z5864 u117 117),Z1041,Z1041⟩,⟨(R u71 Z2016 71),(R Z7741 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R Z5117 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z6807 u68 68),Z1210,Z1210⟩,(R u108 Z2288 108),Z3757⟩,⟨⟨Z652,(R Z5357 u90 90),Z652,Z652⟩,⟨(R u127 Z1598 127),(R Z6993 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z804,Z5615,Z804,Z804⟩,⟨(R u107 Z1805 107),Z7313,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u121 Z2996 121) 126),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4492,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,Z5645,Z809,Z809⟩,⟨(R u52 Z1821 52),Z7336,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3071⟩,⟨⟨Z247,(R Z4916 u84 84),Z247,Z247⟩,⟨(R Z1070 u93 93),Z6030,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z7754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3470⟩,⟨⟨(R u65 Z427 65),(R Z5131 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6818 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2332,Z3803⟩,⟨⟨Z663,(R Z5371 u90 90),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7040,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2611,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4626,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z875,Z5693,Z875,Z875⟩,⟨Z1893,Z7443,Z1893,Z1893⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z305 7),Z4991,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z6732 u68 68),Z1108,Z1108⟩,(R Z2082 u120 120),Z3528⟩,⟨⟨Z488,(R Z5172 u84 84),Z488,Z488⟩,⟨Z1368,(R Z6858 u68 68),Z1368,Z1368⟩,(R u62 (R u46 Z2367 46) 62),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5421 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z7072 u28 28),Z1655,Z1655⟩,(R u56 (R u52 Z2671 52) 56),(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4695 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z5748 u117 117),Z935,Z935⟩,⟨Z1951,(R Z7512 u28 28),Z1951,Z1951⟩,Z3352⟩,⟨⟨(R u71 Z328 71),Z5034,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z6751 u68 68),Z1129,Z1129⟩,(R u108 (R u107 Z2217 107) 108),Z3591⟩,⟨⟨Z548,Z5256,Z548,Z548⟩,⟨(R (R Z1441 u84 84) u90 90),Z6894,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u107 Z2440 107),Z4010⟩,⟨⟨(R u71 Z746 71),Z5501,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z7155,Z1712,Z1712⟩,Z2735,(R Z4284 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4824 u93 93),Z158,Z158⟩,⟨(R u52 Z977 52),(R Z5819 u117 117),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1987 7),Z7622,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3390⟩,⟨⟨(R u7 Z344 7),(R (R Z5083 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z6782 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 (R u107 Z2276 107) 108),Z3645⟩,⟨⟨Z620,(R Z5317 u90 90),Z620,Z620⟩,⟨Z1555,Z6934,Z1555,Z1555⟩,(R Z2504 u110 110),Z4082⟩,⟨⟨Z788,(R Z5566 u93 93),Z788,Z788⟩,⟨Z1758,Z7293,Z1758,Z1758⟩,(R u56 (R u52 Z2897 52) 56),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4508,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5657,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1828 52),Z7367,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u126 Z3203 126)⟩,⟨⟨Z269,(R Z4942 u90 90),Z269,Z269⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6714 u68 68),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u56 Z2042 56),Z7798,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3498⟩,⟨⟨Z436,(R Z5138 u84 84),Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z6830 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2344 u110 110) u125 125),Z3823⟩,⟨⟨Z684,(R Z5377 u90 90),Z684,Z684⟩,⟨Z1637,Z7053,Z1637,Z1637⟩,(R u52 Z2620 52),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R Z5703 u117 117),Z887,Z887⟩,⟨Z1899,Z7468,Z1899,Z1899⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z315 7),Z4996,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z6736 u68 68),Z1114,Z1114⟩,(R u121 Z2119 121),Z3547⟩,⟨⟨(R Z492 u90 90),(R Z5178 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1375,(R Z6868 u68 68),Z1375,Z1375⟩,(R (R Z2426 u43 43) u63 63),Z3974⟩,⟨⟨(R u7 Z716 7),Z5443,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z7077,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2675 52),Z4216⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4716 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R Z5764 u117 117),Z942,Z942⟩,⟨Z1957,(R Z7526 u28 28),Z1957,Z1957⟩,Z3359⟩,⟨⟨(R u71 Z332 71),Z5045,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z6756 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 (R u107 Z2224 107) 108),Z3609⟩,⟨⟨(R u108 Z576 108),Z5269,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6900,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2454,Z4026⟩,⟨⟨Z754,(R Z5525 u93 93),Z754,Z754⟩,⟨Z1740,Z7181,Z1740,Z1740⟩,(R u126 Z2815 126),(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z164,Z4857,Z164,Z164⟩,⟨(R u52 Z986 52),(R Z5833 u117 117),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1995 7),Z7637,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3424⟩,⟨⟨(R u71 Z368 71),(R Z5091 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z6788 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2280 108),Z3661⟩,⟨⟨Z632,(R (R Z5338 u90 90) u93 93),Z632,Z632⟩,⟨(R Z1579 u63 63),Z6941,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2541 121),Z4100⟩,⟨⟨Z796,Z5587,Z796,Z796⟩,⟨Z1765,(R Z7297 u28 28),Z1765,Z1765⟩,(R u121 Z2952 121),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1837 52),Z7404,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u127 Z3246 127)⟩,⟨⟨Z289,(R Z4969 u93 93),Z289,Z289⟩,⟨Z1082,(R Z6718 u68 68),Z1082,Z1082⟩,Z2061,Z3505⟩,⟨⟨Z456,(R Z5150 u84 84),Z456,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6840 u28 28) u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2351 46) 62),Z3859⟩,⟨⟨Z692,(R Z5395 u90 90),Z692,Z692⟩,⟨Z1643,(R Z7058 u28 28),Z1643,Z1643⟩,Z2652,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5713 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z7490,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3322⟩,⟨⟨(R u71 Z319 71),Z5005,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z6740 u68 68),Z1119,Z1119⟩,(R u121 Z2126 121),Z3566⟩,⟨⟨(R Z518 u43 43),(R Z5201 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1384,Z6886,Z1384,Z1384⟩,(R u127 Z2430 127),Z3984⟩,⟨⟨(R u7 Z723 7),Z5448,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z7096,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 (R u52 Z2679 52) 56),Z4235⟩⟩,⟨⟨⟨Z88,(R Z4756 u84 84),Z88,Z88⟩,⟨(R Z966 u84 84),(R Z5770 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R Z7578 u28 28),Z1969,Z1969⟩,Z3376⟩,⟨⟨(R u7 Z336 7),(R Z5063 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z6761 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u107 Z2241 107) u123 123),Z3614⟩,⟨⟨Z584,Z5275,Z584,Z584⟩,⟨(R (R Z1471 u30 30) u61 61),Z6919,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2479 u44 44) u64 64),Z4056⟩,⟨⟨Z771,(R Z5535 u93 93),Z771,Z771⟩,⟨Z1746,Z7203,Z1746,Z1746⟩,Z2825,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4892,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1030,(R Z5848 u117 117),Z1030,Z1030⟩,⟨(R u71 Z2010 71),(R Z7692 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3430⟩,⟨⟨Z387,(R (R Z5103 u84 84) u93 93),Z387,Z387⟩,⟨(R u56 Z1197 56),(R (R Z6796 u28 28) u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u108 Z2285 108),Z3670⟩,⟨⟨(R Z649 u93 93),(R Z5352 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u127 Z1588 127),Z6964,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2556 u117 117),Z4116⟩,⟨⟨Z800,Z5609,Z800,Z800⟩,⟨(R Z1790 u43 43),Z7307,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2963 121),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5682,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1855 108),Z7418,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z294,Z4981,Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6722 u68 68),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2078,Z3519⟩,⟨⟨Z473,(R Z5155 u84 84),Z473,Z473⟩,⟨Z1341,(R Z6849 u68 68),Z1341,Z1341⟩,(R u62 (R u46 Z2360 46) 62),Z3866⟩,⟨⟨(R Z702 u110 110),(R Z5401 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1650,Z7068,Z1650,Z1650⟩,(R (R Z2663 u116 116) u123 123),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5732,Z917,Z917⟩,⟨Z1925,Z7501,Z1925,Z1925⟩,Z3337⟩,⟨⟨(R u71 Z324 71),Z5015,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,(R Z6745 u68 68),Z1125,Z1125⟩,(R u108 Z2166 108),Z3572⟩,⟨⟨(R u107 Z538 107),(R Z5228 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1393 u123 123),Z6890,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u127 Z2435 127),Z3998⟩,⟨⟨(R u71 Z739 71),Z5466,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z7132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 (R u52 Z2683 52) 56),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z5781,Z971,Z971⟩,⟨Z1977,Z7605,Z1977,Z1977⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R (R Z5078 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z6770 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R u107 Z2272 107) 108),Z3619⟩,⟨⟨Z599,Z5293,Z599,Z599⟩,⟨(R u126 Z1546 126),Z6923,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2489,(R Z4068 u93 93)⟩,⟨⟨Z780,(R Z5545 u93 93),Z780,Z780⟩,⟨Z1754,Z7262,Z1754,Z1754⟩,(R (R Z2874 u117 117) u120 120),Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4910 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5958 u68 68),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z7742 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3445⟩,⟨⟨(R u65 Z418 65),(R Z5120 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R (R Z6808 u28 28) u68 68),Z1222,Z1222⟩,(R u108 Z2294 108),Z3762⟩,⟨⟨Z653,(R (R Z5359 u90 90) u117 117),Z653,Z653⟩,⟨(R Z1600 u93 93),(R Z6995 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2596,(R Z4130 u84 84)⟩,⟨⟨Z805,Z5632,Z805,Z805⟩,⟨(R u107 Z1808 107),Z7320,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 (R u121 Z2997 121) 126),Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4494,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z810,Z5653,Z810,Z810⟩,⟨Z1822,Z7346,Z1822,Z1822⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z265,Z4927,Z265,Z265⟩,⟨(R Z1072 u117 117),Z6266,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R Z7760 u28 28),Z2030,Z2030⟩,Z3471⟩,⟨⟨(R u65 Z428 65),(R Z5132 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6820 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2336,Z3805⟩,⟨⟨Z679,(R Z5374 u90 90),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7042,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2612 u116 116),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4628,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z5694 u117 117),Z877,Z877⟩,⟨Z1894,(R Z7446 u28 28),Z1894,Z1894⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z306 7),Z4992,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R Z6733 u68 68),Z1110,Z1110⟩,(R u121 (R u107 Z2112 107) 121),Z3530⟩,⟨⟨(R Z489 u90 90),(R Z5173 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1369,(R Z6860 u68 68),Z1369,Z1369⟩,(R u62 (R u46 Z2368 46) 62),Z3931⟩,⟨⟨(R u7 Z710 7),(R Z5424 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,Z7073,Z1656,Z1656⟩,(R u56 (R u52 Z2672 52) 56),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5761,Z938,Z938⟩,⟨Z1953,Z7513,Z1953,Z1953⟩,Z3353⟩,⟨⟨(R u71 Z329 71),Z5036,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z6753 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u107 Z2219 107) 108),Z3593⟩,⟨⟨Z551,Z5258,Z551,Z551⟩,⟨(R (R Z1442 u84 84) u90 90),Z6895,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u127 Z2441 127),Z4012⟩,⟨⟨(R u71 Z748 71),(R Z5511 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1713,Z7173,Z1713,Z1713⟩,(R (R Z2741 u54 54) u61 61),(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z161,Z4828,Z161,Z161⟩,⟨(R u52 Z980 52),Z5821,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1990 7),(R Z7633 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3413⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z6783 u28 28) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 (R u107 Z2277 107) 108),Z3647⟩,⟨⟨Z621,(R Z5320 u90 90),Z621,Z621⟩,⟨Z1556,Z6935,Z1556,Z1556⟩,(R u57 Z2512 57),Z4084⟩,⟨⟨Z791,(R Z5570 u93 93),Z791,Z791⟩,⟨Z1760,Z7294,Z1760,Z1760⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5661,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1830 52),Z7370,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u126 Z3206 126)⟩,⟨⟨Z270,(R Z4944 u90 90),Z270,Z270⟩,⟨Z1076,(R Z6715 u68 68),Z1076,Z1076⟩,⟨(R u56 Z2044 56),Z7800,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3500⟩,⟨⟨Z440,(R Z5141 u84 84),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z6832 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2345 u110 110) u125 125),Z3829⟩,⟨⟨Z686,(R (R Z5378 u90 90) u117 117),Z686,Z686⟩,⟨Z1638,Z7054,Z1638,Z1638⟩,(R u52 Z2623 52),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4650,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5709,Z897,Z897⟩,⟨Z1902,Z7469,Z1902,Z1902⟩,Z3317⟩,⟨⟨(R u7 Z316 7),Z5000,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R Z6737 u68 68),Z1115,Z1115⟩,(R u121 (R u107 Z2121 107) 121),Z3550⟩,⟨⟨Z493,(R Z5181 u84 84),Z493,Z493⟩,⟨Z1378,(R Z6869 u68 68),Z1378,Z1378⟩,(R (R Z2427 u43 43) u63 63),Z3976⟩,⟨⟨(R u7 Z719 7),Z5444,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z7083,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2676 52),Z4224⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5766,Z943,Z943⟩,⟨Z1962,Z7567,Z1962,Z1962⟩,Z3372⟩,⟨⟨(R u71 Z333 71),Z5049,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z6757 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2226 107),Z3610⟩,⟨⟨Z578,Z5270,Z578,Z578⟩,⟨Z1461,Z6901,Z1461,Z1461⟩,(R u46 Z2458 46),Z4030⟩,⟨⟨Z758,(R Z5526 u93 93),Z758,Z758⟩,⟨Z1741,Z7185,Z1741,Z1741⟩,(R u126 Z2816 126),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨Z165,Z4866,Z165,Z165⟩,⟨(R u52 Z989 52),(R Z5839 u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1996 7),Z7638,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425⟩,⟨⟨(R u71 Z369 71),(R Z5092 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z6793 u68 68),Z1182,Z1182⟩,(R u108 Z2281 108),Z3663⟩,⟨⟨Z638,(R Z5342 u90 90),Z638,Z638⟩,⟨Z1584,Z6948,Z1584,Z1584⟩,(R u121 Z2542 121),Z4103⟩,⟨⟨Z797,Z5596,Z797,Z797⟩,⟨(R Z1787 u43 43),Z7298,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2953 121),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4558,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5670,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,Z7411,Z1845,Z1845⟩,(R u127 Z3257 127)⟩,⟨⟨Z291,(R Z4971 u93 93),Z291,Z291⟩,⟨Z1088,(R Z6719 u68 68),Z1088,Z1088⟩,Z2071,Z3506⟩,⟨⟨Z459,(R Z5151 u84 84),Z459,Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6841 u28 28) u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2354 46) 62),Z3860⟩,⟨⟨Z695,(R Z5397 u90 90),Z695,Z695⟩,⟨Z1644,Z7059,Z1644,Z1644⟩,Z2655,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4660 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5715,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z7491 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3326⟩,⟨⟨(R u71 Z320 71),Z5010,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z6741 u68 68),Z1121,Z1121⟩,(R u121 Z2128 121),Z3568⟩,⟨⟨(R Z519 u43 43),Z5212,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1390 u123 123),Z6887,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2431,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z725 7),Z5452,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z7100,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2680 52),Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4757 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z5772,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u110 110),Z7581,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3378⟩,⟨⟨(R u7 Z337 7),(R Z5066 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z6764 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R u107 Z2269 107) 108),Z3615⟩,⟨⟨(R u108 Z588 108),Z5285,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6920,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u108 Z2485 108),(R Z4058 u90 90)⟩,⟨⟨Z774,(R Z5540 u93 93),Z774,Z774⟩,⟨Z1750,Z7204,Z1750,Z1750⟩,(R u56 Z2826 56),Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4896,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5855,Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z7713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3437⟩,⟨⟨(R u1 Z389 1),(R (R Z5105 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1200 56),(R Z6797 u68 68),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u108 Z2286 108),Z3754⟩,⟨⟨(R Z650 u93 93),(R Z5353 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u127 Z1589 127),Z6971,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2560,(R Z4124 u84 84)⟩,⟨⟨Z802,Z5610,Z802,Z802⟩,⟨(R Z1791 u43 43),Z7308,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4571,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5685,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1867 u68 68) u116 116),Z7427,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z295,Z4983,Z295,Z295⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6724 u68 68),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2079 u120 120),Z3522⟩,⟨⟨Z479,(R Z5165 u84 84),Z479,Z479⟩,⟨Z1358,(R Z6850 u68 68),Z1358,Z1358⟩,(R u62 (R u46 Z2362 46) 62),Z3868⟩,⟨⟨(R Z703 u110 110),(R Z5406 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1651,Z7069,Z1651,Z1651⟩,(R (R Z2664 u116 116) u123 123),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z5734 u117 117),Z922,Z922⟩,⟨Z1928,Z7503,Z1928,Z1928⟩,Z3339⟩,⟨⟨(R u71 Z325 71),(R Z5017 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,(R Z6748 u68 68),Z1126,Z1126⟩,(R u108 Z2177 108),Z3574⟩,⟨⟨Z540,Z5237,Z540,Z540⟩,⟨Z1427,(R Z6891 u28 28),Z1427,Z1427⟩,(R u127 Z2437 127),Z4000⟩,⟨⟨(R u71 Z740 71),(R Z5469 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z7145,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 (R u52 Z2684 52) 56),(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z5784 u117 117),Z973,Z973⟩,⟨(R u7 Z1981 7),Z7612,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),(R (R Z5080 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z6772 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 (R u107 Z2273 107) 108),Z3620⟩,⟨⟨Z602,Z5296,Z602,Z602⟩,⟨(R (R Z1547 u90 90) u93 93),Z6925,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u108 Z2497 108),Z4072⟩,⟨⟨Z783,(R Z5549 u93 93),Z783,Z783⟩,⟨Z1755,Z7265,Z1755,Z1755⟩,(R u56 (R u52 Z2884 52) 56),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5962 u68 68),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z7743 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R Z5127 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z6811 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2295,Z3763⟩,⟨⟨Z654,(R Z5361 u90 90),Z654,Z654⟩,⟨Z1606,(R Z6996 u28 28),Z1606,Z1606⟩,(R Z2607 u116 116),(R Z4131 u84 84)⟩,⟨⟨Z806,(R Z5634 u117 117),Z806,Z806⟩,⟨Z1814,Z7325,Z1814,Z1814⟩,(R u57 Z3020 57),Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4496,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5655,Z811,Z811⟩,⟨(R u52 Z1824 52),(R Z7355 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨Z267,Z4930,Z267,Z267⟩,⟨(R (R Z1073 u93 93) u117 117),Z6322,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2035,(R Z7762 u28 28),Z2035,Z2035⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R Z5133 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z6822 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2339,Z3806⟩,⟨⟨Z680,(R Z5375 u90 90),Z680,Z680⟩,⟨Z1633,(R Z7043 u28 28),Z1633,Z1633⟩,Z2613,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4631,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,Z5696,Z879,Z879⟩,⟨Z1895,(R Z7448 u28 28),Z1895,Z1895⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z308 7),Z4994,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,(R Z6734 u68 68),Z1112,Z1112⟩,(R u121 Z2115 121),Z3531⟩,⟨⟨(R Z490 u90 90),(R (R Z5174 u84 84) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1372,(R Z6864 u68 68),Z1372,Z1372⟩,Z2401,Z3947⟩,⟨⟨(R u7 Z713 7),Z5433,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,Z7075,Z1658,Z1658⟩,(R u56 (R u52 Z2673 52) 56),Z4206⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,Z5762,Z940,Z940⟩,⟨Z1954,Z7515,Z1954,Z1954⟩,Z3355⟩,⟨⟨(R u71 Z330 71),(R Z5038 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u107 Z2220 107) 108),Z3594⟩,⟨⟨Z557,Z5261,Z557,Z557⟩,⟨(R (R Z1444 u84 84) u90 90),Z6896,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u127 (R u107 Z2444 107) 127),Z4018⟩,⟨⟨(R u71 Z749 71),(R Z5521 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,Z7174,Z1714,Z1714⟩,(R (R Z2743 u54 54) u61 61),(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z162,Z4836,Z162,Z162⟩,⟨Z982,Z5826,Z982,Z982⟩,⟨(R u7 Z1992 7),Z7634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R (R Z5086 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z6785 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R u107 Z2278 107) 108),Z3649⟩,⟨⟨Z625,(R (R Z5330 u90 90) u93 93),Z625,Z625⟩,⟨Z1574,Z6937,Z1574,Z1574⟩,(R u57 Z2518 57),Z4092⟩,⟨⟨Z794,(R Z5575 u93 93),Z794,Z794⟩,⟨Z1761,Z7295,Z1761,Z1761⟩,(R u57 Z2941 57),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4535,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z5664,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z7377,Z1831,Z1831⟩,(R u126 Z3208 126)⟩,⟨⟨Z271,(R Z4945 u90 90),Z271,Z271⟩,⟨Z1077,(R Z6716 u68 68),Z1077,Z1077⟩,⟨(R u56 Z2047 56),Z7822,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3501⟩,⟨⟨Z452,(R Z5146 u84 84),Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z6834 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2346 u110 110) u125 125),Z3830⟩,⟨⟨Z689,(R Z5380 u90 90),Z689,Z689⟩,⟨Z1640,Z7055,Z1640,Z1640⟩,Z2632,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,Z5710,Z909,Z909⟩,⟨Z1919,Z7482,Z1919,Z1919⟩,Z3318⟩,⟨⟨(R u7 Z317 7),Z5002,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R (R Z6738 u28 28) u68 68),Z1116,Z1116⟩,(R u121 (R u107 Z2123 107) 121),Z3563⟩,⟨⟨Z514,(R Z5185 u84 84),Z514,Z514⟩,⟨Z1379,Z6884,Z1379,Z1379⟩,(R u107 Z2428 107),(R Z3978 u84 84)⟩,⟨⟨(R u7 Z720 7),Z5446,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z7084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u52 Z2677 52) 56),Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5768,Z958,Z958⟩,⟨Z1963,Z7571,Z1963,Z1963⟩,Z3373⟩,⟨⟨Z334,(R Z5052 u117 117),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z6758 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2230 107),Z3611⟩,⟨⟨(R u108 Z579 108),Z5271,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6905,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2463,Z4042⟩,⟨⟨Z768,(R Z5530 u93 93),Z768,Z768⟩,⟨Z1743,(R Z7192 u28 28),Z1743,Z1743⟩,(R u126 Z2818 126),(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z166,Z4881,Z166,Z166⟩,⟨(R Z991 u28 28),Z5841,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1997 7),(R Z7646 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427⟩,⟨⟨(R u71 Z370 71),(R Z5095 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1193,(R Z6794 u68 68),Z1193,Z1193⟩,(R u108 Z2283 108),Z3666⟩,⟨⟨(R Z646 u93 93),(R Z5344 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,Z6950,Z1585,Z1585⟩,(R u121 Z2547 121),Z4104⟩,⟨⟨Z798,Z5598,Z798,Z798⟩,⟨Z1788,Z7300,Z1788,Z1788⟩,(R u121 Z2961 121),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5680,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1846 108),Z7412,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z292,(R Z4972 u93 93),Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6720 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2074,Z3512⟩,⟨⟨Z462,(R Z5152 u84 84),Z462,Z462⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6843 u28 28) u68 68),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u62 (R u46 Z2356 46) 62),Z3861⟩,⟨⟨(R Z700 u110 110),(R Z5398 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,Z7061,Z1646,Z1646⟩,Z2658,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z5725,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),Z7492,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3328⟩,⟨⟨(R u71 Z321 71),Z5013,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z6742 u68 68),Z1123,Z1123⟩,Z2136,Z3569⟩,⟨⟨(R u107 Z529 107),Z5215,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1391 u123 123),Z6888,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u107 Z2432 107),Z3990⟩,⟨⟨(R u71 Z733 71),Z5454,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z7107,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2681 52),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4758 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z5775 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1975 u110 110),Z7583,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3380⟩,⟨⟨(R u7 Z338 7),(R (R Z5076 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z6768 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 (R u107 Z2270 107) 108),Z3616⟩,⟨⟨(R u108 Z591 108),Z5290,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 Z1541 126),Z6921,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u108 Z2486 108),(R Z4060 u90 90)⟩,⟨⟨Z777,(R Z5543 u93 93),Z777,Z777⟩,⟨Z1752,Z7222,Z1752,Z1752⟩,(R u127 Z2868 127),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5858 u117 117),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z7736 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3441⟩,⟨⟨(R u1 Z392 1),(R (R Z5108 u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z6801 u68 68),Z1203,Z1203⟩,(R u108 Z2287 108),Z3756⟩,⟨⟨(R Z651 u93 93),(R Z5356 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u127 Z1597 127),Z6973,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u52 Z2576 52),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z803,(R Z5613 u117 117),Z803,Z803⟩,⟨(R u107 Z1799 107),Z7309,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 (R u121 Z2992 121) 126),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4584,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5687,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z7437,Z1871,Z1871⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z296,Z4984,Z296,Z296⟩,⟨Z1103,(R Z6726 u68 68),Z1103,Z1103⟩,(R Z2080 u120 120),Z3524⟩,⟨⟨Z484,(R (R Z5168 u84 84) u117 117),Z484,Z484⟩,⟨(R Z1363 u28 28),(R Z6851 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 (R u46 Z2364 46) 62),Z3875⟩,⟨⟨(R Z704 u110 110),(R Z5410 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1652,Z7070,Z1652,Z1652⟩,(R Z2665 u123 123),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4680 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z5736,Z924,Z924⟩,⟨Z1931,Z7506,Z1931,Z1931⟩,Z3341⟩,⟨⟨(R u71 Z326 71),Z5019,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,(R Z6749 u68 68),Z1127,Z1127⟩,(R Z2187 u110 110),Z3579⟩,⟨⟨Z546,Z5240,Z546,Z546⟩,⟨Z1430,Z6892,Z1430,Z1430⟩,(R u107 Z2438 107),Z4002⟩,⟨⟨(R u71 Z742 71),Z5471,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z7152,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 (R u52 Z2685 52) 56),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4797 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z974 52),Z5817,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1984 7),Z7613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R (R Z5081 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z6773 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 (R u107 Z2274 107) 108),Z3642⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨Z1553,Z6927,Z1553,Z1553⟩,(R u108 Z2498 108),Z4074⟩,⟨⟨Z785,(R Z5559 u93 93),Z785,Z785⟩,⟨Z1756,Z7273,Z1756,Z1756⟩,(R u56 (R u52 Z2885 52) 56),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R (R Z5990 u28 28) u68 68),Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R Z7749 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3447⟩,⟨⟨(R u65 Z422 65),(R Z5128 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6813 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u46 Z2304 46),Z3778⟩,⟨⟨Z657,(R Z5363 u90 90),Z657,Z657⟩,⟨Z1614,Z7037,Z1614,Z1614⟩,(R Z2608 u116 116),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z807,Z5636,Z807,Z807⟩,⟨Z1818,Z7332,Z1818,Z1818⟩,(R u57 Z3022 57),Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22230 ok22230)
