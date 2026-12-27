import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s20912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158993305676) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 7231790286609372577804) (lf 59926672416781) (lf 59926672416781)) (lf 1728595) (lf 3162411)) (node (node (lf 1400971) (lf 94562832252972) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 891802892078989348) (lf 12282388627) (lf 12282388627)) (lf 6510321755) (lf 3162463)) (node (node (lf 116558434312338) (lf 1008926169741606964) (lf 116558434312338) (lf 116558434312338)) (lf 140200686117039) (lf 200118431744044) (lf 1138808)) (node (node (lf 106113677861009) (lf 1144030862041055304) (lf 106113677861009) (lf 106113677861009)) (lf 44535120453701) (lf 14093884496544902398014) (lf 12885426216))) (node (node (node (lf 1335443) (lf 17046683750) (lf 1335443) (lf 1335443)) (node (lf 846773498580123788) (lf 747674509863337996) (lf 846773498580123788) (lf 846773498580123788)) (lf 102762974726248130400632900) (lf 3506485)) (node (node (lf 81605370723245044590002182) (lf 7822284272944942678060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 891803991053746214) (lf 135802505339063) (lf 135802505339063)) (lf 69825498701855) (lf 3482023)) (node (node (lf 10268876937) (lf 1008906378532159542) (lf 10268876937) (lf 10268876937)) (lf 175926223028272) (lf 2105521) (lf 119852807651339)) (node (node (lf 11476983971) (lf 9371954912317672259668) (lf 11476983971) (lf 11476983971)) (lf 12175256455500754599946) (lf 3187075) (lf 11543560236))) (node (node (node (lf 11074084997) (lf 837769590141796392) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 882786896731209748) (lf 12819243183) (lf 12819243183)) (lf 2023647) (lf 3522881)) (node (node (lf 3288473609) (lf 9371954890327439704108) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 104465953325118) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332690051161) (lf 3416479)) (node (node (lf 837756402512576650) (lf 864793387868880954) (lf 837756402512576650) (lf 837756402512576650)) (lf 9445602264933595480224) (lf 991349) (lf 10200973336)) (node (node (lf 88859811084653856798556166) (lf 7305649318299359805448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713566560397) (lf 3326217) (lf 12214403126))) (node (node (node (lf 79791760533807327459983364) (lf 139646433034280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106114751783085) (lf 882793493264105504) (lf 106114751783085) (lf 106114751783085)) (lf 52232909905947) (lf 3391821)) (node (node (lf 12013707411) (lf 112155286896692) (lf 12013707411) (lf 12013707411)) (node (lf 105565801365676) (lf 999903577189777470) (lf 105565801365676) (lf 105565801365676)) (lf 140752589652128) (lf 11543085067)) (node (node (lf 1302683) (lf 105561169920064) (lf 1302683) (lf 1302683)) (lf 46734412161093) (lf 206716307144792) (lf 864774696171208728)) (node (node (lf 90067113590792198824411146) (lf 101164197281800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6375989319) (lf 3195163) (lf 139650460008506)))) (node (node (node (node (lf 286731) (lf 119860995244116) (lf 286731) (lf 286731)) (node (lf 11068532857727317475340) (lf 666609716570521612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1745107) (lf 3326251)) (node (node (lf 9887797105876965343236) (lf 1008900880973856812) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 792724799788285990) (lf 29140480991253) (lf 29140480991253)) (lf 6510321741) (lf 3342687)) (node (node (lf 1302681) (lf 8053899316) (lf 1302681) (lf 1302681)) (lf 140200551866551) (lf 1648378493358686254) (lf 116553870016519)) (node (node (lf 864779649745617040) (lf 139646433280072) (lf 864779649745617040) (lf 864779649745617040)) (lf 44535120453641) (lf 140204310388927) (lf 14630469672))) (node (node (node (lf 1089541) (lf 954857684640038952) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 882806691430170636) (lf 3288719403) (lf 3288719403)) (lf 117112149942421) (lf 3506487)) (node (node (lf 1695889) (lf 981879282807144492) (lf 1695889) (lf 1695889)) (node (lf 16577454263) (lf 101166478917674) (lf 16577454263) (lf 16577454263)) (lf 15101321435) (lf 3252619)) (node (node (lf 12416393353) (lf 7822338321638029361206) (lf 12416393353) (lf 12416393353)) (lf 106115691389105) (lf 974931) (lf 918834384642424843)) (node (node (lf 1351717) (lf 1144037459111116896) (lf 1351717) (lf 1351717)) (lf 14698504387) (lf 3260675) (lf 12482723892))) (node (node (node (lf 13221601413) (lf 981884780365135912) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 828752502127362080) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3342661)) (node (node (lf 5436219409) (lf 1144014369366392884) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 909834889216999492) (lf 105015911276715) (lf 105015911276715)) (lf 53332689952801) (lf 3539325)) (node (node (lf 8043618172539877081226) (lf 1008908577555415098) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4765294659) (lf 8523817079) (lf 10201137176)) (node (node (lf 12215181474) (lf 7231871349203642138632) (lf 12215181474) (lf 12215181474)) (lf 112713499443340) (lf 3326221) (lf 123157516910646))) (node (node (node (lf 83572548509828) (lf 1144026463994478632) (lf 83572548509828) (lf 83572548509828)) (node (lf 12953460909) (lf 828753601907441700) (lf 12953460909) (lf 12953460909)) (lf 104576584825608357357895706) (lf 3260753)) (node (node (lf 1728659) (lf 6845694004) (lf 1728659) (lf 1728659)) (node (lf 69823350956087) (lf 108857557385286) (lf 69823350956087) (lf 69823350956087)) (lf 1605796) (lf 12482723851)) (node (node (lf 1826975) (lf 918839885153534016) (lf 1826975) (lf 1826975)) (lf 14295802051) (lf 1007725) (lf 83570937364504)) (node (node (lf 11745468587) (lf 882780299661443080) (lf 11745468587) (lf 11745468587)) (lf 14966972619) (lf 3178785) (lf 119859653066816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139652204838996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 6272586616372495335436) (lf 97318390292621) (lf 97318390292621)) (lf 1794259) (lf 3211569)) (node (node (lf 774698310208405636) (lf 819749695013699628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 909828290939273254) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 3514795)) (node (node (lf 100066162573458) (lf 7822257256844736544822) (lf 100066162573458) (lf 100066162573458)) (lf 7084410014100092207262) (lf 2089199) (lf 819749693805658123)) (node (node (lf 1008911880453030032) (lf 981896877006602316) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 48933166948361) (lf 1153061708849987774) (lf 11543150636))) (node (node (node (lf 4630585349) (lf 102258474123304) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 828750302298767380) (lf 3154468903) (lf 3154468903)) (lf 117112082825364) (lf 3440955)) (node (node (lf 1695919) (lf 1144008871808401452) (lf 1695919) (lf 1695919)) (node (lf 12416630936) (lf 101166881636400) (lf 12416630936) (lf 12416630936)) (lf 15101321375) (lf 3449251)) (node (node (lf 828750302635262088) (lf 8265096208204882935862) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115557171377) (lf 811091) (lf 954865381221548043)) (node (node (lf 11611185315) (lf 5460866824533992112136) (lf 11611185315) (lf 11611185315)) (lf 44535388921869) (lf 3514795) (lf 14227767348))) (node (node (node (lf 73735) (lf 864793387331960872) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 855785095008075808) (lf 1450033) (lf 1450033)) (lf 66526426865689) (lf 3260743)) (node (node (lf 10805715081) (lf 105557948629044) (lf 10805715081) (lf 10805715081)) (node (lf 855787295844221098) (lf 108863999836230) (lf 855787295844221098) (lf 855787295844221098)) (lf 12986944728738600517664) (lf 3441023)) (node (node (lf 6375612447) (lf 8265096210403906191418) (lf 6375612447) (lf 6375612447)) (lf 13356277955) (lf 8523800631) (lf 10201382936)) (node (node (lf 22542605918217) (lf 828759097586614280) (lf 22542605918217) (lf 22542605918217)) (lf 1695823) (lf 3260687) (lf 105565599039546))) (node (node (node (lf 10201727113) (lf 1144030862041055272) (lf 10201727113) (lf 10201727113)) (node (lf 1466419) (lf 828759099465662500) (lf 1466419) (lf 1466419)) (lf 122610245066955) (lf 3490133)) (node (node (lf 46732801122323) (lf 981896874993221684) (lf 46732801122323) (lf 46732801122323)) (lf 69823216672815) (lf 13208400238163494748198) (lf 13690830859)) (node (node (lf 53330676293657) (lf 954868682172563520) (lf 53330676293657) (lf 53330676293657)) (lf 14295801989) (lf 2105565) (lf 8265096191712208519192)) (node (node (lf 12550758563) (lf 5682263784414951669772) (lf 12550758563) (lf 12550758563)) (lf 16040845519) (lf 3326241) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 15033221216) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 828750301761896460) (lf 103915728511141) (lf 103915728511141)) (lf 14698569875) (lf 3375413)) (node (node (lf 253969) (lf 9371765739143089799212) (lf 253969) (lf 253969)) (node (lf 105015777091763) (lf 1071957877524906022) (lf 105015777091763) (lf 105015777091763)) (lf 1008927827197329612) (lf 3162479)) (node (node (lf 48929945329673) (lf 7822284278442500816950) (lf 48929945329673) (lf 48929945329673)) (lf 9371810785588483047582) (lf 17114718383) (lf 981879282806915083)) (node (node (lf 2886000675) (lf 1144026463994839116) (lf 2886000675) (lf 2886000675)) (lf 12101460473106039078920) (lf 17249067201) (lf 112161729380396))) (node (node (node (lf 2483200005) (lf 116553870114856) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 828759098391920660) (lf 7449468967) (lf 7449468967)) (lf 1827027) (lf 3375425)) (node (node (lf 2214731789) (lf 954857687056285740) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 882802289893998640) (lf 34638576050203) (lf 34638576050203)) (lf 17114587343) (lf 3187075)) (node (node (lf 10404368998033136959498) (lf 1008906378935009334) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 141300197630113) (lf 2023635) (lf 112159515148364)) (node (node (lf 56628003282983) (lf 7231844327605877866504) (lf 56628003282983) (lf 56628003282983)) (lf 59928820162573) (lf 3211529) (lf 983092))) (node (node (node (lf 22541129293829) (lf 1144016568389681192) (lf 22541129293829) (lf 22541129293829)) (node (lf 91880723694654925561987088) (lf 101165807829024) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 66526426767385) (lf 3162443)) (node (node (lf 1204243) (lf 1008911876090232884) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 12348751952) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709958095008) (lf 83565568262155)) (node (node (lf 10805829787) (lf 1008908579166224442) (lf 10805829787) (lf 10805829787)) (lf 14161633475) (lf 2023607) (lf 83567715975192)) (node (node (lf 1333088032240467976) (lf 855785093397463048) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7449747535) (lf 3195157) (lf 119859250413626))) (node (node (node (lf 352267) (lf 123153356161064) (lf 352267) (lf 352267)) (node (lf 3557187603) (lf 101166076264484) (lf 3557187603) (lf 3557187603)) (lf 999920078253801626) (lf 3277145)) (node (node (lf 117108257235091) (lf 1008922871206674484) (lf 117108257235091) (lf 117108257235091)) (lf 140200686117051) (lf 15973564586) (lf 14630469643)) (node (node (lf 10625756967207516225552) (lf 954875276826345544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 98531217785703672605851654) (lf 2089087) (lf 11543085096)) (node (node (lf 26941055131661) (lf 6272559594774731063308) (lf 26941055131661) (lf 26941055131661)) (lf 101553310987325458780586000) (lf 3309863) (lf 15033172040))))) (node (node (node (node (node (lf 90117) (lf 13691043916) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 7305577262904345001996) (lf 59926403915789) (lf 59926403915789)) (lf 6107603027) (lf 3195179)) (node (node (lf 1663115) (lf 918828887084269612) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 90165859713060) (lf 12550824099) (lf 12550824099)) (lf 6241869909) (lf 3244383)) (node (node (lf 116558232961156) (lf 123152148201524) (lf 116558232961156) (lf 116558232961156)) (lf 140200686117023) (lf 1957999) (lf 17046683655)) (node (node (lf 123705863905425) (lf 119854821228616) (lf 123705863905425) (lf 123705863905425)) (lf 48933166964805) (lf 14093884496544365527102) (lf 589864))) (node (node (node (lf 1597587) (lf 17046683768) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 828755799320117260) (lf 846771849111306380) (lf 846771849111306380)) (lf 102762974726248130400632852) (lf 3522869)) (node (node (lf 1187979) (lf 9371810775139363586092) (lf 1187979) (lf 1187979)) (node (lf 12416639143) (lf 891803991590617126) (lf 12416639143) (lf 12416639143)) (lf 12913153249393756454942) (lf 3359091)) (node (node (lf 12416393365) (lf 100062403821622) (lf 12416393365) (lf 12416393365)) (lf 175926223028256) (lf 17181819056) (lf 123154631229492)) (node (node (lf 12013854883) (lf 1144030862041350228) (lf 12013854883) (lf 12013854883)) (lf 13758980291) (lf 3195139) (lf 11543707692))) (node (node (node (lf 13221568645) (lf 864791188308672552) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 81369766690836) (lf 16040468655) (lf 16040468655)) (lf 2023623) (lf 3547567)) (node (node (lf 5435957257) (lf 864791188308672564) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559979) (lf 104465953390654) (lf 105016045559979) (lf 105016045559979)) (lf 53332690051105) (lf 3441021)) (node (node (lf 981871590588432522) (lf 7822284280641524072506) (lf 981871590588432522) (lf 981871590588432522)) (lf 9445602264933327044768) (lf 958549) (lf 100065759117336)) (node (node (lf 88859811120685952352403462) (lf 738665111048454152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 121509793849485) (lf 3178765) (lf 112162400469046))) (node (node (node (lf 79791760605864921497911300) (lf 954875276826345512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702701) (lf 882793493800976416) (lf 11879702701) (lf 11879702701)) (lf 52232909840411) (lf 3178833)) (node (node (lf 14161191059) (lf 116553870278708) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 891820483728162884) (lf 1564735) (lf 1564735)) (lf 6913024067) (lf 425995)) (node (node (lf 12819095707) (lf 1144019866924679232) (lf 12819095707) (lf 12819095707)) (lf 97926090784102505085681668) (lf 1040507) (lf 7822284261949826400280)) (node (node (lf 10994466657705893576714) (lf 855758701897170952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 7449731143) (lf 3244315) (lf 12885491776)))) (node (node (node (node (lf 548875) (lf 123159530176596) (lf 548875) (lf 548875)) (node (lf 11068532859376786243596) (lf 8191020978444014092300) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14698586323) (lf 3391789)) (node (node (lf 81000834017446539126980612) (lf 94564845518892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 855785095410728998) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 6241820749) (lf 3408225)) (node (node (lf 1499289) (lf 139646433280052) (lf 1499289) (lf 1499289)) (lf 140200551866527) (lf 1648386740299874350) (lf 116553870016523)) (node (node (lf 1008894837821472912) (lf 139646433427528) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 48933166964745) (lf 140203773386943) (lf 15033172008))) (node (node (node (lf 872488965) (lf 1008900880973791272) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 909828289194442764) (lf 3288719399) (lf 3288719399)) (lf 121510330671253) (lf 3522871)) (node (node (lf 1302667) (lf 1008900880974020652) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 855785096081817648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202833862875) (lf 3375481)) (node (node (lf 88520954912905) (lf 8265060179407863906358) (lf 88520954912905) (lf 88520954912905)) (lf 106115691389089) (lf 974899) (lf 981884780365135883)) (node (node (lf 29140078370853) (lf 101166210785318) (lf 29140078370853) (lf 29140078370853)) (lf 8043708269824413548682) (lf 3318163) (lf 12885426228))) (node (node (node (lf 11074183301) (lf 1008906378532012072) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 828753601639006240) (lf 12819226791) (lf 12819226791)) (lf 53332287332377) (lf 3162439)) (node (node (lf 9731940489) (lf 102259413696564) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 107764488208452) (lf 105015911276699) (lf 105015911276699)) (lf 53332555800609) (lf 3359103)) (node (node (lf 1302559) (lf 102262635036730) (lf 1302559) (lf 1302559)) (lf 5033730115) (lf 8121147495) (lf 116558433779736)) (node (node (lf 12215238823) (lf 7305658325498614562824) (lf 12215238823) (lf 12215238823)) (lf 120960038027404) (lf 3162383) (lf 12214648886))) (node (node (node (lf 83572548509828) (lf 1008922871206674472) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879686289) (lf 747687703466000420) (lf 11879686289) (lf 11879686289)) (lf 104576584816600607743361050) (lf 3293521)) (node (node (lf 12013756563) (lf 8053653556) (lf 12013756563) (lf 12013756563)) (lf 69823350956079) (lf 61029808136231) (lf 12885426187)) (node (node (lf 14966841503) (lf 9371864829330008408128) (lf 14966841503) (lf 14966841503)) (lf 14295867589) (lf 958573) (lf 1143997876692123672)) (node (node (lf 11611234467) (lf 891787498379329544) (lf 11611234467) (lf 11611234467)) (lf 16040714443) (lf 3211553) (lf 123158187999296)))) (node (node (node (node (lf 1138821) (lf 123159932829786) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 7305604284502109274124) (lf 103915460059301) (lf 103915460059301)) (lf 1728707) (lf 3244337)) (node (node (lf 918813498284261508) (lf 7822239236948668891180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512784544503578662) (lf 101166210482214) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305045) (lf 3457383)) (node (node (lf 1253401) (lf 837769594302578742) (lf 1253401) (lf 1253401)) (lf 9371810785588751548590) (lf 1958095) (lf 837764092583575563)) (node (node (lf 1335331) (lf 9371927886321861476428) (lf 1335331) (lf 1335331)) (lf 48933703852041) (lf 1153061708313116862) (lf 100067101294636))) (node (node (node (lf 1409392645) (lf 105557411659816) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 828752501322055700) (lf 4228243499) (lf 4228243499)) (lf 990909030104334484) (lf 3506491)) (node (node (lf 927837191354318986) (lf 8265060173910305767468) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105565532897432) (lf 999900284157935664) (lf 105565532897432) (lf 105565532897432)) (lf 14967070927) (lf 3473785)) (node (node (lf 1269787) (lf 954863183406465078) (lf 1269787) (lf 1269787)) (lf 106115557105825) (lf 811059) (lf 981886979388424203)) (node (node (lf 11611185285) (lf 7305541231908302716936) (lf 11611185285) (lf 11611185285)) (lf 42336231399437) (lf 3547567) (lf 14630469684))) (node (node (node (lf 319495) (lf 918836583665713192) (lf 319495) (lf 319495)) (node (lf 26941189365801) (lf 882806692772347936) (lf 26941189365801) (lf 26941189365801)) (lf 66526963769417) (lf 3293511)) (node (node (lf 11879456905) (lf 918839882200645684) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221082) (lf 108863999901766) (lf 855787295844221082) (lf 855787295844221082)) (lf 12986944727638820388896) (lf 3506559)) (node (node (lf 4228112411) (lf 954865383637680186) (lf 4228112411) (lf 4228112411)) (lf 13624713411) (lf 7986798647) (lf 10201530392)) (node (node (lf 26940786663433) (lf 7231916385199915925512) (lf 26940786663433) (lf 26940786663433)) (lf 5436465227) (lf 3293455) (lf 12482838586))) (node (node (node (lf 1138699) (lf 1008926169741606952) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 792723700276658212) (lf 3691421747) (lf 3691421747)) (lf 122610245001371) (lf 3539285)) (node (node (lf 46732801155093) (lf 1008918473160097844) (lf 46732801155093) (lf 46732801155093)) (lf 69823216672799) (lf 16040681643) (lf 14227767307)) (node (node (lf 53330676293649) (lf 9371900858127027437632) (lf 53330676293649) (lf 53330676293649)) (lf 954875284410613892) (lf 2105533) (lf 954846691940007960)) (node (node (lf 6862972516324592599178) (lf 5903624713299868942348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53331750412361) (lf 3309861) (lf 13690830920)))) (node (node (node (node (lf 1204363) (lf 15033368672) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 6125057699778824273932) (lf 103915460010125) (lf 103915460010125)) (lf 1744981) (lf 3391797)) (node (node (lf 385055) (lf 7084387488397454164012) (lf 385055) (lf 385055)) (node (lf 12416639155) (lf 7305793449980110340134) (lf 12416639155) (lf 12416639155)) (lf 1826911) (lf 3285391)) (node (node (lf 48930482233353) (lf 864791192066850870) (lf 48930482233353) (lf 48930482233353)) (lf 9371806279240076607646) (lf 17114718415) (lf 100059182432267)) (node (node (lf 11208532131) (lf 981901275053113428) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 2105569) (lf 116559775957036))) (node (node (node (lf 4630683653) (lf 123151745187880) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 891813891221798932) (lf 7449600047) (lf 7449600047)) (lf 1728711) (lf 3408193)) (node (node (lf 3288473613) (lf 9371900847131911159852) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 96762929479728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17114587295) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 1008906380142968886) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7121298999747529801888) (lf 2023603) (lf 116557561659476)) (node (node (lf 56628540153895) (lf 720650712538939400) (lf 56628540153895) (lf 56628540153895)) (lf 59928551661581) (lf 3227913) (lf 17046683700))) (node (node (node (lf 40134925950981) (lf 954868679756480552) (lf 40134925950981) (lf 40134925950981)) (node (lf 11215841098488869093392) (lf 101165807894560) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12691792317210304249880) (lf 3195211)) (node (node (lf 1812111379) (lf 105559961894964) (lf 1812111379) (lf 1812111379)) (node (lf 12953559227) (lf 122058139484240) (lf 12953559227) (lf 12953559227)) (lf 1153045214564941984) (lf 327687)) (node (node (lf 1319071) (lf 1144016568390189114) (lf 1319071) (lf 1319071)) (lf 945866985711370435) (lf 1693419988264583256) (lf 954846689523826712)) (node (node (lf 1333091880732508168) (lf 882806691161735176) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 5302214727) (lf 3227925) (lf 123157785346106))) (node (node (node (lf 614411) (lf 1144037459110920232) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 101166076330020) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3359067)) (node (node (lf 117108257235077) (lf 116555078336564) (lf 117108257235077) (lf 117108257235077)) (lf 106115691372719) (lf 1654954) (lf 835595)) (node (node (lf 87046201075363972919787536) (lf 112157031759944) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 12027736546106405347334) (lf 69826438225983) (lf 426024)) (node (node (lf 24741897609229) (lf 6493920523659648335884) (lf 24741897609229) (lf 24741897609229)) (lf 12396576851988690042896) (lf 3326247) (lf 983112))))) (node (node (node (node (node (lf 286725) (lf 13691191372) (lf 286725) (lf 286725)) (node (lf 11068262641749675245580) (lf 7453151215494289850380) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 6107586627) (lf 3244331)) (node (node (lf 1155085) (lf 954857684640104492) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 828755801064947750) (lf 12550824083) (lf 12550824083)) (lf 6241869901) (lf 3277151)) (node (node (lf 116558434312324) (lf 123153356161076) (lf 116558434312324) (lf 116558434312324)) (lf 105015911309487) (lf 69826438291535) (lf 3489988619)) (node (node (lf 123708011454617) (lf 123153356161096) (lf 123708011454617) (lf 123708011454617)) (lf 40136939708425) (lf 115457101795695841518534718) (lf 13690830888))) (node (node (node (lf 1597603) (lf 94561490010152) (lf 1597603) (lf 1597603)) (node (lf 846773498580074636) (lf 828759097855049740) (lf 846773498580074636) (lf 846773498580074636)) (lf 102762974726246480931749908) (lf 3359031)) (node (node (lf 1302673) (lf 918828887084433452) (lf 1302673) (lf 1302673)) (node (lf 12819292339) (lf 91265371340838) (lf 12819292339) (lf 12819292339)) (lf 12913288357932668928030) (lf 3391859)) (node (node (lf 10805780617) (lf 100063611781174) (lf 10805780617) (lf 10805780617)) (lf 175926222913568) (lf 1007735) (lf 139646432870411)) (node (node (lf 12013887651) (lf 1008926170144309338) (lf 12013887651) (lf 12013887651)) (lf 14698520779) (lf 3227907) (lf 139649520484396))) (node (node (node (lf 10000375941) (lf 100060390408232) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 828753601236353050) (lf 11745452199) (lf 11745452199)) (lf 135254830104774) (lf 3178821)) (node (node (lf 3288604689) (lf 918834384642424884) (lf 3288604689) (lf 3288604689)) (node (lf 103916399648939) (lf 1071961177267748926) (lf 103916399648939) (lf 103916399648939)) (lf 53332690018385) (lf 3473789)) (node (node (lf 981886983952621706) (lf 864793391090106426) (lf 981886983952621706) (lf 981886983952621706)) (lf 9445602263833815416992) (lf 958517) (lf 102264782405656)) (node (node (lf 100067236438178) (lf 738665111585325064) (lf 100067236438178) (lf 100067236438178)) (lf 121509793800333) (lf 3195149) (lf 116560447045686))) (node (node (node (lf 79791760605869320014209030) (lf 981896874993221672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12953460911) (lf 87966836457504) (lf 12953460911) (lf 12953460911)) (lf 104576584825608357357961290) (lf 3211601)) (node (node (lf 1269907) (lf 119852807815220) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 891820484265033796) (lf 35738356244535) (lf 35738356244535)) (lf 6913024035) (lf 12214255623)) (node (node (lf 14966579355) (lf 7822338327135587500096) (lf 14966579355) (lf 14966579355)) (lf 11953832472922519257092) (lf 1007707) (lf 954846689523990552)) (node (node (lf 10994520702001000833034) (lf 7305793433487435923464) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 7449862223) (lf 3277083) (lf 112163071557696)))) (node (node (node (node (lf 548883) (lf 14227914836) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 8781316788803793485836) (lf 97318390292645) (lf 97318390292645)) (lf 14295916739) (lf 3457325)) (node (node (lf 9887797121270329483274) (lf 6863008545114027376684) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1387172460461703188) (lf 882806693175001126) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15101305051) (lf 3440993)) (node (node (lf 1499283) (lf 139646433427508) (lf 1499283) (lf 1499283)) (lf 140200551833775) (lf 13503584176538181550126) (lf 119852807553035)) (node (node (lf 1008911880453079192) (lf 9371900864724097204300) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 48933703852101) (lf 1153061708850118878) (lf 983080))) (node (node (node (lf 1409359877) (lf 1144008871808172072) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 101164465651724) (lf 4228259887) (lf 4228259887)) (lf 120960574963908) (lf 3359035)) (node (node (lf 1433759) (lf 94564845682732) (lf 1433759) (lf 1433759)) (node (lf 106115288719513) (lf 891813893100847152) (lf 106115288719513) (lf 106115288719513)) (lf 15101321423) (lf 3408249)) (node (node (lf 101715094446217) (lf 918834387595395126) (lf 101715094446217) (lf 101715094446217)) (lf 106115691323553) (lf 1007699) (lf 918836583665713163)) (node (node (lf 29140078338053) (lf 101166210834470) (lf 29140078338053) (lf 29140078338053)) (lf 1679437) (lf 3350935) (lf 589876))) (node (node (node (lf 13221666949) (lf 100062403674152) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 828755800662294560) (lf 16040452263) (lf 16040452263)) (lf 66526426865737) (lf 3211591)) (node (node (lf 10805715085) (lf 1008908577555300404) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 107764488273988) (lf 105015911211163) (lf 105015911211163)) (lf 53332287299617) (lf 3383707)) (node (node (lf 2214846491) (lf 1144016568389795898) (lf 2214846491) (lf 2214846491)) (lf 5033746499) (lf 8121147447) (lf 119856968712216)) (node (node (lf 100067236438178) (lf 747672310303211528) (lf 100067236438178) (lf 100067236438178)) (lf 990904631520952460) (lf 3211535) (lf 12214796342))) (node (node (node (lf 9664798852) (lf 116555078336552) (lf 9664798852) (lf 9664798852)) (node (lf 12953460881) (lf 747687704002871332) (lf 12953460881) (lf 12953460881)) (lf 122610379350219) (lf 3342673)) (node (node (lf 14161240211) (lf 139646433034292) (lf 14161240211) (lf 14161240211)) (lf 69823350956063) (lf 13208400242012121219142) (lf 12886040640)) (node (node (lf 1318945) (lf 8265096213702441074752) (lf 1318945) (lf 1318945)) (lf 117111747289221) (lf 893021) (lf 7822338305145354944536)) (node (node (lf 12550774955) (lf 891787498916200456) (lf 12550774955) (lf 12550774955)) (lf 14966972615) (lf 3244321) (lf 12885737536)))) (node (node (node (node (lf 1204357) (lf 14630715482) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 7453178237092054122508) (lf 95119232770189) (lf 95119232770189)) (lf 1728659) (lf 3260721)) (node (node (lf 918828891648401546) (lf 8264961094718503436332) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1396180759832092722) (lf 101166210547750) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 15101305037) (lf 3195245)) (node (node (lf 18143619751945) (lf 9371783759039157452854) (lf 18143619751945) (lf 18143619751945)) (lf 9371810785588751548574) (lf 1958063) (lf 954857684640038919)) (node (node (lf 2617548835) (lf 1008918473562914892) (lf 2617548835) (lf 2617548835)) (lf 12101460473106039095364) (lf 2105599) (lf 105564659515436))) (node (node (node (lf 2483134469) (lf 4832264232) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 828753600833699860) (lf 7449468971) (lf 7449468971)) (lf 120960574849172) (lf 3277119)) (node (node (lf 1187857) (lf 8265096202707324796972) (lf 1187857) (lf 1187857)) (node (lf 12886417560) (lf 855780692129726512) (lf 12886417560) (lf 12886417560)) (lf 17114587355) (lf 3506553)) (node (node (lf 50031738740763) (lf 954863184614424630) (lf 50031738740763) (lf 50031738740763)) (lf 106115288670369) (lf 679987) (lf 105557948628999)) (node (node (lf 94569074278532) (lf 828743704423596040) (lf 94569074278532) (lf 94569074278532)) (lf 44535388872717) (lf 3383707) (lf 15033172020))) (node (node (node (lf 581639) (lf 1008908577555300392) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 891813892027105312) (lf 35737416622125) (lf 35737416622125)) (lf 53332287234073) (lf 3342663)) (node (node (lf 11879587985) (lf 954868679756480564) (lf 11879587985) (lf 11879587985)) (node (lf 855787295844155546) (lf 111063023091786) (lf 855787295844155546) (lf 855787295844155546)) (lf 123710025212065) (lf 3539327)) (node (node (lf 6375596059) (lf 9371900854828492554298) (lf 6375596059) (lf 6375596059)) (lf 14161584323) (lf 2089207) (lf 139648178307096)) (node (node (lf 26940786647049) (lf 792708306576998408) (lf 26940786647049) (lf 26940786647049)) (lf 5436465223) (lf 3326223) (lf 112162668904506))) (node (node (node (lf 106507) (lf 1144034160575987752) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 855785095276511268) (lf 3959857203) (lf 3959857203)) (lf 999920078253867210) (lf 3211609)) (node (node (lf 46732801122309) (lf 112157031759924) (lf 46732801122309) (lf 46732801122309)) (lf 96111964126363120197550110) (lf 1949898) (lf 14228217940)) (node (node (lf 10625612834976808763408) (lf 1008911877701107776) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 1630279) (lf 1810621) (lf 9371900836136794882072)) (node (node (lf 1417261) (lf 6051198665889813790732) (lf 1417261) (lf 1417261)) (lf 53331750395977) (lf 3162407) (lf 14227767368)))) (node (node (node (node (lf 1335435) (lf 139653010145376) (lf 1335435) (lf 1335435)) (node (lf 846773498580123812) (lf 738667310608580620) (lf 846773498580123812) (lf 846773498580123812)) (lf 51133264076821) (lf 3424565)) (node (node (lf 647199) (lf 837764096744439852) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 882796791798988838) (lf 105015777091751) (lf 105015777091751)) (lf 69825498701915) (lf 3309935)) (node (node (lf 1261056276323049492) (lf 918834384642572342) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 1581121) (lf 2105583) (lf 102258474123275)) (node (node (lf 11476967587) (lf 9371927890719907987540) (lf 11476967587) (lf 11476967587)) (lf 99739700883462732043010058) (lf 2105537) (lf 119858310889516))) (node (node (node (lf 9463472261) (lf 8053489704) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 101165002522644) (lf 11879702699) (lf 11879702699)) (lf 16577716423) (lf 3440961)) (node (node (lf 5435957261) (lf 1008900881376870444) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 882809992917844030) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9371954918371161129118) (lf 3375485)) (node (node (lf 120409073901723) (lf 1144014369366786102) (lf 120409073901723) (lf 120409073901723)) (lf 9445602264933595545776) (lf 1728691) (lf 10200875032)) (node (node (lf 56628540203047) (lf 720650713075810312) (lf 56628540203047) (lf 56628540203047)) (lf 100344827939109294114897932) (lf 3260681) (lf 102266795671606))) (node (node (node (lf 40134926082057) (lf 1144019866924613672) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215908654132681342992) (lf 855771895499833376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12691900407449987383320) (lf 3244363)) (node (node (lf 1220755) (lf 105561169854516) (lf 1220755) (lf 1220755)) (node (lf 12685107373) (lf 130854232637520) (lf 12685107373) (lf 12685107373)) (lf 1153045214564941984) (lf 1138728)) (node (node (lf 12819112095) (lf 954868679756546112) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 206716307161204) (lf 1008889885857579032)) (node (node (lf 1333091880732491784) (lf 891813890416492552) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 6375989323) (lf 3522841) (lf 12483084346))) (node (node (node (lf 1155211) (lf 8053899304) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 1071957877390688292) (lf 12550856883) (lf 12550856883)) (lf 999919527894007962) (lf 3391835)) (node (node (lf 83572884127876) (lf 116556286296116) (lf 83572884127876) (lf 83572884127876)) (lf 106115691372703) (lf 15973564586) (lf 983047)) (node (node (lf 123705863954585) (lf 1008922871206674504) (lf 123705863954585) (lf 123705863954585)) (lf 12027736546106338197510) (lf 14093884496544902529118) (lf 12214255656)) (node (node (lf 26941055082509) (lf 828743704692031500) (lf 26941055082509) (lf 26941055082509)) (lf 12396644407632502292496) (lf 3457321) (lf 17046683720))))) (node (node (node (node (node (lf 548869) (lf 139651667968076) (lf 548869) (lf 548869)) (node (lf 11068532859376786292772) (lf 666609716033650700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6107586579) (lf 3260715)) (node (node (lf 9887652990688889487364) (lf 981879282806980652) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837769598262853778) (lf 828759099599880230) (lf 837769598262853778) (lf 837769598262853778)) (lf 6510321749) (lf 3318163)) (node (node (lf 1253523) (lf 1144037459110920244) (lf 1253523) (lf 1253523)) (lf 105015911309471) (lf 69826438291503) (lf 112155286634507)) (node (node (lf 123708011454609) (lf 1144037459110920264) (lf 123708011454609) (lf 123708011454609)) (lf 48933703852103) (lf 140204310388959) (lf 14227767336))) (node (node (node (lf 873787397950750852) (lf 837764092583575592) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1433647) (lf 855785093665898508) (lf 1433647) (lf 1433647)) (lf 102762974726248130400518164) (lf 3424567)) (node (node (lf 1433745) (lf 954857684640268332) (lf 1433745) (lf 1433745)) (node (lf 12819292327) (lf 828759099868315690) (lf 12819292327) (lf 12819292327)) (lf 12913288357382577569822) (lf 3424627)) (node (node (lf 12416458905) (lf 1144014369366540342) (lf 12416458905) (lf 12416458905)) (lf 106115691421857) (lf 974947) (lf 837769590141796363)) (node (node (lf 801734203301724323) (lf 123153356210272) (lf 801734203301724323) (lf 801734203301724323)) (lf 14698537163) (lf 3252619) (lf 12214255668))) (node (node (node (lf 11074117765) (lf 954863182198259752) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 855785094605422618) (lf 12819226795) (lf 12819226795)) (lf 53332287332425) (lf 3195205)) (node (node (lf 5436088337) (lf 100063611633716) (lf 5436088337) (lf 5436088337)) (node (lf 103916399583387) (lf 891820490707484740) (lf 103916399583387) (lf 103916399583387)) (lf 53332690018337) (lf 3506557)) (node (node (lf 981886983751221386) (lf 954865381221662778) (lf 981886983751221386) (lf 981886983751221386)) (lf 1597507) (lf 2023543) (lf 105563317338136)) (node (node (lf 11678310562) (lf 828753600028393480) (lf 11678310562) (lf 11678310562)) (lf 120960038027460) (lf 3244301) (lf 119858981978166))) (node (node (node (lf 84122371432581) (lf 1008918473160097832) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751766673) (lf 6494001601647080685604) (lf 106114751766673) (lf 106114751766673)) (lf 104576584825608357357961242) (lf 3244369)) (node (node (lf 1466515) (lf 123151745351732) (lf 1466515) (lf 1466515)) (node (lf 69823350956091) (lf 107758045757508) (lf 69823350956091) (lf 69823350956091)) (lf 1613989) (lf 12214255627)) (node (node (lf 1564831) (lf 8265060184905422045248) (lf 1564831) (lf 1564831)) (lf 13758931139) (lf 1007675) (lf 1008889885857742872)) (node (node (lf 10994520702000933650442) (lf 882780299124572168) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 13893198023) (lf 3326235) (lf 116561118134336)))) (node (node (node (node (lf 548899) (lf 14228062292) (lf 548899) (lf 548899)) (node (lf 103915728511147) (lf 6125012663782550487052) (lf 103915728511147) (lf 103915728511147)) (lf 14295916691) (lf 3178801)) (node (node (lf 112711552868493) (lf 7084369473998944649260) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460461588500) (lf 891813892429758502) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 14832853205) (lf 3490145)) (node (node (lf 1499295) (lf 837769591081353270) (lf 1499295) (lf 1499295)) (lf 140200551833759) (lf 13503584176538181550126) (lf 9328967720)) (node (node (lf 1008911880453079184) (lf 981896875798642764) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 44535120437257) (lf 1153061708850118846) (lf 17046683688))) (node (node (node (lf 2483101701) (lf 100059182432296) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 101164465717260) (lf 7449485359) (lf 7449485359)) (lf 120960574963860) (lf 3391803)) (node (node (lf 1695903) (lf 94566053642284) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 101166881570864) (lf 12886417590) (lf 12886417590)) (lf 17114603743) (lf 3424633)) (node (node (lf 101715631349897) (lf 9371864823832450269238) (lf 101715631349897) (lf 101715631349897)) (lf 141300197744801) (lf 1007667) (lf 918836587893719098)) (node (node (lf 10773096719422698307588) (lf 104465953628222) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 44535388921925) (lf 3449251) (lf 13690830900))) (node (node (node (lf 13221798021) (lf 1144014369366392872) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 828759099197227040) (lf 16040583343) (lf 16040583343)) (lf 48933972287513) (lf 3227975)) (node (node (lf 11879456909) (lf 102262634922036) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 999906881764573252) (lf 102816351084699) (lf 102816351084699)) (lf 12986944728738600517712) (lf 3408255)) (node (node (lf 4228128799) (lf 918836586618650682) (lf 4228128799) (lf 4228128799)) (lf 6644392003) (lf 8523800679) (lf 123155503644696)) (node (node (lf 26940786663461) (lf 747672310840082440) (lf 26940786663461) (lf 26940786663461)) (lf 120960037978252) (lf 3244303) (lf 139650191573046))) (node (node (node (lf 10201669764) (lf 116556286296104) (lf 10201669764) (lf 10201669764)) (node (lf 864788446912544912) (lf 828755800930730020) (lf 864788446912544912) (lf 864788446912544912)) (lf 121510733373595) (lf 3391829)) (node (node (lf 1220629) (lf 954875276826345524) (lf 1220629) (lf 1220629)) (lf 69823216705591) (lf 13208400242012121219110) (lf 1138760)) (node (node (lf 53330676293663) (lf 954868680964603968) (lf 53330676293663) (lf 53330676293663)) (lf 13758931077) (lf 1711434936395595868) (lf 918817894920978456)) (node (node (lf 11745452195) (lf 74772696924168) (lf 11745452195) (lf 11745452195)) (lf 16040714439) (lf 3277089) (lf 12885884992)))) (node (node (node (node (lf 1335429) (lf 139652607492186) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 8781343810401557757964) (lf 103915460059277) (lf 103915460059277)) (lf 14698569923) (lf 3309873)) (node (node (lf 918828891447050372) (lf 819749698234925100) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1396180759362289702) (lf 999900283486847014) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 14832804045) (lf 3342701)) (node (node (lf 48930482233365) (lf 864791188845625398) (lf 48930482233365) (lf 48930482233365)) (lf 9371810785588751483038) (lf 17114718415) (lf 954857684640038923)) (node (node (lf 2885984291) (lf 9371954907919625748556) (lf 2885984291) (lf 2885984291)) (lf 12101460473106039095304) (lf 17249067233) (lf 11543314476))) (node (node (node (lf 4630618117) (lf 112155286732840) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 828755799856988180) (lf 4228243495) (lf 4228243495)) (lf 14967005383) (lf 3350935)) (node (node (lf 1140957193) (lf 954857685848326188) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 882802289357127728) (lf 1531963) (lf 1531963)) (lf 14967070879) (lf 3539321)) (node (node (lf 10404224882845061103626) (lf 9371900852629469298742) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 141300197695665) (lf 111830139851395718072385586) (lf 123151745351687)) (node (node (lf 30239724216359) (lf 828750301493461000) (lf 30239724216359) (lf 30239724216359)) (lf 51132727140365) (lf 3178761) (lf 835636))) (node (node (node (lf 1122313) (lf 102262634922024) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 909828290536620064) (lf 35737416605737) (lf 35737416605737)) (lf 66526963769369) (lf 3457353)) (node (node (lf 792721505079361672) (lf 981890277923356724) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 846779546229620890) (lf 111063023157322) (lf 846779546229620890) (lf 846779546229620890)) (lf 140752589668572) (lf 10201686040)) (node (node (lf 6375858207) (lf 9371927876426256826426) (lf 6375858207) (lf 6375858207)) (lf 13624729795) (lf 17114783927) (lf 774702701744554008)) (node (node (lf 1333091880732508196) (lf 792708307113869320) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 6376005711) (lf 3178773) (lf 116560715481146))) (node (node (node (lf 221195) (lf 123152148201512) (lf 221195) (lf 221195)) (node (lf 3557187619) (lf 891813892295540772) (lf 3557187619) (lf 3557187619)) (lf 999920078253867162) (lf 3227993)) (node (node (lf 10182981044251920580612) (lf 112158239719476) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106115691405495) (lf 1949866) (lf 14630469639)) (node (node (lf 10625756950164884619280) (lf 1144019866925072448) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12027628456416746422278) (lf 17181671612) (lf 1008889887468552216)) (node (node (lf 26941055131685) (lf 6124985642184786214924) (lf 26941055131685) (lf 26941055131685)) (lf 53331750363153) (lf 3227943) (lf 14630469704)))) (node (node (node (node (lf 1597579) (lf 983142) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 828753600296828940) (lf 792728653582860428) (lf 792728653582860428)) (lf 48933972254741) (lf 3473717)) (node (node (lf 647215) (lf 9371783753541599313964) (lf 647215) (lf 647215)) (node (lf 12819308727) (lf 882796792335859750) (lf 12819308727) (lf 12819308727)) (lf 69825498701903) (lf 3342703)) (node (node (lf 10805780629) (lf 954863182198407222) (lf 10805780629) (lf 10805780629)) (lf 35738356162593) (lf 1958065) (lf 116553870114827)) (node (node (lf 12013838499) (lf 1008922872817385556) (lf 12013838499) (lf 12013838499)) (lf 12175202411205714526218) (lf 17248821441) (lf 123156845821996))) (node (node (node (lf 10000343173) (lf 139646432870440) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 101165002588180) (lf 11879702695) (lf 11879702695)) (lf 1827015) (lf 3506497)) (node (node (lf 2214731785) (lf 1008900882584829996) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957843482) (lf 891817192172601406) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1843297) (lf 3391869)) (node (node (lf 120409073868947) (lf 1144014369366933558) (lf 120409073868947) (lf 120409073868947)) (lf 9445602264933595545760) (lf 16510501042) (lf 94568200896536)) (node (node (lf 88858040197222780681601030) (lf 828752500516749320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 121509793849541) (lf 3293449) (lf 105565330604086))) (node (node (node (lf 79790579942186610048679940) (lf 8053653544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681310224) (lf 8191210140623480274976) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1794139) (lf 3342667)) (node (node (lf 10403094675) (lf 1144019866924613684) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 104459510874174) (lf 12953559213) (lf 12953559213)) (lf 140752589668512) (lf 11543085063)) (node (node (lf 14966595743) (lf 1008911876090298432) (lf 14966595743) (lf 14966595743)) (lf 46734143692867) (lf 1693419988264583256) (lf 83570937200664)) (node (node (lf 1400875) (lf 101164197216264) (lf 1400875) (lf 1400875)) (lf 7449731147) (lf 3162395) (lf 12483231802))) (node (node (node (lf 1269899) (lf 139646433427496) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 891802891542118436) (lf 12282388643) (lf 12282388643)) (lf 1810525) (lf 3440987)) (node (node (lf 954846693886673028) (lf 1144030862041055284) (lf 954846693886673028) (lf 954846693886673028)) (lf 140200686117047) (lf 7315497005) (lf 983051)) (node (node (lf 123708011454623) (lf 116556286296136) (lf 123708011454623) (lf 123708011454623)) (lf 13826056386) (lf 14093884496544902529086) (lf 12482723880)) (node (node (lf 59926672416805) (lf 7010429357724455305228) (lf 59926672416805) (lf 59926672416805)) (lf 12396644407632502259728) (lf 3522857) (lf 116561923440716))))))
set_option maxRecDepth 524288 in
private def p20912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a2232c56508c904de03b8136837f014c0df408b80ea022a0f1c07903c504e603b8138827701dc09d437980aa0de2043c075010d0e7e03d839e86ef01541bb437d80aa0df21bdc05506f5070e02981c28383014c0e0439d80f60e72044c0750111023603a808c851b1514146428f8a8a0a3a213c543084d10962a184248847150c211428b8a8a0a2a0f3c07903cd0e8603d83a08abb15042ae457d8ac615f215dc567057511ae2b2846a88cf159423342c18ace0b0215fc567057d0af62b382bc8ac315042b044218a8610822bfc5630afd16162b185848b07158c2c141e580f2079234bc12717611a4e35886a68c4f1ac431346918d821a5a330c6c10cc1182e360860a8b4b1aa42d246778d5219da2edc6a90bb5172e35c85ca8cb31ae434c46438d721962320c6430c81188e32186228bff190c2ff45dd8c861772347c6910d1d19c634886708caf1a8434946378d42195a29bc6cd0a6d140631b85008d3718dc34f46898c6e1a22336c6370cd9192631b86488d0f1a1c34e45f38d0e17ca342c69b0d0919e634d86788bdf1a6c2f745a98d7616a22d1c6bb0b45191e35d86468adf1b242b746a38d8e15ba34bc6bf0add1a56361856e8a6f1a8c29b45018d2e14022d4c6950a0100462d480108b4b169400845a38b4600425c1c0bf00a22e0a5a3c053168d2efe0a68bbe978f032c01e806896d315145b44b1981022c621d5c0830755025e03e809683e702040f9409380fa024a048c07d0121025603e809495e701fc579414380fe050a0a0c07f0281051e03f8146978b165c2bb4bc382b6049c0884b839706017a5e0c15b023e2d325dfc07701b604da5dec2df04392eee0ad812502212ee611680c5063e09625dbc41108f5181e2ca85928bcb181c2f243438ae215d419e433b868615cc19d465f8c6e197a585c04116152ed601f8ba68bbf1ae42ef4bb382be135a5d8c15b054604422e8c15b0165028605085d10d361a1425146038c06079a5d7c16909792eb6020806c975717440504afb80822bea5d4c7bd05d21f425d3c12100d12e9632585b68b57014403d85ab17292e8e1a683a0968f08c45a34ba1823605da32dc6bb0cb52e7e040823d01652e7613580b2973708fc05945ed871e0fe20bdc5ed02f52e66015808a972f049c0c4450d8d0e1a742864b9587a601441a6838906f1173e05085cf0b76018a2eac5d501411b1626486c4972716ec33345cb8b9602825a4cb4903811a9636086a50a6d2106173884097230b9c3e74b8f8b76184a5c6c31f04bd2e2e26483fe8c6b1a6c31a4b5181422d440bd4b53802202845a985a28cab18dc32a4b89808e08545c3c19d036917362e680a08d8b02841ff86c50b952e165ba8324970717b40ba4b8184d208825bfc5bb0b8d2df6120831683c301e40f04b6d8a822db25bdc25706492de617383208c5f1b0431746078d36181a5bbc66d0c6e17225bac6af0c792dce2ae8b718ade1ab436086be8bfb1a842fe4b6f814a2d6a2afc54108061144241855e96db15242ae467d8d8219f2357c6b10d5d174e2e980a08cdf1b043374b6b8a8a09d41464b6984ea0a2a5b3c16306352d860668b408d971b343658b3896bb059c14f81108c0702845a986028c031ae43004b45833213ac0e145f78d5217da2f6c5ed0b771aa42dd462d8d9a18b22e2cb450b892d663018b4596ba096a2fcc6bb0b8916d65a2825a8b0316d42c045f58d76180a2e1c05316c116b60a680a10112172c35c85c28b57195405085ad0ba916862fa85f90b4216ac2db865316b12d962e780a096b32d64031464f8d52193a5b1c5f90d0e194a5b0c19903812d7e04382590b8a2d7635d861096b700fc03446178b56185a5acc00706f12d0603e8b409687017c0508b430b6d2d5e34d85e496ab1ae42fa45e18d761782325c6b90c95169e05085cf0b4e193c1bb4b538d7617325a8cb430bd12d3e18d824106892d3606e81108bb31aec2ec4b4b8b5617e25a4c5f9014216ac2e9414580fe05125a3c199037d2d16050860f16871ae42e54b41808a024259fc0a5014e0c6a59ec19b03892be62a4857f0d7b2bdc2ad462b803200940da45b58d9616d435e856e829301fc0a443158a922be2189c315015a0c4a2d9c5b30c552c9e593862c8b63068c29f455f884619c42af85b10d692cee2a5855a967315245954b23964618b259bc6ad0c371b0430d45af8d5e16bc31e8320966b09441904b3395fe009a598c5510b012cbe0b883228c4b1b343124b2d899e19bc360868a9657158c2c0461d8c3a0c8c2d7863c96531b2c593c6cd0c312c961468b018ade2c0430e46a78d4e14da33dc67b16471b343554b2181aa09ba58fc5af0c4e0a5258ec6b10c392c6e136826501652c6612381f2962f125c1b583c6962b12441d283c69627133c346c6af0d621a32588c55105d20a4a587c01500460dca586c19f033a0b5a585c0d300d118361ab860c9613047c583c0dd01f92c1616e82d696070b7c2bb4b018d621b0a57fc19f0a7d2bf61f880b295f7034409780688d031ae43404191892a0f3a0c6c191014a0632362c6b90cc5183604183e70755081e2b2848509fe081c2b7860d0d421b1257cc55d0afe2bde3558af58d9a1b2a579c0ed02852bc62a084530ac12bbe2a0854d0abd103e206840f004d2bb62b3827b05ca0aea575c1a1048a07322adc5410ab5) (ReplayFast.packedGroup 6 0xcc05c8bd2886b125c21a4bf583fa022a19bc33717e934ee35b85609a731a242514a3d8c460a3a51dc9b514760e2451e4d3787122b6269ac39315a1170e11885c29a671b2c5b645a1839e168262fc40918bd34c664c8cc29a5f09f41694cb9890632e2696c1d114f134ae24b8bf89a531ab430d8cc28b5b01dc2d64d27950607445524d258b3a3362691c61b051d348624b8c469a3f0e145654d1d8a9215f268dc3a509e934661738b389a2f1ab468ac61b05152f4e0448bd301ed344e56389dc9a23121c2684ba5801e00145d24ac787120e3c5634d0f8b6e192c1bb4c17982e0222686c0f3084d30561a48c149a17073c0e889d69a132e3c12d4d078642341632086d49a0708341374d0185b60d0265accb516d533fe0e981d114e133f635d800f06f933ee2de8651071233e61bb800700c10bd60a782f499ef01b4038801302fa02ca2d0c22b0d7507062d081c099eb09f416e82d299e70d241c1837699e308e40e04cef87f22e665cc86668863103c2184ced87de0dfa5f5c59517d533ae1e08ce986a60eaa673c5570b1d339617c84b50291338e2d881c48277118c09d4ce1819a02420e1c23103851a6e065806c8c13078c304869b0a1132fe65f850899bf0dc402584e899bb30b42b04cdb895e165c26b401d838e00740594cd985b615da66bc40919ab156429f4b038b3e2c0a65bc5290a5632da638c15d18e1334e0f484f699a315642224ccf890212742324ccd85d20c8a665c049012d2c062a28b00944707f45114cbb892a32ea664c5030afd331e1468cc58c461adc2ad4b8185be2e02661c273051933062498c46997f1a1c2e94b0196022da265ec6ad0c362da265dc08300fa0f2a65cc403084532de211828d196b188c3394cb38aea15c41a18127068132c614a8caf8b6615725c0c07d01022e02656c5670d212fa6041808117d132ae041808109f52c7e58f86d0995306a41ae84e88b6716cc35b4ca7895e136a652c54d19470a3464cc62319313286015806116fe1a8264fc6c90529327616f826906891a8e3518420993714442914c998d6e157264bc245192b06840e34c93847e323a648c1a50a7d323e0cd81c6991b13ac1bd4c8b80f60f742e54c89898a1292643c163059a0502642c0d5190705740594c8181aa31fe0af80b2959b2b341c78ad898fb08f41068c7b833a07ca365c6cb0d5531e62098c77887a14fa63ac3b1075e2802639c0cd140d2f26231839c8b8b00d42e2403b80762f22638c081048e02ca165c0eb0596052425a831298df18ec1914c6d809e009a635c26705be023c1104c698452065c0fb81e28b8b0ec40fe85c5011531661f38c5898cf2c7431e4af785de2bbc57b8b2a98cb061424984e098c71a3c3694c61892615da62fc4930859041606f81408203041400a810098bb0d742104c5b848e0c62205c40b085931661ab837e98af01241e0835306e51a8e33886a298ab127424084d098a7123c205842e98a3102c21942bf85ce0afa627c409086131362cd84e09897126c2be4c4984e60ba414a4c47881210ba622c36b09d1310e1d28c06988312441d28474987f1a2c2674c3d893a11a261dc6710d6a156a61cc5490ab530de1238316986b16742bb4c33851a14ac2ad4c31882211da5cec2631739307e2418c1e985f14640594c2d96ea0c8a615c1ed09ed30a62b785250ab5309e0f682d0984b14442c74c2384ea0b02610cb710ab5307e201846a96cf091c1668b668013014c329864f16962d9400481c0983b01f406680b2983700540da45eb892211ea0bac1750bd6021a60cc0490125305e2fc864c974b0de45d2806285eb08b418f82f4982b00c41c2837918272e940304c11807a024a5ddc0e51775303e259841108e9137e0b080e50281136626f857109b130360698c0b808601b2604c1230221301e208848d095211d2098c1310221301606f8c0382b20502600c0bd006e0ed404540ed828205140768474968b07dc5a24b9781aa2e5a5ffc0d503112ff62ab858c97f719541bb460380f208cc15c8602867317d40f3433386720ccc2bb4bf9881210b25fbc3d70b952fd6198857697e70e4c0308bf18b8219b41ff4bef80961b1a5cbc15b172d2fb60b48110972f0cd45cb4beb8a3616325f4c51109f12f9e2f7817497cb047c0c44be382d60c425f0c4970aed2f7e18c827d05ad2bf60b58afc802305dc2f7801097bb13341fc4bdb86920dda5ecc51301652f5e027837297ab05dc04485eb8bf217aa57ec24f15f92f4e2ed85c697a309d415d4bcf876a02225e6c5cb0baa16dc32a80631797001c1bb4bc9883e03da5d8c5d30d0e142a5b1cb6306212e8e15b8136973316ec0314b8d87de2e2e1a8837e95f303041c98af896c7093c2c64b5f8aaa16325acc047019a086c048458b8b16093c18c4b49856e0c74188460f8c1e096a5a2c229032e2d640f1435586aa14fa598c1550b952be61ec83fa8d9b165c2aa84af0b191b2631286188d7f08ac0e780bb006a07f435f46c781ba1b0e09180fc8d832d8c1bc46bf80ea2d7a35dc053169116062b185808b5b02e42d645ab87b616aa2d0c0550b4117b606185ec8d730f5c5c546b1845a2e32354c07b17451a9e02a8b44862b158c18a46a180ea2e6234fc04b03691a762b18af88d33158c598406380a2018a02fc05100bd0186028806080cb014403244698aca)) (q (ReplayFast.packedGroup 6 0x11244c34e4d95862ac418f8a5a9c970b9c15d49d1950e33fc4e8494392860bbc48c4e4985d20b9c48940e381c2038c29f4e4788260d6a593cb6905ce2c9a588c1bb162130fe24e8c3e8c07066430149a790f206ec4d349939b1234724c6c993131939163ad845911c511165f684449c87029c05283189c8324f42ad4e3f85d20c8271ecd050afd38ee2ce83409c73167458d83449c6f19b42f846cb8a921b2a71ac0c907f538ce2ca858e9c63165467345b5819208bc2da4c9f993e0a2a717c4c9158116062a785809c5b2cbc4bfcc67051913be0dd84ee88ab11544bf4d778a8235da61fc481187e1192715c4130a7d38a61b083f5088e2cb65968d449c4f14d47074e2586ba351262dc2d718b60b4a68ac27303563452711c2731649388624d85909c3f155470a4c3b8a9a30ec6a24b139626156a70ec017004a0dca614cc290c460a2c297852b184126164c287689c37112422684510ecd35d62a6854b12652616225844f130926864d08453130125b649d8447124924c6139854d05251dde3bb896c91fb095c19048e791ce23ac482844711f9239e4738d7508a6238a473c8e7089a23e23bbc45312b91dce498844d12411da63bb8769088e1dca49ec5490a9a152c49e48f1891212044784e1985a60b540408e1695c301fc04082d494bf10246db4a5d94ba2b842668a5e94bb131c2628a5c9c2f0a0c1428026964b15145924c298d6e30a270ac59905f21642709c549198d3846141853e9adb15646b64d079a0e15fa707c1ab0515383657f81b49a2b34543674e0b8c3a374a704c1ab1ba5381e0778c468817123c2054e059036120440a4e0391e612144804b718a822dc2700c7b509021eca6ffc3f5099d2dce2a08b729bfb1fa424087ea9bf715046104df984fa335a6fbc5490a9620826d9c8050912206a260c2e91b66132c26083231a0a1a626d9c2e915de36cc35584c315ea1a626fac0ef18a537ce2a68b729be31fac24487e49bdf207424488069bdb1ed424487ae931b2674242898c9bd702bc0a14de79bce20222d7c5af0ab937a65898c389bcf12044054de5865a13624c9c4830916264a6f1c483090e204a6e4c4491b91378624a84d697bf050c5ef82d49bbf113422487f88d47104466845438a861a8a6eec0f30e91345e68b8aee9bb7121c3da45dd8a56157208ec6730bba04726ecc54b0ab9375e12885030a45375602380969ba709cc1454d41804a00646a04dd185b609f417b82d29b9f09bc6e24d4186a635026e6c37309d1200640087ff0912202a400c48b090e20026e5c0470125371e1398dc69af7094410e4cb7996e35ea6e4c54316e1371e0d4828a9b8b0fac2914d799af210926e1c53d1b292f7e0a18bde9b832c1416881630285345e1398d169b7f308c3744a0f80ee01d437d8c9709d6283a6dec20f0a4536ee24b836b085936e605783189b6f155429f4db5980a136a6d9c2e91b1d36c60b18316987f19f461f455f8a92157a5c2cb850ab5157e079855e9b5f14d41454dad8aa20ba42bf4dab973a148a593cb2717a136a60c28d9096470b9c5b68b2317a1369e5b58b3716d936266c486d09b4b041c0134da3965215fa6d0c16101ca050a6bdc55b0d5a186c3378d7a9b3f345c2b04d818ac63602559caaf149e13245594d9d81e61d52691cd230d5919ee2018ccf0a9219ea6cdc027050a366620a853e9b2f12746994d958a7611126c9cacd13c136462cd84dc8cf719ec2ae46cb8d96156a694cd2915dd363e6168aee9b1b0dbc6c5c1b309d136263578b6c9b0f15042a188fc9b0b05640594d8384d235626c0c6910d5a2db26bfc0f30e9d35f622384490ff5356e6ad86309af7108c6bcc535051935de2b1854918412dc65b885609aeb111c22488ea9ab71abc61c475f8892112c3af4cef818633ba57bc55115ed04c60b481308c07054c3014cfb8186356a5eac0b917a933de0618cfa994f034467b4ba1817e2e82644c3d719110b2e0b582ca8b57030c2d54bf5806a2fd22d1c0530b4504ee0aa813a991b0f8c6464bcf817a2f3a642c2411909165e2cb8ca6987b120461e46b9818e1ae2358c0c50d611a9e11a86a6862b150418a4d5787a6355a6a1c1651a8508460678210993b167464e4d7385d21a622c5c16b0b151a8605b86a085ff166417f469b807a1a6a0e0c4eb0381308e03b8079184535c61f88d6f849202ca6b6c27d055535ae25484d69ad333445e042ff85fe339a6b3c23f03952ee60cd81c88017002c1bb42b386560aca5d2c1f7177107065d281c0838706640e14d658aaa104425a84449ac712d46184d618096040a6afc493085d357606a84d89ab70e4c26683fe9823032c60840ff807e037409080fe820b059408246bd8a921af26acc59d0a45355e1a583af0739339618d831905b60b5a0a4c163059a091c14f80e506222d9c0a4841119ca15542224be582b603345f24bfd862e2ff41884d55874613d26a9c01901f9302606e829b181135460f6821c8423084402480908c8f0e341da8037017a0f541a48cf30c9a193c323866706c6112c1fc4d4f86920f5460085c71a9b193c1bb4d4b808601aa6a4c18b16060622678c4eb19e1351e24b84329a8b120c20184208d7b1af42be4bd580662f522d0c1950b41350e23981429a8306d42744175817205d269fc5950aed34f662983728b4701e40cc85a297a7) (q (ReplayFast.packedGroup 6 0x114c3b8488d899229322d8c5b1111e226c17788a28b63223444c82e5113d10f621b843d0b61243e48789209e0f0f5c5f94f05888614fa39fc73f0f3603cc3c84e958b2a12ea5ccc0c317323a52781c3d5099a0e1c1ff4ca1816e3282780c34b075e3a543328eff8cb60e7a77ec60103c53bee02681029df3147c27b4ef7808a040a74ac3af1d292fce0618bf29deb2ddc1fd4ef3992e324c11147b782fa13623a8c751101a03cc3db4eed9b3a1eea39eceed0e793bc629f82c909f53bbe24387869ddb1e2c0b887809dd703ac0a0484385d2210a4aac93712aa0b944b9446d89fe082216cc3bf08da3aaa16ac083010201fc16a82d90aea14f423d407d892e0dac03e4ccd999a35ca4bfc27512fd3ba63278e869dcf195475c4ee5810201fc16d82d49dc7104423e4dbd8ae614446de8e80850f009401182869dc31f6c24387d69dbf203c243881a9c331f6424187d6960b1f6424087da827f009c09f8e18850b008c0f68285185613ec58283eb027e0eaa6c5c3711b1535460f682dd1aa23b7611180cf01253b6e0d88c4496bf12d45af4e3d85ce38f448f4ed9992e13da73bc2e71cee247a64cc54d1932374a76bc3c11831305e05e8e870762305a76ac0c31ce130b62a68c2c97d712e45f5494b928e252a769c80f01e61ee26bdc18309c113be2a984ee99c70b94576832103be35ea53fc24b19c504162f5810508e9270e4e1838b14fd3b4602280969d7b3af46234ab9871e2ae24cfc99f004d0c0e1f883028977155425d85909d9f0bbc2a682930b662db2766c41106b10a4e0dd82929d97030406280c9137505e626481789d9308a45d542599d4e075412c4ec7891e15da762c49d1a393b0e2a287b89d8312340a146c38812311c361842c9877112461d4ebf9982124c75ec04d085907061f181c09d7702dc0314eb9829e031c2ea4d058aa606ec7394ccd9a0a333275bc0411c193a9e0178ea69d6b00bc0304eb3804203f2043c02b010d3ac607180fc8d87037402686c29d5f037402680fc992332440f94ead87d211cc67440ed82c60b340764eab87d233a25c7c45f028509665c782589d5308b45a84ea783aa017a752c02b00c13a8e0b281409d4301e403b8a108c9319242e44e9f8f921e2c0dd881896df03745b781109d3b324c2744bdd870e2f72267c3e507b2133a74dc3a50bd53a6612681ca9d2f123c6b14d09818234240314e9587a60fea749c5550b1a12d4748c3e907553a3e24b83ce9d1b371428984f49d17144c27b4e3b85be09a471d4e89809e254258fce1901ca009a34cc551163e1a622e7c0510b9d399601680db017e04e473280609d0f0f6c1a683769743131c0a88ba09d0b03946a14e8382b6049c0c5432f865e0c9c2bb4e779cee18ea740c51109ed388671084d09cff0b8c7104e7d8182018a709c2751c252ca65948b6a9cf735cc682891e864b03241924e79873613d273bc62f1ceb09d415e429384f60a4a739c27b05ca0a4a6f3c51109e9309e16e8c2699ef0f5467b4de39bc6379a6a8c2dd1aa12fd605d8bf49cbf123472f49578ac6255a632c59f18c91b0627586c119e139c61c7803100c139be0208b3298c7133c6318b2a84c3099c13080b29cdb121434a4e6b8926336a617c04d06e530b6616855c8a2f145c617430384863202180c303060202ca4bfc97f123d39a624e86988d7f010c03743cd956229ec51786bf152901f603e80830799399e03f808308f5267e45c899e9c070a8429f48f191e2380a732c5e10b7125de2018424926b126c26d431782d60c5a3b9c7731269248649089769cc72a2c0e889d89c5715647154da385ce368c5b44e618a2a395c2914e5f895230c2553c2751cb9255e2b2856712ad10361b4840d086529be0fb8bd092370b9c48d4a23954e288c537495181062542446c2e905ce223272ec2e70579349e693839889a7121c26942ab8556396e08582b49cb322e466ac41119a9361e0588d869caf08f412184f69cab08f40f94e539556289c0fe8a749c93095c0ee4e2f8a3e13d26c3c0a904dd2f3e01b8bce98cf058407281109837008460d495186a6009a4a4c3531b8a0eaa4a3c947129211344a849478892251a624c017004a3732437c2690449219e24e899286b30d641d547738ee6114c43746a589fe219a30ec61d0515118631786a508c20af2559c5451b0d26161f6837e92b71544624492192b60b9449f491f85ce0c8a48dc8fd18ce2da243ec4f509f606744c5487995660c7c717486f923e2484224892490d313fc434485f89d621f2223c85f10de111c43c490f9c92246a421c2e7121d21064c28841108539464c584f492a7254c4df8cff14d1393e0d58c2184ae08120ebc1ab03ad251e229894693a306ac5b449a390e2351443a49a1814e029418b499f8ab236624c5c4fb130f14540f948a79156112445348bf8a8224f461048b984fe261a457c8af117e111c45c495392a627424c3c281004d261617482ef10a125f612681c692b325643b2845712f9256622884490ecd2516244895892372514177891a92b30fd42694769952a29ec0e889e088ab26143b48455133d254e0ea81cf138d10562ac8415050214fa424c849093a212a4a5c95912a6111c4a5496d9316261c4d0493592da24d24b8c77712c225c422389748eef1ddc4afc44d0892257a4c5c98b1346111c4d44987889a) (ReplayFast.packedGroup 6 0x99a02cc0090162029c07289f1013e006c04c8155029a054c50589f313fe2bf41538c85049628344d889fb13ee074c21f8a03024e0702004c009140603a40738f0480130364506829f0036017c02c80b3016a07144fb80e513e201dc04f84eb07c604ec4f9814d001233f209dc0b5054e31cc4f781c11361036607480e70a7e162402c805f01ca039c074814913fe180c502829f003602cc05a89f1013e0364154831b06320adc18e8b1b13f6097c30885e102761104505460389e6180a2c4c14913fe03a407385890a7d0a7e02c8023053e143e1bf8a02853f006c02f8059016602d40a489ff038a27dc02980e513e201dc04f8b19141a13ac49083e313f632144f9814d13fa174c14f83290d0e390c2bc850e963307144fb8b1913f2147c27989fb140e28140e989b1054e3a144f94b1981ca039c074805f029227fc0ef86038c0614fa354c29f13f9180e2c482a919c901661be83d1029227fc04f860313fa0a7c02c460387a207144fb805301ca27c403b809f0ba61754343865f0c06283458c83e70d512c6607289f100ee027c1e881c513ee014c2ea865f0c0613d2354ca0309d61422301c3d107de0fc41f58a031416281423186a88293052407380e90743110429f414982920df407289f100ee027c0a981c513ee014c07380e91632175432f8a0b0c062814231853f07420d342218a028c0727c402984f30c0627e258ccb1914160f84644cf0514052c6650383d504cd179e2c3853e829305241bec069140d052650680e513e2054c0e289f700a601dc04f8f1f17562d94342864f020e179c501837d191a280435f81488bcf03944f88153087e282c504857b1912281a133c43f140507164ac80210389027e04f82270042071a04fc2670046006c00a8021013e282c2208d9a813f27dc11889f9047228342798a05046e27fc13382cd13e20adc11589fb0036366464289f3140e027c04d80d90992118c09d8d390bcd099e4fb822b13f6017c00d82271b3208dc4ff80b3046227e40108b1904ce10541884d9993ee08dc4ff822700be3ca4795831b05020aa46cc4f2b847228341f58a0507de280c1a683f1141608c44fc823713fe027c06c82b7059a27c4231813b0bce197c1d04f298472146c5064f258136055c02c829f13fd3c261f38f251e113c9e5c98a4c9e4b26c40188f07898a3c1a791c1a109ed3c860a886c49e3f0f645034f1d87b208ec5b2489b93fe053c44d4e7d83a639f278dc6670d713c661fc83ad0c1a3c5e22f84a286f727dc0ca8a0319e217ec32a83e309d60b2c1bd4f15817e046c030416980ce0ac202fc1691362017c50380a51412302c1c68a0082d3017c50383931411017e02f8f1482c319b435c405f940e01a40b0815b13e6017c4fb8053029608dc0b486c5141501a606180c700d13c560b389fe9e132e2c5004bdb87022f6a447c12900e1058603b816113e1030606280c100d327cc15389b080bf017c4d8895900d1017e78a8f0902b627cc05f805102d2282c0b389ff111e052c02f85bb12b22bac4fc8f0b07ae281a784c0ad005e323c4fa4069815a07140528017021201a2447c0a5015a3c244ac81c5002e223c0344f09815a26c46478f089e2b282408d815b13e53c4e06185ce9e13072c78489f49e2303542e84cf387a60d2c1cf4b4987aa199c3278cf294ff0f5450342a781a229fa12dc2a713fd07de11481f704b510f61ea83d7140610f45054259822604420f0c22903ee09645a481e0977705540a889f113e62eec60acc1513611b161eb86c4913322644fd4f0f829e08b42e54f0d93e20adc0a04f0b80f208cc5b24f0983a227f415189f698db0d546364e8593de031c77486671e06282270dc51f141932561138229045627e464a89f699f3073c0ca822b07aa015406483f107d6282c502807b19f227cc0a88b650c9e27bc7434cf980f60f5402a89ef1d0e194c3278b4b16ca06fc0aa8291177627c260ac9ef13f603240ea802f00c616dc3258cf913ee227c60a4cf993de27ec06481d5005e018c2df86170b6e192c6098c15941a0fac7438a04982727ec0ea80c9045e325c12d81f713f12e5e19489fc95f705745ff4ae78186018a53fc071025e27f2526c0c907fd27be1c38a0893d3066c0e48959854627f2304c3e306f508d611a86089243073c451c9f5140e168e27583e30192227c4d889fd15f628244f98f03070e168c333437989d60f8c32785f706f2003c678489f819208e40e986c187120702353c14d1d0a27c2309c05913f9168e327837a859728241c38a06856727f409481499362049e1c58a0880b301644f98bc3024e03944f88153056627fa02cc14d02a2053c4f88a0b13fe319c0898129087e26c45048a030716016432785bb19f1016621c84410c26016453f89f680b310fc0a489f91406319c09489b114120e2c0898059141a162c18e832913f6074c12f405980b232340038c1280b30f8c275819900f208e402986c106f2074c0e8864d0ca6193c32a89fb13ea2d2c2e086a7052201645b2889f0226049c60a806113e62804014814d02a2053c4f88a0b13fe01fc072844108720ca457f82cb06aa009a02cc0bf00b227cc2d180d91785227e63389f1029a226e5cb89f29133034c038888f825227f21bec4eb06920f8c1be47718ee227a41c48ae68ee30e041c289ee88ab11544ac8e1b08b2)))) (q (q (ReplayFast.packedGroup 6 0x744fb81d3000a02d405180090522156402c8a0b087228241c5823f00c601944fa803101822bfc6368a0080b308ac0a489b103a600141f0806902a227cc63989ef04ca01640038bfb0bf501a600280b5029226c40288a07071201a200ec00900be00744ac811080d32f340018264803b042c08989fb000a02d40538149136227f459e89f503aa03a47534005940e02640028a03003a27dc0348149136210fc5048a0b072613140e2866702750306004805f0226044414d89fc81330014501843f01310016503837500d200744fb81491362074c02f889f000a283406089f9010235ba060c01d13ee066403c83d5029226c41c480690456074c0608051179a0f540a489b1071201a400e89f70456074c09381bf0bf62d542db8e7d000e2fea093c069003a27dc11580c1053900760a489b100d2030400e824513f2281c0ca8a030712049c4f489f4832b281c00e824d141a02c403480c1029226c45c58a0118b2097c5024127805e075403185bf0c2e07da00eca07024e280c0348251029226c402f8c8f13ea00bc0ea82650b7e185c60981c703420072093c1e100be0fbc00e406993f601a404ec1cd13ed01a650389fb00be049c03483d907a628345028243010602ca034c9fb1c3627ec12d819513f208c45038069029226c402881c3032a27e40cc89fd13f6096c04e889b04820ca428f826f141a07d411a4127832a27e41188149136227f4503806913f6049c12d805107a20fb41f78a0b141a3c940e1c079197d06560a489b1032a27f40e889f5140e01a44fd812700a2017c5cf823d09ce0fb41f383ef066a0ca45008a0b140a28344f989ff071e01ec11c814f0d890656503806913f6049c12d805f13fa08645cf81c307a20fb41f383ef13ea282c5028a0d032a01ec11c8f250d7508664fe8a0700d227ec093825b029226c4028805f13f201e411885c30bee2d2c10c870f01660f441f685d31e4a282a10cc9f900f201a40a489b100a2090c1208a0d13fe226c78e41c3940e27ec09381491362017c5cf84e707ce28045028031071e2e62093c2191406096c0a489b100be281c034838907aa09645028b950c9e199c09389f901022e6c4fb851f07f6283463a823904ce139c0e889f4824f280c12d81491362281c12c8a05172a194c5a583d500d2049c4fb8231038616ac14ec2910c25049e0ef82590432017c09384fc84b3086402f8083173627dc5018b1b029226c428f8a0d140e08e413381d113ea13dc11ec23d1a050866501825b043215d412c851f141a281c14e8ef313ed0a760fa83d1029226c411c826703a227d410689f9033208d2133c149136201a4360425984b6147c50681491362281c1c480691b0e0f44028800900be099c4fb8c9313ea27f419a832913e627fc151814f15d609644fc8eb50b763c2a133c14913620e241e8823913fa0cd419489f313fe053c2d58a0507d2282c35c857b0a1a19aa10cc21904ce361a10cc1f504b60f4428f8a0d0a4215dc107821913f227d40cb823484cf0cdc4fe426587122b9a12dca0704b6147c50681cd13ee13ac5018c59140a0f7c0a489b100be01a4132823d173e09bc1f6820d141627d40e8802f14120e4c2628bf115cd099628f8a0d039a27dc2758a0318b213e212fc3df071e3c0212dc1cd13ee147c1328a0d140e08e42758a0300d2017c78f81491362014412d8c5907da2814505807b172e27fc2bd8157176106be0e88195005e2b9c0d785f30b7d096e059801f06fd052650382a713e605240a88a0b087e280c74286a71409052644c8149140627f4094888f00de02a400c837e82930524500804313fa04a4037414986920e041ea8c9500d227f402a82a713e6002402f812902222d7414889ff06ee1944327863516ca0bd403b8f0c800b280c4fb800513ea096c1bd8a0c800b08ac02a806907a2168c50683eb07e22814505807b069a27bc2d3800900be05444f982a713623a1c32986551696170403281490009096e1288cf9182906861288a0d07d628141f88a0b13de0d3403d805500d20f440cd81a113ea27e411485a71776055c12d41e19e46071a0e6c9591acd03a60538c8f13ea16fc30b85b70c0200240f089ff05461a5c074814f13e503a605a80a701d20734575843d13f231cc5d289f283c3029c64789f5016a017c14e81cd15d6064c0f089f8847f00bc05a8f1500c627cc0ea80d513f507160e9822b0182002402f85bb0bee019402c814982260a44088413b81820ffa093c24d003903a60288aeb167a27e44fa8079046600bc5a140d982a2322a04fc4f31409026650383d714150016002806280b3074c73e8005800a06fa004c0e701d232240048099141a09344fb824313f6027c02980c100b203944f8807701b229fc2e640d980120264506824f01ca09244f889ff13f20ae412680d88133002404c89fb047e27dc029805901ca27c403b809f024e3c7c1be85cc824f03944f88009013227ec12089ff047a27e415c823f01b327dc0cc809f0671026604c89f713fa008415181c88133002405380150132074c03689b08133016400480b101ca27c403b80230132282c1f2850f018213ac2d088a281333c7c02980c100b2002407289f100ee027c2e98617169602644ff80d913620a9c35889f281b3016402980e513e201dc04f8b65087e280c09383788133091c4fc819919e2) (ReplayFast.packedGroup 6 0x10f6629810b087918d63d787d504ea369c651854d125d08ce11b8233150910f606e843c81c703e4623409f813e038c62945f78e921f8c0b887f881c7104416e857501de027c2fb8e67085a0dc427383690c6a180c24d84b3096e110472c80e30a7e009c21e8271034a068c27b81210a062e744a9878d132624f4651883e8c6b15d4361409f813e195431a82dd0c2212a44a546558c2212a44734635813e184416f84b5095225b44b882e7093609d422a810b0d321dca144cb291a31027e31a82dd013e0a2427481a90ca90a2616e87df013e18d416f87ef0ae617cc27481a9042613dc0a6c5031046207c2a78da2813f18d41d6841105ba0b7c2ba857306ba2c3c70e82a31d12254402185f30512203c3ef809f0fde0b743ef8b6910460b9c353409f8c6a0b7c16e8289101e1fbc22f88230f1a207c173854f0d4e2dac07987530d0e1b3c36a862f0c822a9c5bc891f029a027a353c81f0a9e1e342b686190c422bd43388687084e03cc3a9468785be15fc28184f70216083c64b82af12a50a2632a82890ac21ab435586b70c3618bc57a86410d0e1f5a34bc27316211a1e22f8b6b0d2e1a1c408469790b625bc4b982f51d9e1d8c085891885130a2434b87810fda1fc47678da70f7e03cc08587468d2f15b422f8cb70ac21ab435586b70c5e2bd431286410d0e3674410878f021634143e7468784ea0b9c72e8b791a32055404f42898ada1f4465b856101e60a2435587e10e8a1dfc3ee8625162219ae08587bc8cab345c6cf827104ea33543de46358ada0b7416f863511ba15cc2ba8651121a233c17388eb1212153c301849b095224141fa8c628ca70b9c3654651882212d46b185550b2236dc0b18eea8c6b0b7416f85750ae6158435586b515ea1a3c2f986030ada126c25486171bfe1eb230bc8cd11b2346448344dd9cbe12a460184dc8c2709ec34c46118aea0b74301c4df186117ee72f84a91b6917de26f8e968be714445af42a3854611ea07cc0f901f6009a225c14d08950ce60b8833885ff053417f45e5818e3c0a2f0c3d91c69176e1d78cf2848b167412245d387aa2f6a2e2c5951849170e05b8ea48b7f09a45de45b582422dba2d5c02b1d75169e2aa8bea8b4701d475045a188123afa230c56708c116260b688788af70e046a745458a8a30a2293c3d90b69143e05d85c48a1b121c71444fd85be21ba27cc49509c1130e0668c18894b012c599444b817205da21ec0fd02020134205408783f2021a074c0e90ee20e2c1c3838313cd03a6074843d07220e344f5443d95c60e4c4f240e981d22b921f9cd1315a1092e2cd8de08397092c0e54339923e2dd419c41db8376076a1f8c171089634421f7c5411b010fb60248ce087cf2dd448f40e981d22ba2093c2df0b3a049a1f2cc1b1ac10f466b28b5f171a102a1bec1f1034d0dee2a68b72854f0be41538e1486f312d42088c40813f0a2472e80db17a2397404f8c6886db00dc1b1864901110d262938cc909ed0cde1738d7718721b2c35b84c3066d0ce622b8c3882670b9c2a4813316561b2c36a84cb066f190448f41338936130c61881331ced0cd665e8c388653114c61c43199c9a0f32188c4891bfd0bfe08a8e6485eb03cc3f342cb88a60fcc24f8de885670c0474a8516854f166419f833d0606163a151c141028e059423a429f810a07e4511429d876a0f542d642918b3e3362137c51105fd099e0688c7084bf2d8c2c8425b85ca0bbc4b1425987ba2f220c7c15d031e029c188424d85ba07b41428dc0848b0b7c76340df81be05640a14243819a09060228092847f166c2bb423d8a2208d62aa8e32844713ec11183eb19d508c601281f30492355210cc04100dd07de2b38dfa83c307b416e8222839b166c63041c58a2a2f620e1c36d1a8d06fe2b883ce837b087c112857509e60f2a0dcc0231aa506de07987b4834320240ccc0f30f65065604183e918fd052616d833e827725f427b412784d20cf2074c771071e27b206cc4091b7503062ed80f6813f179409c409d83da13ea034c3a509f5017e1eb81570b9501661278c82803b031c5fb400988aa28fa002c005029226c400480d513e6007408d8a08803b01a44fb8149136200740e889f5000a002406a89f3140e02d42738a011ce2147c2e08a0d0cda3c7c67d8a08803b01a44fb805f02160a4402c8b55000a002406a89f3140e02d40a489b100a2007436c8b470b7627e435489ff029e08dc78e85cb141a0f4c04f409989921292034c95900bf002404e8005001203544f9805f140610fc5058151140e0f5c50484cd029226c46ae8059016a0144034887712721bec0db85ca80d3001400480d513e6281c02f8a031412133421f8d5d1416016405a8149136201447848a0501b206e40de884a80bf01643258009140e05244d88389191a386a02cc009013a16dc002800901aa27cc50380b5029226c400e81d113ea282408d8e7109ce280200ec005001203544f98a07016a05244d88a090726046c0324009941205244d880090726281a004c009140610fc5058a09029226c44fd801d13ee001405a81c50cce281c1eb84c507fd002602c85b70c960b2c4fd801d13ee08ac0a489b1000a074c5aa8009140e035c1ea8377001e06fc1488bc313f901660a489b113f600744fb81d3000a02d4004805f00b2044408982b300c901660a489b113f6)) (q (ReplayFast.packedGroup 6 0x65c11480f71dfa175a25cc5590dea027c0088de30ae6164425d8ce7093612e46ff8b9d0a2e1ffc0dec08f0379149e2b086b50d1e15cc66e8e7f09a1136e3478e20899715d40778c470022202c0088349013e047413a8813083b10742b044b38d1217c40bb43498aea03bc623801106921fe4257c44d10150d262ba80ef188e112422987f4851303bc00885750512311c22a428986920a240b8801105be063415a8a5a8693047413a810d01de027c2ba874d0e860d243a58751167610766cf86ad035219bc71284e88693156436b8409086610341b888b90a7d0a260088d7f01de202c2ba8c46823b15d40778c4705ba1f4c16e8349013e1f6420180110fb60a245828af10d5a19bc210835d05ba0474274821309ed0d2616e87d6851315d416e801101de311c4a3411d8a06144443387e0821b004416e810d023a0a2422487da85130474086809f05ba00443ed87d90f5230ec6548d16823b15d416e810d01de311c3eb410d80220b7c08680ef0aea04746238776823b004404f82df021a37f42a6811d0fd21eac2018d170ab606a4356866f18ba13a208ec57505be04340778c470fcd043613d854d05ca32c2008c09f05ba0b7c265810d00220a2420e85730aea0d24172811d09c111861f583aa869303bc66085730aea12bc4118ab305ca09ec2a884b3123e333431d86390c5e2bd440a8aed08c2077c1a444b385ca09ec0b684db09361a6220ec01109960a2413d85730aea0b7c16e810d095e10743dc828d0c3218944ad8822883b0044265828905ba15cc2ba82df021a12bc1a7854d05ca30b42ae816d0d56136c57a849b1a321eea1a7c27b19490a2616e84cb0ae615d416f810d095e00443f087df05d20a2424d8d32851315d42b984db023b05b461640118996043416e82df013e04743de85730aea12bc4ab87cf0966126c3d3801105121f32008c7a7097e03bc660827515660b9c3e386e70dca1f343e285491a32114420e840301e203d436786d10daa1a4c30d862f0cfa19041458465123e2de41a78010895f155425785910b2e057412f410d8ae618d413585230a0615d4085811d09ae13840b6810d0af2330424d852709961844309899307e118d6085810f0aea352462646278776328230ec32316ea2db230bc811089a1ff2309c2e712fe0c8c31c8af516721ee2308c4af0eaa204422888228bf73bb440845798202168407e45278216185c085811d05ba1d143eb84510fbd132e2658cc10b4215d42b98b0909c1132e259809f05be12bc29384cb0fe1149e25782df0fe20b7c08584af0fde126c16e82df05ea34ca131c2630a45047608e810b05ba0b7c2b9857509c205b426b849b19b6149c3e88579122a244c2a486bd1bae2e122bccccd0fc1149e0b685270af20b946c78e7b104515e629387cf0ca61f32293c7bf0fe22bdc3f742f59752068634381a10fe10bbe5878efa83430bbc3df411d85ba0b7c2ba811d0342336c3dd41a18f521eac3dc85750ae617ea08ec09f05ba0b7c2ba85730c2615e425984b1023a26840c4c18909c104762b9857509c20b7404f84b30962126c2b9857505be184c30881f502da352406880d50c4e047417a8275123e0b9c73b897f0c72187456f89e3156a01dc0d08af503aa014409a85270b0504763ec8e190fae18d4201811d0845189e2d08b0919810bd63f487e705ea0af2309c6270c26336c3f0462799b6205a309c4d7095e184c40886178b422c1c66046139dda0af2308c7450c22336c3aa46118e8e1d4c2fdc3e70ca605b449a4011818a00422afc3230c7618f430d86af18650af665a8cb880230af415d8135032e0042265c7e90fce1fbc3d5855f0e8d12ce2ba857309ad0fc67698752813f15cc2ba8d6b013d04ce2fd8cc0813f0b74353809f02660fc441186a7103a1f844088567090e37221f8c2df05ba027c2ba8627176e04cc1f886a7188e03bc25987f105ba20743dd87e10f9e159c5b5868704ea1534592861b198e132c63743f18d4e208a099c62705be04cc1f887ee8967314c2088575085a01341a98e671cb10fc62ba841107e20b7423b849b0fbe314c07782e710361ee413a86131c5a12ca1f8c575082211dc16f87ef101e027c24d881b1566158c76f86910d160fc43678d7309671f340858752826715d4208862708ee126c04f854105be158c0998611020a1a443678d1d0a0612dc2598e670ae636aa308c13305be0b743e88df50c2204cc16f861708a61f8a30bc13305be384c3d5461182660b7c3f541338aea1044313847709360b7c16e86a7026618446c486168c2304cc16e809f0f521eb42298336826715d43138bb705ba1844358848902660e943ea46b18c2215d4208862708ee126c3588d1904ea194c367861b051a03bc20e8c5310151ac616e87da8c23027c1f743d1820a0b9c77041058fce121c3f5409f87a2042c16e84df08223a6c16f82dd013e04143538611093612a422a87e5100e201432987d48d53356c55346a78aea10f2343c2e517210f9e1f38c388cab0b7c3f7465182e21f6a31ac7d701e61d12309c2e50c25189e16e84de87a30f4416e841109be3a6a21ec4df1ac50f462b9857505ba027c1e88651100d0f4616f809f0fca027c3e1809f0f5e184424d8d730da2189c4ad410585ba0f442ba83a50822041469043d1813e0b742b98c5307a203bc21e86351009) (q (ReplayFast.packedGroup 6 0x1f1424587c28ddb1bb43c347478e8e3bbc435475d8952160a3adc485091226923acc35d0a511d4606682208e9f140c762452d8962160a294c52d0a511d2e4278d17107d1d2647f8d17126d14b629684208e8f121c3c54745908215fa3a1c48710391d0618d83408e1f1b3c10e46f589ee13ec28d83aa84c309840c382df068114666ed87b0861b0c3428c8e3081f3103c07c46ed89161e12372c869105903e607c8d5e8db3259427f88a08277325c09d46d7838e25f466946d58f2e13fc3f946d389fe2202368c7a109fe200a367cdcb04411b361b8841c8d9330e435b86410d5a18bc173833514de2de2362c48b10051b0624685768d77137c77144bd814a02a425e4433807e10ca358c305060e02ca354cb2109c11a9e228844d0eb11a8e2a48481093a2c4a34cc4a90d45052617b81488d270bf405946879b5a375c71f45438d0e1fda0dbc543036e25e2099c493026513e62cd84f885130ea427a425b8512245c144825b12810a2614482e51086249a345c04f189d1a261238e808d0f12143f9466b8ff212243f943b3876619ac1d883af145119ae56483b514550ece5168ad507662b2a32ac26d046b169c11a4653830e02ca328c1ed1d01150e24587f28a53150c2948dfa8c7f169c11a826d0c6918f613486358a2235622f9c5110d990b1668d85f30a72147416245f3874a13ec0f88e9b0be62c54163836f06ce04fa2f9ce9b074a0b3427d44798be6158c3fe4097812e332c02384e8858b32ac31c82c5162903b624883a500d203b423c45f38c6a10662ca85f2858b01a41b781f1058a1062255c48d095614443038e8105862f1231cc4910aed18d62b287f68c670b340a24629865a2bea30ec3851539184e158833a8c23123411f45f7891e31422f8c3d506ed03ce0798d788baf155c2e245b38aca39b22cbca7714d213ac53e458f8b36148a2c1c49309ad15e60ea89ce8abf14fc1678c90854f0b6c17c8ae1054d15462a5854d1099149e27a84fb04923242180ce111b350ace3648296846b0acc180823485270b9414985b31bb1145e1d886a08a1b01fc6c244db89b628b40648a2489b702ec05e8aae89a316c452e879e8997004411244bb80ea01ec50a447188e20fa41ac44b987a60ec41fc8b770115115e2078432885b38ac4cf44198a7e103620c8417004d0f9e1ec83fe869f2ecc2704339878a3062191c09d07d630aa187c4890f150bd60408d70852b01dc59841a185ea06843f0428d8aea0d0c1a2818100b1084e2268449115506f62ca8522836f122c3fa414d901e122c402411d9172380a04fc07904522d9201cc3eb19d1004616e8575002200e4146829510361f7c40f8275013e203c62380ef16d61864312811d02e21d4c08587cd0aa606da08ec0ef16d6186c31d881b06460b943e6810b0ea605c4597891f05c608f4411409f80720a3416e87df052a027c0d4821309ee3a040a6409f80720474338809f102a100c008881b1c0a13a41ae8d7d08410476314863f0da61884319828d05ba00e43ef8275052a004440d881f013e20543c68d0505161f340d4811d100a36f43fd8823093a143208ec0390022206c2ac828d052a027c40a870105ba1f7c2b9811d1046169c0de82e3061a0c3c5e880b3173a077c047821e837b169c25d858f173a06f428b42bb8a9e1274595429580721952146c0390f71085e10b821b09d2315c27d411d8ae612741738b791bae160a01cc11d00720a345b586230d6e0a541a7801105761f242b0845902161d3a15dc11d00720a345b586230d6e2bc414ac11d051a00e4008809f05be15cc14a82bb069e2dac30d863b0fee1f0424083e7165e0ce21f3c55916d6188434782e305ce1ff42c8849b07ce134408585f687cf115c19cc10b0e910aee16f87e2852b0474146803900222dac31186b71bb22062146c01105ba1f6c16e82df0fa2027c16e8011023a00e42b9828d08a61f4a146c7d9160a0a54328874505761ab430d828d04e619aa15dcaef0cd50a562af82e3052a331c14685470a92188426d87e0852b14ac139855b0f7a1ad42ac868f09a2315424d85910fc10a26421894c823b00443da811d08a61eb20dbc2e50529047604f87b300221ed416e87a905be1eac70080f70f76155408e82bb0e8104762ba82df00720b743d4809f0f66042c3d5877b0f4e0abc2a682e515de1ab435586b70cde18943208cb91ce60c843d881cf081229ec273842c821b03445d640398072027c086840d0f650436008803907ce0a240db810d0ab2027c700811d05be23543ad81710672115c29388fe881b00e41448741007200441f38289036e1d7c0868559013e380408e82df0f5605c407b85270f7506de47c81b70eb90a26085810d807204343d34039821a03bc16f857500720a242048433081a0dc437687bf083b22e466b428985be00e43f382df013e00e43f4801112be0a221f3c5751c0d0d26173861c857705c42934039823a09d404f8349099600e40788dbd083a0b9c1f386531872127c35480f702de05cc35686b700ee04e437b862f0c822d5c15d8ec916f1107620e88168513047413a841c8073132c1a4857501de311c08e809f101203dc01c881081ef1274329403989960d242b086b70c821ad434786ad0c5e047413a8d9f007206a42ba80ef0512311c08687c50fea044c0fa84b905c639d415d832101b6) (ReplayFast.packedGroup 6 0xa24021892089df13a41ae80e3055e130449e855b0d5a19bc3ab88290ada1adc32086ab15ea1acc32b863711ba140c28f851d12a6015c34384210a621b4436a84ef073223e43e1468790221b64343889309fe24a23abc7570f09209641b84ff104912d630888dd12a6147c25a482981e612342cd8d6a8e7b20a427f8862896b13dc1638e5e863312d44a8840d058e11ea079c4e9055e038c260893d0ab61adc32086ab15ea1acc31b86ad0cde23741ae80f3100222fc39e875d12a6010c18c475d8a42147c497431989d22c3c62488dd055e0d744a884f50a3e14744a980570daa21441cc88f90fca1a1c3e140f389d20abc0718c4909822c3c46e8cab0b3624bc289851f19d23944079831912a61afc2c982710eee263445f43198dda22fa079c0e3189213a42cd892f0a2633a472884fb0a3e0abc260893d0ab61ab4337861b161e332c46e835d195603cc2c982c90e7a254c60580d106311cf639e875789fe1de2079c56d06ba1afc4a9873d09fe20943ab80f31051164e2cd8593101a15d46bd81c48e7b218c6a28864898314442ca8b5f125d038e65584e906d20dc44a182af01c6385c49a40e3995613a41b4837112861304287848f055e252c1be80e300de063434bca5b12421cf2287c59b0eb913064a1893d0ab61aac31284e906e20da465589470a4e143c45f8def0ee237c418788f109821a5c40c48bf917e35dc2b288168a4f14f429d8e170a4e0eac05880a9015e324423b450f9286251c274837106d232ac4a6837d004e041c037850f07560e8c6c385130a4615cc3ff450f831a15b42b484e91996237415784f50a06147c4a989190e7a1a745248a59149e286452b822d0a1d25364a1894b855e24d24a3c4e919962374157859b125e144c28f8ce9156229ec5178a9515b22b5c11581cf0a1d250e27483690a22165474984f48deb14f429d85270dea0eac0588c908ac7158c2268478928307fc2d749358626068456149118a3a148427a8c57044924364ec8a8b158229d443b81ae909f244412d47758d6e1904356862f109e2164671885c86fb23741be476b9c3a2432228c775130211443b5492f89ea148c6c38ce89243278453d81d103aa2a54558851f1db1214640384ff0f49209e2cf86c08b6311346a242e59082209c59a885084f7159c2a68b7304f616c417284ff12d5246642786e506f5245e72a8ef88eef2db41f786ab0d8a1bb43af87770c4a2c42434ce6314e9209e4208e53104d219e27b84f503e602c4674438b83760e2a344c555047a1a242e2427b8a9a09ec658475b8582307c0ef839b09f50a4e3ad8869160a0a4c4334485902a121440248f98daa13fc1fa879e86df0dbc2744317849e0c5a46cc8f91ca1181e05781448b8b165428886070b890d6e1ad80268e871bd41a984fa837b14440de460797c61632132c02f04c9146e1d58eab0a3511de0e284f686b710341ad43179b620c5c23b44b5804e0ea427d428989ee02041448026887b165474883ab0c0e02bc5fe42a38546394212fc7431021059e25a8555087a15c40b3825e82e31fbc0b8881a85af069c46c42d185a2058c16b491598b22e3427a42a380420a8a489ca6314ca0e3c4de402598b224140128e5083130d3c0c443a3816236e2118c2310745164e60381090b25158e2b1856513390d6e1d4835a843b3b7410e44838906203a488c90f089a25544a182e705d22442435c86b136d24364a88e508b27050c62d451b8a36164a46ac3bf0aed10b6655842c87470e8c27d43a7874e303a451c8d51145229e453890d07220e4c55b490d93aa0e344e948a7914e275a484c8ad0376224244fc89f1239241662c8ced09e9233e43b88ce91f33a2c1d548dd95d63a6427b48db9e26173c05b8a2c91b313a44a884fa91ab23544e68391153923561c9838d1391233e5698d3713c115e62bc8d0b138a074c5394579951215e453648b5938a22be54183891501229e55c8aba9147273c54f838f154921ae4358a589143139c1f940b981722d421c5c38b139a0e1c4e5438b87160e4c550489f837625ea44dc9cf11332a8c1c48aa490f3187443c40ad814e02b40c5488f9aee21c243cc9cd13920e044e5461d8c3a0e3c1c48a9a8c3b1874550486f805a00ac00243f387e621bc68f89de90ef21dc4ef838713b921de1c58d348907120c40a486f958e0e044ed486b871e294a3adc75b131e12044ca486790ce1f92346c453128a1a3457848698f8612143e34457988a0dac76d81b308ad0a5e0dd829690cf12143f4485b86ba349a426c69b181a0892421cd671d32148a416c1bb11b50f9e6ee87ac819303241f342938a960a4a043c0b7010d02661eb80989007031c4014179818e05e2319c1630c65203625887b6897701dc25d4223844613da307c0bd0c1d16262a08ec285ab126c2c4429f84a20a7a11cc0c51e1d00760a8801c8133054404c413f85aa04fa0e0c2390381200e1ea8bdc82f305440bc47ff95c22c7a3f6c56716011d8e10988ae8b47283c2d14213914e084c22988b48ec31d8c228844d0ec11d8e3b1845912b91fae29f8355085230ba3bac44d08b21dd23f1caf318b51f762b9821c8fa3203424388188d8b1b1440645918f62122c3d7416782ce1642367c2df0d9e16fa185c30b1d291eae408848b100d1dde3f3848b0fc90c3e18787848ee31f0c24487c88ebf))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc2a681f680af0df41e680570982158c12dc37b0b2614942a5854d0ee2096a2c9c55d0d5a186c7048e0f0ee214bc5b9456386fa130402b80e3039e14a62a58ded0a8237645b986ad0d5e11e422981ae89830df402b84c1034e1e6426084ef07ea158435986370a4e0f32260c057079a0df421e84c089a3152c2a68938887b158459b843c8983015c1be81a706fa015c07183cd0a82158435686b30d5e18dc0d782018a521eba0d7cded11e632b42d988cd1202123c692405781c616741e6837d00ae080425a84c11156224445684e90a9a34c46ec836906e203bc3558c5315ea22a44a481af09ea1d3c45844c186fa114c3cf420189fe09ec0d584c108a6227c46e809714ce080450d44c1925626547048b371bb1015e1e684c109a2015c452890911ba025c51083b91549015e2b084d10d6618dc1be80570a8b1e642b086b30c6e14a61fa852789d2237442d4057912a22cc45e84e911ba025c0dd835d0af2288402b83b9073113be1be879e89a306ac04b8a7304022872260c3cd11ba025c3c884ff11ea23140dd8a6d040628821bdc79f08a611e4335837b112112d64408453111110f60d58e090ee215121e6c0e306fa15440fb830f079a0fbc5b985650a5e328c0778c530c6a21d21e6c55101c60df43c1840f08a613a446e8097122a0f342ae86ab15ea356431a85030dca15f434e849b05c610246598c470d8635a419d43cd863a0ac41e6440f8d4a20aa0fbc30f1076209441a845307de07dc41f883105f208f21d1cb7106f6212c229884486fb0df407184930b3e0ccc270437d81c631941808e6b0562038c2cf8d590b06140c74c849b12a6264c3c7434f8b3e3564270834f0633061c0e243018d7e13a2172c3ef16e2159c42c429385c62f4213dc8f308a6238212dc37b1272114c49141cf91d2114c48141af881232ac2aa8a5f06021bd20b3c7550f76343440840e389d2038c0fa816706d60abc46e8011109a073c13d821d04b60c4c4278a75151627645608393035d09ee00884e906d6244431c425b81c6059c0e784e90022087446e82af09d20dac49e89110ab615dc1df827b09e9073e274801106ce363465581cf0aaa087411181e90b89087616e81ed0445073e1d28d1b00d207ac013840d0bd6310407585e682cf038c2748167039e087446e82af0022078418981f5109e2454426890c843b038c00881cf02ce13a40f081f51956362c1b4821d03d6009c15788dd127a157413d84f504b60374629425b89d2245446e831319d202a4605887704b6243213dc6ab15ea140c28f82250d36254c3a28774839f038c0b384e903c2252a0b3c4e901c607840b381ce83c3354402481e0839f038c274874303da1a220bec51102fa0d4c27a41a788f219ac5b8417d8a2210f427a40f385060df2071ccab01c603cc68d84910a3a15dc16282e081e713a4071836b02fa378c0d3893d01e60a4c4b640f382fa13a407181a706d6378c1ae8e410d5a186c33780f3039e084e3d8879b1c121f120e7c4211a8a14d43d98e0f0f39069e740851109ea0efc69f82e1058608f20bec4e901c60dac655859b092a17cc0be824b09f209ec24d85230a0603e44c9845082fb038c24a88dd055e05f453d8a9504f6073c558417d89d20d74071836b0be624f42ad86ad0cde03ca07cc17d03060712079c7891a8a1e1a071c4e9122a23741578cab01c603cc6248b0f01f235940d382e504261dcc47381ab19310b96308848d05c209ec18c804312a5069e37681a707de1e0c226887084f7166c72b86a881f303cc07184e901f224f413d896d10020a4e10989710ee6239c1f78c9905d2250213dc0e301e613a407c85630eba2c3c62488dd055e32ac2cd892f1292262c13d829312a61afc2c982710eee185a149c6ed07de246213dc4e90eba166c079892f0a0603e449e80e311ba0abc2ae86ab15ea069c4a98c0b01a2136424d857d10a1069e39e844d0da903ce2748cab06d20dc40798c53098203cc274837106d232ac25a80f318a60b9449e850f0aba1aac57a86ad0c3603bc247837d0c06126c1d18def04f503ce0d384e906e20da407188dd055e32ac3ae852701f20a4c1be802701e6103c4a981070d7d103e187878307de114c43d4293927a0b844ab81cd16e60a4c18741a789d20dc41b48cab034e314c20784c181ba009a207c1a709d20dc41b48cab081e12d670b81a505c213dc28e8ec6881f069c62980ef05ca24f42ae86ab15ea1ab430d848f0ada0df4301849b04f60e8e0d08b3884f71f8413d8b6b11910b9627489151ac9069e07984e906e20da40718ccb11ba0abc655875d0a4e03e449e855d0d5a1aac35b862f15ea19040d389530d7e302c0688e43097a36941be84d10342394a0d3c4e901f232ac1b483710a4e332c15786e5104a069c172840f0a0613d449783ab0ae60e8c3ff440f8afa21246d6878085cb394443384f311b1069e46e837d034e0c4c42081df17a20b9207cc5110b2a24ba079c4e906e20da4071891511ba0abc65581cd05c2385c1be840f01f214fc35f85470aba1aac57a850f0b3613a43ae892f10ee160c4a985030a22312c43040e389d20d740718c49161e130449e855b0d5a19bc07984ef0d0e12d440085291aee204225ac2af09d232ac308848d05c20c6402184b48d0f1bb4294888e89df03cc27482af01c63124587875709de) (ReplayFast.packedGroup 6 0x44217cc48d08e60be46c840bf8a7e2bfc0758e8880cb02fc03241d194f2277c5498ad115ba074442f432d9c760b7c1824327819a372a18cc0dd06aa1292188c51d0aed0a864c3886681771ab4355867d15ea0a8204fc0bb013d0c361e983af0bd901ae0358d4b08650c2e61b8b7d0441071e64b81c71d3a029c387430985be0cb41824307836213a2182c7510e1d066e63d84768277066c09d42fd8f3e121c3cd42f981aa1432172cb4f067d0b16226845310150a9e2898d8285433b1402e8cce852f0e9404e429199761254134834e851b05fc18c40599702360c0938c9d0a26061c02c427b80220b82136c3090bad09863538e4484b7301c62c8698846b32ac162422381460982109c5710519080624684dc83ef031c79041eb84d21b3a0e7c2f91dca0b6c2cc85550b4e08d418582a716360ac40c08340835b027419183aa83333b9c1bb418588a60c420bece370d7105d66e987ce82cf02f425c405d8a0639e202bc05700ba052665580e309d100e627d803909ed01760a481750022017402b84e903c224540c2861102ce0c340be4185821606120b3c01109d22134308810b04460ad43b0845110ee077c0b38b230fa5059e35388e2829305240ba801102ea017427481e1030a0d74488823f0c2211fc1118e6103be05f42b086ad0cde06643f381670fae2c8c3d84199884e35140cc874c82eb01740ba8149030b063427486bf056a115434b4175812e01740c281750292015c182830706120b8c2748e1d1956017415a813b0d7e166c0d68e8d12a602cc2c780d70a0605b418a845119ba21720bac4e91c3a05d20d6c51f0eba13dc1618610830b017402b814909d2387415a813b1ada05d617089170b36394430889488293042c02b405d80ae32ac274805d01c70da4366405d81c6017402b810b08a9038e02b818509d22c3c70e8057027609bc0718d250291038e2748e1d00ba015c24c80e30a3e245c27a846f1ba1038e02b826f09d2387409d80e3161e0d0c17b81498ed6010c0a440e380ae06142748057055a1afc70e813b04de05240718d248293245c2bc817481c7017424c805704fa335202ec4e900ae06b402b859f09d231240c28149122a017416d83310d32038a0d6c37119560da420e4149812e167c2748cab18922c3c02e81491ca2245c3b58dc51292010c0d682fb064e0bf406b80b2835b0cec6018e5e830b13a427e84c30092327471d8dcd05320a841aa41498b3e0a446e8814902fe3b020bac6ed0eae0b9202ec59f104e017448b80e39292394202ecda11ba1016e27f83ee80af016c02b80e309d201746ba855d0d5a186c109878680b7016c0ba844d0f8105d602b805b18920724071817504d213f460885790ef905d60ba805700b61d7c0c287c306c21f020c2c1850d5a156c0d3c54b0f95061630d866f08421df4713879282eb1e9c02dc05701c6153402d81750aba1ab4355866f030a069c312859109d20d7402e8421104a073c29a8296830b15340ba855d0d5a19bc02b805b0b22038c2ce84e906ba01740d6844d084e35140c281db89fe1eba0e7c88b09fe23d20c2c73f110e06140d7c48d09c106b636988e082eb015c02d85910a9a05d40d3855b0d5a19bc3ac84e8834f11243da417580ae016c2c88c4901c613a40d387bb1aee11341f788ec80b71534071827300b61574355862509d2017436882970ead01762ce82df04d2078427e85bf03d2306426180a50c6a1d0202dc05701c6167418e805d100213a402d851109ea0d4c749405b9bbe35dc40e87fd0f1e201c1bd805a80bb015c62480e309d2069c02e87ab08fe122c37686c51d9e34943ea405d81c6015c62484e9034e05d46bb805c834f16742888e810c6a13d41348e551a8212ac17c851a82eb0fbc30b405d8a9a156c35686ab0c4a19bc3fe878f1042201c1b081bb06f6059c49887a5030a0b8c71d405b86c212242b086b50d1e1acc31b86ad0cc21a341fa831107320ef40a8805b00ba05d202bc1a701c6015c27e8b810b7e09a434d8aeb12a60ac427481eb1b160da46d241a7834e1e0c229878501c6015c1228269034e1e0c1fa87890d4606f43c741a786fa1e2a02bc1ad06fa069c071805708a606bc36a825a835f09ec25a81cf09fe14a202bc0571ace038c13681ad034e0df4268855d0d5a1abc30d81af04b613a448a8c0b03b6225427f892a83b73824455838b117906be2a0827b096a13fc0d741ad86fa069c071859d0aa20c3c2a0855d0d5a06b42298782835b103c2608690834f07dc3c981f7035a0df40ed81a709de1e641fa854d0402156a0edc1f7035a015c1be8d6703b6151436a41db8a9a156c35985fd04a222ac45e81bb03b613a448a889883ef07dc0d6837b0356015c128837d0ac210f435984ff0bfa24740ee84e9122a22ba1bdc54d198a38220d6c7790efa038c1be81f70aa2156c356837b0c36330c6e981ad0d6a1a3c35986370b3a0c3c18e83a3034e15942b384e906ba13042938865079a214a293c3f5128a0c441cc8151022a2e0a260c5670aca21cc42a83cd85b63b1a1bdc4ff0f09080635986370a4d07de1be82011112158435986371102220c1fa852703ed08063d3837d00ae07dc1bd85610d6618dc1e68201034d0f3602b81f709fe13a446e891511c223d460681bb11350dee6f680e30e4623cc27f83ef0caa241a0fbc37d01c6)) (q (ReplayFast.packedGroup 6 0x105a1e6ca9307ae0f1c1f386670cca16ec32d83cd150e033c06a80d3143e292c4e3802b082f3c5454a43cd952608b4117822915162a6454283cd1aae117c231863314890f9e1e38a93016a0fe41d88a1f019e2934543438995262a5c1eb8063143e032c0668357138e292c54983c7016a0e241e8c11b15290e2602886670cc616ec00e800300c10d5e1e38a93016a0ffa031c07515262a5c1eb83c7016a02a405380a30712292c0688f11138e2a1c028802b059a2a441ab83e7052a017c5228a8b07a23c9c03143d181ca271c0158a87078e2a4c05a80a312a6105c2e185b90b8217e433683d10415105e072811318ce156421d8a95094a046451a43e7878e2a4c05a866307f20f4606483b515320f365c68a8c859b271c0158051150e01d454983d7078e02d405383b102ce0fe467781f503f2198c4a98a85052a017c63d8a45059a2a2a1c4ca9702a201d454983d7078e02d41e685cb0142198c22f83f9075a0ec41c443cd82da0f1c26c8736878f2a4c54a838d151a0e1c54780a917150e263068a90864f2e3454742fd887e2a3a151cca104c307e412fc4f31509082e04581f9190e2a1209fc66319f504160d5891a81db11fc08280ed1a7e097a076c47f020a3b7c5b685490d562bd4076849b165604fc61a83d0827f378c11a880081db378c400847f020a3b7c1d28c411a36105c2818c3509f603b418a83d107960f1c0f88049027d041628c82610fa2041435682a2820b1f443a38105100206ac12b83ad0ada182c30d820b1c1e0a3c13c832704ae19042ff88fd16f6077408a814f17a6121c5ea4105820a0b7c16d85191dc21d1c13a82fd0fa2383c31183278d6e0a8e6ec8ede84c3004417e401f87ce1fd200dc491074a104411a82a28027154c2a7893e800b092c26c838900ae0c9c00983cd003e006c00282611482290c1da87f284c3004c1e6859b04960e2402b81a90b0613642888cab01f2098469181d0803713642cd824b0712015c2c181011ac21edc0c1801b0389007e125838909ce015a009c24b0712015c27384d90496166c26b838900ae04342c1801301d212343068427064e06a400f83b31b2623bc22c8c990eda042c4944427889a364c00fc0f9051a0ad2009c013003e0dcc67680e8879b1bbc2cd858309b21fd407c83e687131ee42cd8583049613641c483cd07e2109c40283610ff5109e39d80f8879b166c2c1880f0ff6092c2cd858309ae12341c48427038e13641b08739079a19cc65c844f01f21dba213c99b13220d844c143898b36135c24688150b36160c0e384d709b2109c1c483f0884f11fc1e6867312ee203a1e6c1a91479071e125859b09ae15d426c851f0ff613a42618b8d036e08943dc878d038e06ac3d143898e0203e21bbc999129e23dc5938968869f00b45f9433f88e63a4217bc0171d650ace0c0850c843b167413e8dd105ee0b6c10e84f50a3e0d040ac8cd5082a050a10ec59d05b615dc6e8846f1b4101a60f684e9043a01a40f0427384e606ec1598e0885bb0f34093429d87120cfa0e3c8b513860e4c1c389c0836f03446054147828e015c3fd41478f5a1fec14e84e7035208f40e886ad0c360d3c0a3828f027603bc10385f7036e09aa0a3c59b09ce06c416e81c70d82051c67a81c0869f08f414e84e7010619ac13581b303620b7461381c71c2e0ea40dc429d8fa61eb40d4823d16d2188c35b87fb03a315745b6834e8373081c14e838b010607040d988b9047a139c1bb81b90a46166c5d741b98936074462c850309e6109c4c980110e1e0c4425e810b092606e415a84338bf6114451f44278022088434d80e90ff507460e8832c86ef14f462c8cd0853b070462c83e905390d3e2a58988853b14f466842078382020c6a083ab016202a40578477053a0d3c1038c7a853b07046a083ab053a3684103429d9a820eac05481c1010602bc23b80b103e609fc66b8c48840f0ddc69741c1847a316404181c109ce0a74103862b075602c405480af175a11dc63d842718b20fcc2a1826a884f0abc692847f01d209ae36a83ef0ff9081e13582af079a081a135c1f50382139c11e8c59024e09ac5d68dcb06f60ef41c5c51f041a13da135c12703ea0704273823d18b209ac2138abd15822afc1c5857b1822289a213c0a7014a02a41d580230342103e16e81ed17bd0ef60d0838a853b0704273823d1b4231641de80a90756350413583cd024e103c14e438b957a2a2c55f89d9155600c4115838503a6342214ec127071630441bd890f157a291c5458ac1157e289c5558a51006e014c115829c881f02a405280a709ce06a40b6810d183a0fcc1bd892511d625844878e0a879b0ac415781811c750ef60e084e718b22eb43fd887907471f3440f81bb0f190e2e1f987fa840f07ac0e8c26909e635620e0c23d18b2015c2748ce901520fac6058c19040e078427e82af121e07445628a8b157e27645138869017a0e240e0420789d233a40548c0b0072077c02b838b0542312462c820708561b0c1ccc8cf0ff5081e6748c470ae23714128878d102a16243dc87a3100a06ac103438b89d233a47558da118b20ddc6e182d286fb254c3c64377815202c42b982db1b9d051e1a783770046050c0a380a51b960dee16e8c2b03da147c1104377875606b4303434f8c56306c6f583aa868706cc0d88026867f21bc03043319cb2) (q (ReplayFast.packedGroup 6 0x8a42fc8a99150a145c2798a908063035454380a5014e02a460e8a1f01a2271c1e38a93009601344a98a69151a16ac0fe8b7f1801003e22f8a9300062a5c02f8031149603540688037143e000c54b804f0136018c1668a8f001e2a42027c0b515260f1c0018a9707ae128c342866907fd00c65498003152e0f5c00580b5014a132402780311515013e0018a971526013c0bc831f150e034c4e38ba11529013e0018a9715260f1c0be40379526000c54b83d7001602d405280cf019a2a1c52584c902a200c4545831f02f217a434084a28063039c0a882a50222128c08984b2805f002c29d853d014e07d40fc803080072a4c0178a8d000600dc4e38ed50b6e192c2e982fc806f0bf40178a8d0196287c01b8a93076a174c32685f901c9000e089802f151a002c549843f151e0f540738bed152a0a943238a8b0006287a017ca93005e0f641ea8327153100c62af8a84805f2a54017800b009e271c018811b0232292c1528bc11469013e0658a1f01a62a1c021800b0a7614f41e38a9301460a94073843f088a2a3c0908a350066305c548835312a239bc0d2829f043e1e5a018c02f00160f1c54989c70062292c26682a501ce10fc0988a8f009a33dc33c845b0836040a018c00b054a039c5f681830302063c2c582c909ed00be005853b0a7a0f1c54980a9014e028c5458003143e00bc52580d11902271c543822d152a00c40a98a45087e2a3c02785c30b6e192c2f88e87068e2a4419f80bf075a027a027c1130232319c51a827d180900c64e3802b00ea0f1c05a82510b9d00be545816d005e271c069804306762a5401789c701a62a1c18f822d029e000c50f807500160f1c54980a5014613340188113022e28d421f8b4d151e22e402a8347033100c603a8735017100be0a78003143e01d400583c7152602d4028802b152a133408d8f150b6e16f42e585ef0466112c52282cf09bd000e1e38a93016a032c06780cd138e2a1c525831f029e2a540178003013100be266811b02f63c52005ca93001600bc1ea8a8f086e31da017c04f143e2a540b389c7019a292c08d8a93099a2fcc0188a8d02ce271c00580a3005a00bc51a8a69088210e418c409980a208e409f4031952a059c4e3804f143e0334525811b001610fc018404f952a002c549804f151a026432382fc8133013c54680c9014602a400580a70132292c6408a8702ce271c54a83c71526170c65085b70b8207e4321866d150a2be454c84f30bb62a42027c0c9014602a400580a70132292c6408a8702ce271c1e381e5009e3282105c3d31521079606480a30152002c0538099149632040b389c7152a2a4c08c8a3501ba110421f843906aa129404f8a8e8193028c054800b014e02645258c81150e059c4e3807500a2126c1e38a93016a26ac1d683b1076e0ee41da8a91151a0d4c755833f148a032454c83d9045e07942e185b70cb2172c285850902a616020f2c167138e2a540898119041628d2064c3ad00162a4c1d88a91076a2a341a9833f148a3aac23882d9014602a4053809914963204543816709e62a1429f822903f2161c06481e50c02183c128c4e712a5082e05280a3009a037419840c9856e0ae4545832f062d02660b389c700562a5400583c71526133478a811b0b7216f42fc85ef089629141058a8d01920eb41d880988417059c4e38a9500560f1c78a85b90bf22f3c549416782ce2a3c21f800a82cf032c50f800b1526059c1d683b1152211c41d0416795260f540688a4b152a0f1c40186670cca193c2fc8bcb01cb032c50f80c9816a022204fca8714d209945bf8bf481333ab454840318196271c54783c7016a00c403085b71526192c2e9400b95262a5c005805f898a2a52027c1fd09ce29a2005ca93152e0f5c1e38389151e002c50f80991496034406a89c7150e00ac0078a9107620b340b3825319dd003e06889c701aa2a1c02f8a9307ae0f1c05a800f07f219942fc82610d41003e06a8a8701a2271c03a805515260f5c1e380b50152029405183ad076a13cc5468a8506a633a4114800f0c0a17d42dd85cd0b8609940aa8113009e29140728330801f07e4114805503c631a40c9800f14d23a246a6809f02aa0394522409980ea015454983c703ee017c54983d7078e02644e380d3150e08a454283570cce193c2798e87152102660a88a9307ae0f1c05a80a90132199c34183f9075a0ec41da8a91151a3c5c674409980560f1c2dd841680bf2a6402f8a8701aa292c02a83c71526032435c86670cc6082c34085070131082e1e3864f0c110326525807515260f1c0fb405f80ea015454983d7078e02d405480a504a208bc06481f70cce19943318a4b0b7617e402f829501a209945458a45138e0b3401585c3152203941058113075a0ed40888a8d05523b3457f8e8880170e245478a9700162a4406589c715262a5c1e6825f15190f3618686650cb6176a12fca91019e032c549825f09ce09964e3895304ca29a212fc34d15260f5c1e38d0e80172a4c1eb83c7016a0ffc0668a4b00aa2a4c1eb83c70cce198c327825f001600721c4ca9707120f3454883e7143e097e067825e87cf2a5c1c483cd15220f9c4e380d304bf097c54343e7879a2a4412f8a8701aa0f9a12fc22f0452097c54c43e7879a2a4404d8a9307ae0f1c05a83e70b6e1704340866d1e310f9e525802b078e) (ReplayFast.packedGroup 6 0xec41d78a1f09862a3200ec387152900360008a91001a0f4c549400d952a001c51a800315261334005834f138d002e005869b143d00060058a1f001a00f40158a97003a291454a8007146a000c000809307822a4c546838d098a107c22d8007146a036c00186750bb200ea006c02b001a2a5a015c02b0016287c0038a35152a0f04546841f15260e3421a87f48057002c50f8001012a001c51a802b151a0fa400e8a450016287c54a8003000207d40178019007a011c1d589c714d2117c1c882ff1496065411381e9150a065c0f186050b763b54549402f8016287c00080928057002c01a8a1e803b002c50f80830002007454b83e908e605940598d43028a00540758091184e2bf4669401d8016287c549800d152a131424d8007146a30441e08a8d086a107c125880a801b2a540038a35138e00b40018f071525002e54980bd000e28d40198003152a0074546838d083e2f3c00585c7001a030200eca95152602f40038a35006600741a8802b15220ec41e980890b9219b41fe84c5130a2a5a015c01d06a22a545498007146a00cc001803100562a5c26283d7005e2fcc1d689c70c1a010c69e402b887e007654a8a93017a001c51a8033010a000c547838707aa00bc1d683b11522020c1a980371496007416c833f08e23aac522842f08be013c4e3802b0539013e1a9804306e500765498a8f07aa2a540018001152e13145f9801d138d00de1ea8007146a00cc1c3802f07622a441d680bd000613342f286690bde05dc2258151148a0cfc54b403580023b5a018c0011816013a015c007146a036c2db85b90bbe17e409c800102aa054c54b8a8b07d231c46428050803b04946a5400f9daa2e4c1864007800e00740078c5f01ba001c5468a9501fe271c1c8802a801f001c5468a95003a12fc00185bd0cf2317c07f89c707221174003801d001e2a3c62f843f01ba358412580568057000c01a400f803a003c0038c5e801f003c01b8a1e801f2a4c54a8007151a0e0c00e84bf07aa00c405e8b4907f1001e5498007151e2a540018001070e00ac33385bb001e2a4402a8a1f0b862ed44e3405587820902015c007151e2a541c383d5003a12fc001802b138e030c02a83f9143e0eb42e185bd0cf2139c02b845c8057001c5478a9500022d6c09585e51495003e54a83871dd1001e0268001000e2e9c4e340079526001c50f802b01ba2a5400e84bf0006003c1d683b1152218345f983d709522a5a007c003152a0e4c2e185c10cda16f42f780b7003a12fc1fc83d707b20f4c54b8a991522350c04182a3148a2a1c225800f1495001e54a8003000209041e083ad15262a441e9805f138e030c1c980550cce19942dd865b000e018202fc04d000201b202aca930002090454a801d097e030c1c983ad0782082c1fc4051950a021c543404f9526271c1c98a94806f037477b4007800e0e7a018c001075a0ed41208a1e803b007454a88e701de007454a89ad009e00c43b1800107ca2d045348203143d00c601b8a8d152a00c44e38391003a115400181f5020e3bdc3138a1e809f11540768e2302161dca01bc0dd003a3bea01ac5c31dee287a018c0011769007654a8a93000200741c68393151a271c214842b024201aa00eca9515260074547841b000610fc54b84c50ece116c08f86771e36292a00eca951526000400e8a9515260e1c20d80030ece116c090867919ee271a00ec4cd098a292c54b815f023e062a001ca93003a044c5e3801d0006292c0188a3516c2090c089800102b62f94148818a806300dc4e3401d8002044c00e8a8d1a96271c54a81191d5e28d2017c0bd1dea022200ec113000200741c78071138d007650f83b506ba000c5258113003a00c40558629005e2ffa018c0031496003c1da80bd07f619942fc8bce805f2a2c03f808101063b945228a8507920ae4397401d803a271c5438a1f005e0ed42e3865d0cce1a842f081f915322a142798cf3152100be4e381130b7616ac4a98037146a012c07e80dd14690076089800100e1003e1ec83d715320c0c54b400b876a0db2001c3d1138e000454a8117176a28d2000c02f1496000450f80cb138e000c0898115146a011458340038002287c06589c7019e2a1c0018a97005e292c54983c7001e2a14005821512a601940b085c0801f014403c822903ed002e0008a1f0196271c02880cf150e000c54b802f1496054454984c907ae002c29d853d016a029c0d281f30abe0b245228a8b00ee0c7c754400180062a5c0178a4b02a22a4c26483d7078e02d403a800f07f2199433186690bf217bc0bc81770112044c00080350056007453489c716162a1c12a808c801f2a4c1da8a8d001e2a4c05483ad076233a4548402f80062a5c00580a9014a029c60e80d5143e2a1c0188a35009e178c02a81f503f200bc5428a4502aa06940f980db1745015602785c7014a029c0548c1d143e03444e3802b001e2a4c05a8c010a2e022c5468a91075a33a2027c031146a029405380a9183a287c06889c7078e16ec2e1803782322a52018c0a5014e02a460e8a1f01a2271c015800f00062a5c005853b0a7a0f1c54980a301c2037c5228155006200dc0cf84a5068e06d427381f5151a0ed4600864906c900de05280a70152307450f807501a2271c01580d5150e2a4c0018a9707ae0f1c4a98a690b56236c0fe85b9045e)))) (q (q (ReplayFast.packedGroup 6 0x20e61186e281032234554407f84d2356417a81ea80bf03440de8b3f0675013617d86928097012c489838d00bd012e03f89b8808b09a41828c9c807f09a419640378216335c140803701fa00dc02680451d1e00dc0258057009a011407d85a1007e13f415a818d00e221ac3fd4037806e2454627403781021a2c01b404389ee118427d4037881202040e18cd700ae313c0218036810332ac0718cd704fe10c203fc9130726017a03ec3f1146101c60b8875280b301643da406f955a2afc18f8a54806b00d403785a7083233a46f3406f806a32ac274841904da3a040de820d006500d6136826f04f600d2035c56f164a188c13a828f10ae06ac44e406786ea0e52032c55304e5018e28184f680c334b44ef405f922626ec1c88a6080b32da43ed40259956009202acbe90c7d008e03e802280a3093c131404f84fa007412640498a9a0ba42d74047934e24ea01dc03b103500f6273833909f900ee40c854b0f6a00ec17187c91d3e32bc498403b807a00ec13481271c7604bc3c58e9f0ff2011c02b8c45095e15e2023c7f909ce228a01dc2b11d3e00ea01ecbb915d616fa01dc1270396000201cc2710a7d00d62888e811a7e13d41df81bd18fa13a2019c87d1a820eac05880a9015e066a017ce8103be0a4c11e4025803a01a2011c49708ad0066622805680270eb402b4005926621b447d8e09116d000e2cd8cab000a1254730801300323a342918c9b194e140c14680f9004600941b583ed09ce0f2c279824b0312126c05a802f056a04041f88002805f264c15a81010865000e51b800314722d1451940258026001424a859b0aee13a45ac81908047166c0028495002215da00cc0190026001424a83330b3639845904019800a12542cd8577041e3be200ac3e309d632fa009c4f90009001e27f8694800b001471780051cae001c2468e5f074e0be2003c005005e00942cd8007064612b442182071bca361a003c3ab19d235041c584e8800b00942cd8e8d000a001c00983ab00323504049837a802732ac3088e5f027a0b1c23b4007800e166c0028c591d1a00bc01285f3014e02942c788430a0613cc0d781c1075633a46d082e319ca3504274827106f606a460880e9002a207c47589250026327a00ac93d062a32c449340078b36001462c802f0be600540c380d11086390c15780071142051a00ac59b1d1a32ac29185150ba1001627a8cab000a07142cd8025013a025c01784fb15d63a3440682b100e2005402b837c800b009404e80970b3600bc27d8aeb1d1a00142ba82db055e3134003810d002b139c31583b306fe0fcc3f9400780ae13a40db837c800b166c0528025013a025c27a850309f607c46038e8d005e17cc65581cd047e00f406b8033000a390c00a8ec105a614ec75b8057103e1e8c3f787cd10461e340098006802b00540118c1b1b99001665585f3004a00bc2cd8e8d180e13ec0f884f5047e00f404e809701ae00cc05285031a0238e41718ef10562151c0338005170e126c02b87a30f9a208c3dc878d1a2a1612019c0a50a7214f420987e31b3605a471c402f804a32ac2cd821d04fa156429f8e2b19aa06b404b802f1d9a13ec27a81f1192e147c21682ab05861ac411f803d01ae010c02084e8805f361c7464025805e13a401284f718fa163a012c5f30066096c01784e9035232ac28f8035120a00943068e2b002213ec0ef8b890072396c1d9803b06ed00f626a80048077201c3d787d516461f9201cc59b051a0d0414c8058806b00bc28f85150a2617cc2cd803304b610542ac84e9027632ac01a8ecd09e60eac087853f1a8202cc0dc801113420c2414c8344806b13a4655887d1c8e0d0a019c02f09d204ec2f98cab006609ec15783130c22070427d84f510fa31f40fa81b30072391c01a8343020e01ba01cc905050e31e4002403586260ef2019c02f09d2166c019848d04022c0c60d40338b36398401784e9006602bc0bf880d0562327443e862b075500ce01784e90b3604ec2f98cab0636070427a887d0a26088c0e2402f8b3632ac730802f0b06124c0e6852d095a1384329827a805f166c27380331cc200e402b89150be632ac62482a10022213401a84b1095a3aac5ce80b309ea08940248dcd00760c6c16e890f055e00bc4ec403b9c5600de14d8398806b00cc01c84e718920a84008884d0be60bbc64b8057122a00d428f821104d213d467480af061607040a3810b07e20ad451d403589ce166c02b81c70a4500ce273859b091a096c25481330c22397c6248b0f04f600446018141122e36a40b1861280631564155402f9d32147c0008cff0f1900b60b9832509a500ae33f86310eb5007604e81b103660a141d48026801f100c05d400d83760002005c2e70629001e12b82e91a0d000e5198a3903aa26d2000c00b138e0034546800107222a52000c00d151a00045488003075e2a4a001c003000e00346278a35151a2a5420f87650016041c08480011522003c54b83dd0696271c01683630c8a190c1ce825908be050c522400d95260004548801d171a2a641ef800b138e2a541c9800f152e1314006400f887e0072006c00d149600045488007146a000c01680c3001e018454685c10cda0fe41d683b10986287a00eca8f00022a44015802f1d0e0074549402f80022a441a683db1dfe1932015ca93075a0004548800d1496) (q (ReplayFast.packedGroup 6 0x32ac00588d311a2237c1fa84530d46235c01b84150fce0d6c1b0806680171eb422987bb001603dc28187b3082a0a22028c0230d5a186c64c8b69051609c421687bc805f002402281a900061ed43ed80590c32188c31686b7005e008c13a881f12ea26a4725854f1b46013e0ef8062809b013402284e7009e083410a8071037e148a027c4f709f6147c18883c30441013602284e70aea086c1e7404b812220ca023c8c7037620f2022c047008a004426584e90a3e148446a84f4808f01142748c45078a0f0410b831109e9011602280370006002402b810b009d011600482af009601140238c0d0d36132a025cc971d32359c3ee8522808f000c02b8001008e1e34000881f0376249449683f500c1011618381c900120abc02b83a3000100f65b487e08013011401e800905be000c61a8037093101161348d59008a31ac04784f309fa139c1e44045807a2e041538003009a049c71d82ad015a174201fc87f08a61d2a01ecd8305be30d401f84e709fa18f401e83c505ba078459f403f80fe0ac42ce803f09e6002416f8b8100060c1c022812d0d3613f41e481b30aee10c424c404580fe0ac4089805104d218f401f8249192e000c18e81f5008a0cac0f6831b0296228c02588a71d9608ac12e8be70c2901fe31e803f09e609240938c9d02ba027418d40518a0600fc64b863d0f061f04028812700020b8c0dd881f062a2622028c50300060114171863d0f8200fc16f81ed186a2cfc01e84e903521fec18a8c9911d9011671d82dd1d0500fe00180090c7a09a416f85bf044200fc6e5832d015212f459f84fb049a31641ac8d94807f0b7c13482210b3a15dc1e184fa8013167416f803f00a218e431e8b81001216fc02281eb036606c4052840d004a13ec18d83a9023900266c1807f0b3a0b7c2bb8245193a00fc31c82691702000c289826704260404004407f807e01fc14c8cd480ff360c208863d007e2d9c2ce82df00a218e403f84f308f901fe0b58025063500fe2ce82df0c7200fc71d82691ab201fc25b815909e63b8a03fc59d05be18e4093809500fe0b7414d8cd4812b09a42ce82df0c72356401f802509e61aea049c59d05be015c27e8577078a13a2048c82d118502361b484e8806b144474085950aaa08f401a858d048e01542e282c9087236da045c36f00ad022610c8300803b0074011cdf70ab900762f985610aba14945b68541006a008c01b80d9003206a404484530f6a23044cb8def003a001a044c03503a1008e2b08b6d12d9007658e86af0045005600e8014810f00740504083803a3c7203ec01d1d7101ee00e8b5280f300742ea4077803a2eaa03ac01d0b99007e00e85a48013115400489e107e2007c02b84e7159901ce2ae86ad0c362da43ec407189e60f22034ca23053e07ec538404f856a04040c6807100f900ee24f85051325007637f801d0d5a024a011c5dd05150076371801d0c5e1bfc61180230076024400c403b8076008c00e804f03523112027c3ad0c5e308c20d861b051e03bc044403b804618bc611801d0c361cb401d8713009e374c01b8726809f1bfc0d480568077182c37f8095007306a400c40238072008c37f801d00ae186c30581a91ba637e439480950e2100e600e836b003a186c01d803903520a3c077828b0a6a008c305807500f217dc027871918421c32027c67d0c1601dc03d807500f211ac2b682090dc100e6622801c8047186c00e806903520a3c14580ef04e2008c012824c803b1bcc00e80390cfa01dc03d8c1f0de21be414b808c807300e40d4804f0dc201ec03b867d183e06a4317860b007601d403c820504ae1c14383870d184608d4048404f8c1600ec03a80790e2e081412b870a80731b84305803b00ea01e401c871f1c9e1c2a01cc67d00ee01ec60f80390dfe015c33e861b06f2021c38680831c1209b437340398c5e013c3928c230071013e03b862f007601e415f803980f601dc33e8c1f0dfe015c01c82350df100e6045871c803b1bfc1d6801d00ae182c0d480950dc100761d680390352007201cc0570dfd00761d6861b007200746e986e6803b19f4317803b00e601e438d808715da007438e4039875a025c33e862f007601cc03b8079010e06cc0d8804f081a1c7415f87250582155c01c4097875a18bc6118073009e1ba204ac07500f211b201dc03b0dfe024e6ec86fa807700ec375408d81161b8a041c67d0c5e01dc03d80870106308c04640838cfa18bc3988c23010d00ee04186ad043a024c01d8235004900ee356867d0b3a336423f8003012600ec04c86ff05b602545f080570352025a04cc07700f61c84234849d0936387c39240978cfa186c03b807b1ba61cac6d7846a812b1ab4049867d0c36021c3738dc700d1024e2ce8cd905b619f430d81cf012a08d45f080870dce374c0d484e9078a0efc73084f509f6024c25d40958b3a336403b807500f2025c04a8d410132010c2378a108133025404b81cf0b3a33642798aeb18b202645b3846f040d026603b80751426168c50b4095812e073c27a84fb09761454049c51316ce167416d851f067a340415982b08107020c37440918e2619f430d860b00ee01ec03a807903520824145856d09fe14d4396846b10fa0e9439940838d5a18bc041408d983e1cca043c07700f6021a045c62f1b7d022639680230e61021e38f8c1f0e41) (ReplayFast.packedGroup 6 0xc01c8005003a1ab430d828b00b214d400d8013017600f2003c025001e06ac2a0803b000a007413e86ad0d6e1abc30d8641051614bc29a8035000600b402b813b008603b40038cd50062004c17188fd100e02ec4b3402d800600d40078005007608d400980451bf20b14076802503560074356861b051609dc13c852b0a660a3c35b86410d6a1a3c35986570bfa19bc01f87f110421c0c408881d04ae23f45bd80f50b6200b40eb81dd046e05bc1af807b070a133c276403f804a06ac00e86ad0c360a2c29a828f0176042c01f40439bf2001201dc21d0009003e01c803b000a0874118805100760154002801d00061e943cf879b001e010600d80128077000c01c8035000a00ec00c862b00a100ee07687630f36008c35b86410d6a1a3c1d687a50f421e5436f879f07de00ec01680290b520bac17680748073015c0d4862b006a008c356861b051609c401c8bd7120a01240218b8700820132024ccd5000900e60d4803500461ab430d828b04e2335c002402580a6002c01c804f004a0124025805b00921274240804f00720adc61c86a30d961af435686b507b208ec33e868f18aa031c0a7805d073611942348407026e2d5c36d807680bb2c5c3c3405b80921274224867b00ba1af2027c049097e0c3c3bc805b0f0900e63bd804f000a0074356861b0efe00e45b4404f809e1dec024877f00a60cd461c81a900ae00143c386dd09d2022c00783671cb2004a029c0350f1d013e024804b88a60112024c0030f1500fe6bf880a80530c546cb8503005100ce23a80128053346c0094025846a004a00ac49100250016005802509d218ac482804f006a06a40228003058a00542ad86b30bfa1ab430d88dd0052001401f8175121623240dd861d03b100160278033004a2c54009804500060b1400a855b001e0012014c7b51ba61f22002c049004a13a43158905009e00cc58a8013008a000c16280150ab61ad434786ab15ea1acc32b86ad0cfa186c1d680ed1016001476284cf0d4602ec62a85070a060e041c7853109ee13d42788b8717120e6c0298029008226cc2d68c3c80930094274862b120a013c0198b15008a000c16280150ab61aac57a86ad0cde012c281806109ed00960228003009e0b1401a80150ab61ad434786ab15ea1ab433e866f0c360d7402f80131a8a202c031804900ce009447f8dd3126d0096027804500060b1400a855b0d6a1a3c1ae805f0d5a19bc0098d45101619f43558af500c6012403380bb0a6a00943d84049806a224c4428715009222ea033c1ab0f61018e0098d45006a268c3848839108e01260248d2880bf006c019404b806a004c6a2880b1d8a012c4d188bb035623fa025c0351a8a202c76287488067015c27380571956013c0018045001618ac482804b008612640198b871a4a010402f404b80ae002c31589050822012c75b804c80bf0abc1f9404b80ae002c0258b87008218ac482804d81d20112025c057001618ac482804500960224074404b88be011402b800b0c562414074812900ae002c3158905008a03a4020844111ba00040298057009e00d4005862b120a13dc022851f1baa136c086850309f60fac00182c5002a156c356861b035232ac0da819300da017c721804d0466012c037806315b60e04567406382ae0f8403b8075010e1a142fa808105aa129c71e81e68097012c6e987be80bf084c692805e809f011400580190c56139c482804f00c6337c5c3840b0085018e273862b0bee010c030cb87008203a2027c01909ce34aa024c49d15ee120424e8e691d8a1a8c62a818505e60bc426783f700fa01dc32f8b57177e30f42338405073d004e001804f0fd2204c40a80130fb21ecc0248019008a06a42298d171bf21f1a024c7b301da2024024800b0f39012601a8817008a114c6bb80610f8e01240ff8d1680c3011401a881706521ad434784530d6e19040168cb701ea03c437b86ad0cde186c13e8559059614fc20087890842383c5bd88fd06be09dc0b782eb00f5004e3d98013035220545b4861b0c76186457a8035102e0cd448f84c71a31004e40a8013003203b401a80450046205c22982cb0d6e0b9c1a483370d921a7432086f7064205bc0b9822f0a0201e2028ccab00c1013e03187b300a2087440a8055102e1524027807280c71ecc028821d102a015440b854900e606a404940618812125c75e841c80a320543d980090f8e3264027c79d03561e22026cabf008a139c55e8381158101163fd8045009a07d401a80030f5a013c335826a809f00d43fd801d0d5a186c3c189d10006013c11a87d2809f1fec00e86ad0c361e0c70785350ffa1fdc05d87f8808b0114026c00b0f2d01163fd8035009a1f042a6800308f21e0c2ae80450d5a13fc30d8e090f6a238c47688e111d2003c76788e5046a232a026c7c1003206a464c87ac808b15040768df2805f0b8c01840258516326431187731a7500562a681a680170134022800900160094615837b050a194428a8dcb014a103a005c04500163a0410681bc8017002402281a90016207c00a87df0fde208c2a78da3009e2c9a00ac7b900170024017804503621b5c02684e7036606a401186b30d561adc31b8af50c8201443d4800b055e24f4000804b0ef61eb43dd845300a60b9c5bc891f1a3212842bf80c50456074c2648015072d002e01186b30c6e))) (q (ReplayFast.packedGroup 5 0x13942718135003e020a008c023020a00e2006c56d093a100c61f8b2d07360d7443e84e8800f010c00940058036001400c802d007201940264005843a000400d80050006003c01e800d051e1884338861f0bfa001c200842508461d8c4b880551c920142006c01b005a06ac01c40058002042c0204001802e000462385711086002c00284e7005a006401c804d0376006c0d58e090c3e17f40ec8a6d00a629aa002cc4f0003001400084e717f1001600280dd0002005c00680fb17f20da465580f3004d003606e801501f900166228015009a005c2da8005011a004465580dd004e00840d186c700721da400689bf00a629e2010c0dd01fa001400b8cab01ba13a43f58443002200d40468027009a2f04091810905c2237416b81ef06360cec28f80570071001600b800502460ac2002c00506d6005c06e837100163b442da802114be2f0407e8109006e0c4c0d08033144e359c64b803f005900de2ce82e480670c4c01c81a110d1008600b8cab01ba00141b48371004e00040d18021169a302409085770a42254c01c40218a760424758400597f2000621584e9009215d4000800500161a7a000c00b17de005c5e0842b092e01242ba857101de106c768869f177200d417b800102120b92002c02105062c340ce82d1171d0006026856508fe0abc18981a1000226bc55e8a27000a013c1dd8046802f005c2ac8037081238340a44017802a0dc401b80170d3e313a00ac37109d1004e02580151ca2004c01980211d45015e0068596800f1564003404587ee011202ac3910089014e1c98044802711ec009404b874a004a024c48f0025010e2088012807f0214034403d807e00f4021850f0095010e06c803f808600f46218048807b00fc01e80ed06d62c52014c035003900360068005000100360d5800d0051011e0188497001d0016002804680a30014223404f800a01aa026c005103d012e0028484809300142414043800a0532020c00507e100fe0028e04807b00146d9403b800a1bf201cc0050f1900c60028804805f001440d402d800a1e8a014c005112d009600287ee804700143ef401d800a208a00dc0050f71006600287cc801f0014407400784fa14fa002c00b000e003c022805709d20d7400c803500461ab4337800511fe16c40204005800e003c0028cab00ae13a41b3808b1172000c01a80230f6a006c2ac80130a7e100405d400f800e1e4400380030f6a001409d8035001e007410e827d0f7600bc014401d800e00d400180230d562bd43da87bb10fa0e940098ec50a0613dc5c48c7b09ce06fc730400f800e00d40018ded0f76076c1f74007800e009400781ab006a) (q (ReplayFast.packedGroup 2 0x6ac01640038006002c004800501da001c3f6802280170094005801b005a00d400e80050021001e005800709fe00b2003c031001600140038005004600a4002801b000601340078275005e00ec01c8d7d001a011415e80f501e2004c4e8802c80271274201854f0ad215ac30c8b1d15ea14dc01582bb0afa) (ReplayFast.packedGroup 0 0x1003600e400580090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20912 : (runProg 6 (evenMask 217) (s20912,get4 s20912 0) p20912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5005 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1092,Z6893,Z1092,Z1092⟩,Z2083,Z3517⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5196 u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z7548 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2351 62),Z3750⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5390 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,Z1588,(R (R (R Z2795 u50 50) u53 53) u56 56),(R (R (R Z4116 u14 14) u78 78) u124 124)⟩,⟨⟨Z801,(R Z5671 u100 100),Z801,Z801⟩,Z1819,(R Z3234 u64 64),(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5050 u14 14) u78 78) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u118 118),(R Z6967 u108 108),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2157,Z3569⟩,⟨⟨(R u7 Z317 7),Z5237,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,(R Z7613 u104 104),Z1374,Z1374⟩,Z2411,Z3830⟩,⟨⟨(R u75 Z574 75),(R Z5447 u100 100),(R u75 Z574 75),(R u75 Z574 75)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 (R u116 Z2922 116) 120),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z849 65),Z5773,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1897 u53 53),Z3318,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5088 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R Z7148 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 (R u75 Z2234 75) 107),Z3619⟩,⟨⟨(R u7 Z340 7),Z5297,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),(R (R Z7736 u28 28) u104 104),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2455,Z3875⟩,⟨⟨(R Z646 u78 78),(R Z5509 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1656,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨Z940,Z6799,Z940,Z940⟩,Z1957,Z3359,(R (R (R Z4954 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z5137 u84 84) u100 100),Z163,Z163⟩,⟨Z1210,(R Z7463 u104 104),Z1210,Z1210⟩,Z2308,Z3672⟩,⟨⟨(R u65 Z421 65),(R (R Z5352 u90 90) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z7788 u104 104),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R (R Z2506 u104 104) u108 108),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5596 u100 100) u124 124),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,Z1723,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4826 u100 100)⟩,⟨⟨Z1044,(R (R Z6844 u28 28) u108 108),Z1044,Z1044⟩,(R u7 Z1995 7),Z3443,(R (R Z4978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5013 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R Z6897 u108 108),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 (R u107 Z2112 107) 121),Z3525⟩,⟨⟨(R Z269 u14 14),(R Z5201 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1296,(R Z7584 u108 108),Z1296,Z1296⟩,(R u62 Z2362 62),Z3757⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,Z1592,(R (R Z2848 u53 53) u56 56),(R Z4149 u84 84)⟩,⟨⟨(R Z805 u78 78),(R (R Z5701 u100 100) u115 115),(R Z805 u78 78),(R Z805 u78 78)⟩,Z1825,Z3255,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5063 u84 84),Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z6993 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2171,Z3578⟩,⟨⟨(R u71 Z322 71),(R Z5250 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1386 75),(R (R Z7647 u28 28) u104 104),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R u107 Z2428 107),Z3854⟩,⟨⟨(R u75 Z580 75),Z5454,(R u75 Z580 75),(R u75 Z580 75)⟩,Z1637,(R u57 Z2940 57),Z4327⟩,⟨⟨Z864,(R Z5852 u124 124),Z864,Z864⟩,(R u117 Z1914 117),Z3323,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5094 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z7401 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3641⟩,⟨⟨(R u7 Z344 7),(R Z5326 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,(R Z7742 u28 28),Z1484,Z1484⟩,Z2463,Z3879⟩,⟨⟨Z651,(R Z5525 u100 100),Z651,Z651⟩,(R u1 Z1663 1),(R u57 Z3019 57),(R (R (R Z4739 u14 14) u78 78) u100 100)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),Z6810,(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,(R (R Z1973 u104 104) u118 118),Z3380,(R (R Z4959 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z5147 u84 84),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u120 Z1223 120),(R Z7491 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2319,Z3692⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z5358 u90 90) u100 100) u115 115),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1560,(R (R Z7823 u104 104) u108 108),Z1560,Z1560⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5606 u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,(R u114 Z1746 114),(R u62 Z3181 62),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u117 Z1053 117),(R Z6859 u108 108),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u71 Z2018 71),Z3469,(R (R Z4983 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5020 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z6920,Z1105,Z1105⟩,(R u121 (R u107 Z2121 107) 121),Z3546⟩,⟨⟨(R Z294 u78 78),(R Z5210 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R Z7591 u28 28),Z1341,Z1341⟩,(R u126 Z2382 126),Z3763⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5421,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,Z1600,(R u120 (R u117 Z2853 117) 120),Z4195⟩,⟨⟨(R Z810 u78 78),(R Z5730 u124 124),(R Z810 u78 78),(R Z810 u78 78)⟩,Z1833,(R Z3260 u125 125),(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5074 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z7072 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2186 u108 108) u122 122),Z3593⟩,⟨⟨(R u71 Z332 71),(R Z5257 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z7693 u28 28) u108 108),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R u107 Z2434 107),Z3861⟩,⟨⟨(R Z598 u108 108),Z5466,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1643,(R u57 Z2945 57),Z4383⟩,⟨⟨(R u114 Z897 114),Z6713,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1928,Z3337,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5102 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z7444 u28 28),Z1182,Z1182⟩,Z2258,Z3647⟩,⟨⟨(R u71 Z365 71),(R (R Z5340 u90 90) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1495 u125 125),(R (R Z7749 u28 28) u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2477 u64 64),Z3883⟩,⟨⟨(R u7 Z714 7),Z5544,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1689 65),(R u57 Z3031 57),(R (R (R Z4746 u14 14) u78 78) u115 115)⟩,⟨⟨Z973,(R Z6829 u28 28),Z973,Z973⟩,Z1977,Z3386,(R (R Z4966 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R Z5156 u84 84),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1235,(R Z7512 u28 28),Z1235,Z1235⟩,Z2332,Z3713⟩,⟨⟨Z450,(R Z5365 u90 90),Z450,Z450⟩,Z1571,(R Z2637 u52 52),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z777,(R Z5615 u124 124),Z777,Z777⟩,(R u114 Z1758 114),(R u126 Z3202 126),Z4861⟩,⟨⟨(R u117 Z1067 117),Z6885,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2023 71),Z3475,(R (R Z4990 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R Z6936 u28 28),Z1113,Z1113⟩,(R u121 Z2128 121),Z3563⟩,⟨⟨(R u7 Z304 7),Z5221,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1368,(R Z7596 u28 28),Z1368,Z1368⟩,(R Z2396 u78 78),Z3818⟩,⟨⟨Z561,Z5433,Z561,Z561⟩,Z1604,(R u120 Z2860 120),Z4223⟩,⟨⟨(R u1 Z823 1),(R Z5752 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1844 u52 52),(R u126 Z3294 126),(R (R Z4926 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5078 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z7118 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 (R u75 Z2228 75) 107),Z3614⟩,⟨⟨(R u7 Z336 7),(R Z5275 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z7708 u108 108),Z1461,Z1461⟩,(R u107 Z2444 107),Z3866⟩,⟨⟨(R Z621 u14 14),(R Z5489 u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,Z1652,(R u121 Z2956 121),(R Z4548 u124 124)⟩,⟨⟨Z924,Z6785,Z924,Z924⟩,Z1940,Z3352,(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124)⟩⟩,⟨⟨⟨Z153,(R Z5114 u84 84),Z153,Z153⟩,⟨Z1203,(R (R Z7448 u28 28) u104 104),Z1203,Z1203⟩,Z2262,Z3661⟩,⟨⟨Z387,(R Z5345 u90 90),Z387,Z387⟩,⟨(R Z1499 u125 125),(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2502 u104 104) u108 108),(R Z3979 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5570 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u65 Z1703 65),(R u121 (R u107 Z3060 107) 121),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z6839 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u7 Z1987 7),Z3413,(R (R Z4971 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5176 u84 84) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z7526 u28 28) u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2345 u125 125),Z3729⟩,⟨⟨Z470,(R Z5375 u90 90),Z470,Z470⟩,Z1583,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R Z782 u14 14),(R Z5653 u100 100),(R Z782 u14 14),(R Z782 u14 14)⟩,Z1788,Z3211,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨Z1079,Z6889,Z1079,Z1079⟩,Z2052,Z3505,(R (R (R Z4995 u14 14) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5007 u14 14) u78 78) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z6894,Z1095,Z1095⟩,(R u57 Z2089 57),Z3519⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5197 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z7557 u104 104) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2354 62),Z3753⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5398 u90 90) u115 115),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1589,Z2825,(R (R Z4117 u14 14) u78 78)⟩,⟨⟨Z802,(R (R Z5685 u100 100) u124 124),Z802,Z802⟩,Z1820,(R Z3235 u64 64),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5056 u14 14) u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),(R Z6972 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2159,Z3570⟩,⟨⟨(R u71 Z318 71),Z5246,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u75 Z1375 75),(R Z7614 u108 108),(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R Z2423 u43 43),Z3833⟩,⟨⟨(R u75 Z575 75),(R (R Z5449 u100 100) u115 115),(R u75 Z575 75),(R u75 Z575 75)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z4288 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5788 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1903 117),Z3319,(R (R (R Z4935 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5089 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R (R Z7163 u104 104) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 (R u75 Z2235 75) 107),Z3620⟩,⟨⟨(R u7 Z341 7),(R Z5314 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1475,(R (R Z7737 u28 28) u108 108),Z1475,Z1475⟩,Z2458,Z3876⟩,⟨⟨(R Z647 u78 78),Z5511,(R Z647 u78 78),(R Z647 u78 78)⟩,Z1657,(R u62 (R u57 Z2971 57) 62),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z943,(R Z6801 u104 104),Z943,Z943⟩,Z1959,Z3372,(R (R Z4955 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R Z5138 u84 84),Z164,Z164⟩,⟨(R u120 Z1212 120),(R Z7464 u108 108),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2310,Z3689⟩,⟨⟨(R u65 Z422 65),(R (R Z5353 u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z7798 u104 104),Z1553,Z1553⟩,(R u57 Z2521 57),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5597 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1734,(R u62 (R u57 Z3125 57) 62),Z4828⟩,⟨⟨(R Z1046 u53 53),(R Z6852 u108 108),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u7 Z1996 7),Z3445,(R (R (R Z4979 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5014 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),Z6898,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 Z2115 121),Z3528⟩,⟨⟨Z270,(R (R Z5203 u90 90) u115 115),Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7588 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u62 Z2365 62),Z3759⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z5411 u90 90) u115 115),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,Z1595,(R (R Z2849 u53 53) u56 56),(R Z4151 u84 84)⟩,⟨⟨(R Z806 u78 78),(R (R Z5707 u100 100) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,Z1827,Z3257,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5066 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z6995 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2180,Z3579⟩,⟨⟨(R u71 Z324 71),(R Z5251 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,(R Z7688 u28 28),Z1389,Z1389⟩,Z2430,Z3858⟩,⟨⟨Z583,Z5457,Z583,Z583⟩,Z1638,(R u57 Z2941 57),Z4339⟩,⟨⟨Z875,(R Z6409 u28 28),Z875,Z875⟩,Z1919,Z3326,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5095 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R Z7413 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2255,Z3642⟩,⟨⟨(R u71 Z361 71),(R (R Z5328 u90 90) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R (R Z7743 u28 28) u104 104),Z1485,Z1485⟩,Z2467,Z3880⟩,⟨⟨Z705,(R (R Z5530 u100 100) u124 124),Z705,Z705⟩,(R u1 Z1666 1),(R u57 Z3020 57),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u115 115),Z6811,(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,(R (R Z1974 u104 104) u118 118),Z3382,(R (R (R Z4961 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5150 u84 84),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u120 Z1224 120),(R Z7496 u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2320,Z3694⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1562,Z2632,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R u71 Z751 71),Z5607,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u114 Z1755 114),(R u62 Z3188 62),(R Z4848 u100 100)⟩,⟨⟨(R u117 Z1056 117),(R Z6864 u104 104),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2019 71),Z3470,(R (R Z4984 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5029 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z6925,Z1107,Z1107⟩,(R u121 (R u107 Z2123 107) 121),Z3547⟩,⟨⟨(R Z295 u78 78),Z5212,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1363 u28 28),(R (R Z7592 u28 28) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2386 126),Z3789⟩,⟨⟨Z546,(R Z5429 u124 124),Z546,Z546⟩,Z1601,(R u120 (R u117 Z2854 117) 120),Z4199⟩,⟨⟨Z811,Z5731,Z811,Z811⟩,Z1836,(R Z3261 u125 125),(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5075 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R Z7085 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2187 u122 122),Z3595⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5261,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z7694 u28 28),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,(R u107 Z2438 107),Z3862⟩,⟨⟨Z599,(R Z5468 u115 115),Z599,Z599⟩,Z1646,(R u57 Z2946 57),Z4391⟩,⟨⟨(R u114 Z909 114),Z6724,(R u114 Z909 114),(R u114 Z909 114)⟩,Z1931,Z3339,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5104 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1183,(R Z7445 u28 28),Z1183,Z1183⟩,Z2259,Z3649⟩,⟨⟨(R u71 Z366 71),(R Z5341 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1496 u125 125),(R (R Z7750 u28 28) u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2480 u64 64),Z3885⟩,⟨⟨(R u7 Z719 7),(R Z5549 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1692 65),(R u57 Z3033 57),(R (R (R Z4749 u14 14) u78 78) u124 124)⟩,⟨⟨Z976,Z6831,Z976,Z976⟩,(R u7 Z1981 7),Z3388,(R (R (R Z4967 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5165 u84 84),Z194,Z194⟩,⟨(R u57 Z1239 57),(R Z7518 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2336,Z3715⟩,⟨⟨Z456,(R Z5366 u90 90),Z456,Z456⟩,Z1572,(R u117 Z2761 117),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z778,Z5616,Z778,Z778⟩,(R Z1760 u100 100),(R u126 Z3203 126),(R Z4866 u124 124)⟩,⟨⟨Z1070,Z6886,Z1070,Z1070⟩,Z2035,Z3495,(R (R (R Z4991 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5040 u14 14) u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,Z6946,Z1119,Z1119⟩,Z2136,Z3564⟩,⟨⟨(R u7 Z314 7),Z5222,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u75 Z1370 75),Z7605,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2401,Z3823⟩,⟨⟨Z564,(R Z5441 u124 124),Z564,Z564⟩,Z1605,(R u117 Z2865 117),(R Z4255 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5766 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,(R u126 (R u120 Z3304 120) 126),(R (R Z4927 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5081 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z7130 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 (R u75 Z2230 75) 107),Z3615⟩,⟨⟨(R u7 Z337 7),Z5276,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),(R (R Z7723 u104 104) u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u107 Z2446 107),Z3868⟩,⟨⟨Z625,(R Z5492 u124 124),Z625,Z625⟩,Z1653,(R u121 Z2957 121),(R Z4584 u124 124)⟩,⟨⟨Z926,(R Z6788 u104 104),Z926,Z926⟩,Z1943,Z3353,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z157,(R Z5117 u84 84),Z157,Z157⟩,⟨(R Z1205 u56 56),(R (R Z7449 u28 28) u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2264 u43 43),Z3663⟩,⟨⟨(R u1 Z392 1),(R (R Z5347 u90 90) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1530 126),(R (R Z7760 u28 28) u104 104),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2503 u108 108),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5586 u124 124),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,(R Z1706 u113 113),(R (R Z3092 u52 52) u64 64),(R Z4789 u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z6840 u28 28),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u7 Z1990 7),Z3415,(R (R Z4972 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5177 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z7527 u28 28) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3733⟩,⟨⟨Z481,(R (R Z5377 u90 90) u115 115),Z481,Z481⟩,Z1584,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R Z4103 u14 14) u78 78) u115 115)⟩,⟨⟨Z783,(R (R Z5658 u100 100) u115 115),Z783,Z783⟩,(R Z1790 u43 43),Z3231,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨Z1082,Z6890,Z1082,Z1082⟩,(R Z2053 u56 56),Z3506,(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5010 u14 14) u78 78) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1097 u30 30),Z6895,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u57 Z2100 57),Z3521⟩,⟨⟨Z247,(R Z5198 u90 90),Z247,Z247⟩,⟨(R u121 Z1280 121),(R Z7568 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2356 62),Z3754⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5401 u90 90) u124 124),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,Z1590,Z2842,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z803,(R (R Z5691 u100 100) u124 124),Z803,Z803⟩,Z1822,Z3237,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5057 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u118 118),(R Z6982 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2161,Z3572⟩,⟨⟨(R u71 Z320 71),(R Z5247 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u75 Z1379 75),(R (R Z7623 u104 104) u108 108),(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R Z2426 u43 43),Z3835⟩,⟨⟨(R u75 Z577 75),(R (R Z5452 u100 100) u124 124),(R u75 Z577 75),(R u75 Z577 75)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2938 57),(R Z4311 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5818 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u117 Z1905 117),Z3321,(R (R Z4936 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5090 u84 84) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z7322 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u107 Z2236 107) u108 108),Z3632⟩,⟨⟨(R u7 Z342 7),(R Z5316 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1478,(R Z7740 u28 28),Z1478,Z1478⟩,Z2459,Z3877⟩,⟨⟨(R Z649 u78 78),(R Z5519 u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1658,(R u62 (R u57 Z2972 57) 62),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6802 u108 108),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1968,Z3373,(R (R Z4956 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R Z5140 u84 84),Z166,Z166⟩,⟨(R u120 Z1217 120),(R (R Z7479 u104 104) u108 108),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2316,Z3690⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5355 u90 90) u100 100),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1554,(R Z7799 u108 108),Z1554,Z1554⟩,(R u57 Z2522 57),(R (R Z4061 u14 14) u78 78)⟩,⟨⟨(R u71 Z746 71),Z5598,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1735 u50 50),(R u62 (R u57 Z3130 57) 62),(R Z4839 u100 100)⟩,⟨⟨(R Z1047 u53 53),Z6856,(R Z1047 u53 53),(R Z1047 u53 53)⟩,(R u7 Z1997 7),Z3446,(R (R Z4980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z6900,Z1103,Z1103⟩,(R u121 Z2117 121),Z3531⟩,⟨⟨(R Z271 u14 14),Z5208,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7589 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 Z2377 126),Z3760⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z5417 u90 90) u124 124),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,Z1597,(R Z2850 u56 56),(R Z4159 u84 84)⟩,⟨⟨(R Z807 u78 78),Z5716,(R Z807 u78 78),(R Z807 u78 78)⟩,Z1829,(R Z3258 u125 125),(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5072 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R (R Z6996 u28 28) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2183 u108 108) u122 122),Z3589⟩,⟨⟨(R u71 Z330 71),(R (R Z5253 u100 100) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1426,(R Z7690 u28 28),Z1426,Z1426⟩,(R u107 Z2432 107),Z3859⟩,⟨⟨Z586,(R Z5462 u124 124),Z586,Z586⟩,Z1640,(R u57 Z2943 57),Z4379⟩,⟨⟨Z881,(R Z6411 u28 28),Z881,Z881⟩,Z1924,Z3328,(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5097 u84 84) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z7424 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2256,Z3644⟩,⟨⟨(R u71 Z362 71),(R Z5333 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,(R (R Z7744 u28 28) u108 108),Z1487,Z1487⟩,Z2472,Z3881⟩,⟨⟨(R u7 Z707 7),(R Z5531 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u1 Z1672 1),(R u57 Z3022 57),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R (R Z969 u67 67) u115 115),(R Z6813 u104 104),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,(R Z1975 u118 118),Z3384,(R (R (R Z4964 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z5152 u84 84) u115 115),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u120 Z1228 120),(R Z7497 u108 108),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2323,Z3696⟩,⟨⟨(R u65 Z431 65),(R (R Z5362 u90 90) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1563,(R Z2634 u52 52),(R (R Z4072 u14 14) u78 78)⟩,⟨⟨Z758,Z5610,Z758,Z758⟩,Z1756,(R u62 Z3191 62),Z4849⟩,⟨⟨(R u117 Z1058 117),(R Z6865 u108 108),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2021 71),Z3471,(R (R (R Z4986 u14 14) u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5034 u14 14) u78 78) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6926,Z1108,Z1108⟩,(R u121 (R u107 Z2125 107) 121),Z3548⟩,⟨⟨(R Z297 u78 78),Z5215,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z7593 u28 28) u108 108),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u126 Z2388 126),Z3811⟩,⟨⟨Z557,Z5430,Z557,Z557⟩,Z1602,(R u120 (R u117 Z2855 117) 120),Z4213⟩,⟨⟨(R u1 Z814 1),(R Z5733 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1839 u52 52),(R u126 (R u120 Z3292 120) 126),(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z7097 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2188 u108 108) u122 122),Z3610⟩,⟨⟨Z334,Z5270,Z334,Z334⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z7701 u108 108),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,(R u107 Z2439 107),Z3863⟩,⟨⟨Z615,(R Z5471 u124 124),Z615,Z615⟩,Z1649,(R u57 Z2947 57),(R Z4421 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6738 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1937,Z3341,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R Z7446 u28 28),Z1184,Z1184⟩,Z2260,Z3651⟩,⟨⟨(R u71 Z368 71),(R Z5342 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1497 u125 125),(R (R Z7754 u28 28) u104 104),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2484,Z3886⟩,⟨⟨(R u7 Z720 7),Z5550,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1694 65),(R u121 (R u107 Z3056 107) 121),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z982,(R Z6834 u104 104),Z982,Z982⟩,(R u7 Z1984 7),Z3390,(R (R Z4968 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5171 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z7522 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2342 u125 125),Z3726⟩,⟨⟨Z460,(R (R Z5368 u90 90) u115 115),Z460,Z460⟩,Z1574,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R Z779 u14 14),(R Z5636 u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,Z1765,(R u126 Z3209 126),Z4867⟩,⟨⟨Z1076,Z6887,Z1076,Z1076⟩,Z2041,Z3498,(R (R (R Z4992 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5041 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u118 118),(R Z6955 u108 108),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2149,Z3566⟩,⟨⟨(R u7 Z315 7),(R Z5233 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,(R Z7607 u104 104),Z1372,Z1372⟩,Z2404,Z3824⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z5443 u100 100),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,Z1606,(R u120 (R u116 Z2909 116) 120),(R Z4259 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5767,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1893,(R u126 (R u120 Z3305 120) 126),(R (R Z4929 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R Z7132 u28 28) u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2232 107),Z3616⟩,⟨⟨(R u7 Z338 7),(R Z5293 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R Z7733 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2451,Z3873⟩,⟨⟨Z641,(R Z5502 u115 115),Z641,Z641⟩,Z1654,(R u121 Z2963 121),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨Z935,(R Z6789 u108 108),Z935,Z935⟩,Z1950,Z3355,(R (R Z4952 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5126 u84 84),Z161,Z161⟩,⟨(R Z1206 u56 56),(R Z7456 u104 104),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2267 u43 43),Z3665⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5350 u90 90) u124 124),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u126 Z1535 126),(R (R Z7762 u28 28) u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2504 u104 104),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5588 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4792 u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6841 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u7 Z1992 7),Z3439,(R (R (R Z4974 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),(R Z7530 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2347 u125 125),Z3735⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5380 u90 90) u124 124),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1585,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R (R Z4113 u14 14) u78 78) u124 124)⟩,⟨⟨Z791,(R Z5665 u100 100),Z791,Z791⟩,(R Z1791 u43 43),(R Z3232 u64 64),(R (R (R Z4906 u14 14) u78 78) u84 84)⟩,⟨⟨Z1088,(R Z6891 u28 28),Z1088,Z1088⟩,(R Z2054 u56 56),Z3512,(R (R (R Z5001 u14 14) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5011 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u30 30),(R Z6896 u104 104),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u57 Z2102 57),Z3522⟩,⟨⟨(R Z268 u14 14),(R Z5200 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1282 u90 90),(R Z7578 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u62 Z2360 62),Z3756⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5402 u90 90),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,Z1591,Z2843,(R Z4147 u84 84)⟩,⟨⟨Z804,(R Z5692 u100 100),Z804,Z804⟩,Z1823,Z3254,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5059 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1129,(R Z6992 u28 28),Z1129,Z1129⟩,Z2162,Z3575⟩,⟨⟨(R u71 Z321 71),(R Z5248 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u75 Z1384 75),(R Z7633 u28 28),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R Z2427 u43 43),Z3837⟩,⟨⟨(R u75 Z578 75),(R Z5453 u100 100),(R u75 Z578 75),(R u75 Z578 75)⟩,Z1635,(R u57 Z2939 57),Z4315⟩,⟨⟨(R Z859 u113 113),(R (R Z5845 u115 115) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,(R u117 Z1911 117),Z3322,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5092 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z7353 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2253,Z3633⟩,⟨⟨(R u7 Z343 7),(R (R Z5325 u90 90) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1481,(R Z7741 u28 28),Z1481,Z1481⟩,Z2461,Z3878⟩,⟨⟨(R Z650 u78 78),(R Z5522 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1659,Z3018,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R Z6808 u28 28),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,(R (R Z1971 u104 104) u118 118),Z3375,(R (R Z4958 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5141 u84 84),Z178,Z178⟩,⟨Z1222,Z7490,Z1222,Z1222⟩,Z2318,Z3691⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5356 u90 90) u100 100),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1557,(R (R Z7808 u104 104) u108 108),Z1557,Z1557⟩,(R u116 (R u114 Z2602 114) 116),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5601,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R u114 Z1744 114),(R u62 (R u57 Z3131 57) 62),(R Z4842 u100 100)⟩,⟨⟨(R Z1049 u53 53),(R Z6858 u104 104),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u71 Z2016 71),Z3449,(R (R Z4981 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5019 u14 14) u78 78) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1104,Z6919,Z1104,Z1104⟩,(R u121 Z2119 121),Z3545⟩,⟨⟨Z289,Z5209,Z289,Z289⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7590 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 Z2380 126),Z3762⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5419 u100 100),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,Z1598,(R Z2851 u53 53),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R Z808 u78 78),(R Z5727 u115 115),(R Z808 u78 78),(R Z808 u78 78)⟩,Z1831,(R Z3259 u125 125),(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5073 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R (R Z6997 u28 28) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2185 u108 108) u122 122),Z3591⟩,⟨⟨(R u71 Z331 71),(R (R Z5256 u100 100) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z7692 u28 28) u104 104),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u107 Z2433 107),Z3860⟩,⟨⟨Z589,Z5463,Z589,Z589⟩,Z1642,(R u57 Z2944 57),Z4380⟩,⟨⟨(R Z887 u50 50),(R Z6533 u28 28),(R Z887 u50 50),(R Z887 u50 50)⟩,Z1925,Z3333,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5101 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z7434 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2257,Z3645⟩,⟨⟨(R u71 Z363 71),(R (R Z5338 u90 90) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1490,(R Z7745 u28 28),Z1490,Z1490⟩,(R Z2475 u64 64),Z3882⟩,⟨⟨(R u7 Z713 7),(R Z5540 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u1 Z1678 1),(R u57 Z3029 57),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z971,(R Z6814 u108 108),Z971,Z971⟩,(R (R Z1976 u104 104) u118 118),Z3385,(R (R Z4965 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z5155 u84 84) u124 124),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R Z1229 u84 84),(R Z7502 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2330,Z3708⟩,⟨⟨Z440,(R Z5363 u90 90),Z440,Z440⟩,Z1566,(R Z2635 u52 52),(R (R (R Z4076 u14 14) u78 78) u100 100)⟩,⟨⟨Z768,(R Z5612 u115 115),Z768,Z768⟩,(R u114 Z1757 114),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4857 u124 124)⟩,⟨⟨(R u117 Z1062 117),(R (R Z6874 u104 104) u108 108),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u71 Z2022 71),Z3472,(R (R (R Z4989 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5035 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z6931,Z1110,Z1110⟩,(R u121 Z2126 121),Z3550⟩,⟨⟨(R Z298 u78 78),(R Z5220 u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z7594 u28 28),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,(R u126 Z2391 126),Z3817⟩,⟨⟨Z559,(R Z5431 u100 100),Z559,Z559⟩,Z1603,(R u120 Z2859 120),Z4215⟩,⟨⟨(R u1 Z817 1),Z5737,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1843 u52 52),(R u126 Z3293 126),(R (R (R Z4925 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5077 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z7108 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2226 107),Z3613⟩,⟨⟨(R u7 Z335 7),(R Z5272 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z7707 u104 104),Z1447,Z1447⟩,(R u107 Z2440 107),Z3864⟩,⟨⟨(R Z620 u14 14),Z5472,(R Z620 u14 14),(R Z620 u14 14)⟩,Z1650,(R u57 Z2948 57),(R Z4485 u100 100)⟩,⟨⟨Z922,(R Z6783 u28 28),Z922,Z922⟩,Z1939,Z3351,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩⟩,⟨⟨⟨Z141,(R (R Z5113 u84 84) u124 124),Z141,Z141⟩,⟨Z1193,(R Z7447 u28 28),Z1193,Z1193⟩,Z2261,Z3656⟩,⟨⟨(R Z386 u104 104),(R Z5344 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1498 u125 125),(R (R Z7755 u28 28) u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2501 u104 104) u108 108),(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),Z5565,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1698 65),(R u121 Z3057 121),(R Z4751 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6835 u108 108),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u7 Z1986 7),Z3412,(R (R Z4969 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5173 u84 84) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),(R Z7524 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2344 u125 125),Z3727⟩,⟨⟨(R Z462 u14 14),(R (R Z5371 u90 90) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1580,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4089 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),(R Z5652 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1787 u43 43),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4887 u124 124)⟩,⟨⟨Z1077,Z6888,Z1077,Z1077⟩,Z2048,Z3501,(R (R (R Z4994 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5049 u14 14) u78 78) u115 115) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1125 u118 118),(R Z6961 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2151,Z3568⟩,⟨⟨(R u7 Z316 7),Z5234,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u75 Z1373 75),(R Z7608 u108 108),(R u75 Z1373 75),(R u75 Z1373 75)⟩,Z2409,Z3825⟩,⟨⟨(R u75 Z573 75),(R Z5444 u100 100),(R u75 Z573 75),(R u75 Z573 75)⟩,Z1614,(R u120 (R u116 Z2911 116) 120),(R Z4275 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5772 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1894 u53 53),(R u126 Z3306 126),(R (R Z4930 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5087 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R (R Z7133 u28 28) u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 (R u75 Z2233 75) 107),Z3618⟩,⟨⟨(R u7 Z339 7),(R Z5296 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1471 u30 30),(R Z7734 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2454,Z3874⟩,⟨⟨Z644,(R Z5508 u124 124),Z644,Z644⟩,Z1655,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z938,(R Z6796 u28 28),Z938,Z938⟩,Z1955,Z3357,(R (R Z4953 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5136 u84 84) u100 100) u124 124),Z162,Z162⟩,⟨(R Z1207 u56 56),Z7458,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2295,Z3670⟩,⟨⟨(R u65 Z418 65),(R Z5351 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R (R Z7787 u104 104) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2505 u104 104) u108 108),(R (R Z4053 u14 14) u78 78)⟩,⟨⟨(R u71 Z740 71),(R Z5591 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1714,(R (R Z3094 u28 28) u64 64),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨Z1023,(R (R Z6843 u28 28) u104 104),Z1023,Z1023⟩,(R u7 Z1993 7),Z3441,(R (R (R Z4977 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5192 u84 84) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R Z7547 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2348,Z3737⟩,⟨⟨(R Z488 u78 78),(R Z5381 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1586,(R u62 Z2792 62),(R (R (R Z4115 u14 14) u78 78) u124 124)⟩,⟨⟨Z794,(R (R Z5670 u100 100) u124 124),Z794,Z794⟩,(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z3233 u64 64),(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨Z1089,Z6892,Z1089,Z1089⟩,(R Z2055 u56 56),Z3515,(R (R Z5002 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20912 ok20912)
