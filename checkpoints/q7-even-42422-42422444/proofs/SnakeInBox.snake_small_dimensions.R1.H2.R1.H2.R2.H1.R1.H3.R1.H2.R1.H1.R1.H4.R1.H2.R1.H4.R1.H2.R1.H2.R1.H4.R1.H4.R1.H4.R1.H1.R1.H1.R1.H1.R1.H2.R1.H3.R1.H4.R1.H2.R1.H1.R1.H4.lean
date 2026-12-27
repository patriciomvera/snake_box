import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s31187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981323) (lf 90117) (lf 90117)) (node (lf 55528088969251) (lf 15435907174) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731147) (lf 1130493677161185312) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 81371243085844) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 9371927879724791709760) (lf 1466419) (lf 1466419)) (node (lf 14295834777) (lf 16845832272) (lf 14295834777) (lf 14295834777)) (node (lf 3490073) (lf 891802891542118436) (lf 3490073) (lf 3490073))) (node (node (lf 12013756563) (lf 1144030862041055272) (lf 12013756563) (lf 12013756563)) (node (lf 139650460467358) (lf 9150593986731289870426) (lf 139650460467358) (lf 139650460467358)) (node (lf 53332690051105) (lf 7231817306008113594376) (lf 53332690051105) (lf 53332690051105)) (lf 3424597)) (node (node (lf 981871590588432522) (lf 126456051843126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 138001058463756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 6051252709085342334988) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 100064886702087))) (node (node (node (lf 1204359) (lf 1035930178205564986) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 9371846809433940754486) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632368042000) (lf 137999447605280) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056413) (lf 6051252716781923729434) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 8412580072309605793816) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107957911) (lf 9371864833728054919240) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 134703462858822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 909820588586516522) (lf 3260711) (lf 3260711))) (node (node (lf 30238650343447) (lf 123156845821996) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 137998776573974) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 6375612447) (lf 112163071557696) (lf 6375612447) (lf 6375612447)) (node (lf 13490512009) (lf 1103472078591655956) (lf 13490512009) (lf 13490512009)) (node (lf 958515) (lf 882806691430170636) (lf 958515) (lf 958515)) (lf 1026904286984699928))) (node (node (node (lf 2483134469) (lf 116557561544788) (lf 2483134469) (lf 2483134469)) (node (lf 32438613270563) (lf 918836585679126586) (lf 32438613270563) (lf 32438613270563)) (node (lf 12544308438262509764628) (lf 1103475378334548006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3227907) (lf 7305793443383040573466) (lf 3227907) (lf 3227907))) (node (node (lf 1302673) (lf 9371954879332323426328) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 9150611991234194735176) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 5903588682303826657288) (lf 761941) (lf 761941)) (lf 3391803)) (node (node (lf 18143619768329) (lf 7527172396562072010796) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 1130494775062216712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 4362346521) (lf 136352864600136) (lf 4362346521) (lf 4362346521)) (node (lf 981897982156300482) (lf 1130493676490096662) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635)) (lf 136348770959400))) (node (node (node (lf 1105927) (lf 1144039658134208523) (lf 1105927) (lf 1105927)) (node (lf 12684992683) (lf 7822338327135587500096) (lf 12684992683) (lf 12684992683)) (node (lf 14161600663) (lf 134702523826218) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 7305793446681575456800) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 14630469672) (lf 10805715085) (lf 10805715085)) (node (lf 12953559213) (lf 8412724216084984234060) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 7453151213295266594824) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 12416393365) (lf 1008900881645305900) (lf 12416393365) (lf 12416393365)) (node (lf 117111747322053) (lf 137997836992520) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999717) (lf 7231790286609372577804) (lf 16711999717) (lf 16711999717)) (lf 3219847)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 720660610626617370) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523817079) (lf 747678907372978196) (lf 8523817079) (lf 8523817079)) (lf 13691347020)))) (node (node (node (node (lf 155659) (lf 837769595577647158) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 17046683754) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 1130496975696117792) (lf 13893198023) (lf 13893198023)) (node (lf 2039993) (lf 720658409120333846) (lf 2039993) (lf 2039993))) (node (node (lf 1138699) (lf 112160387203096) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 9371954901322555981888) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 16845832302) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 891813892429758502) (lf 3391773) (lf 3391773))) (node (node (lf 5704425491) (lf 1144034160575987752) (lf 5704425491) (lf 5704425491)) (node (lf 21475368992) (lf 1117012562409242714) (lf 21475368992) (lf 21475368992)) (node (lf 1585320401457348640) (lf 828750301493461000) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359067)) (node (node (lf 2214813717) (lf 105565599039546) (lf 2214813717) (lf 2214813717)) (node (lf 13893181639) (lf 1103492968776024076) (lf 13893181639) (lf 13893181639)) (node (lf 7315693645) (lf 7231844329804901122060) (lf 7315693645) (lf 7315693645)) (lf 119855827861515))) (node (node (node (lf 1335435) (lf 109960491778120) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 9150566945342316298294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1745107) (lf 134702523777060) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 7231844337501482516506) (lf 1810621) (lf 1810621))) (node (node (lf 7527046280383705464964) (lf 8265042148516679974936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 8486457146985404858440) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1130525565817438282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 909835988728627270) (lf 3522857) (lf 3522857))) (node (node (lf 10256632915856673923078) (lf 136350985551916) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 6644359235) (lf 1103463281693196296) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 828755799051681800) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (node (lf 13490495625) (lf 101165002874900) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899)) (lf 1143997877296545816))) (node (node (node (lf 4630814725) (lf 119856096428122) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 981886980462428218) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832803989) (lf 101166210834470) (lf 14832803989) (lf 14832803989)) (node (lf 3350935) (lf 7305649331493499338784) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 1143997876692402200) (lf 1302663) (lf 1302663)) (node (lf 1414197357163397146) (lf 8043735291414593568844) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (lf 3408193)) (node (node (lf 101715094462613) (lf 8043699245025388494892) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042021443) (lf 138001058430984) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427854647335) (lf 8191246156226359771144) (lf 65427854647335) (lf 65427854647335)) (lf 3391859)) (node (node (lf 6510092321) (lf 123158993305676) (lf 6510092321) (lf 6510092321)) (node (lf 981896882577490058) (lf 134702523662358) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 6051252713483388846100) (lf 2056371) (lf 2056371)) (lf 900814492802809900))) (node (node (node (lf 581639) (lf 139646433312779) (lf 581639) (lf 581639)) (node (lf 11611185293) (lf 8486421113790339317824) (lf 11611185293) (lf 11611185293)) (node (lf 1745097) (lf 1130514568553513002) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 891800692518862880) (lf 3162383) (lf 3162383))) (node (node (lf 1319057) (lf 868392) (lf 1319057) (lf 1319057)) (node (lf 17114341563) (lf 9371954907919625748556) (lf 17114341563) (lf 17114341563)) (node (lf 17114603743) (lf 5682272789415183171592) (lf 17114603743) (lf 17114603743)) (lf 3244363)) (node (node (lf 6789122479188201341064) (lf 9371972904725949218860) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111747289221) (lf 1130485979237498892) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 8191020978444014092300) (lf 2040037) (lf 2040037)) (lf 3441021)) (node (node (lf 2886000675) (lf 14630600794) (lf 2886000675) (lf 2886000675)) (node (lf 120960038027460) (lf 1130493676758532122) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800631) (lf 891813891221798932) (lf 8523800631) (lf 8523800631)) (lf 14630469643)))) (node (node (node (node (lf 548883) (lf 1008906381149601846) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 8412580088802280210486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523156041) (lf 1103489671583268896) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007707) (lf 7453250300183650320406) (lf 1007707) (lf 1007707))) (node (node (lf 614411) (lf 125354526933016) (lf 614411) (lf 614411)) (node (lf 837769598262853778) (lf 1116998268758081600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961290) (lf 134703328395332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 101166210727974) (lf 3522845) (lf 3522845))) (node (node (lf 117108257235077) (lf 1144050653250650152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581241) (lf 9371981940512506298464) (lf 1581241) (lf 1581241)) (node (lf 15101304993) (lf 720650712538939400) (lf 15101304993) (lf 15101304993)) (lf 3539291)) (node (node (lf 2214764557) (lf 119859250413626) (lf 2214764557) (lf 2214764557)) (node (lf 44535120453701) (lf 1103503963892465676) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 828752500785184780) (lf 61030076833871) (lf 61030076833871)) (lf 10200743943))) (node (node (node (lf 1597603) (lf 1008918476045942860) (lf 1597603) (lf 1597603)) (node (lf 126455045701766) (lf 7379562422871689527354) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728707) (lf 1103490771363348516) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 828752501724708890) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 253969) (lf 9371864807339775852568) (lf 253969) (lf 253969)) (node (lf 9076626847213796245654) (lf 8412697192288196706376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 138003608223824) (lf 6510321755) (lf 6510321755)) (node (lf 3260715) (lf 111063023091786) (lf 3260715) (lf 3260715))) (node (node (lf 10268893331) (lf 819749697295401004) (lf 10268893331) (lf 10268893331)) (node (lf 13624713411) (lf 1130485978969063432) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 765686708812726280) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457383)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1103492969312894996) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7305586274501646270484) (lf 679987) (lf 679987)) (lf 112159246352424))) (node (node (node (lf 13221568645) (lf 123154362876000) (lf 13221568645) (lf 13221568645)) (node (lf 102266125508746) (lf 1144016568390074426) (lf 102266125508746) (lf 102266125508746)) (node (lf 1728711) (lf 1103492970520854566) (lf 1728711) (lf 1728711)) (node (lf 3383707) (lf 7305658338692754096160) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 1026915279751708712) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 954875278302806092) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197329612) (lf 630578722004631560) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3547567)) (node (node (lf 10805780631) (lf 9150503889449974857772) (lf 10805780631) (lf 10805780631)) (node (lf 55531042086981) (lf 1130512367248523272) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 74774173319176) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 123708011454617) (lf 136353133035596) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388921869) (lf 1103490770423824406) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 7231844334202947633172) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12214951990))) (node (node (node (lf 1630343) (lf 864774695634141208) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 8265096213702441074752) (lf 3154468903) (lf 3154468903)) (node (lf 2040033) (lf 134701583810602) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 981886979388424232) (lf 1812127763) (lf 1812127763)) (node (lf 12550856863) (lf 9371981929517390020684) (lf 12550856863) (lf 12550856863)) (node (lf 14967070927) (lf 828744803935240200) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 6107127827) (lf 102266795671606) (lf 6107127827) (lf 6107127827)) (node (lf 7822338331541218279556) (lf 1103469879031496716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136354878750920) (lf 6051225687487578062860) (lf 136354878750920) (lf 136354878750920)) (lf 3359103)) (node (node (lf 15235063971) (lf 126458870415456) (lf 15235063971) (lf 15235063971)) (node (lf 120960037978252) (lf 134702523695130) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130743) (lf 7453367392674450538516) (lf 16712130743) (lf 16712130743)) (lf 15301927012)))) (node (node (node (node (lf 1138821) (lf 900822189384204346) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 8265042165009354391606) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553310987325458780586000) (lf 1130514567882424352) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 999900282413105174) (lf 2056379) (lf 2056379))) (node (node (lf 1663115) (lf 139648178307096) (lf 1663115) (lf 1663115)) (node (lf 1396180759362289702) (lf 8265060189303468556360) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610379350219) (lf 1130514570432561222) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 8191246172719034187814) (lf 3195173) (lf 3195173))) (node (node (lf 954846693886673028) (lf 109962706092076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115557171361) (lf 1117018059967381604) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 828752500516749320) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 1279072873453092876) (lf 12483117114) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1477224663142137864) (lf 1103464382010146836) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13503516619794991923246) (lf 7305658327697637818380) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918817895927611416))) (node (node (node (lf 1409359877) (lf 1117004867103031372) (lf 1409359877) (lf 1409359877)) (node (lf 162730472685604) (lf 8265042167208377647162) (lf 162730472685604) (lf 162730472685604)) (node (lf 1744981) (lf 134701180911652) (lf 1744981) (lf 1744981)) (node (lf 140204511772894) (lf 7453250302382673575962) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 647215) (lf 8412724187497681911832) (lf 647215) (lf 647215)) (node (lf 1116998273120780440) (lf 1008916274808094792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321749) (lf 138003608354910) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 999906875724660804) (lf 3359031) (lf 3359031))) (node (node (lf 6715326495144419672198) (lf 7527136367765052981292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161600707) (lf 1130491476527284232) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 101164197216264) (lf 15369789605) (lf 15369789605)) (lf 3457387)) (node (node (lf 14966579351) (lf 123158724870216) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 1130488178931875862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 6051225691885624573972) (lf 2007251) (lf 2007251)) (lf 125353386082344))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8412616123096857378880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1826967) (lf 1103503965637296166) (lf 1826967) (lf 1826967)) (node (lf 3260681) (lf 891813892027105312) (lf 3260681) (lf 3260681))) (node (node (lf 2214731785) (lf 12885426216) (lf 2214731785) (lf 2214731785)) (node (lf 102816351084699) (lf 8486484170782192386124) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 6124985639985762959368) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)) (node (node (lf 101715631349909) (lf 954857686116761644) (lf 101715631349909) (lf 101715631349909)) (node (lf 112713432342723) (lf 137997836746760) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 6051198665889813790732) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 1008911880453079192) (lf 125358553464916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 59928820162573) (lf 137998776270870) (lf 59928820162573) (lf 59928820162573)) (node (lf 2040053) (lf 7305649324896429572116) (lf 2040053) (lf 2040053)) (lf 12885426183))) (node (node (node (lf 79790579942186610048679940) (lf 7527046284777389129752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581229) (lf 8265123235300205346880) (lf 1581229) (lf 1581229)) (node (lf 2039961) (lf 138001998348358) (lf 2039961) (lf 2039961)) (node (lf 3227927) (lf 909828290805055524) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 981896874993221672) (lf 14161191059) (lf 14161191059)) (node (lf 105565600006302) (lf 1008922871877861460) (lf 105565600006302) (lf 105565600006302)) (node (lf 17114587343) (lf 675614718278418440) (lf 17114587343) (lf 17114587343)) (lf 3244369)) (node (node (lf 85232590957989897410068490) (lf 116560447045686) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 1103473177566429196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930564976683) (lf 7231817308207136849932) (lf 59930564976683) (lf 59930564976683)) (lf 3473791)) (node (node (lf 12013887651) (lf 126459138850916) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1130514567479771162) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 8191246162823429537812) (lf 2023655) (lf 2023655)) (lf 1106026))))) (node (node (node (node (node (lf 155653) (lf 16644137080) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 136354877866086) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 1103473178908606496) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 7305604289999667413014) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 900799099506311300) (lf 102264782405656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959873587) (lf 8412724209487914467392) (lf 3959873587) (lf 3959873587)) (node (lf 16711852185) (lf 134705074077790) (lf 16711852185) (lf 16711852185)) (node (lf 3522841) (lf 8191246171619522560036) (lf 3522841) (lf 3522841))) (node (node (lf 14161240211) (lf 1008926169741606952) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 9371954915616207143002) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 7305604282303086018568) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 981886983952621706) (lf 12214681654) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12027736546106405347334) (lf 1103489670241091596) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742821) (lf 6125039685380314759180) (lf 7315742821) (lf 7315742821)) (lf 102263909990407))) (node (node (node (lf 1335431) (lf 102263910383674) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 9150503894947532996662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 6125039693076896153626) (lf 2056381) (lf 2056381))) (node (node (lf 112711552835717) (lf 864774698452910104) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639143) (lf 8043735289215570313288) (lf 12416639143) (lf 12416639143)) (node (lf 120410684874907) (lf 138001997742150) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 891820490707484740) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 125355869110316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 1103458883646619656) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (node (lf 13490512009) (lf 1103473178103300116) (lf 13490512009) (lf 13490512009)) (node (lf 1007735) (lf 891813890684928012) (lf 1007735) (lf 1007735)) (lf 1035911486239457304))) (node (node (node (lf 4630618117) (lf 1008926172627337306) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 9150503897146556252218) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916741) (lf 1130496976098770982) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 882790194729222170) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 9150611964845915668504) (lf 1695889) (lf 1695889)) (node (lf 32439015923739) (lf 1035937872572366920) (lf 32439015923739) (lf 32439015923739)) (node (lf 761933) (lf 6124949611188743929864) (lf 761933) (lf 761933)) (lf 3522875)) (node (node (lf 18143619751945) (lf 8265042159511796252716) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1103475376321282056) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 8191237149027105013768) (lf 56631493189671) (lf 56631493189671)) (lf 3342703)) (node (node (lf 6509830169) (lf 139651399532616) (lf 6509830169) (lf 6509830169)) (node (lf 8043708269824413548682) (lf 1103473178237517846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603)) (lf 11543863340))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 11611234445) (lf 8043699256020504772672) (lf 11611234445) (lf 11611234445)) (node (lf 14966907031) (lf 138001058709546) (lf 14966907031) (lf 14966907031)) (node (lf 3244301) (lf 7453367399271520305184) (lf 3244301) (lf 3244301))) (node (node (lf 1187981) (lf 15033172008) (lf 1187981) (lf 1187981)) (node (lf 105565801365676) (lf 8486511192379956658252) (lf 105565801365676) (lf 105565801365676)) (node (lf 140202833862875) (lf 666607517010395144) (lf 140202833862875) (lf 140202833862875)) (lf 3457353)) (node (node (lf 10805780617) (lf 9150593961442522431532) (lf 10805780617) (lf 10805780617)) (node (lf 112713432342661) (lf 1103463281961631756) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040039) (lf 7305577262904345001996) (lf 2040039) (lf 2040039)) (lf 3375485)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 1103469879971020826) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7305676346494193844244) (lf 8121147495) (lf 8121147495)) (lf 14228185172)))) (node (node (node (node (lf 286731) (lf 918834388870463542) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 139654620758136) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 134702523744288) (lf 14966972619) (lf 14966972619)) (node (lf 2056315) (lf 828752501456273430) (lf 2056315) (lf 2056315))) (node (node (lf 106507) (lf 116558433779736) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 8486529200181396406336) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 1103490773510832196) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440925) (lf 909828290939273254) (lf 3440925) (lf 3440925))) (node (node (lf 5704458261) (lf 1117015860944044072) (lf 5704458261) (lf 5704458261)) (node (lf 12953559225) (lf 1144034160576118874) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401323032608) (lf 7231844327605877866504) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391835)) (node (node (lf 2214813709) (lf 109963645616186) (lf 2214813709) (lf 2214813709)) (node (lf 15503843527) (lf 1130514566540247052) (lf 15503843527) (lf 15503843527)) (node (lf 7315693613) (lf 7305631306099873546252) (lf 7315693613) (lf 7315693613)) (lf 123154362793995))) (node (node (node (lf 1597579) (lf 1117002667811340360) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9150593966940080570422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 138001058660388) (lf 14698586323) (lf 14698586323)) (node (lf 137455329837244) (lf 7305631313796454940698) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 918828891648401546) (lf 9371846792941266337816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388631) (lf 954873079279550536) (lf 12282388631) (lf 12282388631)) (node (lf 9224362949183415074970) (lf 134703731294282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 108863999836230) (lf 3162411) (lf 3162411))) (node (node (lf 10256632915856606773254) (lf 139649520484396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570650179) (lf 666607519896076296) (lf 5570650179) (lf 5570650179)) (node (lf 59930162274341) (lf 7231889363602151653384) (lf 59930162274341) (lf 59930162274341)) (lf 3457381)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (node (lf 1646729) (lf 138001058529300) (lf 1646729) (lf 1646729)) (node (lf 1007715) (lf 882782498147827724) (lf 1007715) (lf 1007715)) (lf 100064618266664))) (node (node (node (lf 9463472261) (lf 1026943869403299936) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 9371954898024021098554) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295802005) (lf 138001058676774) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 738678305187987488) (lf 3449251) (lf 3449251))) (node (node (lf 1695879) (lf 11543085096) (lf 1695879) (lf 1695879)) (node (lf 11585104749883086422042) (lf 8265096220299510841420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 7305541231908302716936) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 10268893333) (lf 8265060173910305767468) (lf 10268893333) (lf 10268893333)) (node (lf 46734412161093) (lf 1103489669972656136) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 891787500392595464) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424627)) (node (node (lf 53330676293657) (lf 125358016593996) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982089117834) (lf 138001058545686) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795)) (lf 981879286095626284))) (node (node (node (lf 1122439) (lf 139647305891946) (lf 1122439) (lf 1122439)) (node (lf 12684992653) (lf 918839884214009920) (lf 12684992653) (lf 12684992653)) (node (lf 2040021) (lf 134701583564842) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 8191246169420499304480) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 16643981352) (lf 1204243) (lf 1204243)) (node (lf 12953510047) (lf 1026932872340865100) (lf 12953510047) (lf 12953510047)) (node (lf 15101321375) (lf 5903633718300100444168) (lf 15101321375) (lf 15101321375)) (lf 3293515)) (node (node (lf 1269787) (lf 1116987273641803820) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 1103466580496564236) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876169) (lf 666609718046916620) (lf 1876169) (lf 1876169)) (lf 3473789)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 1130494776270176282) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798647) (lf 101165002522644) (lf 7986798647) (lf 7986798647)) (lf 14630871130)))) (node (node (node (node (lf 548899) (lf 1008906381418037302) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 7527172402059630149686) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412361) (lf 1103490771094913056) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007675) (lf 882806692101259286) (lf 1007675) (lf 1007675))) (node (node (lf 1155211) (lf 126454038577176) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 9372062987713613070400) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 107760394567748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178785) (lf 7305793449980110340134) (lf 3178785) (lf 3178785))) (node (node (lf 83572884127876) (lf 100067101294636) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953526433) (lf 1117015860944126048) (lf 12953526433) (lf 12953526433)) (node (lf 123709958095008) (lf 8191075019440519381000) (lf 123709958095008) (lf 123709958095008)) (lf 3162463)) (node (node (lf 6241394709) (lf 123157785346106) (lf 6241394709) (lf 6241394709)) (node (lf 40136939708425) (lf 1130525561656688652) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 7305649320498383061004) (lf 61030076833839) (lf 61030076833839)) (lf 10201653272))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938015243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7527172404258653405242) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728659) (lf 1130512369127571492) (lf 1728659) (lf 1728659)) (node (lf 1720444884832141422) (lf 828753601236353050) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 385035) (lf 9371900836136794882072) (lf 385035) (lf 385035)) (node (lf 106115288719513) (lf 981894677043822664) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869909) (lf 16442572880) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 122058139484240) (lf 3309867) (lf 3309867))) (node (node (lf 12282175639) (lf 8043618180232095678508) (lf 12282175639) (lf 12282175639)) (node (lf 14161584323) (lf 1103466580228128776) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 882806691161735176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 1302683) (lf 112163608428616) (lf 1302683) (lf 1302683)) (node (lf 99739700883462732043010058) (lf 1130514567077117972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 675621313334919188) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116557292929064))) (node (node (node (lf 10000375941) (lf 123152416636939) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 9372062984415078187066) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728663) (lf 1130514568285077542) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 747685504442744864) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 1116987273641295912) (lf 1140957193) (lf 1140957193)) (node (lf 12550824107) (lf 9150539935839179931724) (lf 12550824107) (lf 12550824107)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 101715094462601) (lf 9371864818334892130348) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 1103492968507588616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 5534689831825006821388) (lf 16577781959) (lf 16577781959)) (lf 3408249)) (node (node (lf 123708011454609) (lf 139651667968076) (lf 123708011454609) (lf 123708011454609)) (node (lf 59928551710789) (lf 1130512368188047382) (lf 59928551710789) (lf 59928551710789)) (node (lf 991349) (lf 7305631310497920057364) (lf 991349) (lf 991349)) (lf 12483354682))) (node (node (node (lf 1122313) (lf 1008889885857480728) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 8486457142587358347328) (lf 7449468971) (lf 7449468971)) (node (lf 1843353) (lf 138000118693930) (lf 1843353) (lf 1843353)) (node (lf 3326223) (lf 747687703466000420) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 1008911876090232872) (lf 10134659219) (lf 10134659219)) (node (lf 17114292407) (lf 1117004865827848268) (lf 17114292407) (lf 17114292407)) (node (lf 17114587355) (lf 7231799291609604079624) (lf 17114587355) (lf 17114587355)) (lf 3490125)) (node (node (lf 6107389979) (lf 105565330604086) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 1130491476795719692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030211084363) (lf 6125012663782550487052) (lf 61030211084363) (lf 61030211084363)) (lf 3383707)) (node (node (lf 11476983971) (lf 15033253984) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 138001058578458) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 882786896194338836) (lf 17114783975) (lf 17114783975)) (lf 15301640203)))) (node (node (node (node (lf 1204357) (lf 918836587893719098) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 8412616117599299239990) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396576851988690042896) (lf 134700912476192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007725) (lf 7305793441184017317910) (lf 1007725) (lf 1007725))) (node (node (lf 1155085) (lf 7379517368183718068248) (lf 1155085) (lf 1155085)) (node (lf 1396180759362289686) (lf 8412634141893413404744) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 121510733373595) (lf 134703462613062) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 101166478917674) (lf 3162407) (lf 3162407))) (node (node (lf 116558232961156) (lf 112161729380396) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559201) (lf 1144039658134257764) (lf 12953559201) (lf 12953559201)) (node (lf 7181492323) (lf 7231862342004387381256) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 1130485979774369812) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 747674509326467084) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954846692946640920))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 8412616119798322495546) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12544308438262509879364) (lf 1103503965503078436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3162371) (lf 891813891624452122) (lf 3162371) (lf 3162371))) (node (node (lf 81605370723245044590002182) (lf 8486511163792654336024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136351858475160) (lf 9371954905720602493000) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321741) (lf 5460866824533992112136) (lf 6510321741) (lf 6510321741)) (node (lf 3408183) (lf 909835983762571334) (lf 3408183) (lf 3408183))) (node (node (lf 1253401) (lf 7822284272944942678060) (lf 1253401) (lf 1253401)) (node (lf 15235342531) (lf 1103472077786349576) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 999900281473581064) (lf 125909316706469) (lf 125909316706469)) (lf 3162479)) (node (node (lf 1826975) (lf 125357748158536) (lf 1826975) (lf 1826975)) (node (lf 113813212455107) (lf 1103469879702585366) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 6125012668180596998164) (lf 2007219) (lf 2007219)) (lf 126452897726504))) (node (node (node (lf 13221666949) (lf 1144037459715145824) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 8486403099391829803072) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023623) (lf 1130525563401519142) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 909828290536620064) (lf 3293449) (lf 3293449))) (node (node (lf 5435957257) (lf 13422362664) (lf 5435957257) (lf 5435957257)) (node (lf 9224218816401005428890) (lf 981896876067078220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 828743704423596040) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 10805780629) (lf 8265123224305089069100) (lf 10805780629) (lf 10805780629)) (node (lf 117111747289283) (lf 1103503963624030216) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295)) (lf 3506553)) (node (node (lf 1008911880453079184) (lf 126458065109076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114947140) (lf 1130525562327777302) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007269) (lf 738671708118220820) (lf 2007269) (lf 2007269)) (lf 12885426187))) (node (node (node (lf 79791760533807327459983364) (lf 8264916047727113371672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417361) (lf 8412697187890150195264) (lf 1417361) (lf 1417361)) (node (lf 15101239497) (lf 134703731900490) (lf 15101239497) (lf 15101239497)) (node (lf 3277079) (lf 101166076264484) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1026932871938015272) (lf 10403111059) (lf 10403111059)) (node (lf 139650863153334) (lf 1117009263874359380) (lf 139650863153334) (lf 139650863153334)) (node (lf 17114587295) (lf 5903651732698609958920) (lf 17114587295) (lf 17114587295)) (lf 3342673)) (node (node (lf 120409073901723) (lf 119858981978166) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 1130494775330652172) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)) (node (node (lf 15235113123) (lf 15301689444) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1130525562596212762) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 891794097462362132) (lf 16577781943) (lf 16577781943)) (lf 868363))))) (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 139653412798566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449731143) (lf 1130494776672829472) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 828750302432985110) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 900803497552822404) (lf 105563317338136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959840803) (lf 1008911876761583680) (lf 3959840803) (lf 3959840803)) (node (lf 16711950489) (lf 138003608961118) (lf 16711950489) (lf 16711950489)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 119853881704488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2621505) (lf 1035947768177016922) (lf 2621505) (lf 2621505)) (node (lf 53332555735073) (lf 8191047997842755108872) (lf 53332555735073) (lf 53332555735073)) (lf 3490133)) (node (node (lf 981886983751221386) (lf 136351656640566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736546106338197510) (lf 1103490769752735756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 6272613637970259607564) (lf 7315742797) (lf 7315742797)) (lf 112159246352395))) (node (node (node (lf 1597575) (lf 918844284475113544) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 954863183674900534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1103475378200330276) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 6272613645666841002010) (lf 2007261) (lf 2007261))) (node (node (lf 774698310208405636) (lf 9150449835259330035736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416639127) (lf 8265096218100487585864) (lf 12416639127) (lf 12416639127)) (node (lf 9224371956933029675210) (lf 134703731048522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326247) (lf 909834889216999492) (lf 3326247) (lf 3326247))) (node (node (lf 10256524826167014998022) (lf 126455380754476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 1130480481410842632) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7453232278088559411208) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 6375596059) (lf 119859653066816) (lf 6375596059) (lf 6375596059)) (node (lf 1646789) (lf 1130496974890811412) (lf 1646789) (lf 1646789)) (node (lf 974947) (lf 909828289194442764) (lf 974947) (lf 974947)) (lf 83571944275992))) (node (node (node (lf 2483200005) (lf 1026940568519524363) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 9371864826031473524794) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916693) (lf 101166210785318) (lf 14295916693) (lf 14295916693)) (node (lf 3260675) (lf 891797393983979546) (lf 3260675) (lf 3260675))) (node (node (lf 1302667) (lf 9371981900930087698456) (lf 1302667) (lf 1302667)) (node (lf 1414197357163462698) (lf 9371981927318366765128) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 15101305051) (lf 6272523563778688778248) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 900814490588217388) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 42336097181763) (lf 1130496974085505032) (lf 42336097181763) (lf 42336097181763)) (node (lf 65428391780423) (lf 882780301137838088) (lf 65428391780423) (lf 65428391780423)) (lf 3482023)) (node (node (lf 4362346513) (lf 116561923440716) (lf 4362346513) (lf 4362346513)) (node (lf 927853687049044106) (lf 1130494776001740822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 7453178241490100633620) (lf 2056419) (lf 2056419)) (lf 819749699509993516))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 8265060184905422045248) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568218308758) (lf 1103489672254357546) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293453) (lf 882793493264105504) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 15301640232) (lf 10805715081) (lf 10805715081)) (node (lf 12953542839) (lf 1008918473831350348) (lf 12953542839) (lf 12953542839)) (node (lf 123710025195679) (lf 8191020976244990836744) (lf 123710025195679) (lf 123710025195679)) (lf 3490121)) (node (node (lf 12416458905) (lf 1026915280154820652) (lf 12416458905) (lf 12416458905)) (node (lf 125908377215173) (lf 1130484879725854732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892553) (lf 7453151215494289850380) (lf 1892553) (lf 1892553)) (lf 3391869)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 1130491477735243802) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 7453250299084138692628) (lf 8121147447) (lf 8121147447)) (lf 14227767307)))) (node (node (node (node (lf 548875) (lf 954863185889493046) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 7379535399074901999670) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 101165808181280) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 828753600967917590) (lf 1040507) (lf 1040507))) (node (node (lf 221195) (lf 119856968712216) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 1103492972534120516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473693) (lf 101166210482214) (lf 3473693) (lf 3473693))) (node (node (lf 5704425477) (lf 1035953265466703912) (lf 5704425477) (lf 5704425477)) (node (lf 1581245) (lf 9150612004428334268512) (lf 1581245) (lf 1581245)) (node (lf 15101321437) (lf 7305631303900850290696) (lf 15101321437) (lf 15101321437)) (lf 3440987)) (node (node (lf 6241394715) (lf 112162668904506) (lf 6241394715) (lf 6241394715)) (node (lf 8486430125394151096454) (lf 134699570298892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 7453205258689818394636) (lf 7315497005) (lf 7315497005)) (lf 126452897726475))) (node (node (node (lf 1335443) (lf 954875280517398604) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1026920777712959542) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 1103489671851704356) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 7453205266386399789082) (lf 2089087) (lf 2089087))) (node (node (lf 918828891447050372) (lf 8412634115505134338072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282290327) (lf 9150539933640156676168) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956382669815962) (lf 138002266177610) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 999907981276201030) (lf 3195179) (lf 3195179))) (node (node (lf 87421443301523) (lf 8264961094718503436332) (lf 87421443301523) (lf 87421443301523)) (node (lf 6644392003) (lf 1130484879457419272) (lf 6644392003) (lf 6644392003)) (node (lf 13134604257418382426180) (lf 7305676339897124077576) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506533)) (node (node (lf 1319071) (lf 12885770304) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 1103489670777962516) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 891789697402585100) (lf 811091) (lf 811091)) (lf 102263909990440))) (node (node (node (lf 10000343173) (lf 1026943867054456843) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1035930175990972474) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002017000365523092) (lf 1103489671985922086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 8191093047033168429088) (lf 3514795) (lf 3514795))) (node (node (lf 1695903) (lf 918828887084204072) (lf 1695903) (lf 1695903)) (node (lf 12685107379) (lf 8412670172889455689804) (lf 12685107379) (lf 12685107379)) (node (lf 15101305037) (lf 7453115184498247565320) (lf 15101305037) (lf 15101305037)) (lf 3506497)) (node (node (lf 88520954929289) (lf 8412634126500250615852) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505183301) (lf 1130511267736879112) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 909801896888844296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473779)) (node (node (lf 87046201075363972919787536) (lf 126457528238156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 1103489670912180246) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 6272613642368306118676) (lf 1859763) (lf 1859763)) (lf 1026915279751708683))) (node (node (node (lf 1237127) (lf 1144050654123114616) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 9150503900445091135552) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745049) (lf 138000118448170) (lf 1745049) (lf 1745049)) (node (lf 3244303) (lf 909815091028377632) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 17046683688) (lf 1543675923) (lf 1543675923)) (node (lf 17114341559) (lf 9150611993433217990732) (lf 17114341559) (lf 17114341559)) (node (lf 140202833862863) (lf 6051207670890045292552) (lf 140202833862863) (lf 140202833862863)) (lf 3342667)) (node (node (lf 6107160603) (lf 1144008871808679980) (lf 6107160603) (lf 6107160603)) (node (lf 125908377182341) (lf 1130488178260787212) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711983305) (lf 5682272791614206427148) (lf 16711983305) (lf 16711983305)) (lf 3506557)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027404) (lf 765696606900404250) (lf 120960038027404) (lf 120960038027404)) (node (lf 17114800375) (lf 999900282278887444) (lf 17114800375) (lf 17114800375)) (lf 15033491552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920777309929483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 7822320307239519846454) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 1130512368859136032) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089211) (lf 891813891356016662) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 10201415704) (lf 1269899) (lf 1269899)) (node (lf 30239992635415) (lf 7822338331533634011208) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1103503967650562116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244321) (lf 882796791798988838) (lf 3244321) (lf 3244321))) (node (node (lf 954846693886673028) (lf 102266124582956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581217) (lf 1144037459111002208) (lf 1581217) (lf 1581217)) (node (lf 1859683) (lf 720650714552205320) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 1279072873855795220) (lf 125356808634426) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 44535120453641) (lf 134699570544652) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 738667310071709708) (lf 69826438291535) (lf 69826438291535)) (lf 10201686040))) (node (node (node (lf 1089541) (lf 112159515033676) (lf 1089541) (lf 1089541)) (node (lf 126456052375686) (lf 7822320309438543102010) (lf 126456052375686) (lf 126456052375686)) (node (lf 14698569923) (lf 1103492970386636836) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884832141406) (lf 7305658335394219212826) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 385055) (lf 981868288764755992) (lf 385055) (lf 385055)) (node (lf 105565532897432) (lf 9150566955237920948296) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241869901) (lf 16845226064) (lf 6241869901) (lf 6241869901)) (node (lf 3326251) (lf 12348932176) (lf 3326251) (lf 3326251))) (node (node (lf 12282159251) (lf 8264979109117012951084) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 1130488177992351752) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382180388) (lf 891813890416492552) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391851)) (node (node (lf 14966579355) (lf 116561655005256) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 134700107169812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 8191029990041315360788) (lf 2023669) (lf 2023669)) (lf 116553870016523))) (node (node (node (lf 11074117765) (lf 123154631311456) (lf 11074117765) (lf 11074117765)) (node (lf 102266058326154) (lf 7527172407557188288576) (lf 102266058326154) (lf 102266058326154)) (node (lf 1827015) (lf 134701315129382) (lf 1827015) (lf 1827015)) (node (lf 3211529) (lf 7305676353091263610912) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 12214255656) (lf 2214731789) (lf 2214731789)) (node (lf 12550824091) (lf 9371900864724097204300) (lf 12550824091) (lf 12550824091)) (node (lf 69825498701915) (lf 5682263782215928414216) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 10268893321) (lf 8265096202707324796972) (lf 10268893321) (lf 10268893321)) (node (lf 97926681079912863791333380) (lf 1130514566271811592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 5682263784414951669772) (lf 16577781927) (lf 16577781927)) (lf 3424633)) (node (node (lf 864779649745617040) (lf 119860995244116) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 42336231399437) (lf 1130514567211335702) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 7453205263087864905748) (lf 958565) (lf 958565)) (lf 12482723851))) (node (node (node (lf 40134926016521) (lf 94568200896536) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 954868681233039424) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 134703329247300) (lf 2040009) (lf 2040009)) (node (lf 3162391) (lf 828755800930730020) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 1116998268757737512) (lf 10403094675) (lf 10403094675)) (node (lf 17114292383) (lf 1144026463994724428) (lf 17114292383) (lf 17114292383)) (node (lf 14967070879) (lf 7305586267904576503816) (lf 14967070879) (lf 14967070879)) (lf 3178833)) (node (node (lf 50029859659795) (lf 109963377180726) (lf 50029859659795) (lf 50029859659795)) (node (lf 8412670170696942895236) (lf 1103472078054785036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 6272586616372495335436) (lf 61030211084331) (lf 61030211084331)) (lf 3408255)) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1103490770692259866) (lf 5436465227) (lf 5436465227)) (node (lf 2089207) (lf 7453376399873705295892) (lf 2089207) (lf 2089207)) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 1026922976333217803) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 8486403093894271664182) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502292496) (lf 137999447359520) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 893021) (lf 882787995705966614) (lf 893021) (lf 893021))) (node (node (lf 5167751181) (lf 7379535382582227583000) (lf 5167751181) (lf 5167751181)) (node (lf 12416639155) (lf 918844282260521032) (lf 12416639155) (lf 12416639155)) (node (lf 122610245066955) (lf 138001997496390) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 116558434312324) (lf 116559775957036) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953526433) (lf 1144040757645885542) (lf 12953526433) (lf 12953526433)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (node (lf 13490512069) (lf 1130488178797658132) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 828755799320117260) (lf 974965) (lf 974965)) (lf 981868290710913048))) (node (node (node (lf 4630585349) (lf 1026937269984591883) (lf 4630585349) (lf 4630585349)) (node (lf 162730472669192) (lf 900822187169611834) (lf 162730472669192) (lf 162730472669192)) (node (lf 12544308438262509879316) (lf 134701181157412) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3187075) (lf 909828290133966874) (lf 3187075) (lf 3187075))) (node (node (lf 1187979) (lf 1008889886529028120) (lf 1187979) (lf 1187979)) (node (lf 1116998273120780440) (lf 8486529204579442917448) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794717) (lf 5534653800828964536328) (lf 794717) (lf 794717)) (node (lf 3522871) (lf 999907975236288582) (lf 3522871) (lf 3522871))) (node (node (lf 18143619768341) (lf 8265006130714777223212) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 1130493675550572552) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 101164197462024) (lf 15369543845) (lf 15369543845)) (lf 3244399)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1130491477466808342) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 6272586620770541846548) (lf 2056439) (lf 2056439)) (lf 9329000488))) (node (node (node (lf 13221798021) (lf 1144037459110920203) (lf 13221798021) (lf 13221798021)) (node (lf 1351139264859291684) (lf 9150485886046581620800) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1630359) (lf 134701315375142) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 101165807829024) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 13690830888) (lf 5436088337) (lf 5436088337)) (node (lf 12953559227) (lf 9150566957436944203852) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393756454942) (lf 7231790284410349322248) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743)) (node (node (lf 101715094446217) (lf 981879283881033772) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311491) (lf 1130525561388253192) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 6272559594774731063308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321)) (node (node (lf 8265006124671624741008) (lf 14227947604) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 100344827939107644646129676) (lf 134700241633302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007253) (lf 828753600833699860) (lf 2007253) (lf 2007253)) (lf 12886040640))) (node (node (node (lf 79791760605864921497911300) (lf 8412490000317058220056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581201) (lf 981890278997311552) (lf 1581201) (lf 1581201)) (node (lf 16711950549) (lf 138002266783818) (lf 16711950549) (lf 16711950549)) (node (lf 3293463) (lf 101166076510244) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 1117004865827602472) (lf 12013723795) (lf 12013723795)) (node (lf 139650863153310) (lf 8486511200076538052698) (lf 139650863153310) (lf 139650863153310)) (node (lf 9371954918371161129118) (lf 6125012661583527231496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375445)) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (node (lf 56629748359235) (lf 1130496974353940492) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 137999044952090) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 909808493958610964) (lf 2023607) (lf 2023607)) (lf 1138794))))) (node (node (node (node (node (lf 548869) (lf 17046683659) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 16643981418) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 1103475377931894816) (lf 7449862223) (lf 7449862223)) (node (lf 25233924212) (lf 7305631311597431685142) (lf 25233924212) (lf 25233924212))) (node (node (lf 900803498022609030) (lf 109961363914776) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550856883) (lf 9150593972437638709312) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867118911640) (lf 16443179118) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3277083) (lf 882806693175001126) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 1117012562409111592) (lf 1220629) (lf 1220629)) (node (lf 21475368992) (lf 9150621008329054142554) (lf 21475368992) (lf 21475368992)) (node (lf 1585320401457348688) (lf 6125039683181291503624) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539285)) (node (node (lf 8043618172539877081226) (lf 139650191573046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 113812943986883) (lf 1130512367516958732) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742765) (lf 828750301761896460) (lf 7315742765) (lf 7315742765)) (lf 116557292929035))) (node (node (node (lf 1204363) (lf 981894679258415176) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 981884781439172662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933395) (lf 1130496975964553252) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 828750302701420570) (lf 2007229) (lf 2007229))) (node (node (lf 918813498284261508) (lf 9371810764144247308312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107859607) (lf 8412670170690432434248) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 138002265931850) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 107764488208452) (lf 3457321) (lf 3457321))) (node (node (lf 10256632912558071889926) (lf 11543593004) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5570617411) (lf 666607519493423112) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 747672310303211528) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 6375596055) (lf 123158187999296) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 134702523645972) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 101164465651724) (lf 974931) (lf 974931)) (lf 1116976279532273688))) (node (node (node (lf 4630683653) (lf 1035947770123173978) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832804037) (lf 134702523793446) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 828752502127362080) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 1116976278525526040) (lf 1695883) (lf 1695883)) (node (lf 1414197357163462682) (lf 1117002666804592712) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14832853205) (lf 828739306377019400) (lf 14832853205) (lf 14832853205)) (lf 3375425)) (node (node (lf 84122774184073) (lf 7822338316140471222316) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505150531) (lf 134702523547656) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 6509830161) (lf 119860458373196) (lf 6509830161) (lf 6509830161)) (node (lf 981897982156300426) (lf 1130496975025029142) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 693635711844433940) (lf 2056403) (lf 2056403)) (lf 837764098019508268))) (node (node (node (lf 319495) (lf 136348770959466) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 8412634137495366893632) (lf 12684992677) (lf 12684992677)) (node (lf 1843413) (lf 1130512369530224682) (lf 1843413) (lf 1843413)) (node (lf 3326221) (lf 8191237162221244547104) (lf 3326221) (lf 3326221))) (node (node (lf 1187977) (lf 15435874344) (lf 1187977) (lf 1187977)) (node (lf 12953542815) (lf 9150593979034708475980) (lf 12953542815) (lf 12953542815)) (node (lf 15101321423) (lf 666607519023661064) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 12416393353) (lf 9150611975841031946284) (lf 12416393353) (lf 12416393353)) (node (lf 125908377247941) (lf 1103464381473275916) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999689) (lf 666609716033650700) (lf 16711999689) (lf 16711999689)) (lf 3416479)) (node (node (lf 3422855203) (lf 126458467762266) (lf 3422855203) (lf 3422855203)) (node (lf 121509793800333) (lf 1103472078994309146) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 882806691967041556) (lf 8523800679) (lf 8523800679)) (lf 14630838362)))) (node (node (node (node (lf 286739) (lf 981884783653765174) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 7379562420672666271798) (lf 125355869642914) (lf 125355869642914)) (node (lf 122059683872966) (lf 138001058627616) (lf 122059683872966) (lf 122059683872966)) (node (lf 1007723) (lf 7305658333195195957270) (lf 1007723) (lf 1007723))) (node (node (lf 352267) (lf 123155503644696) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 9371981922920320254016) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 107759991914564) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 999900283486847014) (lf 3490077) (lf 3490077))) (node (node (lf 117108257235091) (lf 136347495776296) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559201) (lf 9150621011627589025888) (lf 12953559201) (lf 12953559201)) (node (lf 15101321377) (lf 7453205256490795139080) (lf 15101321377) (lf 15101321377)) (lf 3490139)) (node (node (lf 1812111373) (lf 116560715481146) (lf 1812111373) (lf 1812111373)) (node (lf 1646665) (lf 137998105182220) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 720652911562194956) (lf 69826438324327) (lf 69826438324327)) (lf 83571943735320))) (node (node (node (lf 1597587) (lf 981896878281670732) (lf 1597587) (lf 1597587)) (node (lf 100066766635142) (lf 9371981917422762115126) (lf 100066766635142) (lf 100066766635142)) (node (lf 1794259) (lf 1130511269615927332) (lf 1794259) (lf 1794259)) (node (lf 69826975227999) (lf 720660608143589402) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 139275) (lf 9150503878454858579992) (lf 139275) (lf 139275)) (node (lf 16577388695) (lf 8265123239698251857992) (lf 16577388695) (lf 16577388695)) (node (lf 1810525) (lf 134705073340496) (lf 1810525) (lf 1810525)) (node (lf 3244331) (lf 108864000081990) (lf 3244331) (lf 3244331))) (node (node (lf 100615582834835) (lf 8412535047308448284716) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 1103464381204840456) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426148) (lf 7453250292487068925960) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539301)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (node (lf 50032947060803) (lf 1103490770289606676) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 828744804740546580) (lf 811059) (lf 811059)) (lf 109960223064104))) (node (node (node (lf 11074084997) (lf 1035951068658057312) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 9371981919621785370682) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 927828394321723526) (lf 981879282806915112) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12685107355) (lf 8486457149184428113996) (lf 12685107355) (lf 12685107355)) (node (lf 14832804045) (lf 630578719991365640) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 101715631349911) (lf 918828889097732140) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042054213) (lf 1103490769484300296) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 999873890375827464) (lf 15504007367) (lf 15504007367)) (lf 3252619)) (node (node (lf 123708011454623) (lf 13691076684) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388921925) (lf 1130511268676403222) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691)) (lf 1116987274916986924))) (node (node (node (lf 1368199) (lf 10200875032) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 8043735284817523802176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843401) (lf 1130525563669954602) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 999887085589217312) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 981884780365135912) (lf 1812111379) (lf 1812111379)) (node (lf 17114341535) (lf 9371972922318135263308) (lf 17114341535) (lf 17114341535)) (node (lf 140202833862815) (lf 6124994647185017716744) (lf 140202833862815) (lf 140202833862815)) (lf 3440973)) (node (node (lf 3959644179) (lf 9372062976718496792620) (lf 3959644179) (lf 3959644179)) (node (lf 8412670172896167502018) (lf 720652914045222924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040009) (lf 675616915288408076) (lf 2040009) (lf 2040009)) (lf 3539325)) (node (node (lf 12013838499) (lf 125359358771296) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 1130496975293464602) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040055) (lf 7305793440084505690132) (lf 2040055) (lf 2040055)) (lf 15033524320)))) (node (node (node (node (lf 1106053) (lf 100064887128118) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 8043681236124437119030) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750363153) (lf 1103492970118201376) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056411) (lf 101165136740374) (lf 2056411) (lf 2056411))) (node (node (lf 1400971) (lf 136349643374616) (lf 1400971) (lf 1400971)) (node (lf 65424633159703) (lf 8043699260418551283784) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584816600607743361050) (lf 134703328641092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277089) (lf 891803991053746214) (lf 3277089) (lf 3277089))) (node (node (lf 116558434312338) (lf 105564659515436) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953559225) (lf 9372063005305799114848) (lf 12953559225) (lf 12953559225)) (node (lf 6913040483) (lf 6125057697579801018376) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 1279072873855795212) (lf 126456320278586) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 44535120437257) (lf 137998105427980) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 828753600296828940) (lf 69826438291503) (lf 69826438291503)) (lf 900803497418096664))) (node (node (node (lf 872488965) (lf 1117004865827602439) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8043681238323460374586) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (node (lf 17114783967) (lf 828755800259641370) (lf 17114783967) (lf 17114783967))) (node (node (lf 647199) (lf 9150566928849641881624) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 8486511190180933402696) (lf 136352328261814) (lf 136352328261814)) (node (lf 761947) (lf 134705073471582) (lf 761947) (lf 761947)) (node (lf 3522861) (lf 909834882237677636) (lf 3522861) (lf 3522861))) (node (node (lf 12282224791) (lf 837764095804915756) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 1103469878763061256) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 909828288926007304) (lf 15369789637) (lf 15369789637)) (lf 3441003)) (node (node (lf 1302679) (lf 119860189937736) (lf 1302679) (lf 1302679)) (node (lf 99740291233317385855918090) (lf 1130525562193559572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 5903651739295679725588) (lf 2007267) (lf 2007267)) (lf 123154362794024))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8043681241621995257920) (lf 1417261) (lf 1417261)) (node (lf 2023647) (lf 137999850012710) (lf 2023647) (lf 2023647)) (node (lf 3227913) (lf 882806692772347936) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 12482723880) (lf 5435957261) (lf 5435957261)) (node (lf 12550758555) (lf 8265123241897275113548) (lf 12550758555) (lf 12550758555)) (node (lf 69825498701855) (lf 5903624711100845686792) (lf 69825498701855) (lf 69825498701855)) (lf 3162439)) (node (node (lf 12416393367) (lf 8412670155297269645356) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943860034904068) (lf 134699301863432) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15503777959) (lf 5903624713299868942348) (lf 15503777959) (lf 15503777959)) (lf 3449251)) (node (node (lf 1008894837821472912) (lf 123159530176596) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 134700241387542) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 720657309608706068) (lf 958549) (lf 958549)) (lf 12483387450))) (node (node (node (lf 40134926082057) (lf 7084324427007554584600) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953428113) (lf 9371900858127027437632) (lf 12953428113) (lf 12953428113)) (node (lf 1646745) (lf 134703463465030) (lf 1646745) (lf 1646745)) (node (lf 3211543) (lf 891813892295540772) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 1117002666804314152) (lf 12013707411) (lf 12013707411)) (node (lf 17114259615) (lf 9372062994310682837068) (lf 17114259615) (lf 17114259615)) (node (lf 140202699612367) (lf 675614716265152520) (lf 140202699612367) (lf 140202699612367)) (lf 3211601)) (node (node (lf 50031738740763) (lf 112162400469046) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 1130493675819008012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930565173291) (lf 828747003226963980) (lf 59930565173291) (lf 59930565173291)) (lf 3441023)) (node (node (lf 15235080355) (lf 139653010145376) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1130512368456482842) (lf 5436465223) (lf 5436465223)) (node (lf 17114783927) (lf 891794095449096212) (lf 17114783927) (lf 17114783927)) (lf 15435874315)))) (node (node (node (node (lf 1597573) (lf 1026922978950807610) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 9150485880549023481910) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502259728) (lf 1130525562998865952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1711434936395595868) (lf 8191246163922941165590) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81000834017446539126980612) (lf 7379562404179991855128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 9150503904843137646664) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 1130525565549002822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 891806190077001770) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 119858310889516) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1144050653250650218) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (node (lf 1646791) (lf 1130491477332590612) (lf 1646791) (lf 1646791)) (node (lf 958547) (lf 7453250294686092181516) (lf 958547) (lf 958547)) (lf 1008889888475185176))) (node (node (node (lf 1409392645) (lf 1035944471588290644) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8486421110491804434490) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 137999716040740) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 101165405175834) (lf 3195139) (lf 3195139))) (node (node (lf 1187975) (lf 9150593950447406153752) (lf 1187975) (lf 1187975)) (node (lf 136352328261784) (lf 1026930673317609544) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241820749) (lf 5682227753418909384712) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 13745439023113) (lf 864785693569187884) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1103473177297993736) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 7453367386077380771848) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 4362346527) (lf 13422641224) (lf 4362346527) (lf 4362346527)) (node (lf 120410282221763) (lf 1103472078725873686) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 828747003763834900) (lf 2023651) (lf 2023651)) (lf 136348502523944))) (node (node (node (lf 7231862348606289805445) (lf 125351439925259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 9371846814931498893376) (lf 11611234469) (lf 11611234469)) (node (lf 2023575) (lf 137999850258470) (lf 2023575) (lf 2023575)) (node (lf 3178765) (lf 999900283084193824) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 14227767336) (lf 9731940489) (lf 9731940489)) (node (lf 12685107373) (lf 9371927886321861476428) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932668928030) (lf 7305577260705321746440) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293511)) (node (node (lf 10268876937) (lf 8412724198492798189612) (lf 10268876937) (lf 10268876937)) (node (lf 125908377182403) (lf 134699302109192) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892581) (lf 828743704692031500) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 1008911880453030032) (lf 136353669906516) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100344827939109294114897932) (lf 137998776516630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023543) (lf 7305658332095684329492) (lf 2023543) (lf 2023543)) (lf 13422878792))) (node (node (node (lf 684626317392527492) (lf 9150359763266782461976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12886311056) (lf 9150566950839874437184) (lf 12886311056) (lf 12886311056)) (node (lf 15101239449) (lf 16443179088) (lf 15101239449) (lf 15101239449)) (node (lf 3326231) (lf 7305793448880598712356) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 1117009263874179112) (lf 14161207443) (lf 14161207443)) (node (lf 139650863120542) (lf 1008926170412744794) (lf 139650863120542) (lf 139650863120542)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 837756402512576650) (lf 125356540198966) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027628456416746422278) (lf 134702523580428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288167125515646877738) (lf 693631313797922828) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 83571943604235)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1103472079396962336) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 999880487445594132) (lf 2039929) (lf 2039929)) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p31187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186418882fa9feb3fd44c14ff78bc2180a385c7670e153fd67fa8ff9140e182c7fd8f331fee1dd27fdc61713d2135423889f29ff317a430585d30c061d4c7fbc7670d823fa27fac615141123262b18a00916b185c30a88c9116a135423888bc9fe73eb435747558eae1d527f8c67101753fbe2e985e10c0b181421284b30ea610f437fc7670dfd3fb61888bf29fd706cc18041878362061a7f4c283058d3f9e0708f9c8ee31dcc3b88f389fcb2fbc2bd8bf89f6701946378fb3034e04aa627c40307fe313a7f1c6150c3206dc15283009fc3037c3244f4781ea3d1a7acc0c1018a3d625cfcb9f1fc22d940c48b6c9fc306440c58b9c9fbf185430c830105660bf27eec06d036e0a9409c4fc79f8e2ee40ce8bbc9fb7066c604819d033e2fbc0c38bc69fb3048c07880ed17391656033866f0d4202ec2ca822a9faf091c05d8f8b0d591aae3af86aa9fab037c03f4fd3809e3c227e8c61718d23c1c6334fcf8e9e1a7a7e6c0f11f492e7e5b98b9f031e2f925d2c1891749195e3a786569f9701940924c4f98a63c1c6274fa580ca3e9235fc7730d7d3f2619883f09f8f067c0d18be49f8b186430a85c90b7a06b47bf82b106013b566298547193119863b086608ca316cc30f8ed50e8d18d632886349f87174c3288f389f7332742318cb09f531d843564fa39f521a7a7c1c0671f711a6e334875f0cbd19260498f828c8f1b8405d86490ce518f634d86a30c7a191c32986df1f45190e3218fc18cda02ea7dfc0bb0cd219b431e86430ca61b6c7d1cfa300f93ef63a786da9f77078412a4fb983d208927dbc547064a0e120c3c095030d3ed67838c9e9f6703ac0788f4717dd3ec603c800302453ebe026807e9f573eac05d4fa79f4e02ea7d6c74f0cf13eae33c8fa98e9e19b27d3c66f1df6048a7d2c0bb0cda190c33c812a9f47001c1c04fa1811a023c5f74f9f8b1e24927cec0931eb13e463af86749f07012c0524f7d80ca3df27b7c065007603640a08f5b80f202ec7ad86529ed301bc151822e8d0f1cfc3434c2f985e2cf41c98c3299132e5c6448f5f8c32185418882a305f52e5e7ce8c3f172e3e4462f8f5f046e2d84035804b0756020a7afcf691ebe3e246104f699f3a30fc62f81e300ce2e5c0498f911f06186430a826318e6023c1388f691ede0c0417e82930622088c34f874f1f0a19b406783f301753dbe7c18b9704c631cc138808f00ce186430a81bb197232b405d866d0c861a7c7ae82931edd3da67c48f6918413dbe7b782fa9f3b2e5c1348f829f370a4c17d4f719ee21a6a7ccc1a302453e5e31e867502493e563af869a9f2701ac03f4b97972e3e246108f9503663e4a7cac6190c2a3dbc17e46858ec21a127c9c18b17f93e467c186190c2a030413b82fc9f1f1d7c36b4f8d8c861b6c1bf4f8b8ec219aa7c4c1ad0c3218547c3c31505f93e0e7c18c889f0b17242de806d00de0ac47ab4f838c32185418882fd1f03030413f4f7f8c3218540d6831305f93df60788f7b817619b4321867902493d1e0d98f469ef301540524f778e7e1a827bac12300f23dce33a8f718ebe194a7b7c31119113db630c8f6b812e09427b4c0dd19693bb604c8eec9ecf191c3514f65809601fa7b1c7750e6b1d9c39a42178d4602ec3238670830f186430b8186841f083c00e82169ec3186430b8183812a060a7afc19b0c32185c0ce819f17fa2f7c04a81869ebb07a4111418781f6061a7adc75f0cd13d6602980a4995b185c20183ff1947328c7838cac9eaf186430a80c906013d5630c861501820c027a9c06f03d608ba042c06b01093d4622581189e9f17847a086329e9b007c018820c9e97179c7a4c6330ca31dc432887638ec6187a7a3c6190c2e3d1604a81868d7b033417e464f8c9e1af27a1c1f503ee17427a0c7710ca21d443004f2b897a3caa79fc13305613cf62f186009e7705cc0ca4f398bc23cb2791cf230d7d192e3aa864b0d960c12326c7210c9a3cde36683069e6b07c40194f338bd218d235cc7730d713cc637f87670e393cbe0e483069e5b183431a4f2b838614223a5c74b0b653ca634587018eae1c02340c64d0d013c9e37e87098ee61c22792c7091e471dcc3a84f2181d209fa78fc4931e3b16cc38687570e953c6678c85d09e3709f40674f19805a00bc2934f17899e0d9c1f44f158a0e3c4e3aa87570e3d3c4600d802f06e13c3e0f781ed1e053c367818f0b812e07b41274f0980d60eac0424edb866e3b6a783c09908120cdc1e54f05822600b410942db8c320b7c16d4f038c320b6a780c6151dff0b843154efd8dba3bee39f867a9df301c42048ef7871a153c2a985d09deb031c06580329de7175429a8ef18c3e1ca43ab876883e307bc0f885d09ddf02645ae8eed88160f2a775c60902ca121a774c4cd07d93b9e07281ab029a075a772c0e500d6058c1d380809dc7056c24347138ebe1c4a770c4cd07e1077e05f80c903b507660ef80c103b13b7e03580e701050ea603583a901053b763af86f49db7026420483c29db3187c18287650ece1b2276bc4b50c220ec42c284910c3e1c2476ac7730ec53b4e2e986030a5e3b463a987278ece1c9a767c5c70b723b36266862a9d97184425a83b1092d3b2625884929d8f1d44762c7730ee13b0e08181808c0f174c3034ec18ba617943024ebf8c260a0c1624239843e08e2300c5d30c01) (ReplayFast.packedGroup 6 0x185c5c58b931e0e2e7400880f114a22f525cecc0f036605647ec8fa10336018c05d866d0e9e19e45ce4b93920631e25c5c1591fb2318a339c673017509160d6824484932f6c2468bd4848b06ec0d981591fb23e8448186750336018c5d28c8904e602ec33587610d5a185c0b982450492327a122c173036605647ec8fa1120619d40cd8063174a06dc6448273017619b43a786790db619ac3b086ad0c2e12345c98f07183206240c58bb317163de41228f58972705c40cd8c15024a2f4a33ac617195a327c65c86748493307c7838189031632a45db8b930af63d6412b82489783185c6514ba59fa212346374903837606dc4814b9d824a2f2a122c257036605647ec8fa1048a09240f28c3f0af630ba5cdcba518110496031814102492a060ac8fd903662e747f28bfc94a315ec1dc490386f616f42e3846491f3140c76e46d38cae1be233dc0631f7d19d67838ca88c5f19a405d4159836e05622c8cfb51951085e2468a8082b316440d98bb903762f6c06280cd0c2e18640ac8bc704aa00c41e58bd5091a2f140f68bc1046e18847e28bbd17b2144c2818902831b085c11241598b222f7c2c88bc504e206ec5ed90310b2a06cc5dc808d1642066c03186170c16185430c815917aa12342bd8b0b149218bc1618fc5177a036405d866b0ec21ab43738247076e0ee42c6832b065a063432841598b2a06cc5dc808d0336033406280630c2e3c1c1e383cb17a60f34017801f063e0cc42a38bcf007a0e4c1c086d70db21b6c3af87610e9e1b4c31f866d06a6005405d843901de03645cd8bbd1796056408a4595818a18640f081e904aa2f1a2c8c11f0b2206ec33a859503663f145f288f914a219ea5f4c2791ed929461888c0e91f306cc5f280f1011a066c11b8c0f18023fe4149903504e230842038fa48d471d9c3a485b28cf703c42ca8591023e018c31086170c2a18647e282fb052619ec60c848d0d4609c4604902716e630741f683d111f11a8e03180f103363dd435187170cfa04aa33dc19b019a031430b8619079600c412a812b181219ec1388f771eb919d67e28c1e8b2b164408f8fc5180916462c8859505263fe462545958b2a16440dd8c5b03662fac0a080d90336018c80a86750ebe1a4c0e6850318ad1ac60b081128b231644149814101b206cc0cd80631ff22fcc0788a5118561ac45c04a518366407c5f94591836629445f983110b2129460cd814101b2018c80a867503161d7c2c8865317020c445284b8180c608dc01d807894a32e047bc8c2a8b2b185430c83031f361652358cf970ca51656181814101b206cc0cd80630b222fac04690150cf61cfc33785950176317c80c4595989e06ec62d45918366033406286210c2e309c2c88b9d0b2a2fa480e8bfd1f923f922cac14101b206cc0cd82370cb609d45fe459180c605040cd90150cf61cfc33a875f0ca6309c06c86b10b22196c03c827500763ec22c8c0d900c608dc2ca859104ea3ec22cac0c50c32078412a818b16f91646337808d033602ec35086170c2a18641158fb10b221654585817314a13ec6639901d187d1ac603181410336405433d873f0d62023406c80c103d209c413f8257048e06ec8174c27828203640cd80c100c63ec404690150cf61cfc33786a10d623eec11b902704fe3ffc12b8c2703d209c412380bb0456164461f4fbb828203640cd865b04e209d48138c729f63050406c81b303363ec432d8271204e2fba7d8c1b3046e402265cc4011971313e30b8c4e985f0334062806300e6185c61b8f07079630cc18f8331185e0dfa7d1c503083d3dd606286191eba088c7dd8c088cb7018c32d87170d46088c00780051ee9196e031865b0cfa3ec2656c407195908a67d182289803302480e8c00a06b036406d8c1c9f930f1c7e483caa067095c13f50318c2e0ffc2018bd51e0e2f4a817c27103d2023c33786a1017608ac2c88cad197140b630a86191fd53e2e00a80bb1f1618fa815c7170d6540760f6901ca05303cc7ee46e18d8a1b8262fd027188609cc62f50278126186413182508d371a6c05d50258cd602ea811c31d057d3b7605d841f1dba19a27ecc0971fb1401e8038308a043038c13f501f83163de45c0501d8c32025c12f82529ed307ac7b4501b82b20afa80cc18b16f52da60c58b68a02f195c331501581e2048a809c6150c3240460d982fca01f023c1224b9d916a06cc5ce4ff78ba63fda800c30513593f6630c9000973b3d8445a46c18ece1b0245acfd9173a22d4035804d01ce057c03f48b5966a3fb445a500d80b207ac5fdc27904192db637d86c50ccd22d645a80631fea0a4c30a86191f122f9417e8b6d01b2066c0db8bb9028201ec329875f0cea04a245acfd9173a23a430a861900ee0bf40dd8bfb17e6058445a82bea01701640894b6d806e00ec5b6900997d23ffe071826904fd3f667ff8bf302ca2fcc7fa8fd9054a3f1a7ecc10717e63fd47ff82b3173e3de45f480e302760a4c15182a517d62ee413f806703c63f6412b82630cf62fbc7d0873f04e21ac41234f798126038c1348f78a00f1d543654fff9ffe2fcc802c609057d3ffe7ff8b35200701ac07383ab010d40060f982549fff2fcc44a8143063a2f927fec89502162772301c6031ff7187c3a987670ec91a9e3a286a69f5f03040648fae8c0b174c3024ff58c323fd44cc4ff98c2a)) (q (ReplayFast.packedGroup 6 0x1a4e809902d0cf30c44158416d9ec218640ac861505fa05b47f6466d97be15ec5e34669817619b43a786db0489191e7c786528b2302ec481866884a3018c0488647171505b65f9816c8453016c7a8416d82b205b41f98229195a322420086170c2a32c46538b7709f908a61fb83fb07ea2f020b6c16d1fb2056430a86191f120c047af825105260ab4644808d00c6318c13980bb0cda1d3c33c8bcb202a05046074171864a29420b6c1590b9216f430a861905fa0c0418882b102da05c46448cad080a3ee20b8c3f702e216420bbc57b18c505b60b6861902b218540bb416d9f1228fc0b6819d147a115460a416d947e322430c81590c2a0bf41888c4b0c32056430a82fd062205b422a8c7882db08a40ac86150c320c0414982fd06063e24310851302da292a114c1590c2a186417e83111f12303a0b6c08d00c609d405d86690ebe1bd4349816d0c2e18542818b0315fe07342c7822900ee3e8a51fc1590c2a186417e83111f1228fc0ce8c0e947f322430c81590c2a0bf41888a3f1895291660286210c2e18542898c5b0a062c0c57f858f15f928fe0ac86150c320c0414982fd06223e24046806304ea151c1148237181e407c6154229845202ea51ec1a5033a307a373c2711eb919ee3b086e68ceb025c06743c781320f1a2c8c61707f20fd42c8464384f6033a1e0c0e903ad0dee18e81d482db2fcc1bd816d1502190a1bdc6430c2a05640b6837b19120fec7ec808d0c320c047c48293055a094422a8c6717a609cc7e6437b8c8605640b8c6150b9216f430c82fd06020c4422c82b082db05b40b88c2e84a305ac30a86191f8e092e156830082e305b40ac86170c8618540b884fd16ee3f64046861907ee32241288c691f120c041398c1905260ab40ce8fcd17a905b60b88c89080a0234125867500c60dec36d874f0cda05b405d437b880a0dec03183c1063e0c9436b8ed50cf60e0a36bc617079702641e5467584ea315a1e0c40500c630741c2424b82e2322420286170c8618540ac84fd09fe0234031839504a20f0412585470cea09cc7c480bb033a3012125c06302e2190c30b861502b213f427f8c89072a092a33ac37b0c2e186476a854701320f2c621803104a9092e202824b07050f06202837b0c2e19a4336875f0e9e1bd436d841906fe0e0c1e6831f07823b52128c39502e2322420286170c8618540ac84fd09fe018c192837f04971b5c3af86f5083d05c60ac86150c32190c2068c2102b2185430c817102ef0bf41888c8082e3190c205817702e23d7c63e417182e605dc644817104e60e541f980cb011a018c192857b04a208c40f0824b1f1a1aba128c619072a159451e41778c8605c420581590c2a18640bb8ba50c8616f420685c50aba32240ac86150c3215ec526854717c905de644817104e60fcc046815900c6185430c8177017619b43a7869f171e30020b8c1711fb219d20b8c6431912102c20683f3018e02340ac80630b8a16f42ae817304a228fc0b8902718863e2413a8a4f1fb6191a0b8c1711f1206745b94a3f8c42026c1e883ed147d094630a861918d20944520c27905f928fe30a8619148229142c78a3e82e3190c644840b07e62df45bd827502e12ece03780ce970f0e5c20c4b778132185c1e58331004a0f1c06780e31dc12a0622a8c9c8cf70e546534171812e023403180bb0c86186480e902704a2095412b81e102e2115464c866b0ec218fc334875f0cbe02340318c33170e00ec33d4171811a018c05d866b0ec218fc540803b16ee314c192817096ef018c2a3823703192a0633587610c7e02340318c3716ee0c9401b8170949f018c7db46438c86292e0ac86150c322a0417e467b976e0ebc0b8464397e632b404681a50c862ecc5278c8904e6018c05d866d0e9e1b6c334875f0dea05cc61786171e0e188430a86190cf6292c04c8063184d30be7af8c80984f185c1ca841b079a0dfc18f83c8983b151c62b4a4f949e2fce06c80db1f123072527ccad011a06943218c8904e6018c05d866d0e9e1a7c36d86690ebe1bd42de861717663c1c2e2855d0c42185430c8bf30cf605cc5278c2714973e2460a85131495309e1ca85471f463e24602467b8c2e3c1c0ac86150c3219ec610c2fd062231e25f9cbf3193930060ac86150c322f925f9c27302b2018c30a861918ae2e3e0f4854706020a4c115467b80c60e5404c861709aa0dfc20c831f079a0f22321c61717663c1c0ac85bd0c2a18642e3864306020ab423246438c8632245d981590c2a18645c7867b04ea2f9617e8311189519ee30b80990c32095401883c9079a07b412882571e0e32b40d2808d00c602ec334875f0cbe19ea321ccad034a02340318c73188609d45c786430cf2056430a861906020a4c7d98bc71fc6318a5ecc5470ce12f3e1e6841a971f034c06d8c6d204e2e3a33dd0270cf62ede01b809e8cf72e3c5bd8b8716ee0e542a382370cf519c605d86710e2e1d042cd4a4b8a06292a5d9c48d02b2185430c8ba585fa0c4463e4b9d8cae1aba5c5c3f500c60c945c54b9380c62e2e1ca838095030c44642417182e20052481c75f0dea106a122c063072a0e0a0acc1ad206a06cc30b890302b22fdc7838a8082b306b40dd81591fb2091464482730ceb3d7c631424582b2240c33a8f5f036e32240d981591fb23e840cd8063017619ac3b086e7048a) (ReplayFast.packedGroup 6 0x195c03e4b2183462c825aec22305260ad25acc5f50c712d560d180f11f952d46197839d06e92d3629e8374968b1c242484b419f22049259ec32f06e92ce67d68fca966b187c19ac6cf060d0cce19a83330ba12cc603c8f7314952cb61fd841a964b17d427486389643194c7c88fca960b1da439085068d431a8477d812a94fb03c4095469b81161a6a0c6c067031918d63068634949f01c477b425187fa094231ec0690c79240e0cf8f6e8ee70cdc77c476f81b62e1a3b6c3f91f4505c604881708ed718347e1476780b23c123b2c19f17491d860358a4e8ebf01c44814125833e04923abc3f717251d3e0458bb68e97184c7f447458c1a3d3a3a1c60d1e651d0630b8eee80fb018c03e407980c601e203dc06300f5160630785808aff183c2bf457d8c1e15f224ac6110929124630884908a63175429845338baa14ca111c0670445027e045809e848f023c1234179811a05e21c0c06907010ed604883b486ff01a41bf438580d20e121c1c0690705089e03382268457019c115422580ce0892095c0650255049e032812682530194094412380ca048a1d9c09107650ede04883b68883175c220443f8bae10fa21ec5d7087918c63068630858b184c16244978c22125a249c61109251cfe3088ec88597184c16542c98c260b22163c613058d10ee2eb843a8c67183431945358baa14d2296c5d50a5914be2ea852e828f01b40a3473b8eae1d2a394c7570e511c8e3b387648d131d9c34446418e9e1902317c75f0c5d18ee3af863a8da31d7c39d46cf8da21b3a361c6d10d851ade36886b68d531b4435446918da21a42341c6d10d051c8639187208e1f1c8c38747058e461c12379c7230de51b9639186e48d1f1c8c34747398e8a1ce2398c7450e611bc63a286f08dc71d14371472b8e8a1caa322c7730c891cce3b987328d8b1b143a147198d8a1c6237dc6c50df51c5e38b87408d2f1cfc34b463f8ec218fa36ac7610da91a663b086988c3f1dbc30f47698eda187a3b2c7650c3d1d363b5861e8e8f1da430f45b38e9a16ca322c7470b65005632280148c83190400a463f8c7e005231dc63b00291b9e03386e6949703c40328f98948b037c0258f92878702641e140ad812602b2054c093015108be037822e878b02641e243c981320f22119c06f046508c60378230846b01bc11a4255812e0952127c097049d094e04b82528c73185431c44a78c2e129a254c617095112ae30b84aa894b185c252438d80e20e3209cc06d027102060358080810f01ac04340a78126029a052c093014902ae04980aa8a7f176c29f444d8bba1132041c06b010528fe04a8ec2830302540c0417f812a05fa0c2c095030912b630b84ac80ff0eb403f4a27812e2dea3a4c14920511bb60278ede8d67014477246ad82b22d8234fc15916b91a4e0ac8b588cdb05645aa464982b22d42305c159169917260ac8b448b2b05645a043b982b22cf21c3c15916710d660ac8b3086830564596432d82b22c92195c159166905de03681ab029e04e20b6c16d031606246b2416d9b1a063c6ea415d8a7a0dca06ac6f5083902ee27e842f095501fe2e485bd00fe061c349407f8c2a186403f82fb17d201fc0ae80d501763fe430a86190602185c5138b49009606ec7ab8f551f122414644816d160a087c5228c5682db17142de89030ab902ee0ae88b50c2a186403f80ba81ab057430a861900fe0c047c480d50655057603f8ff902ee322206acb9f02be3eba05dc30103763fe40b6407f8b9216f405d8f8505620354073815d012e2dec00e813300fd057606a85bd0b9202ec158832d1f12039c0ae432d81ce16f42e482b11f0a19240db80e70126033c02585c90b8a171c1348fd5010607f40978033014e0e1c1ac834082bb3e140ae42498d8a1bb20aecb9f028f01340a340d5969202ee7c486150c320c4417e80c50192030412486190c2a0c4417e80c1019203147f186210b9217142e380bb01aa012c7b28fff010605740fe81050066029c1ac83e881ab186430a831105fa030413f8f89077102ee14980d50c32185418882fd037603047c48fe31f8e2ddc048815916822d745a283ff04e207a413f8257048e02ec356432b82b22ce452588b481ab186430a831105fa030406480c51f120354124d02716f60074124832d00fd09260ac8a3f1669035606a8595188609d45cb40d58c32185418882fd01823e247f18fc7065609fc12481bb019203542cac57b172d0ee6311826f009e3c24196c15d173d03560488bef181231bc1ff80d51eca05745cd40d58c4609bc5be804f1e12035409d8f7c865705645c742498c32185418882fd037603047f18b770122185c3058bc517722c842ca8bdb04920ffc13f825716d22f1c336827114fa091c5858a490d5e1acc16183050e9e1c5c364869f0dd61d9c11583b90e92179c195832d0b652da67f18bb91f122ef48138b68974b03b409e8122971f2d142bd8b6096f7186412a4b4982b22d225bbc06500ce2f125b9c1ab019d2a060f582128e2b04bc082466b87ea100465a40bb8ec219ac36d80ba8cdf02ec337873f0e2a1372247c06b009e020a245c48f09161942528c0e103a9293e2b28082949b19bc05d4a4b83162c9251fcb2503162ce251ec023003a240e1d180828d371a6c04f46db82b22ce406e8b58828f051c03f416d891a32120acc15902d9))) (q (q (ReplayFast.packedGroup 6 0x42418887cf0fde20e404e83af0486219a1d7c093012e3672120c1090482200a14dc2030a6909062358311018a02f40138019048211e40eb8115203205cc06280bd004e00643e5846b08f2075c08a87d084b7087c6344241818a40a4180410d9f321422084c311023e02643e1900904b6204c14d8e25101a130480a87810ba6184c0498089012e02540b9861f0ec61a443848c850fde202c04e83af1aea35b40cc8197048204340848b930ec91fbe266884885372fb44078173012e025471b8243102d096e18887c3053637342e98093012e025425b81730506184c71b8d7704b6187c36182c685371f0c42a85d305361fbc41a84c3109220b241ac2831fc91fbe14184c10ba63f9214dd0090fde21043e1831110aa026404980950982212441a858d013a35dc14d8d850952410c43548558f86215414185d3095e3f9242ac7c320120c4442a84cd098a20d414d8e3c90ab12bc81784c9108605cc42a82830b0e2e1a817c311106202740498097012a36748178d76a08b1c1421d504389a61daa804d0090f854106391903f8ea6181a804c4bd0ba6184c8049015102e16a639187530c0216a47f250098ba6184c760875320121c8a6dfcdcf1b7e062c6af4e3d8132024c04a8d771c7a0f4471f503d8bca40ee2e98602a073024c00c80970052084c1375037880219c281ac7171fe140c66e4818b1ab140be12184af0c26174c40b829b0bca132441a858d0c0537365f687ea970f090c5c348498132024c1f647d19092090c3e84d858132025427184a88fa3025c3e88d850316063c6e64d858fa2024c04b8d5d03123612816c42508792fb604c8095098e2fb2712cc2b101d2fb621584aa823f047c01380c5027211e44014b878c26025c04a82cb17da2e1a6decc5b04dd1f5e3a6872b0a591f460498097012a35d471281911b791f1628e85d08d7709bc0a5c0190052084a08fc0c50fae052c18087c5023d0a6e0b98848823f1f4481484af023e174c30987230c3e1aec36182c702e60a6c407502981320254813c42f09e612b280ec6130e4540263e185870ff91f163eb90270f8a047c81447c5a02a09e43e2429b8bca0a6a7f2c6131fc9052e3eb8027018a04e40a581572012054480e47d185061f42804d0090fae047c40790298506405e2f29016a04f031417c501f8c9e0a6a7c6c3251f1940760b99019812602547138d77032236fa80bc29b0c02193e327875ca02b161c40b501389aa124a804c099012a3fee21784aa9ff300dc03d90170e9d35fe0c881891afd3b5676a87469fdb3d5421d4feb8ba618043a987270e4616ac2974fe983e608c27a5c60d0b0e163c7a54fe58b0e090c3b186bf05893f8e0fc81fb0ba13f6e38e85089fab07ac118463b80ce078c31d4be5865e2f927e8c0e9063a09fa7e6c54707053f2604883ff0c5d081611b81e304093f1e071826301513f160d982d702fd3f0e2f386329f7f03a40d680ce835f03a40d780ce9f7737ac1cb8de69f7339640d6831505f13ede02780808ee31dc43a84fb59da21802299c5190a653ece1e883cf1ac13ebe7d782bc9d6f0d341d88eb69f633fec7604faf835a3eba629cc5306fd3ebe23881dc9f5703846b34fa388aa18e27d0c6c50d693e6e02c81189f331c843b44f9781da03c46aa4f8d8c7e19527c2c6c9060d3dee0328f7a973b2e748074f7780ba3dd629e82129ee7079412c900e9edf148c2fd85d086f310241bc4db59b6a11546d84f6d833e3eac0944f6583660b5c17c4f6189721c7c2834f5f88ce11bc1b84ec79d823b1c7964f5d8a2e14ba3bdc7210ef53d66265862a823b03d40bf4117823a006c08b4379866e0e321b7c36f003e0de27abc05707c60cc41b84f558e0a1da27a8c4d509621422656c58319593d3e37f87270a5a16b421d4f3388561132784c36708993c160998ef98bfa119277bc74d0e7215fa777c3670a7d3b9626984a69dbf135424a4edd8eb6180276ac70108793b263a986008e3f1c7438f86ff0eaa10f42d386009d87148428f80329bab16a43004d8d885612926bec42f094d32e616f862a990b12cc6424cb588fe307a658c2cf0c5532b6048808f193132a63aa8736994f12f4046808b194707240cb4c9f8e1a32763aa8600993314642bf4c85884a125a640c2d71fd531f603386df1f7a3d9c7e0800b044931e604980e1019d31ce00d820c98df18a41f44c6d899212aa634c54b0e6216ca633c057014d318e1e383cb06623b8262fc3810c8e01f262dc5db0425315e01e83930702314e323807a989f012c0534c438042060261fc4f1186f10bc2524c33836203ec0bf4c2f81ce0ea602883a8985710bc26284e10949309e0d4817e8087035c02183d7013d30861d58082983f03a40ea4c1d84d618aa19cc33b0672174260cc4cd07d1305618d862a981303a418a827e980b10942484c01835607525f9c1e317023dc41114be9874202025f2c39d07192f7e1fc862e97b70c5c3154bd5832235f25e9c26b01492f2e0db8311054a0be25e3c4b10e8d2dce0368b72978b09cc7e04bc183760be25dec4cf0c552ee63048486976f0bfc5d2c2871e050b9e17380ce973f0c841bf42af86660dd2155c2af055617425cdc3a701092e5e0f8821297273bec00a4b8f84da18aa5c3c6bf0ec52d065a0865296fb001c1bf4b7b804608325bbc2c30ca12da60f8821496c3) (ReplayFast.packedGroup 6 0x18ac185878984d609fa3c3c0b300d601c46a487ab0826105c3c4813b02c2059466f8d0d00d601c40368cf5033e03b40378d230f0e3dea41fc1891a051eae0358071012202346a38d0309420b623c4c071016601ac06480bf0f12075c686478980d602cc038806d19ea067c3cb838f090e01bc6918413082e0ecc66f80ed027a417c3c3c2751a951ac618981dc8a8705940eb42cd82c2112c2434221831233a2059c391072a104c20a84170f2e032c064806b004202cc6998d430442150c27e82cd0c5a01ac0368cf300de3484030808d0346351413a8bd88a87008400b842b098e1ac422643b38042005c089422180d60e44036839519e60e3c2438eeb027605846858cdd033e03b47e586770cf6088424481891a02128469f830f864a0eca110c06b00da33cc0cf806f1a4203240108221059b06046804221811a3df413a8d4481670e542098415082e0e3c3cb806f00da01ac830848702760b340598d1f1a7633c43c2905d09e60b6467f80ef83463df2059d061071e1e5c20b8413072a0b342fa84870276009400b83750abe14dc2ed869f00de01b40358eeb02c218e422784f30ba20a0416c80ef016633646698cd5061e067c7be821d84ea339a077c06f00da01ac6838ceb19f60c3c0d18f7d04ea3452059c281004a005c1c783750a7a157c1ca8413082e01bc036806b0a0a02cc6778ced061e01140f1822119d203bc10e827519f10b660648c4284430324036806b0042067467482d51e89087603090250ce618fc370837d044102ce1c7806f00d60184076819f1f9619fc7d686e104420df410e8d1701663f04045809119863d5c69240b3808a067c0768fcb1df60324037806b00c20084059801503ca34740c48cfd05b23d1210ec0ed05020c3c10e8f7a844320fc43183850c0e0c943a88709180a211a10ec221043a0a743d5430f812202343c687870f1232142a185490bae18442128f1c859b1e5c2438025002e0dd42ed83710d3e01ac1668d3b1dd605846898ce51a0a0c3c3154d05819201ac01084c907ce060465f430f819201ac18582fd059e062468242cd8f2e121c012801706ea14dc2ed83710d3e032c064806d00d60084227845709fa1744264862b059a0bf4185830f023605a2834c0c920d1418634f9060a0d30c2c17f469f8196032403586150c2e13f434f5061888e112c830839520ce1e5c23682bea0cf177431580c9017e01ac010801710160c6417080a502fe419665f8cd71976062c66a4cbf997e33040c78cfa997f06440c48cbea0c30e441ca85dd019202fc0358021002e2d24699844b088e336c830880b0c560b84052817f198e063c67f50618826105c831806f00d6347c82e9060a0c7032405f813b03ba3812830c06b00da33c466d80ed019202fc236905f03ba067c684478580d6022c0488785198e0f8c69b505f9ef611b43bf505d84ea34f282bd0551a69317e009800518bd1e5e304846b0f2d1ebe1e6837686ab00f403d83550daa195214dc58b05351e5e82b847920ba1ebc23a8071004a005c3cb8395072e15a41ba8ea2a0af11d43ef905d00d6009400b84790f3615a41ba90570f41417606480bf0042005c09d860908d6416e08c81d71c0933760388cdd072a0e5c6f74cdd80e201ac66f839119b93816036806b1c0941662588634a0af0d3c6995055872a0e5c75150539702194c110862e98af0c8462b4e059b5e381466d806d00d6414609e8cf09c0b01b46d7806b1a1136be7028141028636ba702cdcf027e3812350c6a10455413e01080170231413609f8e169c33032405f81d69bdb34ec70c813f1bd9412e39084bd0a0d412618290478d9e1df2821c0ed1ef540de0a081431b651ebe30487aea06b097c13f4817902e1e4a3d7c47508d61eba817c0771a114066038806d00d6385469a81411cb11ebe038806f00d6009400b80230ad20dd41098eab1d1a34e47538e7b072608dc3d7501580da01ac70b8d3902823972804c0170046084a7f2c569042536f63138dbc9e3f0eac0434ef58cb21b741ca837f000f001c03d463d8c7a089271ec1e31c6f09d41124b6196c21be2718c04b01be02025cdc0511735389677a838c9c17155c7ea4dcd819a030c0a881dc9b3b0f8c6c8c3310785361607483150a1e076a24fc49f1e8935b67a1822e8dd70ed42cc87170dd531a6246817894fb068c53e4c3f80ca069c7f84b9381c202925c3c431067e1742435c4c9077a30fa42ac0df0105210612386b50d8a166241ad0350b3120b60e58821a00e181a0e9c1d30a25207e3a687390af9206e448810b13b1205e08587e2902701bc1188029019d203e3a987270a59203625b8611050605cc78f480b8c320b7431548098be618e23e8c4290f9f17f42e847818b121e023e5c04d01091f1e1a787c38a3214b23d6c1330bfa11dc3c1c42f094a0de42324781869a14b23b0c1ad0ce90f6e28b85890a5a0f6c379872c87bf1d3437883de875f12c426a84908603347c74383931d1109067428e8b0af63a4208fc279011104262e984bd0c05022618881090f8e202408f80bd01260064014822f0f5a090410d821f10421d842af881f0422080c68c8d9101a6382c04a8e31013239e43c180c501120c040d1862d206e39f2120c7c70132024c00c809700523a146cb8e8b04b239c4108853d07d63a3474383cf1035042612084710482)) (q (ReplayFast.packedGroup 6 0x240c111813b1ba60a4c18982b89af719cc37d841c9a931224038806b19be351c0368db1034e0fe406d80611a9219ba18cc31903a9352e0f182229a9302fc0388017011602446b18df507c6029a6a3c06f00e2377c13a8dfa9a87032c038808b0122358c6ce8df49097212c20b4d2584863afa68ec07100da172c2df8464882f01c4035841708962c9e66d8de9072a37aa20bc06b05a20e3c037806d00c2347420184171bd634e470b8e8d034e1a7c5938e7b202a397401d823701b201e43298f8f1f2204a409280090022414c1c244179a3a01ac1ca841719b5347603884171bd12c9e0ad8b269a2f173c68ac5c308c9344e3178f7b0ca6000c03c4295852a1d12683cc9b1a0b0e5c6454d0384e23e0a5f9c23717e51dc63b88ff69a0313341b84cfd85be05fa67cc0bf002e029a672c025002e17742ed837499b3032c037806b004a1b5c03fc07f0cd921466a683d5199d0c9e259902c85a30c9c42882d099ab119c8274b2b9cc20e547324b278896413a425c44b10952146233841690970584827479d8896058408a46978abe0dd21d9c2371cf50c9e1d987ec85a30b44193807100d6337c1d98b2707660c9c0388df705a211b4038806b19be33740378ddf071e1a7c4258dd885a30c9c038806b19be37dc1cb80db19ba2ebc6fc806d1b6201bc6ef834107660e3c05f8025002e143c2868dd3033e05043ce847f0d3e0dd46ec862b0a5200ec0f182371702195432c86990d2e081c0e6825706060b8c0528d63031609646e182d11bc51e76035807119be01b46d88df90a1e374c0a08de90c121e9c233879b09d213843d4879d1fee12cc3a986ff08811ac66e18dd30316358a193c32707661ac41c9839510a237ca593c79f00ee1eda428c8510f0e376a428c06f1bc2212e11b87b68d630e3c1938393072a37fc233806f00da13846d98de11be61a7c2878ddb05b2375c6e380d9206e03c4322cb4117010c9e193832988e21e5a193c3b300d63394193847310ae1e2c595806f19b201b46698b2719b60e3c0308ce307ee11b47758cd7033e0374322432780d601b46698b2919b60d0419384e909c2143c2868cd719c6067c06e83f7043a0b643158cd5011a03c47d2829320d10c9e0358b2b00de33640368cd3164e336c030878b10ae338c1fb8329064e191614a8ce6864f032405f806b01ba0c9a194c06d00d6334c06480bf033e0c9e3588cd6843b01ac037821d19b10a562a382751f823ef41c2801106520c9c7d28297052a180432287508a630d0c28a8537109621442c1852c876701ac27f800f0a620ecc6714cef8dba3ef477d8fc100123f2a1d9c4ff0766003c298806b02c234e2676c5190b0614ba674c6070f4d310e30383990dca1d6a60ec62b062e0afa3ccc0c9017e075c73245318a621e64423c16107651efe28b852c8a63003c29880711bed14c600783931be614c460e87bf2012376a3dfc06f1bc208dc3cb88470f7d30760378de10f2e0d9c29e8ddb046e1ec63df87b10c0e12ec78a4531871e0e4c6f9806f1bc21e5c34f8ddb046e14c25a6c1651c311e660078deb0f32056c70c4799871e1e5c0368799027640641c984870896384c0a08e568f33003c3cb87990f4e211e303904b0eb51e9675587a187263a9a3ccc46d082d1a7e0128017169914c63df8f610f65105e01080170235003e1c7869f0f2e01c4037806d00d6009401080170046105c059800f18ee34d47448e151d5a41542988de90896121c77183750276115c2278e590a6e14f40cf85d11cee2e043298f91024a04a407882930f3238ea298c00f00e202cc0358ead00da032408385311b0a05a2298c0b300d601c40078d3500da385409f81070a611e1e29e900885ab14f41348210859b0b34715818f1b150b360c881891af5003e3c3839701660e3c3cb807100da003c09d82d51c320b3470d81411cc1104e2ed862a85ab003c09d87870166032405f806d05aa075c14842d5828605046da429180e201b4703813f1ba5003e3c383970166104c20a8417071e01c4037806d004a005c01188470a6211b4007837519ba386c749816501da398409286771df6198432c8b811cfe0a44108400f85aa0e3c0128017001e0dc216ac39700e201bc03680170046337470d8e9302ca03b473081250cee3bec3308659170239fc106829184ae09a43a78da8801f176c34f8797017e01c4037806d0a6e05940078e0f1d3239446ef8457089e03b42e881250cee198414882b304fe095c3a78d9907ce3072148c02100460a44038806f03120adc71a880b09920b62007c1650a7a14dc2ed807100da0084011800f1b6a381c70f8457089e174414e829105aa0624701400f8bb614a403887a10f4a095c0078b811d06115c22785d1053a086e18882b6801f01c403086530caa3e4434c8fcb02520024001800f01da18bc6ec821b040d1e9605f831104fd1e860b280710042008c05a81a3033e39247158e6b046e115c2278bf30ba20a4c3ccc2d5052114c61cb80b3082a0e3c3cb87a70f32181c3a987590e4e1cc429887a1090e1e3e21484cf1e1114c629887a50f4515362f086308a63178c28b854d0a6208dc3c747a580e201bc2fc855d0a2a14b42c187a4908f1e1c1cb84150d3e1e5c0b087a70f32181c3a9875b0dfe1c844238bd9897a1422423c107017e1414220879b0bba133c22583f10f57) (q (ReplayFast.packedGroup 6 0x5c1b88447182a077c298c47f03a90a5e1bd806b02ba34e41c88d3301161e1466383cd19f102ce20b837b00d6057469c83911a6601bc68f807100da34ec28780b30f2e215c14b88110ee2216c31b8d3d0562151c2e6855d109d0a5e3cb885700d634ec0368cf100de347c03882970ee2180442d87530c6e1c9c69e8547109e14c42ae477f882e0dec035815d1a720e44699821d00da33c4076806f1a3e01c441f8d3b0a1e02cc3cb88570ee2216c31b8d3d0a8e213c2ae85cd0a620ac439588110eb20a5c300441786f601ac69c815d07ee08740368cf101da041c0b48d090efe067c06e8b3900d601b4678819f00de347c03080211f8209c40c484171a510dee1bd80d302ba0e540358b49071e02fc03880170f4a31fc6d3866517a618aa332c025002e0f9c679437b82ba0e54038806f06f61e947468b810f0e39ea1bdc6531f2205741ca821d00da0dec5fa8e1701da323c332850f107e3aca332c21d02ba0e541c78ce501920094010801719260dc467c84470cc9324e064802107c20f8c332cda7031e077c3328e3e991f08740ae839500da385c076806f1d1a19543298039071e018401280171d620244192863b191e39ec74d869f0a7a111c1b98c9307d92fd610e806d0ca63e440ae83951cba385c5cec19f108f03b47e5483f834e3f2a1bdc15d07260e54753415d80e220fc1bd815d20aa3aaa332c80b02fd057610e806d00e20dec70a883f027e01bc744801700463aac06d815d0ca62e047ba8e7682bb0dec41f821d00da01c470a813f01da0574332850f1d5a069c2888c77037a01ac32480bf002e3e4409182931f7218ac42382df1c7602940c78da28ccb057406480bf062a076a1bdc37b02b90d1618c862a8523059415f415d907e08740388b9d1cb2057467c8071182601ac32487ab07ce39841cb8e6882bb01c46c5806d1c0e03b4083829100720b3401080c902fe0b0405f807106223f1472a903300de01c472881e904e2034c045838f00c2009400b900f0d5e40ac32b86410cca2e043a78e49079a0d140ae8e60801f13fc0074b9d907e08740a180d9019202fc038806f0042005c0c8818917ea3a5c6d68e45014a05fc12b82c11ef2098c7408e9f1702078c1388b9c97eb08740648021107e0e5c5fa818103223374038806b0c920e3c6708da9170a18ac67ac025002e1324679c44706e1338e26483ec99c30324010818119ba20fc038806b0c9202fc00b80a70992338463b862a99c31324038806b0c920e3c6708ce50f553386038806b0c92341c3d54bf5831201c40358649017e005c5fa82cd1c76390467080a699bb0874038806b0c92189c3148cdd0a26062467182cd0f5638ea671c4e105b1337666e8ce3043a01c416686290c4e01c4035864917b61e22671c83f00e2335466b8dad001e01bc0388d990c52189c0358649017e2f6c3db827f046e099c6c94cdd907e08740a1810700e201b40358eab02d2003c3cf4cd78322087266ac0c9017e008400b8cfd014908667d680ed0eca08643204789817e1e22669c071002e008c62d8c3096f7005c5bd483f80d601c410e8d3506f634340c8883f1995003e281800e907f01ac03880bf002e029412b883f19a634b241fc06b00e201b467a819f01da04f47e586771f5201bc69180c9004209c40f4900f058205fc41f4cd3817e005c13180a4992702fc00b82650149323e04781e90c7d212e31682fe86f7059406480bf06f5211e0648021059e05fa20ec025002e132c68042d18b96113214ac4cf0852113210ec295043a01c4035841d043a0a5442382d08f5301c40358d0b1a220e44686479d8722349a3cccccf07223322222c07100d6107669a8d33072234e220bcfc519fd0d06036806b19e60e4467b42d180d63374671429585a20e5c14a80711d56211c6fb42d180e2087414a8ea3108e37ba14ac395072608740388df3052a05843d2429585a2134c1ca8393080608741c7807100de01b47538e1d1926323c74a8609034e3354243844508ca17d43cc806101b205043bf87a7052a1ea210ec38f004a005c10e837108da005c1c78025043a105c304837108860b44269807100da11942fe82ba843b105c01080170f3a08740358ce3082e0b44425821d083a334c0d384cd079a100c1c78ce500d60d043d58bdb1ace00dc0698cd699a701b46d9441d843a01ac1a082d11096100c20b838f19ca01b420e8db3034e334c6b38ce187ce1eae05f87aa99a701ac1a0838f19ca0f3401b80d319a62f6c66bc06f1bc202fc030827f04ae380413a869a99a70324010844709923bac0c08dd70316371a20ec06b19c50876168884b0806105c1c7806b072a10741b3821d09fe140c7758cd6843b01ac670821d00da334c0d383cd019202fc0308d7b01ba335c0b2837a99c3022c0488cbb07c6338220ec84b072a105c16883cd08060e3c012801706ea350c035821d00da334c0d380cb00c2351c66b80dd083a1bd43898fc90c5e1374670808b0912367465d4d4782ca119c70c4d43804a005c1c78375088e105c425806b072a0d0416880c9017e13fc2818cd702ca419c0ee484b882e0b44038884b1bee350c27f8503169a374a6a1c07100d6337c6a3860900da36c40d383f901b601bc6ef838f00c2009400b8d491a863f0433986571f9e1bec6c283731b6b0f3420e4d858a7a376411b81e31702) (ReplayFast.packedGroup 6 0x736036800f00d60e3c059835902ba0054672841d0c1211cc60e41939c1206443d58d6e802b01b41a08393072a3872007c15d00e2003c0c98393072a089400a8b2b0a1e3ae40d381cc802b0894059815d03260e4c1ca800f0c120e3c1bd8159002a067c0e68eb90a1a3072112c0b302ba064c1ca800f0c12087409f8015020e0e3c2438ce908521d6c2268721082e0c6210cc4cf0899073627f821d032604fc0ae8393002a03b4201883f08ce19fc238879b0e321e9c26e82190c0d064e0078015016608741c781931772041c06480bf00d6008400b8429089a133c26381d70302029c65f4193802a119c11e400f802a02cc10e8343001e1824112813d0f4e310c0598609002a0874112813d001e0e3c038806d039a1e7c2438ce908861d6c39081930a0e0aec2698ef8839b13fc11280d9043a02cc3048015027a067c0768fcb1f5a1a540e68303057d08961c78025002e089434b8467043a02cc00a800f052e0c5c30483191e2633a214bc225002a01c40378e190a1e17e468e855c844b08940078343043a04fc1cc86e30eb201bc059806b1a4e18240ae87f50a9218043ff4225871e02cc14b8ce5044a18240078015019202fc3d387a30bc618043ad8721063210741a24225816618240078343002a057410e838f062e1e9c3d185e30c021d643ad86e30e420e6418c841d04490df6259842508750c6616a879e862f01ac09f8d10852f01ac7bf8386847b205c10e42198ea612cc212844480c33d04318400f802a0874012801700c204f4007879f1ebe005410e821906ce205a10cc21d00c204f400a838f001e1e7c012801708ce0dd2030c15d072a0e3c6728015016601ac03082191c320e1c18b421980c205741c780150166107410c8ce51efe032405f8344843301ac1ca8cc1071e0e1c672841d0f5501860ae8015043a02cc03084671c32111c03583870c120e3c6728c1c80c3026c1ca838f19ca009400b837100c2086411e83e10a26138414b423d804a032c36b80c9017e0c647664219871e2ee2030c38f004a005c1b88ee91771005610e80b3071e01ac0b2837d002a086404d806119ea08f2030c061002a086404d838f08da009400b83ed06e10866239821d01660df400a86c50432059409d80ed08f21cf40cf80dd001e3f2c42b8fad0d2a07343c2c64b0c0d1cf61c78ce500d60c5e18b8cc08d8b0594035873d0d891dfe7cc850a8d8b08641c78ce500d6333c18bc6650f55018600a838f004a005c030846d06e101861c78015004a032c36b8ce506fa02cc0b2821d00d60f341f083e30d8a018418b873d8322344218bc21d071e0054672837d0166059409d80d7007e2f6c06480bf00d60084304862b04fe095c16f809f056e05fc33182931f5a064418b406186fa02cc0b2815d00de01ac0308ccf1982330c1fb80dd001e067c6bd827519a11b165ed80bf00d6023c0458cc50c56098413f469f89420602322c5b90b6a119218bca4b19f50b66106853e847b0b6465f421981923f7a0e3c2931ec900561be80b302ca057410e87a9002a01ac18b878903221e6200ac15d00d60df410e80b30d3e1014322854702ca1ea40cf8cd9027603b400b80151a822d2c06e800f0c56071c047808b0f1634ac66484cd1f8d071e13a80c900c23e9c33982930d8a011e2cd8311109500560ae806b06fa0874059869f080a19142a3860902ca1ea466c813b01da0e441908b570c5608f42af8047002a20fc77e8384802b05741c8837d00d6353c28680150f6e1ee43d8834f099e1eca023c06b002e023c04580911a62333c6a683e51f8d005610e804702ba0c842028275033e0df409d8061002a086442b81c71f811a7e6a883911a8908f60ae837d043a02cc322860902ca1ea40cf806b027603b403084050a8e09d43c687bb10c600546a080dd1ef5005613a8547080a03b4190804704321cf42cd8ff70eb21a9c11e81e3002a3bec41f87708c8b01bc035879d1a410df60ae8395072608740ac80b302ca04ec1c7837b0d3e08943d58393072a0df40c887871b550df6076819101b20e540378d9b0c8a3652112c38f07260e541bd803901da01c40378b2b1ca60df46c78787044a392a1bec1590f5508960f182370116034c5c086531f223e5431d8fcb06fa02d4112469f843a05740598395072600e40b2813b01da0e3c038806f00c2009400b84171656394c22386650d3e0dc46c78e4b07c2022c0698b8103c63e34736441782ba0e5410e80ed071e105c2238665024a036401c806f1df619640c880791b3608dc34f8d94882f05741ca8393043a03240108417099206040c48e42888b1bfc21d441782ba0e4c1ca821d017e005c05381911b550dee6728c9085ab12f4285429785b201ac65f41df8612142c39086cc81670874059806b02ba01b40ef8cf1072a41320efc21d016604fc22280b3043a041c702813b019202fc0ea81df00d602cc10e813f071e2d240838e05168e107460a41df816604ec10e81071c323812059c15d043a01ac00b802306f634e41c88d33016600fc0228cc705aa3462059c1df052e01ac1bd838f043a01b467880ed1a7205741fb83911a6602cc0d3877f0cee105c0378d1f00c21e1434f8d1903c618fc1928d3707c6331c06b905d1ef51e1606480bf08ce11b40eb41df80d60dec1c78d3902ba0e446998417168e2d2406480bf004a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc05f81d505fe1f1e0b282b08f4f186416f84c9197e2ff43e387a91a8620143d387d10ffd350e0fd82df01320ef4264884f0b9d34de2c187f48f6f26c43db87f5135d1f1e26483bd01320bd465c85b90b6a1f1c321481f8c1e14642c1881e8ff71fec43187f29a5b14742fc85d09a1b03046864d118c2a344245cc1c9038222e264ec5d30c1e2fac3a385a51939349e306877e8f0f026401981130f0d348e2678d218bba32e630c8cb89a3b033417f4d118bea1742686c181018600bc1e54d0b8382317a132c26507e1341e23681129a030b8465f4cff8e6e1ca43e14cfd8ba617544fe4481899e0d8424080f5089932a64d689f318d2260a415c00f105512062678361089a12040894c99819a04e260ecf3d1409032e01280ca948306f4183484b8b063262407c16b19091c4615f8c288197032c1e546c3867e0f2a169c5f90ab907ee169884b0d8607ec12a80310796033452041fb84aa18542ed81fb03da14fc1f08ca88d8708fc1d6880f0bae1c444cc89e9183a05cc3614c1d933230744f44711902226544f28173190a1b0e38886c3059130760b98c848eef30743bb47798bce163c2c087390ef133ee0d880fb030133e63aa860699ef11e408b4ce780ee339a660cfbb19b50d8e28d8bea85a7212c783823f075a09e416980cd07760d8c31284cd07ca0f8412f8cf716b233ec660853f0ad6172c2df8465090e04cc17f4cc197fa2cac660881113ca27fc67c89fc875f10941d74cfb93ba27a44f98a07141233e621283af193f178464f4cf784be030c065824d0132158c2b785690a4e18642f78479022e021c02f8033051e33d621985d099e717b431c43638776033406582df0c32330c13c8f0719ca0d8a674c425190a3c9c21d436384c60fc413c824d1e0e0264019836b06c633a2675c811137533a630c82df197e18ac2dc85b50b6e15c42ae82ff055a3be2661ccc30c71339617f8ce1886604d477c4cdd8b1e1d1266bcf4f0ea52ce62e58135020914ae09a843302090b4e425827901320f2c012833f0662098c13d825f0c86318c29f8ce10c4a2ce412f83cb067e0cf40128619047e0eb45fe82d305ea1d842e8852b19ba335a59cc3cb067a0cfc30c82d31671096e2eb88e513ca27fc4fc897f084a146c2f3858f04b514ae1d6823f1656175c1e58331004a02647df852a99c30f2c198826307e133766608bfd047e072440885f913ca27fc4fc84d519b3163c737452b8f5227a44d689f313f6282426a81c9021a39342958e6699af20444d44cd589aa1dc2668c1c9191f323c1844ccf8b062a0a663cf251e791c6e384871a8c0b042c3024cc5803e084a661c5b50c55330640889ee997f17643154cbd9e26181a425c4c9109635f2654c2610c55160628d858f0b01324e19a8706991f327436547798ef218ca634c1c918bf401c7604c4f86d6310e105853e983b1d547fb4bfd8ba6175c4ef4bf9835207525fbc1a9019d2fd62af89f097df01947b64beb8c1e3bda5e9c5e10b1e146c34b858097731d4c7fb4b4d8bc23b4a59cc5ef0ba122860e188a08fbf003c3ef4b2b93b22774431c5d5102121560e4819490972154431884a949707cc12a486381820954016817e90b703d408d484b81320ef442548578352076a42ac4a309920ef430b809905be18ac42a884f84f6213a42ac5b50f8d213e0bd80ce90973f140d98021019d203e4ec89dd0f62175440748118c1e203e2c185191ded1fd630687d18bc2180a3e3c06d00e211923ddc5e10bca261a3dcc9fd0b06281a3dbc9ad0f67160c4d447b18c26183c4cc47ab9fee3b044c347a98c1a183c50447a78fe2160c3fc46eb88021baa3d2c45b1f4517a62f48ec68f47036c77a43db869a0f6a128c0db04a11e7e0d28c688f3b160c3e347998bba1f42102c03b04091db62028fcc8ecb12c476f475f81ba1db20b8c3fd02e1084602e8210862f058c18b469f836a1a7a10ec0e3043914ce2c18532849706dc125474f80ca1d923a0c0e70ebd1cf6069874e82b305643a045bd811a185c0488bf91e0e2fdc0478bef1fb22fac5fe85c50b7a1cf23c6c6170c3206cc0c1449f836a127a112c55104491e2e02588548f130f1c1e2842b0f0f0cc4226463d8a8e18f22e7c4a70b9e3c0a39ec5470aba1fda371c2030b163d7236bc02d0036084a362c1eb04651a6e3ad8f3c8d2f32a4300469586263eba31ecc5f0c7919962798d7c8a93016408d45439e06097c786449f8206127a222c0df189d084612f853d03da084220ec42b094d105e0da811c86f7035c1fd869a868b12dc79d43338ba20ccc1a0c525006501862f0806086333f8c12a431781ca3c7a14bc01f022508f60db82fe844b16fc2db85c50b9608867a18230843b098c0e6c0570149064e04680f103463e2a0aec5890a5902ce2f18517101e180200ac5471c6d003e036806b001e02cc0ae80c9017e073400a81930a8633aa0c9c39500da032405f85431c110056036800f0166057410e8193072a08f41c782210cca0052110c38f07260894036806b06b21eaa0c9c00f043a01b4035829700d6003c0368b2f03260d640ae838f002a19943154193816607345a6806d00d6003c0ae821d032608846754297832232f2110c06b001e01b410e8cd7044232f20c9cb4d0c52189c036806b06b20e540c9423d832235ba112c06d19ca2f32110ccd50441) (ReplayFast.packedGroup 6 0x276428c881f0e8e163c39489db19d71e042b289b495d70f6457585d7075a1ea44e789270b1a02742e787690de60f741a5856b137d32a63a687390af920162c1880495d7175c1ec8aeb195215a42af892914163d2c5014ca994ce183c2eb8ceb0ed21bcc3fa8ca899d724ac2af8cdd12490b66018801f05b1335e061827e99530eb44e9809d07ba0d2c2b589c28afb146c2c7857c94cf161c2c2891a944b37842eb8ca9144a0d445334ca993fe27f44918f4b0ac627e2533c5190c1e299a575caeb07b2378430783ad19522bee28c8de10c1e175c3a3872915f633461a8815c95f7274c4e8856315f532a62eb83ad13fa272c491809d0ed21bcc1ee834b0ade26ea575c3ad1bc22b4c2eb8cea95a72b2c512cde10c1e2892565c3510a32183c2eb8a678e8e2986394815c944b175c4e98afb0e8e1ca42b2879d1365259626189c4929f204468a894d8ac627f241dc83b0b1616244a7483b92ca163457548058b0e16144a645cf8bae249c4fd89cf0b1a0d4404e87690de60f7216cc33f06620b6224dc53f0ad60dc21ecc3d9095e126c65c85b50c71126e24d83bd07b212bc16f8099144a173c0bd8279100a130425e80991076190a512c3d9097a289424d83d9095e0b7c4eb8ecf05ae129a512c4c107b1126e1ec82df0c32126c53384a3898212f42618aca8937186416f83d9095e32fc13c84c10946126c2618ad50c963fda251c4c315a5126e2618a6088eb130c56843d985be18640fd847507b232fc24d8f03051a0a1c2518cf304f20bfa251c0c1019a0f1400f80a71fca09ba1ecc3d905be07ec30c84a305e60ba45338a2513be174c30789a3138a37644eb44a387b227740fd83d904f20eb430789a317fa27144f085850c3e1d343958db313ae364c2ed89d90a32207c3c0858f136a15944ed43d985be18641ec82f305d2299c2518ca9140d128e30c82df07b2128c533c4c51985128e1ec847505be0ba440481fb0946299c2ed8cb9093635ba533ca67135e26a44d089ab06a2335c79e44a385e620241d684a30ad6183c2eb8cd113ea27444e081c90b0a362a668c60f0bae33444f889c90bc616143014cd18c1e072462f8977130216142f1810889470b7c30785d71b5636646f081c90e46317c3a98f3d13010f660fd83d9094627cc6c985db1a91128e0fd82791b52128c6c985db19a1299e2c2858314cd334666889ae9b530b7c0fd8475094613146c985db0c1e175c1d68dab1b521f446f0c5850b06272a6d4cda9174b06f428944a387b207ec30785d713ea27dc4e485850fa10f6623a827909fe0f642518279135a281c0e482df0bb6317c65c898309362e92251c2790945377e2178ef8894711d40fd84a3135e26c44d085850bc2183c2eb86029bb7163c4d544a38bae3394251860f1bb22742251c60f0bae128c6ecc5851b87187c6d9c6cf1e5d128e0e489d30bc2317c4bb828705b605ac2518edd0d1e21540858f0511110f6623a81fb075a0f644f982df1b33183c2eb89ef1392160c6cc43d983f60f646a4ca070bae35221ecc47503f60eb41ec82df1b5536b62c2858315d936ae30785d713fa1ee44e88d998ed21d341a886f30e560f746cc853287b311d40fd83d919a326c44d489a10a320d446ce43d98392175c16f8cd102d636a469b85e10c1e0f644e54da98c1e175c4e9858516693346781828718be334469b897e9b3b05747688ff69b371c142204d9983fe026c1374cd18c1e274c4c385851f612cae7a78bb895f7272c4e68af98b1e207a23ac23f03f60eb423a85db1b262cac4048cf305e60ba46688d99144b2bec57c8a2518d229d2668ccd1140e0bcc6548cd1847e0eb46688bd313a13346404823f075a2f4c4e489a1139a178c6684b2b88ea07ec2b48b2b13ba157c2b4823f075a36665fe89c506c6276a595c4751656176c6c98a0713e6366413c89ac9b3328242f08cd087b3072430186010ea61d6c344872119460f642854d9582d635f26c9c4c519712cae23a823f03f60eb45958bd38b0a175c1b1855f193a280a595c3ad13a627445e984378abe27320bec43702fa129a1edc41507b511d613c823f03f60eb423a8cf310122cac1f285d71a2a218c4e78a0106a202ce2c480b29a2b272c4fd836313f128fe3048dce86c716141b147a79eaa110223ac23f03f60b7c30c83ad0f522cac2eb8d15197e131423a87a708f22cac2eb8a3f13e627ec4d689cf039216246c5c4150efd28fe2eb8a3f10221da44e5881b0e0a0d2c2204d15875a07ec11f83e51656175c68a8d4993f628246a489ce9a2b175c68a4d858c320a1c7b74d498b121fd268aca3f102233ae3fa89fe99cb0cdc20483c4947f161443189ca8f4f33ac4df43e593fa218c50341fb85be07ec3d38f071a2a07ec16f87a704f236146a483e504de082c10485db0196026432183bb006614e414782db147e34447838ce48efb0cd43be4d8583f61e9c13c82df1a920f9413786d71b0a2edc06681b307963c3c6624bb783022eda6c2c2df05ea06046b7c6390b863c0a6a6c5830e45345606683cb067a34526a4c7a71a9203341e5833d05be07ec7838d15836606dc68a8f029a930b7c0fd8d491e0616ec65c4d498c320b7c3d382791e0e06046618ce49a8f27ac3dc81c909aa04323d3c7a70992176c65c4d458c1e14642c18d439de214ba402c513197216ec2da864300da)) (q (ReplayFast.packedGroup 6 0x28044c186110b162b2a2a1c7d105be1eac1e383c9019a18e4017833f0662170c0c085430a7d2b4e1a78a258f86261e822872c929f0f2c19880310196026431c82f50b86093c0678d0d1e06038c31483f08f57186416f87ab1985096e5ac825a90233bc43e143db8ade0f6a407c22f0ab90f6e4fd89f3139e28041ed89be8f5712bc0fd46f18bb60b7c65c84cd078e0f24066802f067e0cc413c86f1176d1cee02e83748c63163c2f386308b9f10944a6443f84063b4a12dc3d9075a096c21f85cf05b20f242af85690fa21de450489e9140e27cc5008cc7075d173e21f825b07b21cec26085d7075a27a43d48a0913f6249c2e7858b0ef21d8c4f98709075d1cee12d83d9087e13042eb83ad13d21ea450489fb124e173c2c587630e120ebc4f984cd0e76144a21fc4c107b20b7c0fd83c707920334017833f066209e45db843f0de3097c29f443f875a0f6412d84c103f6282430684c10bae27a44e789fb084a16241a887470ec61d3438087090de210fc642818f07b91de626683150a251cee66b865187961cec63144378216226212dc4c107b2096c21b81fb0ef2194430785d7075a36aa328c3d904b610dc26081fb0ef2183c2eb83ad0e8e1d8c38087090e66362c2b486508ef3161c6f789808e77007c5c946518abe282c2be8a02886f13041d683c9086e09e416c8a24886f0f1c1e4802f019a13042eb83ad0ef210dc2948afa886f0f1c66b860f075a1d8c3288733086d19461e4802f078e03341d682df176e08fc4a783631bed096e26083d9075a1eac18182dd04b607ec5698c9f0a32183c2eb88111b321d1c3b1823f0e521c243ce86510bc2261c2b2873b136e203c78149878bae183c3a387551bb519462eb87630e1227b44c38425190a1794328816b05023c0a64fc3d90f56096c26081fb15a6183c2eb83ad0e8e1d8c3aa87010e12362c2af8c1d9fee3072569c3ad0b0e260449585db1016133464f8e0084b70b7430784c11e0e0eb41e383c9019a00c4017833f04f2093c0c08a6705b20b94781822f0502170c2ae8ad304b51eae30784c10bae1eac2c18d148e77175c140873b084a15944db4e01923e0ebc4904bd38aca270a3d5c60f0982175c1ec83ad0f5607ec5e987470ec61c0438487d11b1713044f289ff084a0ebc4f78473103610f25e9c9810fa30b6466b83ca8f57183c26085d7075a0f1c1e480cd005e1de43d582d90ec61d344f289ff1396248c38486f1013a0ebc1ee89ef069611bc4dd47ab875a0f1c06683c9005e1de40c084c10bfe183c2eb83ad0e8e1d8c3aa8733086e1f443d583ad050e0b6c11f8bd28fa3183c2eb87d113fd10de4e989cb0afa10da3bcc5851bc2299c4e9855f05be27343bc823f176d33ae28c85d5138a130c2ff8d8b0e8e1ca467545cf89821ea42e74d9b9b361cb2377c01d045d0f661ec86ef099237e2167c2cf0c5537fe28b85e31da537e630c86390b8216d465884a6859f0b3c33249818b06161c49148c98e461d4c79e46038bc626021ecc6ef099237e42ed880b119237e42b4860307b224743d489dd13c2275c4ef85870bc204226fcc60307b20eb46ff891d13ba27844ec8df90b0e33b439285630e6615f44ed4dff93c224744ee89d913be3fdc3a9872719da37e610188de8eff072c3bf48c99bf2144a301c6ef0992180c28988c90bb6202c6fcc0e91afa11cc0bd81d48c070f6430188c90f5a37e46f74bf58afa2fd26fccdf91bf715a45034df98f5213042eb83ad0b0e1d3439c857d1bef15a42af8a029bdf15a449447ad8ad2282a301c3d90dde1324464856b0982176c40585d70f5237e46f78dfb0c0637dc4f9460387b21bbc30c84c90ad637ec2ff81c918be180c3d689828c07161c3014dfb8bfe132430c89210392317c48987ad850e1eb26f7c7a90bae24ac50485870e8e1d546f74df98982175c4d88917135a37de2c387f48c0717842eb86029bdf3cf42af8a048f5b176c243842f0f5a1f162fe87c4929b175c7f646038972180a464c3d911911c1e08b8ba08d071c1c341814491931ea44a68927141227ec2c584c10bae1d1c3948aeb140e23a437188c89bb73cf47608980929b1ea44a64db39bb626c26ccc5830bae207c3a3872905ca26c42c789ab0aca1e744cf494d875a25346cc85830982175c6d5c81f0e8e1ca46d98daa9bc707246ecc1c1111d36ce2b285d71a8a1e746d9820311b536ce494856f123136ae6d48dab0b1e280c2b7879d137936ae50286e311d936a67cf892a9b33160c26085d71a2b1d1c3948d150aca1fd43ce89c29a2b175c26085830e8e1d543fa8c1c95d713042eb87f4929b13042eb83ad13fe248c2c3874d0e7215f44fc894d0bfe13042eb89ff13fa248c2f085870c051bbe1ec8aeb05d2298437782f3101224744e289dd13b2276c4bc85870986183c5658cf313bd2b2e2f585d50c05298616c8d148ddf2bac1ec8809075a2b2c26089cf124e20ec4fd8a0106a2027428b83dd14c21bba565c8091b3220142608da9159633cc4fe4da999e627426ccc8050c1e13042eb87230ea636645658f3d13f1366679e89cc95d72bac4b2c4c112c9345666b83c495d72bac4ee8aeb07b20eb468a855f0ad227846c5c60f14ce276c5fe8ca89a2b2bac1ec83ad1a2a27844ec89df0baa207c2c7856313b535be307903a9a93174c3e84d158ba6201430789c513c2) (ReplayFast.packedGroup 6 0x27cc4fd8cfd0ca232e44934651896218442c587230ea63cf43fa8a01101228222bec1fb0a4a1ce426785dd19721f42292c1fb06c3131c21584a70bba0d8223fc4bd10a90b3e30c82ce82fb032c2ee84cf02fa0f2c018802f003e0cf4241878682fb202c65c8cd682f707ec23581fb02f6032c0be8199899611fc0cc83c9006200bc00f833d0f0d066639c819882fb2d640be43e5805e0b640c082da82fb05ec29283c9067e0cf4018817d1e0e07ec2ee83ad13d627444fa8a0b0b0a13545c983e5140514c629884b509622b9a298cb0109762b72292cb5903f6348c0be89f502f6183c0fd8739135e27ac50584b10fa233f46a343dd8bf614942e8425b897a12dc580417d96b205f211fc9c9096a278a0bec17b109e0f2419e801f005e00c406581fb047e1e241e383c9006209e41728d0d1bc20b7419f802f019a3c1c1d687b703022ba412d817d1b1627c44f384d50ed5096e4ff8d8b13f108fe0bd884f078e07ec298817b109e0f7411f85190b060b7c1e4802f078e03342e983ad0f6e19420a2c077028908fe0bd884f078e0f2401783dd0afa0b7c06680c30ba62edc0ed823f04b61a5c2c28de1138e26844e4855f0392135466c89cc8d2f08fc1d68c9c84b70eb412d89d30abe0d8c502457d875a18743468a610bc2157c57c86970af90f760bd884f07b92be64f884b113cd213e0fd8d23109d2bc62c78fc295d32b7c2e1880e95bf093c7814a6193ca12c44f7484f83f61ce40bd81990c1e1f444c087b7103f174c82047f1839204323dbc4bd096e278a3c4c4cb0a2607443c3468d8d1a12c425d8ade8e731774267880a8d1b2ba425a8b028a0f10542834199899e17740cc4651976e08fc5f5419999720662299c5d31a6d14c606684cb0a610f966c2863487bb335c1e342cf850e1e620ccc4cf0a261944066853082f707ec2ee84c7101605ea0bec92b0ba6351410188ec82f707ec263817d07ca05ec0be81fb0856131c253816b01320eb41de8367089a157c08387ff135e280c42782cf125236ac4fa858710aa1a3439c857d1bf2282a0bdc17d03f605ec0cc842b098e0d9c2af844d094e0ef430e8099075a14cc16784bd13e20f743a987350afa37e44fb45338bba364c42784bd0fd906660fd8af914c105ee0be81fb0a6605ec30785d30ed21a3c1b3842b098e113408384a702d6066404d83f087bb3cf44f8417b8a6605ec0be43618c3232c2167c5131fce3b820bdc1fb0abe131c2ee861902f60b3c2c3892b124a36a41ee8f3c82f707ec21584c7094e0d841de817b01321f7c32146f38bc2178c578453383f6131c1f2817c8903157c4d543e59a4229821eec5e10ea23b14319417d83f6327c0be842b098e129c0bd816b075a24a440f8dab13fa26bc3dc8cfd0c1e27d43a3876907ca0724394868f032a065c0838259089a0d0c299417d993e05f40fd861d097a0f743c443338bf20cca1eec42b098e129c0bd881f098e177430c892107ba0b3c4fb43dd8a323fdc3a987270a5e080c471417d993e26040fd842b098e129c0bd817d05820f7437985d31bf21eda1b0c3610902113402983f08de7174c21584c7094e05ec30787470eaa1bcc6fc87f1103f32d428947f19fee27da3c4c46713dd1bce2e9860f0ed21a3c3a387290eaa10ac26384a702d605f42ee809910aa041c226834306d23b043e186190fe225fc79e82871b3227e21eec9810ba605ac30783ad1bee1d1c3b487550e521a3c3798def07ba328c42a8ddb020e207c431844d0f1209cc1a183f31e7a1fd4299859b1f423dca1eec9a107ba245a6fbc531078a00c4012801f08fe1e1a298c0c30a62144a6f7c92113920f7604e83dd03320d0c083844c9bb7272c04e89229b5712f44fa4d9d898612f457348c388da230a570c4bd15c1299625e84c314c92b862618ae09b3317ec1994d15897a130c5744c9f83f62be62638d20929f12f426189c88ef3130c4e54543898e10ac1ecc05d00b2113212dcde119fa183c4e989b113ee130c6e141fb84b627742a18569193e150c12d83d9075a275425b81fb129e0ba43bc85631a29253e2a1856304b6327c1ec89d5096e07ec66b89d913b6253c2ea83ad15f2278264fc5430ad2327a6c5c58f0afa3d8c7e14c9f8a86096c2b18cf3075a15bc64f4cff8bb2186414385f10ba1327e4f089d9138a37844ed89b50afa0d3467f454384b60f641d6854305d2327c2ed880b1a1a09e4266855f1a2b27544f0891d13ae276c2c38cc69a1b0f2413c82d899d7161c3914c9f993e150c174825b07b227545fe89df13c227643bc89d7096234da64fc54305d2096c1d68c9e998f13545c94c9f84f2183c4ef89e113b2378467546f18b063ed43e146358bf2203a2a1c25b07b2277c4d186350de2150c12d82f312f220244ed83d913aa3cf43ae86cf193e2714520c4cd1482144a64fc5830c1e12d456546f18c6a096c1ec8c9f13b21bc43e84c9f84b6277c4f08635193e133428981bd04b6268c661d0071fed327e28c825b13c20f644ef8bfd13aa0eb44e284b515f2276c2b289b5069a367231acb590c69150e2a189d88c6b0f6412d89d513ae12c41d689e109aa18d466181fb123a161c64f4cc3875a27142c28c9f8abe2e4c4ed463584b6275c1ec89d513c213544ef85e109622ff44ec85830c692e4e2be8f630c612bee2c587228f5727a44fd8927140e))) (q (q (ReplayFast.packedGroup 6 0xdda7ccc5170fad3e3606d8c529da307b47684f8b81961292408c58310213e1e27c86389f07176c2ee8b3c9e9318347a4454b8bd6152a7bfc6131db13df61018cec893b0cf424e83ca882f105c2524f4f9e9e3b227b9c0530159039607281d69c0f381c019464f8bca372c3278ff696570d2c25f858916553db62ee8617098e18aa7b1c4d50a993d8626281808153012c0544b458966109428c835102ba0ec45a24e838bae222a6bbce831ec235da07cc0f501f2129a741c1911aed35ce0c881891ae518f6202863c9c5317ac6e5c21f1d0536262eb84c10e452f8e6c48be303222daa6c4c18f03122dc26bccd79031e06246c44d799af206447144dbb9ab636ec0c58dca9aef361c0c48d769ec3063c7134f5f92fe080c4894525809e14927aac57b10513d2e01d807a9e8b31cc08942a9846a08c41548f429e83376c0894f3f8816364279dc78d06553ca601b807a9e4f05fc78ec01b1e393c960da817e842b0174019835f04293c760178372951307cc11748c1809a0462009c00d00260632453c8c11512070c45348c1839207044604f15844a3f5429f4f138662299a786c4c120753c2626386649e0b0fd420d421580ba085277bc4c11deb042c2204d438baa3fac2d285a31a851a0e34184408787102c1e14eeb896e1c8a76fc5d309861fd276ec5d309864102768c05d1c393b1e58c858915e53af60d68f869d733d0c1194ead834e211a751c3fd064a0dfa74fc1a702551076263841c9d371c845ec4e9988d21f7a74bc42f09e6119274ac5cd0b7e0ac2749cd1f0a8e34d2741c28305311e8e1fb87a2973b04f45ce4e818c2a104a3e1c5830f8539162628e449c6f183471b4e7f80ca3e9a677c06519dd314e1cb803d00f504960a087a3072a3bec09280110006314a077c08d01dd2bee2ea8afa8f4f175c3d34e7989d2144a08acf11022939d60e08e6a9cdf01340404e6d89da18e2735c4b7084a042c21e8f2906890bbe17780ce97b307245ec4e6989aa1d0a733c05101093996049809907dd398604a80990955395609a82b09c0f117c70347d1825e0ac2054c0df015108fe3e8823e87b712cc1ed4e5383760bf257ccaf9097212fc54c4e51810a2d22726c521093532662fe8c989c9709541374e49835a0bfa12ec24304b939162708d7c9b5f36bc684905119b50cce21483329c8711cc15f4e4186ce0fc271bc613133910b61af842d089929ae2c6858714d533d62fc8cf49c3b026470e44fd837613f23e7c6170f9d38d605e827e8f9f117c254c42f0f9d02ee05d84a89c570b641e24e2585b20f2a70fc1b101f604e2639c02d18e5387619880329c370f2428f83310a7d126e00e80310935382670489289c3315ec1234e13846237e258fc40d071925be58f896e9c1f299c25549098bc2407c7fb48f791ee242c20a88fc8dd715ec375477f89761dfa480c90106fa2422704c99b0486281a58fcb1f0486294a703c5fd19e9117e1448e0688a7117c22985d09c0f0a2c0194e05857e2d22701c4bb082a142a6d9cdb3135938062fe8433051617426fcc5fd1e7d37de78284869bdf016c08c4de1826e3be26edc0f701f21742587c90b043e2c3a631c0c905f90eee7748c6307763bb26ccc34f1021364e4cf85190f01362e52e834d14d9361606082fe9a9f39d473e857b1cf1351e2748808976f2edc3b14d45a08e18ca5d2c4d317490a6e1a6829a9a6f0d441a78a968f1332743c44d2387f609cc526476b896a2b92291c60f096a1daa1a0c5f90ba2148c1a044938b62124a21fc5190b0610fa690c13b057925ae2c5858312d533a639a83ad109533661a8834f15312d165a287249023183c408472d840621ba386c34f06f91b961a786e48a97087c2a546e58e1a2c221ccc72d0dca0e6241dc0e5010d2016402883a996b17546a24cb180a60462651c4d319e5327e2e987f4993b102c1e34c99886217425dbc70909251c36386870106f92c2e308860f15b51dfe20a877e95a318343078b1e94cf102c1e2495994ce16342c2895894cf2b442c38946909f299c42789269613109439f4b03884a3b2a580c01d00620dc23e2c5db0f892be654a84bb15490f9630783e495d31094809494b95d216142c3894a95d32b942c689608d371c1434d4acb8bc62812530c4b319d128be2f085e50bc628ba4b6c3c7081633ca42ac6110c1e27a2427c58d139d1f4625d84b1138d1eae2148d10851f0a3414780328f133c1c1e38c9908c91e1e308860f16111dae3b187091d951a5e19883c48ca319442c2858712a519464b6858d15e918d631a85850b0e254231ac96b0b1a2bca2e7d0490c65170e290851d1c4914960f8820c87cb18343088b0a87b718442e74199838604320bec3310791032e0fd852501960664292817b075a05f44f489f309620f941ed817b02fa273c1f289fb0b1214944f989e9096218442e18a0910120bcc5008acb1305170e2e985e109aa41621f2c63502f605f44e789f30a4a27a41e48331067e0f1c0618f070ad614fc1f289bf091e170c504463582f627cc29289e9096205f41e483ad05b218d41edca070ac60f6a31ac17b0a4a05f41e482d9006227cc19f8f0703f617fc4f484b1059e18d43d545c3882a135475c8ebd0726353a1f2c331067e14fc06686390b86097c1f2457d897612c456d417d8a4a05ec0fd85dd099e05f42be89e9140e) (ReplayFast.packedGroup 6 0x9cc096cce5025a32921a3c03d0bb20d1c61c80430cc6195c03d838b82761c421a3c03d0bba081c03d8655032219842a480431769081e2ee813b02863e6c33e41d5807a17645ff8c1b1ffe0e5c5b880430cc6195c03d815b82760afc60541319f4219f2096c32307aa1baa093c5db0c4e09ec321867501261aea00ac5d904f204b400a8161057d0056093801501b631fa00ac12d01e62f2409385db0dae30a40ea8021004e190c0ad8c0b028203ac017801b0bba31fc00a837518ea2d04098415b82b6177408b41d5825a17740ea813b022d0756066812d01e62f240938021004e06ec7df8c831816081c0ea8c74840f0364017801b0bb617741ba839b18ee23cc63f41d5824e0084013812d01e603d45f88fbf181603645e480eb164204c66298c7e825b008401385bb0b7209ec0ea8105025a06cc067412d8b7616e40ea81050262049c13c85d9025a0afc2ed86d7185231fc06d80eb005e006c01685dd040d07562ec8279025a0afc33e80fb044e06ac0ea422797e2062460541d584f204b413d81d48263049c13c85d9025a0afc33e827b027e050c5e48c01181504b609885bb0b7204b40d98104826304c407585db0dae049c01080270c862d2c1f9813b005e006c2ee822718722e845df8039068e0e3c03d86530cba3e4437d883f083630ec1e6840b06ee30d41e78c2c868f0fcc2ed85b50bba16e41ba8c2d072e314c32e86fb08360f3c61a840b08121192113c5bb0b72041413c80eb0bb6049c01080270c862d2c09d802f003600b42ee863b040f00541ba83f30bb617642b88207044e194c7a58b8118a60e5462685571915089e2ec85db0ae215041f98f910da2089c1a3838b0a8216dc2da880f0526048c05a81a70b361dc43da83951a091ed62ec89c0868f150464b8c5d18ae155c65042279f2a08dc1138e3d1a060a4c7b28c70840f15045ee8bcd1f6a314c2ab865317863e5411b8e3c802b049c01d83f301d600bc00d802d0bb6177412b838f073e01ec32986550cba3e447ca86fb08360f341bb8565046200545ee8bd11786151c7da4015802a313441f83cf18b2102c62840158d3200ec03185dd046e078c103801519160d441a387b50c7d005641f8015192e32dc1e7840b195518ee093803b01d600840138643169604ec017801b005a2f5c5a786531f222d4c1cf8c9b107e32bc2058565194a08c404883250c7631525a9c3f300c6176c2ec85dd06ea32442b88cb30a82315c64d8409081a155c6528caf18aa069c13a8fc8969f049c017801b0bb617642ee8f4b17020e3c62a83750ae2155c648839319352d2e06d80d90f8f306c0b28c7e8cfb176415f8ba6824f006c13d8c21024d08ae23b8082824f2d5c00d802f0bb61774093812f874a0dd2093c67d045609e413d8b4b0036404c804812f005a16d42dd8b5f07f6049c2b282310f8d049e00d9013201204bc5978293027603ac2ed85d90ae215045a98b4f06420e0436e8efb024d2d4e010802707163efa33ec22b04f209ec00d9013201204bc01785db0b6a16ec2ec85dd071e0dd42b88b4b07222d3c2ab87c6845709e413d801b202640240978b2f0526176c36b8b3b027603ac01785d90bba2cdc5a9838f06ea15c40cf8123169615045af867d07223d9c5a78557167e09d40f1822a96a709e413d8b5b16a540262ec82b7168d2d6e00d901302c22d1a5a9cb3701ba176c36b8b3b04f209ec00d9013005e17745ad8b5f07f62d4c37b841b079a0ddc5a583d7014e2c8a5a9cb5f165200bc01080270b7616e412b8fa903222c8c1318b4304e60794123857b16a6102c77680cf094204b40824b5b96522cdc00d901302762d6c3af86f91f5a4022809cf931fd54026075818920122fc407d883f179140262ec82bf056e0a4c097874f02ce2cba04fcbaf16c62e845da8bb107ee010406b83d1013e2db65b6841a982f0f440c88c168e77176c31385dd04de36f439d4fed9fd23f541374feb8bb20afc5a34dbd8062007c6de4f8380ae3e0a7f3c6250bb617741b7805d07da0cc41ba4f3f87e22e0c6458ce50e7a0f446464e658bba04ec08b81d5057e302c0a18ba69c5b12f40ef4cef9ef633bc710c01106fd23ce1fc812490e706cc16d487190e2070c0e088f290e321cc0e488709b9304040bf4dc58b1225026bac0e717ab059c0434acf81ce210e02880829063039c043449987c2126479f48238982130c56745238b0a148a3f5c425021610f23f0c2430132024c04b8095013a367c6ba83b102e6208a0b6c7eb0fc21ff41d88099012602540b6883117aa38b2418c099012602540b68dc4905f133c1b38e648efb1df441884b1105d1df625a84bb1085031e3be87428177185c06380c50132025405d4dc3897a370a6dcd0311b7136066c08e21031e37226c1c097012a0a1c16d46b1831e360a166c2cd0d613f962258374895b10bc25642d1899e0d9c1688eee9e4b183c2c284c30e45291e25e84c1148d10d6017843518da3c942524aff897a29c253cc6150c551dae25e84b714f115f62be876b15fd310e1b68c429fbf09bc7e6c0e3014d3f1e2798b589a8b35141834fc3897a1c8a7dccfb913bd3eee1ca8c309f730d444e84fb597ae2f445e680db18ad3ec60768126844f078c11b82269f5f0f8c6334fa793fa23ac10189289f47238c4f7820312413e860c88b7e8c8f191c7514f9f87c6)) (q (ReplayFast.packedGroup 6 0x2d9c0f98b70808700d406d8023000e00ec096807b0caa198412b8ff900860f340ad827904f604b40118257029600d406d8007007601ec32a866100863fe43298f91002a17642ee82b7052607540d5811b0292406c02d8c11179a07ce0cf8128835704b40118257006a036c7fc83d1079a001c01d807b0caa198402180150c4a17742dc8bad03562ec20eac14b079a18942ee85b90322059460b8c1103570cc40fd415b8bb617741a38c74829717642ee82bf022e19f40c8818f18162fe45f8412d84f609e409d865f0bb204ec15f85dd1cca045c33e8191027e302c0d58bc8806b176413c869f0bb209e43318023002a177412b80350236007c02d8b8d01a6081a01acbb5171a06443e340238c4e001c0ff826f002a18942ed85d90bba09e412b838f0ae215040118b8d196600d462a806f0aae07cc64d839319220dbc1f68e1d00b62ed463f82bf02ca064460d4035846e38f434e86990409008e2ec85db071e15c400380150bba09e406d8397072a008c01a812d02760afc2078c771bde19f422e813f179104b62ec85db0ae22e04096855718ee0afc0b08165175e0644609412d8bb2311c15f816102ca2e8c0c88c02806b0e541cb838f0bb6177412b86530caa1c4c330873d079a105420883d106de323464584091db601c422a8127091232540cd84dc8047150432f8b95170a04ec2ab8b79046e2e047b88e3c800f176c2ec803503aa04b4003838f072e056c2b84007825a036c01a81d504be36f42ed814b004609e42c8865f0276199c0038b8318a6197437d841b07e60fe41fb8b9119a606ba003c03503aa097c6de812d0b2209e432f86670276036c2ed85dd00ba084c0f58b79172a0fec5a8841b170a1be42a38fbd0cae001c3ab46678bb617741e6866700ba0dda333c3cd0276036c5c183cf18a62e243298f8f172a33941fd8b9f17091646096803503aa097c6de85db0296008c00a86250bba16e413d827904ae1aec1f8859107a20f5c0fd8c8c881f1764207459181b617642ee8ff90e7a04ec33382bf1f36164235dc0db0bb617642ee805d06ee0f347fc873d0276199c15f8def0b2319f437d813f08362f241f98b72825b00d40ea825f1b7a176c2ee827904ae1aec096873b00ba0e3c1bb83cd171a034c7fc412d825a1642103cff9079a081a096c1d504be00d431285db0bb20e3c2b8854102b62e3463583f119660e4c139812d1935164601a8b8d04f21aec12b80d30b223fe235dc5d90d3f04ec331c2bf18fd164601a85911719197e2ec82bf16fd16461e6803503aa097c6de8015040f081c65283d51921103e15f8c74840f18942ee85b903f70f1453383c9019a07ec0bf84a683ab30e401a8b75006e07540698279071604ec03d865d0df6095c7fc83cd0046176c2ee827b07a20f5c61a8c2d0662081c1bb8c3100b60fdc5d0841f031e13fc42b8be6871717643884207873a075401a8b7501a6176c2ee825706de0f3461e873d07f62db20eac03516ea034c045862704de018c31285db0bb2177413d8257071e15c461c8c3d072e0e541fd8c2d1862334c1b78557079a0fb4611873d081209d432f8675033618ba01ac26903aa081c01a838f072e3e0c6164035840e075401a826904c60e2c0518057185a309461e8ce507f630d4191c323081d0e2e103807103aa00d41348263184a023c01180630c4a176c2ee827b014e0f345a88c3d07d20fec13984090b22066c63c420783aa09a4618839507ee00d41318c2504f630f410383c7186a15ec1928c67079a0e2c20d43c780ae176c2ee83c6840f09a41318c25187a0754618839507ee00d404980230bb209ec13c8c2d0642103c61a820700de032461185471cca315a103c207081606ba207c3cf0b3615ec1c5c6f70cf60ed2103c5b50c723efc75e80cb081d07561348c38806b09a406d8c38804709e401180d901a62ffc7ff8b708047176c2ec81d500460e3c2b8803504d230b461c8f831f7500d61c780630bb6177412b815b185a30e461e836f072a0f3461884550aae2d4461d8c2304ea2dd401a837b03422ffa0adc38f0c4a095c12f8fe719220fc46328c97072a09cc6458f3f0aae339432f8c4d191a1aac0f48e188047075400a85db0bba09e412b80231872324460d8fff04be01741038b8d1b7a1ebc7fc402383aa00542ee838b0cc6008c6088b83032215245d6402384be36f42ed85d90bba09e412b805d06ee0f340118b7102b63fe2011c5db00ba084c01185dd04be36f41bb83cd002a09e412b82070a923fe45b1803900f6197437d869f03122daa34fc75f08362e441f981b5024d198e2ee8bff185a2dd40c88ba10c77016c08d438b83aa176c2ee8269185a015c1c583c786623e7a1c5c1d504d230b402b8279071600542ee8c35078e01ec01c811b17410f1e1fa85db0bba197437d841b079a0d1e1d2836e83ab09e412b803d03aa0d1c1348c39072e0e2c03d86570cba1be41e3859b18690f1e1348c39002a177437d875f1876102c31d83c70146046c34f8ba103122f9a31dc4a10c762f9a1c5c5d9071518ee2ee818917420e6e029811a868f095c13c81d5007a0d0c00a862507e20d1c5c68b75072e097c1038dbd00f6197437d875f07362e422cdc3cf1e090e6e5ca83fb14ce106c1e78b88868f00542ed85d904f2095c1a3838f072e0e4c2b88c391966326c2a0825f18d6) (q (ReplayFast.packedGroup 6 0xea41cd45b98752354c060813b0cc632ec7c9801d044e08ba1d4c5b9075232ec33180748b730304117801d0b7204ec7c98663197516e611a85571ac608bc00e80c100ea020c5448d5d011e066c6b5840504e60e3c18b85b91aad0ea633e85410aae35ac6b1838181820ea46b082931ace1014190839107021b740d981bb1df63e5c74f8d688cfb03041c1c23103730074610407580ea04a60d5823480eb197c6b585571ac6101465d80751abe0d1c2b182b680eb358c6b5854103360a4c094867f0dc20e0c1c28075001a004473f82730371198e3318667835a355a331c1410cbf06dc6a945c188ba358a24ec29315123574139808f045e07ac6ac801d046a066c060849d01060cf41c78d63080a16e667780dd1acd127665d8903080a12722c8ccbb01b207ac7058fd51ac615046b5840518ae3ddc6b0450f852608ba24ec5571ac506e60dc8d5c8937150412244639faa08d41d18d588843002400586a0882310142038d6303ef11546b441539ace0fdc1fc81531ac507d60fa81f716ca2d8c037440f827605041e3c1391aa50e9e1fc88f880d701ac07380ce874708dc6af82a71ab50e6e6af82a71aa50dde1d58d751abd0d1e1888d5e867b28f406183a30062155c1c64291835a307a116c0db00f908ae1ca839119761acc6b04227854e357a103c40507050816377808283f709cc42041f383e617040fd80cd081618e417e41fb867a10bc1e541f381960756205849c83732a240d5c2a31abd05de14981679aba3d946aa415b88b2354a0abc3950c79054e2318d68829f054c6ab8177029e03ec6aa81a51ad20c4c34a8d8509d207620a9c19d1aaa055c70f414b82a6357a021c60f0085052643e81478b1a22b2098c58b0b12254a093c58910f1027e6bb8dbe80df116c22885d080a310dc459404b90ea042c48e40438c22184c52440359f6637ca011c0231bfa0f546b3402387ae0f3c6b2401581b62d842cd400f806207dc24d8376800f09e4003800f002a3fac59b8165000e2d1c00ac2790292003c18b8c0a801f001c00a85dd04f2003c1499009004609e42ec800f05260adc5d38fa104f2003c1498007201209ec025814a801f06f40038279001e04c401a8feb2012010c1518168808709e400380352012003c00a862702b63fb4116804300b2316a021c00f000e00d43138b2304de292c16b818b166500d600a85dd0046003c0a38279029204c43138035151208bc5e48c29174e09bc63081e100ca03b43a780450f16023c33b83a1074e18fc63b832118e900d6007814704f201bc0de8007002a189c13d82570296007402580510462155c021803504de3f141d581670376049c2058be3175a0e4404f41678c4a17642ee85b90a2637da0a5c22b2025051e02781468263001c13d82790262052a0adc5dd0735051e2ed8a80801f001c13c800f167e0524623400f801e051c13c800702973fac0999008828f003c13d82790263051c0aa8149148a04c20a4c5d9029100d65c28191175d003e00780070bb209e401a82bf02962c8c0c881611651052e13c85d9001e00d40a4c167057d04b600f838c80872e340c88bb4806b001c00a85b50b76177413c82b120122dfc0c88ba70047057c460400f8046001c2da85bb04f20ac400790088047008c131812d000e176413c82bf0292010c01a414982762cbc5a18b57011e03741fd8bee8087012c3a04035827604b42ed85b70b6a17642ae857102c20eac5978b4316ae2ca40cf808f01ba0fec0768e7e8047001c5af800f87561e2a003c0150bb209e4003802304c6003c15f82b702760a4c15182a5006a03640218bf3025b09c413a8c70808703640318c411786010c62a8c5d011e067c77d8d22808717745e1874f07362e8a01ac00f04f2176415b82a3006a0a4c15f813b0046098c0038c07180609c45f980db183500d613c85d90522003e0118007002a177413d8279001e0e6c021867d18022f240ec813f18fe036c01a4043801e05442ee80150046003c1cd800704f609e45d38bc9027631fc5a58035035a076a01ac4ff0a1e320c1fc80350ca61bd46da8148806b320c0d38f91108d003e01180150bba003c1cd8ba6801f003c039810702d201b40218625001e04ec0118263000e018c6308c0b03ca036463f85130372049c1f9840d190e31dc0a583950ca63d2a007c5dd002a008c6588279181619f40038227008613fc312827b18fe144c0da8035001e139c0934035828603647a5865d0df610841e680348087008c00380150bb2177413c8c0b01b2010c658867d0286121c1c78c7f1e9604b432e8f910df6056c3af8c8282b711645ce8bc8825b00ec37a865301b217642ee8487071e01ec3af8141190611645e4404398160364003802304c631840f280630276010c11b8c4700de31fc64383fb0296194c7a58c53071e0e540968c74829709cc04782570d5618bc123819b034215ec0938c83081631ea0a4c5db0bba3d2c629838f06de31d2021c13b1816036400380230076005413d80790cba1bec01a83cd008631d41e38c7b18fe0fd420d838f072a04b67c18c76808731fc6438397165900d631285dd0b72319c0538c75003e31fc1cb81fb0b3631ea011c007007609e4011803501b604b403d86531f22010c5bf865f0bb20adc0a4829316c605940ab8b710e9e2d9a0a4c5d9056e0a4c32f81492036) (ReplayFast.packedGroup 6 0x35ac2bd87bc802b359c023807106ee32ec03a8675042210246b08d65007a0e5c00a4047808e358c0b88377197601d46b3814b072a0fdc03e8d6517163ef437c815b1aba025c5d98d5b083635ac7d9827502ae084411b8d5882b70d1c03e8d651ac60ddc65d8d67072a011c03a815b1ab6204c5d985651eaa35aa0adc17106ee32ec5c586d91f5207a46b59033070101f6023807501322ecc6ad8d671ac60ddc65d8d6b04ea055c11b8d5900fa09e45bd8f1a80fb0ddc65d8d6b1ace09d40ab82371ab22d945b190351aba01f46b4815b0c56099c1078f4d0a7a0fc4533415b86ee32ec13a8157046e356481a8d5d00fa35a41fb814b02e201d424c8d6118ae04ec286815b03b9011e6b1817116ca2d8c1f981f50c52089c1178d6b1ace07dc6ad82251fda08ac2aa85650abe09446b281f3008e1742128c37719760e540a58b8b1f7a1be42cd841b1ac20f34124c44706dd07de12b83f306ee32ec13a8157046e356412f8d5d00fa07a40fb415786ee32ec0a58156845f09e4113422b95123d4c1374227868e335a0facd6316ca2d8c11381f519ad089e12b817107e60ddc65d8b6516c635ac6b3862b04c2099c6ae8d5903ca01f40fbc1fb1ad215ec2dc41f597b6357a0c9c395045905c66b383471ad605c46ad85471ac615041cf83791aca1004048807104ea0ddc65d8063002601d45b28b630296064c33a827f081a097c1308d691ab218ac11b81e3007607d47e08f5b1f9e04ec1118c1f0526103c6ab41f58342069c6ab8d530a2237320c9c14b068e35ac0b88d5b0a8e358c2a0839f06f23594200809104ea0ddc65d8d5d03d2064c6b0832f17ca2c7c66b8d6904ae0e048158c3f0679064e2008397064505d603880cf00560e320b8cd670a823fa46ae80751ad609cc047881301fe358c1bb8cbb1faa356401d823103c20fcc0318013029601f46b4840b1aca0c942bd819319ae095c7f6838305be1abc35a8fa902fe190412490251aaa05d40b8419386ee32ec7ea8d59007608c40f0823500c62d945b182e511d20e8c6a98d5f03260aa424f8d5481ff155c0fa8230808f0a7c6af4013805e07dc6b180471aaa004c1f9840307fa35a46b284a10795004e6b582511ad2156c0fb8d6301fe354c24d80eb0036009c03a8d670026355c0cf8125197601ac073840b1f26359409d80911ef5004e00982511ad200846b3822f1ab6126c0fb8d630a8e009c18b81af062a08ac65d840b19ae1db411b8d650dbe356438b825f07521662009cd6703ee358c1178d5b0a8e156c07f8d530936004c0cf8d57062e089a17fc4ff0831094601682511ab6143c1288d5b01fe354c0d380471aaa126c075855b1f4a023c6ae82d71495094612881f71ac635ac2a380ff1aa6069c24d80eb0ab610847d2425189a6011c6aa80ff1aa6126c07580750526357c1888f6505fe3574679808f0ab6069c6908f7a802731f40098384808f35ac2ad80ff1aa608bc6ad8d5f03ee358c20281a3093602340328ff10e2e09442a38075008d09460fb8d63080a03fc6a981a3011a126c07582930ab63e92117c02d035608ba0fbc0ff1aa6008401381f7034e067c6b48d57081a3efa0fbc0ff1aa607dc6af859104a215041498065093600bc00d8021004e01d45b28b630622359c17f82f9029618b42f9828f0a9e17446b581031aaa0234338459188aa359c1fc8d6884a300bc128839f071909460fb829301fe354c24d80eb0036030c1f9840d081235a46b28d67034e02440a58d5f1ef604ec1cf80810d2a32ec0a08d5683ef03fc6a9849b01d607dc1f9840d081235a46b28d67034e02440a58fa483ef359c0fb814b005e0e7c1c68541086603fc6a9849b01d62d945b181a707f23e9404684211aaa356c080855883bb07746ab4227845618f465d40ff8b2203fc07e802f16ca2d8c1138d63073e293a113c027004201d42c880cf01a2089c6ad806701f63554046849b01d600bc6b58547080a01ac7df8cbb1aae359c0ce8d5f149a09445e586871aca0b040bc84890795197e1528d5e8b2303ec07e80c30ab616446af8bcb06220b6c13f45b9881635922c8c591029e357a2c8c591081600b406582548b2303ec6aa808d09360fcc1138d5b00ce293434380eb005a359412a82c10f3e11646b4455b8296359a113c2270b2115662ac855b0ba11646016822e8937118c016822f0356118e6ad82751ad5053e152814e874f06841d343a98af635720adc3f70296315c0a0815a873710641e68edb0912137203ec07d034e06846a98d57068e01d40a88c1e80fb0e540a5840500d209cc0478a4d0c5e19cc77d86530dc20e6c1d485471ab63f5411a8d59052600ec03e84631aa6388474f43a9811e09cc2028069029619a21cdc069029619cc370849a87073fa41188d5d03c20e061398e1881df04ec80140758706359c0a583a91ac601d46ad845508ba35a46b58d530702198c13a80ef0735052e06d80dd02950ea61d4865e893b0e445cf43a99ace06b46ab83f701ba04941c1ccbb01820eac5ea8d5e8703101c6b5433d88ba354a0a5cd57062e32ea03ac1b700ea052c6b58d5301820cf46b183810a820e0a19ec33d0aae08c203ac6671aa635ac65d814100ea00ec2c88d5880eb198c03a80d9093a2cc41cdc1b31aa9052e11780c1037101d606083a91aa616e403a839b045e00740a58f928737)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28043d884050ade26fc1f78383139d0fbe4cc87b108c2277421083ee88c323a42ea83a9080a059c17089270b163bc4371442183a227cc0e1856f137e23a41d484051cd60d3c08589e9088213243818d010e561b8c4934399882a0e6220dc58b2075105e27b863887331e041a68398882305ac255440f869e042c341440d8ee22822202c1d1097a27ca1f7c47911290f4e25b8173176d0e0628e8eee86d3070418340e58bae03921a3c821135907461b481d108e2281a0e8c1d1139e12fc23789bf069611cc44a83470702202450085e30c021d4c37f8ef487030f4c1c08a0687a707444e784c30f5211bc4df85690ac627ec1c18a00874715a44fd43838baa145c2c48ef10f0107461c18471140e07441a38a01135a3cf43ae86cf14810e0e1a388090702158c5034381870607441a38381139e0ddc2398c1e87030da41d184c308de26fc1a583808747282437f8bb883a311bc4df8b251412074431484cb099a13144ee89cf165627ec68683a283a32c9450485d3068e18347fb87530eaa1a2437f83a907a6273c1bb81bd03a2119c44a89dd02161304816819513d205ac72243d3879a130c3a3884f0b123bfc2ed89fa878f17747ac43a394120d1c7fb87530dfe0e8c4e784cd07d23b3c1a184a506fa27a21d1c3a306fa30ac4f443a98c32185c3c688b5133205cc4f4438386d228242f0834707060e8c4e78377037a073c64789ac87470d2c1a889bf0ad627ea1c1c4c11412178430087530dfe0e06220810b08e622521bbc4cd0a250d1e27384eb08e2281c1a3875d0d9e1fe43fe8f1b20010da623389dc868f3fdc2748a08867f150c5b4433d89920efc1ae83ee82030a1c0808c26866b17542eb8aa68667023c7eb432380b63f9208ac05b0896045218bc44b022d088611082b08627393c70681411a3d0aa628b8cd0852f135479542678c260a0c3514261993e3fdc3b8875d0a020cd2128c4bb0a0d04961fb8124848b160c6cc422f8bb6313c3e7422b9e721dd4360870b09260b1a091c40b0245089e0bf8185036a1292112cd4107a234fa111c9db0216224a108c0e1015507ee1f884c907960faa0fbc3cf07a62c120fac7470b5614b20f9c2e11ed9077620b8ffa838f014c05341ab835611ac50541ab9412133c4e984c707ca16142e984af208106a62d3903a83270b5c24f418d809e02120bbc613207505c619f83c882cf133c65f415b86d208620abc5ab1da5052e4f18b250295054e0e08820829f169c2d184c11da9052e2f089ec82530fc41f6812386620f2a090c5a3103d0396260810b1da902e6017829680fb042c4ea40799c2e37ac09f8d3880eb06a407240478856178422683430de1005609d81171b5d004e1f1817c801703d40c04009809a2fa2002c0dd17bd000e0018463000602e40024003800610446b540038006356c002c1ab00fa354c00a80d106ee32ec11a80e90aae359c6ab81251ac5000e004807d1aa600146ac81e30006004c3298f950446357c00a80d106ee32ec0318141008e355c31783130015004e0028d5906ee32ec01d800300fa354c00a80d100f205040748d56800b000c03e8d53002a02fc1bb8cbb002600240a08d571f56048432980751ac200143528f670dc2048c04780911aba3b446b2412386ee32ec00a807d1aa605046ab8fab01a230fc6b484551ac60e545be8192800b000c00a807d1aa60ddc65d80090282355c7d581210ca601d46b0805d000a357c189813b16b900161bb8cbb00ea358400a80bf017a004c0f080050066064c1978d6282430ddc65d807d1aa600246af81411aae0c4c001801501a2018c0098f95001618bc02381a30dce35547e28d5c8017023c046800b1aba35540e382228013000c03e8d53002a03441bb8cbb01d2355c0cf865b1abe0a4c1888009011e02340b3400980fa354c00a80e91aae067c06883771976018c689400380fa354c00a80d106ee32ec03182371ab2357c07483111ace355c0a0819f001218bc329812100063dea004c07d1aa600540748d57033e0ddc65d8141011e02340bb80088243005406880c3017e02f41bb8cbb00262d945b18c5300f635841ca853d00ba358c5a8860917ca0cbc23682bd08be0cca004c0151ace01f46a980d106ee32ec04780091aba048c1088efb1ac21964629407d8cbe01f207fc50309bd01f603e8d5b025217e407f407d8b8201f47c78d6706ee32ec1ca876d1ad503fe03e8f8f1ace0ddc65d8b6516c604a42a08d6d08c2358c0a9824480fb1bd400a80e91aae359c1bb8cbb08ba11646b18d69072a1d7a03ac03d072e08b2023c293002601d409d8121078d0056023801501fe356a00acd67002a0fec6b540159ad6053c023807100ea00546b28099019d00560b880151aba09c46b3814b06ee32ec031807d029e00546ae81e91abe011c038817100ea02dc18880cf04fe02646b582571aca15ec0fd414f802a357413883771976357c6b3814b008e05c403183f3081a10246b48d651ad601f40a781a71aa501f62bd808f106900561bb8cbb002a357c11b8d59062240d200acd670296011c038817100ea357c03e8675002a0fcc20684091ab235a46b28d6b03c6024471e82751ece055c0c6407d9abe359c0a5804700e205c41bb8cbb00c601d46ae808f04e2340c7b3807d019e0fcc2068ff11ad2055e0a78c3f1aa501f66ae80991aca) (ReplayFast.packedGroup 6 0xe644fa42a98c1a1fc44fa426184c20094154426184c20b844d342618c5210bc02884a709a63f1c2858629085e014425384d3004a174c30684bd0fe10146012805109a609841b48c9f097a3f1c285c7770b710da67e38369097a27da1b4c2df1f8e26741708fc71362009413085d31f8e184c391871d00a2134c5ec89f684c30144269810505c226bc4fa8bd903921932028c10505c20094285846908ee01447e38a0b0c1a0da44ef4051885e0b7c61984650a1611dc1d0846905c207640828fc7004a098445382bf022e00540288dce84c318347fb8c9f0ea606cc1308d8913ad142e2178629094a0b7c61984650c4e188c28545558c4e188c2ac450b866e10242e18a4e855312f464f422f897a207a082c4711f8e0b7c117846b004a0b840828a47131a26744c789930c1a13c42b7898a820b18a4235894f0c260aa40828d890d920c1c0e081c90a0f11e444741058c2627844eb81c9060e2cd436486c70b3a16843608ec51e5a041416342a99342269c4d185d70e9a1cac278899f0ada159c4d482a9135513c66c4871d0bae0d2c20a87a70a1606441ef43698bae3624364871d0982187c34884f1134e0da444744f189e23cbc44244f1898218a40e1810b1e5604140ca422f85c20b7c012822e84d71734110422f88e211e40ec846b022e182431485ab0ade17bc21786270c4615a42b185070f0636bc26984f503f63fec1d681d111322e4c44941fb9b923c640bf41b389822bfa012c0250ade06cc2698fc70b2207ec2aa42278aea091a0fdc0250c520b7c21a81b309e209ac1d281fa81f3179c1134025845e009407c84790f7103e631481b309ea13c427080f9085e398424387970c85141e314829f9c62399c1f8422f804a06cc2698fc70ee2193c4ff40258366115427084d30a0e3f1c2fe842f05c2188c2b485f9004a08bc3e2851d053e1572117c22f136236cc030463d94e6163c53a422f8ee227dc65e8bd8804b18a417085910a0e3f1c0d980250c7a13842178e61105608bc28e833d83a226bc50589f51406179c2c7822783923512012c507085e0b7c314862700620094017801f0a3e089c70e833d093d17e60d985690c520b7c2d584f509a6141c7e385fd0b2210bc73082e10c4e188c63185f90b9a37247fd833d066208bc2aa433d8b9a06cc26985071f8e164421786291cc2189c311853f171e082c22f833d0aa917e63e282208ab727bc0e489a88367141c21782df0c5235f46198ef9094a189c31181b31b920e7c3b9450785be0b8431485f90a0e199222bcccf150904162698d9481f311ac16f842f0ab603e42798f0918661e9477c40f985c2156c16f865b18c6188c313862901f210d422b842f1cc2197c0ad85ab0066117c80881048cbf18a416f86630cbd15662ac82b08cc711546be81b30239197e07c82e10ab60b7c631862910d610bc73085ab1df213d4321465b88da0b8415f455b85be0b842ad82fa8c9f160c0e8455b9e12141e0d982f888af17f421782891e8616ac15840f981f21154672850681f318a417082df0b22119c23589d11342115c23685ab085e3be407c844d03ba02e453340f98c520b7c07c8469085e156c78e82268ab718a417082df0b2216ac233846b13a2268422b842f1e263be222bc97718d2272207cc59101f20d9c16f846b0ab6115c31ec4d30aab274c3b889d088af18a428382df0b5603e41b3842f0aaa0b8407c82df06ce156c2fe82fa81f310bc314844d08da18f42df845701f118f6314846905be11ac217844d08da16ac327851d0f0613cc31e464f8c4e188c6218f408c7b0b8431386230b9a14742fc82bf044117e616f82e105f50fbe1f78a85038222f22f9c0851b5d03e662180f90225170e0d98dc88b8316ac3c145b99e7227da2d5c459186635f22cdc5f90bde15c22ccc16b1dc916462c281d08ab710bc2798f090bea141c619855599ca1192113c227095514b625987ea886b0efc21a425d8b0e0972187c3fd061d12761fb849c840b039c102400982be0022287c0d31e51074e26681d28a0f131c6c645018bea3e1a26fc4b915a512a62c18a24893f185c254449b8a3e170a24cc4b315d10f7614483dc8927038463344638ba627aa230c0591e6910861f1844488370c34315440f89423bb2202d0571d550fbe0e181c911450d1e25d83511e9d07de2e981f684ef32f479541f7884a1da41ed870f03ee12420e8c3a3140e074413b834683a309dc4d681d1039227ca1d4c1c91c590e8e1d1847911d222540e889f3097a10821ccc77b17b109de0e889f307322824202827713f615a450385d30fea09e442783ef0abe28042f386010ea61c2c1d482e51332103c26484cf13d227740b98ae8881f0c3420943ef84ee27ec2af827713f628046fd88e913060e6450484050ba6193c3fa899904ee27ec2ed880b03a227cc1cc8a0907de13544f484c9081b09e442743ef881a0e6613b89fb1bf623a413b89fb0abe280479e87510d72178c13b89fb0abe280417482ed1332372c4c1427787de103c2fa8f870732281c20287f90ffa0bb417789830bca106c13b8926881f0ba43d843ef8732281c20287a914121784300875315f609e4493439988f223a42b18a010a2e0fbc20281d113e622540e1856f137e01dc1cc89cf0e72103c4ee43ef8ac60fba210c1d113e6070c2b7846b137e277403b840e87df)) (q (ReplayFast.packedGroup 6 0x3a6408c846f20c515de2bb8e768af339dc73885778a8e39f22b6c4b72039156e141897c8ab30f4439e454b8a9636e22aac555031e062c6eb4555800606246c7454f812a2fda2a5cd81032206246b8425d8d6e09722a4c09d000514ce64c8e0687f70fdc1fd83f51d75142e2a4863b0a7d141e306861314a5136e0b08316848f07a4138824689b317745de449791da1256101892a868b18341c141cd836e04e20b6c3ed039a0fa20a5c14b15da16344b3414b8b1616244a8410d92d6259c2c38b188203145c3c0407d85161c52028c1c31cd50096080846b05be009402887b700fa263c2b7898b0bae15a44ca824503a101f6080846b004a01f40b989d508f20094080807d02e601444f1888d05c2076416f810d039210e40858117147d04364d28173131101f6080834500a2009416f82e1021a05b4235807d131211e40a5407d88f2134c23585ef0ade040c0b6807d03a207640e48be10ade221c3db8117111636dc1228569103501f62f7856f09a6040c0b681cb03b211ac08b8db700fa13540e581d9022e36dc0858cf313c105b64d3899313c611e444781c108d639ac4eb410d8202014401282e1021a05b44d381c10a0d05b62b7856908d605b40e489a5133e1b944d1416d93de279423589a902da2762081c185030633ec081802f019a0e34232410d82020b7c0128051021904a623c8886821b15bc3db81d1021a26e4094834b8ad227ba094c5d5048a11ac4eb410d83a2010c094856913ca17542c1810c825304a47ed42c78baa2042094c6c10e162c2439f84950b3e16c43918579059611ac4c741058c5204a2080c2e100a2041401289eb13ea26bc0e487b71f0a0b7c4cd81730d821c2c16382c90b4216c480e8101092d0d160828051004a158c4fa89eb068a134c26a880914150d16082856305be266c01289eb02e60b844d7805113ea07247c282678d821c2c16385b10e7d052e44281c30295053e2fa832f1f0e0e32082c10500a2009416f82e104ce053c4c9898913220d14236898e868b07246498326829f00940288105068a13644f1814f13ad0d1601282e1068a12cc4d2434584ce0b84082834b068913662368266869707240a7834a868b0d14345868f0e021b341938307069711b44d1426780a20094170810505be099c441888d111e22140b981c9069611fa133c2df04ce0b8426d898884cf014401282e1020a099c4d389e303820d141a5c68f1e6d099e01282e1020a070c13388211349099e0e1834519f21a2a0b6cb090e362f62082c05102da00941708267020a275c25989a284cf269425989e2820b13640b98051004a1edc26c8613103e181c3a986c10e16041464241b592fa12cc4b9416d8c4618a417082df004a01442ff810704ce05b42148629089a0d0c3db81d1036a0ae64d4855b104106d62e9881082db11b40ec84690fbe10a4226842d0f1e0db415c816d03690ae623681d908d225f44ba8977057225cc0e484151cb906d6214845f0f321f14761834b030603340da838d1bc1136e16f8051132620b444144d985be0b844c48051132612ce0e4882084cf0b8416f826713120144634899285f3146c2a5426780a2009417082f909661dac4d28173084a099a115c4d50455099e14186130bca174c81d86010ea61b0413382cb0aee0742259c2e100a20be401281d1020e179430087530d821dac309903b0b0616143a5817314de298c3c78a7a85f3317c17c86c103121d2a17cc7531d8106b60d682f8894f15a44f2443b82e627aa21bc43713c10e66233811686d314cc0e8411b805e007c08d434b8b9a2ce2115c173096e08aa028c47300a10a16788863a838b01f4446414b934a221473589a281cb153c5f24051829603942388467004a0b7c12b8051111a222c4418897096605cc11584db09b217843c8862d19860da43008745038a1d4c36082c705920a141398575066501460e0834b0732266c0288990873307047358cc313d50d2e66189de82970394233846f08e2009416f82e10c52052c4ef82a982a6222a0a5c4c10296098421b810b09d22234441888702e60d2c15482f711021d2c7918ec086971094308894d0876298437e86bf059215e444a42a986860d2c444851314a20fc20a5c14b110626440e08c930a59052e27f814b13d639d444b414b829e052c44686010382401a0a7c32702e61bf438286bf0eb6375416340e5804a0b7c1708467134a268c4c488850c2212cc21281730a5a039437e87090d7e125c082c2c9020315e40e8405182163fba012c2e1004a0414028810108ce3f1c4d8814f0982268a0a7cc9f135d0406028847308ce3f1c0128101029e0da408582a913c1053e080805108e6041416f846717fa3f1c0128467029e0da644c8aeb1115053e23382a9133a2784309814f1e190aa60e08cc28203041431482df00a2119c239846f1c8a30cc27082e11f8e10bc17d85fd1df21e0c15f810084c3225c08589de8203045c61985551b92040406080871b5e225a028c2e105be01442fe8fc705f5014608282e105be0094217862900a2129c269826105522ff47e389f71362267425e81c906d10aa61308629085e0144253810505c20b7c01282a908da3f1c45385d309a627dc4ce84bd06d3184c08642a99f8e282a130c051020a0b8413089af0c5210bc25384d3020a00941b482a9020a36aa1b4c59d1e5a) (ReplayFast.packedGroup 6 0x30cc25644118bba185c21585d0880f0bc406742c3804a09ba0d4c2c303522afa19fc0071f010b864c081d0858706a42c28a9a853304d40894271885609c2141c28b0fa109c62ee8617067d099e306860f1635091e26783e88457117c2e841e99cd213540b982670ee905be2e9822503d225d4113816f048e262c4dd822b03e6177c16185a10ec508ae4db85d3044a05cc11585d70b12160c2c58a991fea250c17084d8848f119c0b7c22712ea17947fb87530ea21b0435c898b050617a43a2901705321d2c75f816f04e2101c12384c1097a2a92123c1a70bca08940bb8afb0b06091c3578fad1f9604ec24344078d823afc1128aa71b1215d455f42719fee1d4c3608ebf0e9605cc0b582830ea21ae42f282990bd21d142039017034e134c27f89bb04e213146be42718bca0894208817715f6160c12384dd0e321ad20f4c1e9044e119c4cf8cc3039226e2113c051138507a602885f90bca187c30087530ea21b0435c864d0276196c3a2865f05061d2c75f8909053207a413886430bd617943008753044a06cc0bb8afb044e3fcc5aa465f946231a451c465b94be31a455d464d890e187e2fc805108e6187a321cff70eba1b3c1828a588c3f187c7fb87530eba1b0436786430e960c140b581731c8a295a321ca311a16227230fca5f1a1622aa2fcc0511442286c5068a0f142a17843b884c11986134c0bb81bd0392162450c8377142517ae3258ec08bbf3b1435f874309a61d2c0b5841c8baf05cc25b85d68823130425b8aa2835b17543eb405180a211ac4e085c105d226ec0d6858b123217044dd81ad0c2a014417085de835b170417685eb035a26ec2e985c100a208942fc898b137212f43b186bf12ea0a0c48c89b70856131c0e8851904862fac16583ad082117e602885dd044a07cc7808a17095e40f22f5c5c105da262c2e9822502e612dc4ba85d78ec61afc3a545c18b8211b402845c1910e27040d685c1097a12dc7e38aae8b8301444dd899f0c2a07042eb80250b82177e26c81a88baf070416185c18ba6089459a434188520d022d9c4b709862a5a2d0c4bd1371153e121884a89f3130c25e8a9882bb13cc0ae43a389f2033a1a3c34706c70d8c1e883cf1b410d8e75283d71b4901c60388851079e0f5c66643479b4e3ac41ea8ea6835b119c028c1ad05d2014219ac27d0a020bba0d6c1ad13690ca607180aa835b06b44cf423984061b8c39786a9047106b60d6836300a20ca427984c9085e3e2a194c33513760ca42c183a28653130411287470e0226dc1938479064106b61a38af906c6014419a8225137616cc0d687470e520ca427988090b42153a2d9c5010c2a0b7c65f84d12052169e17a8440865326cc4db832903a116861128dc28a9f33643df8ab6802f005c2a74533802e14ca230c01708c10d0600b83408b3f005c7614215802e0852177c01705dd0b9e00b82e688bf005c22f428f802e0a3a2cec0170ec106be00b81ae8a47005c33a4491802e3efa220c0170c850f4e00b8f1a819f005c0674033802e00ca1b1c9c100a20d1c19a89bb0982193c11287470e461d5438e8ec11e7a0d8c2698bd905e628621b1c80905e628721a3c47100a20d1c52c8363002e1404274837705ea31e40658ee886c70d8c239889e86c729541a881a90982042c22087030e56351c3df8a5a868f11cc4438051138207041798c5f12e90c860858886852307fc65a40519f8e01420d6c58b1b8906a62c48583153905762fa85c0825312fc1a883470b4a169c4c3815c80a326d44c5829102520bb419a89bb0ac626dc2388051084a06b44de40519432014423c889a825326d414881a9131626dc4dc8051025106b628b85eb194620320d4c017052217b42ec81a9099a29e473682e306420ddc0d682f718f20412190c0170fde13bc32141ad835a0dda148c29113690b0e2c5858312890a464c58335137607442c189b7084a08944e08d8907a61d4c2698f3d101226f20fbc1f719d906a60d489b284bb1b8c10181f784ba1cba0d4c9b503520cd44dd81f706422aca0fbc3510b1212fc19482910ac62b0a0d4c33503522a5454b8425153628cc11285711012134c54e858307a506a619a81a915622a8c69b84bf10222aca0d4c59d066a089425a83630b1207dc5558aad07621da438785231552202426981a9092107de161880909a616245a2880909a612d41128ac703ee351c55c42c3866a10941a88589096a08942cf83b10a322d143e184d30e4a1cac31c87090e66177c581857f058616ca2cfc2251f322b0a291c22511910d8e25a859d066a08945538ac1084a2afc2c283b10a463b5c2698809157a178c28d8b7706c5167651d8a37146a0d442c483da8653328c5a2432186a212fc40842919f32089630781d08193138c31c40bf862a0a42038c2251991005e194801680db0c841a94021898a104a00bc7df08ee1e4c00b846f0fda04ec15d8469004201b43e987e300a21f9a036c46908de01c4036402185ca167200bc46f019202fc01080170b3e04ec234905a8973342469d85031a7101c626987ed0ffe205c2d084b900e1168613b879a80e31c7c795879280db01c40368dde827b050409e8b288b3b16742d090048b87131c79945b987ee0dfa2d8c6f103a102c6058807a868f16241a3459d8b3a1e4c2d0c4770fbd167e23b87928b3b04ec3ef8021002e))) (q (q (ReplayFast.packedGroup 6 0x16144ae46ef9a2a1bba39fc5890b16233239ec8d10b1a23ea39dc9610b06257a399ca4507d51cbe303881f0eb63a6c4a5471f97361c7a394c0290056149a392c2f7019d1c7e3148a4507e11c1605680ab00361c1238dc8b7076222ba38cc8fd013a234a387c70f1521060643981808e2f29b454883b114fd09a602a82688e2b36b476343198c2a0c62388c4c3096e2b72387c1c916251c264ac858d0b0e0df456d4081817a02020efc41503bd1c16060817e8d870fc402980a507d2030c36147038a9a178c411454d8ba640ec300847588ea13042a687528dfb038c05246ef8ba6327c81d85e30de623145478ac50efe2c42098c1310ddd1bde04c80bd02d90576263846902b906560e081948ddf2bbc2c689688dd716242c589388dcf17547cc46e5958e2a7c1d88ab48dc7387c22c841c8d7f342435f8e568dbf1b7c2c4858b128d1b7e4ab858d1599051e2c581468da3070c0e08a868d8f22fc0e488a48c3f185c30f46bf8726396235dc4b7097a2b5a2f5c5eb1a1102ee21a84c9017600ca0cfc09901260d1c412419d81c20faa0c3c19d033e0cac0c383588d731e2401783c88d6f13ac27383d28d231a44832467f8cfe243a01ac2cd20ca0e4c6bc80030d6e062c6e04023804600d46f846b79ba20e4c6e94375805e0dd235acc9d0c711ac6290853e8d23152c11b86908d57347c74483951d191a6673b83951cf518f6414882510321f243f088268bd717ac72e425f84be3c2a01bc039006e000a202c4050c7a1e8469c467f91fa0ec4483465b8982042c1a78d9b0f3918f682a83911a6517ae1cb8e56848b175412245c784620ac22ccc59f0cb512c633f8ad909622b8a2a6cf250d3114b626186aa819317dc06444ab898212dc4ea41b588560c2419884aa822332f470140218b320082087c82f05a23bbc08781110b3d00860da802103a107d630087530eaa1c9c0fa44fb8c2640f2010c5eb0041120601281b3075f025c049826e836714042d3417b8f16347a010c02102f611b423981b30c1e245c2c3881e82f70084239852d004211b430785e5036605ec24089b10c0240ec3a987510e163b142a683af0abe13ea1d7c573134e0ebc4d2454d94de29c42e38f62890311b42f2855f0902180427dc7590e6226ac17c88d8890317d40d9863909a6268c30785e50c0240ec3a985730e1630144d2417b8a5a009427d84c91d0200842f2846d0366183c300903b0ea61d443608ec5136205ec3a285751d7e26220bdc4c9085e12040bd854c8903163c24045c794ee157c31e417b89a605ec252452d804211cc29681b30c1e17943d9903a89f7008423984fa8b3311cc01044fb8bca13ec307852d094640ec2c284b3139114b6236802089f7299430785e5207616144d0447f97da1df2224c5851db910f65ec859908fd0a3616f828c884f183c35a43498c1e174c6a6428d851a0934781887300150c262158e0f08390aa61a182c6848f15ac448402183a200844408153004225ca100c1c31279008610085e50c021d7436782a9060a00820bbceed0195008601081770bca18043a9860f122e161c2338d89134500860bb85db0bca18043a886b90ea617fc15e85d30042091c0a98f251112133465c88830abe38a435842479a1621ba010c5e50c021d4c37f8885048e045c4d1810b0a5a00945d580211349091e012824682ef1794300875d0d9e05dc184860f134e245c2c3822e82ef17fc24385e50c021d7436781770613378c18441778bfe0af42f2802503b20d244d38885131212f40bb81c30b0a303c26c89a08693179430080250eb61c8430c84d9134e22144cf89a10386380a154c56b040109de224862a848f132c1e382770b8d080610082471a16224213bcb9b1691091e10085e50c021d4c307858309f6362415442018bca18043a987350dfe1c9c2ff82bd135232b467687c30092091c08b88d9110a1f644d1820102161e742608349087a267c213839f0c7e37ac6f486d90b71091e2f286010ea61c9c4d487c30686160c2338885134e09dc25e84d302ee11a44c486b70196091a35bcd9313411abe46c8203122d171e1e385c71692113423d87ca8cd30eb433444fb8c1e160c81e84670d5e20821d1c4fb07451ad62c38fc28d6326ac685889283d722e44508a82839f13140e7416f8bfe05ba0abc5a302ad03fe1fc80fe801f07ac007412581b2049221ac4c90869186e3118a2704dd07d62ea81f482af186c0ab40058342001207fc1a101fd003e00e800e89bf160c26f445787de160c45c88a108ad1abe25e8dd88d5712dc4e346a98146016c1f845e989ba0f14066811d0bd11a8671b881e8d3f12f4496469d897a130c572426984d202b234cc4b7159111d626084748d2b13ec5ac42f585ea0602348cdbb1ae61ac471146038bca180a272c4c109862b520e7c1cf09c91a2e345892f0b0624c2345c5870b1628b2343c587163519fe25a84bb15f919f633e89410b0a251233ec5870b1a2a7233ac7211c050d062ee83408c670ec4121809d1b3d0bbe2f0863283a713a40e982ee8ce7130425e89d68ce313cc26387828cd313cc61b4667a076327c56544e589ca144a332c1c1039222ea331c1c91c05197e53380ca8cb7117c3cc464d8b9a384a321c585076232a230fc4c50c5517e621484648bd3107420584dc8baf170c793841c89bb10ac26381dc895b) (ReplayFast.packedGroup 6 0x18342ea84f109f213ec6c487230d3e177c25e895489f714a417044f99fee1d4c360860d0baa162c7e181d11a4a25f2278cff70ea618342ea84f1126e24d42c18fc289e33fdc3a9860d0baa162c7e1899285cf11fc26687ef04fa073c0b682e71fee1d4c36085d50a5213c427c856d02e61d2c34544f983a2247c692897a89e33fdc3a986c10bc2183427884b715f6327c2c1893689e324cc524843f0e850b9e065840b05cd073e0e787ef099a09f40b683bd07a5139625b84bd12b511fe23f89770bca03240ff860109c71d4c3938ced03a1130e2f287bb05d225c223fc4c30b1203240ff8d4288eb253c81d40c9881a085c06489ca881b032410b84f103a2183c76e4369804a0b8a064c64f019207d64a7876a8193119c0fa80c903a2272417ec60f0b0608ba064c4f905fa0da430e84e5019211d21b4c4f903ea0bf44e981d10192160c32642fd92ca0da20fac40d09f20bcc2618131042e0bf42c48c9f136207d41a1834d044e207c30885a313da1804263842b0b861d4c3ad847b020e1a24390843d13ed103627c821709c611fc206896488ff175c27185890262085c2ff81f506860d441a685c108fe13ec40f85a30c7911fe0fa85d30eea1d4c79e856508fd138e2c485910bd110364a7852d05ee138c23d840c8c7b180402187530eb6131c21585c30d121c8423d8107087a264a17ec58912ca327c17e81f48bd33b7c4ce45d7826216244c48591898613ee309881e89f304c401041f58ba607d42d285a30fad13c62c889ca836b131c0da4309898e0c220fdc78d03f512c63078642892b12fc2784047898e011a1d3c0dd074d106e2fa8670881b107408e85d6828f17743d5413184f204c4176814687df090c4c941478262085c1f782e9129e10340a388d709f62352206c3ef0262253c20682e90292106c1018d428837244c2f2903b1a86184c1018914881b04c417683ef02620ba410b8ae11246272c4bf89950b1a13ea1f7c1311a8e085c2ff846f0ae10bf61a889e08537184c117413184f2085c1f782fd11da12540ab89d3125604c42e984c31de23d7414d8bd314090bf61f782fd0836119c20642fd9236162417e440d881a0fba23fc9cd06a2276a1f7c21713fe085c49185e10c1a0fbc3bc903a88373fdc3a9860d129e2bea206c14912ca327a1f7c58d13950bf664f84c3123505262c585891235051e39f873c824f05240a381268507327c4ff419f880a067a10bc55f024106de2df82830b3d05f609a822082431df4090817d08ce106c236815d036e174c30386bb0ea506de2e986070eae06da0aec15d09e60d820dbc1d90bfe1a741f7881f057e30320bec1210ad6106c20685db0bfe17f4233817d08da181c0ec87530eb61c8423f88a7096217a40db82bf0d42303470d8cfb08b21bbc72d8e271cbe0bf410b44b1914e345432884f90dde1d3c3078e03162911fe206812108da05f420d85db0bfe11fc2f484670bfa17fc0db86a10e8a12c464f8db305fa0fbc2c786648bd300942e285fd0bb60db47ef8097063611b409a81b688ff103420d8ff70ea605f4090856b08ce17f42ed85ff0ba617a423f868d08da06dc31e86a18afa11641b0447f97da11fc350468d86da3fdc3a985fd0ba6167c09a84470d1a18f631e86a10c3a1aea350c63d0c1a327c397894b09aa1d02346c78309a61dc231ec60d0986327c397894b0b0a163426a895c8bd33fdc3a985d314ca327c535893f1e4a24e20dbc2bf04d505f6206812108ce106c2ff853f059e0db41af85e90f320a2422f847f08da0afc0db817c8bd330bc2368e048947171429f42fd860e330c36587550c02178c37985851639048609082fd0bfe17a217ecb250bb61a34012861f08361a8431e41b7804a176c72581b70e1214fa0dbc5fd04d606dc17e41218d1a009423981211d023f1c268412188e6128c090877d88361a863c286a08e1309ec63346a18b222682346c68d0bb6106c350884f08eb174c30384750c991a8630f84e11856032c171468d909e128c3b5464d90aa207a31ec3e50a9a1784565412182421ea481d45e98ad6121a135c5cb0b8a09aa20dc56b00690c6e1b6835f0b310a161888b48806b157c13c840d05da00d413e8087081a176c18882e502fa12bc5a4841a82fb213c350403588da09e414285ff090e10340be8311050a045c2f483290bb6393413e853f0462021c2e2851f1d2a106c18a8c33098a00d2142c31102fa1034726864d0a7d00d622e8135006905f62ff817d090e0c6c142840d04fa210c18a877c863705f420685ff0c7905f634680e906362c042ed861f108608c40be807f0a22104a346cf1116020a142f4827d108608c4186868c8d371164289468d86860ca420685db0c3e0bb40c280430e12281434d87808bd30b94206457d8bd2170a258c57d0d1a337425844f98cfa13e23c4c2e504a918f61598486806b017c01980350c791e0634889008e1317847fb87530dfe1c223bec13302d11dee143849e8eef11cc444440d8eee103401047778ec225943b54775a03a263a3b0c7610ee709e4010476b844a207a3b0c5d308ce213c3038753129e089439145e9817217a23abcf250ea51aee58586bb0e451d3e2e98723193e183c57a437b84ea0dea27cc22509f2207a3a6c09d13a51d0e4778905119e349447847419292161c56d47098a9a1c244ac837d1292)) (q (ReplayFast.packedGroup 6 0x115474780bf816a3774005845d01d500fe0008fae80230e9405a8ddd00160044077845508ba3a3c70681a7108e3bec32c850f01ca347a008ce8d0022347c08e846d173500460798e4f06623a2407b80d7001602d46ee803f00f6197437d83f70ca63e3c1bf8011024a38340a880be824b002c3d18efb07ee2d5441f8e331d1e2f3c1e1411d9eae365c05a8ddd01cb1acc07240f7816a377435584210d6603946cb40ef81ee10240928001023a03ba092c40907c6365c08ec0b51bba000400b80e481ef11541c780b51bba38cc07b83e3031e365a07bc3791db610742af836e81e702d412540eb9d5a383206fc3a102c6021a06ccf8d0da6175a05ac00908e60e62036c3cd07c6037c20c403d873a3a22004c00908ee01b408b4009801201b467b400981d63a1c03684871dc6057c7278d1f007a03ac74380091d1900f601e80d9001601ec32e86fb1d1a02d43af8e8e81d703ac036863a81df319c6cb40eb81e63834036837501d63a2407784871dc6057c7278d1f024a3a32077cc47189617bc29b8dda81d7016c0368c4718962cf41978371079a03bc719863b005a03ac07b80f31c1a047428e8cf4823b068c197800b06f20e3458f8e8b07e63a3c5aa848d0cee1a1433d8179076e0b0412a824081df01b402d885a80db11a4746806d08da03ba036c46d1d1a112c74380090872002c00088a91cde347c01e8f8d0ca619547c886d500da0d4c1ab8e89002214a402884551156117474784d71f963832004c00107220e5c74480091a3d03be2258e8700160f5c6cb8e311a3e0e5c443400b8276002c05f8e4e8017002c0778d1e81ff29146cb400b837a01cc189845d00e606f40a18ddd062603cc09d800b1c66044c029818b1b2d002e03981bd0642170474781a10286377418980f301b2018c09d80010362387c0058d970116070c67d8fc509123a1433782731d21002e04a811d0016101c43581c681cb064472740e188aa3a2205ac455016a3a2206fc3f51d15001607084188003039c0028e890002030c05e80df035e393a070c6f91f7a127206fcd1f1d1a02d622c81251c19001622a800180023a3c74685030169000674780011d12038c0028d96816b03a472740059d2203a4727806901ca3a34002875f0df21bd405a87130b2e03fa068c4891b2102d60728fbd040d0016727808b1d1a03941d34001800a3a3c000833301d2037c74580b51d1a0fe407280d101c2194c32e87130df60e6a070c07301ca038206fce8d07f2039406f86f90cae038c07480e71b2e347c070c26f0a1d037e0728e8d01a210641e8800581c6365a000ce8d1d1e0fe41968d9701be03841bd8d1f1c9e3a3407280d104de018c37c86f50cae0014000807a86f7039474680d1083d0cb67468e8f07f20394068808b08ba383403281a70c5e19bc37a848908320f341e88edb1d15039619680c3188e312c1bd8e8717ca03942a980e301d2365c72781911bba112c6ed863a86f73a341cb833381ce347a196c0e70d550c8622c831284df1174189426588b23832125c1911bb906965e08cf2830f185c65f415982b201fa033c3211369010603f8f691691004e3108013008214f413240418c32004c52585c5079a095c29f835d185e3cec1dc859500ce098c196807f0082056434986ad034a0dea009c5c50c46185c30a861904ae1a74137853f002630bc7c4807f0b9219b41dc86db030e092c0f2866b19120d642bd827300ca0cca0c3c187070d1a767bc853d0c420fc226fc42509bd1a360e185488d1715a402843c389420f0a16ac1c305a91a1e0478bc48ce33ad469e83951d5d125e24b89fe8ccb1a1c4b446518baa26ea040c0190101193610582090065190e3068437175100de01b807a8c7b1d3449545e98abe15ac1bc45df8d5e26a2096c12d010912d65838a29043e241a258c4b50961175e1fa83cf0edd155606f83ea88073e447c784031c4220fa1bac01b06e90b468328555072a0b32090c2d10241170674484031d1d15562aa8e2f0aaa35fc6e3405f80be14fa22fc5db06ba0dac29b845f006614cc3c684f882fb17f422f817d0065168e11884988b231484104853e8a933d447988326893317f424c452b8bee1854115c5db0a6e08aa27dc2870a65003e78a800f046113e6145852a815721fc457811704c202ac2a444f198e6402a087c10f042d017e02f859e88870d741b5845e84570db4221835f0455130e396887489330a2c72a447f970e0f22163c2c703a10fbe260888a85cf32d40e8429b80623312117c20f026108660b9849882df05bc01041dd804a13620e9c61113d905be23f81d302de133c2ee8f01045e07442c1860f05ce0a6a0e9c22f03a2160c30782e705360ba411781d10b06183c0ee85e503a507760e88583045e05bc23f83ef099e160c307903b0c021bc43db8753068610ac39a821910960eb40ee43ef8c1e04241f78920853727dc3dd8108845f119c0b7c16f05ce08bc17489e0845f07440b782c1098613042c18d6e83a708bc4be416f84f207440b785830c1e19cc81e829a82df11fc044816f0a02074a0b7c1d105ce14a44f08473113211bc32d816e8537244c4b8897d0b160a6a021c0430e450b9e13c847f05ce164427d852909e213e42728c9f0b061cec66a895c8b230b9c23f859109f71ce427d8ff70ea618342ea86730e4516467fb87530ea2) (q (ReplayFast.packedGroup 6 0x13342ed862b0026035a077c347080a19f42d98c9f154103662b480d8816b2ff405a8a0281b311cc06c40eb85c6104a06dc00505c502d64e88a0b016a27aa06cd023062a3c8401285db01d215ac0438b490a2218aa05fc4c509c2144a002c4c90c2e01ec05f820f0826001429e8c6e800b132403d80bf041e176c40585390abe15a43bd80210d8a036415b8a0301b6087c00240e58bb634b206bc53d07e2015437e407b899201ec2ed880b01ae157c010856914060adc06c806901b700844c240d9804223aa06bc07b01ae0a1c2ed8537093d035e03d84c91092185c2098c6f07e20ef407740c7839224ea03dc0d7019613cc05f80d901d6132406b80cb077e103c06d880b00f639142ef849709a6037c0638f5f11a901ee26480d901ae032c1df840f01b602fc0ea84d301ca0bcc1f884970ee201ec7d340eb899203ac1f883a5099202fc06b83bf0196103c07583f118120c8c2a5407b850e185c2b785f119fe158c293801d00f5039606b83bd017e0394077c0e3080d03ae05f80d901ae132406583bf081e036c405902081cb132437b40e18986224206fcfa30392177a06ac0d507d9036e31385bb1e05036606c862701ae032c0ea80bf0c2e036c234824f0b363f8a06dc0d7019613d406b80bf077e0ef404b824f003a033c26480da81b3185c26c84c901ae02fc06c862b01960ef41df85bb15be00740dd852301b7038c09783f081b3128406540d799c602fc26480d581c605b2069ca9303922c5a05fc2df0992185c003862a816f042c4bc40638576018a05ac4b103a102c605a84bd0162223a05ac0b5112e160c64f803f113102d605a82e7004a130a05ac3ef097a11f444740b188ce0fba03dc46b055d01b626784c9099a222c44684df111d01a610f8235000100fe01f888100d2158c449886f046a087c0008311056901a601f8881112e05bc448855f10de08d415d889300c7087c000403f807e0bb444b8785110900fe01f888f0f2a15a417684bd1122221417982f711060c1430986c915f621d4022c501088100fe2fb8795099a0bdc73680cf01d239e201ec5611122222c2b38887069e3f1c1ed888c807315a444840379d2634f200bc4cd019100461a388fd043e288a000c0171a3e018c00580111c9e001474580011d22100474680db08aa11747478e0d017e069c33b8fad0d0e1984742831504fe095c13185591b2d005e0058011006e393a005c0171d12004472780051d1602d46ee800b1d1a00f47738d1f0d5600e406d80ea807b0044727801709fe00f40a69002807b3a340028e8b1d120ff468f86ab0022393c0028e8b016a3774005803901b6036403d8e870cba1bec20c83cd07a2124c6cb40179d120014745832507fa383400b806d070a00fc33b867b076a146c1878ea3071e00f405a8ddd01da01a40488001188a312474882410a8a15cc2478e71008a18fc0f380b1091638ca058c069000a3a2c04880b51bba03b419280450c7e078403ac2d704a900fe0028e8b1d12383400b806d1d460e3c19283fd007a02d46ee80ed00d200447278091001600044238fb1107e2d540cd82931d1e38cc2478e71008a00fc1da86e90c820794742859d19020b5c27b8182807f0014623803e80db02d46ee80ed000a3a2c19283fd0016311c36c86dd0cf63bec1da8fb1107e2d541498e8f1c6600fe120819319020b5c31b8318807b383474480051d1602d46ee800b1a3e00e43558ea30dba1b8477d865d0162211a00bce8d079a001474580111c9e0f441e78d9709263a1a008c0f31b2e005c008806302f500460088e8d01ba001474583ff0342024405a8ddd001601b47e090251f520624719803d007e02da01ec03d1d0e3a3406e80051d1600441ff81a1012202d46ee800b065e01d405bd0431c1901d600080f31b2e00f47438057014a095c04980fb186600cc16082d703c2403c742406d81e6365c01e8e871d2209cc10e8e84807f005c0798d971d1200fc35581551c6100fe0028e8b064a3ef42dc8e8c807b005c0798d9700223a3428180051d16002c06c817a802f00447468503000a3a2c00580171d1200f474380d90742347a01ec03d002f0e3c0798d9700223a3428180dd000a3a2c0008325007e3a1c2dc8fbd002d00fe0028e8b064a0044746850301ba0ffc1e784190df23ef42dc40178df201b463340119d1e115400b801101e61aac3c58d9680233a3c22a8e89000a3a2c05a80111bb9005e22a8e89000a3a2c05a8ddd071e004622c8ea3016e3832002c0171c9e00140798d96800b01d474680171c9e0014747850307f203741e6803f01a90016070800501a6026400081bb019d001603a8e8d00223a1c1c883f7002e393c06e83cd1d1e140c00240d380ea3a340088e8707220fdc00b8e4f01ba0f3405a8ddd0016102c1de8e8f0a0610640c486f51c66100c67d8e0c816f3bf45ce40759d1a0044743800b088a347c7c6803f0ca5005e74680111d0e002c01f86531f1a347c0b18016807f00447438f8f1f2212740728e88802f03fc0088e87016a377400b8163007e3a2474680d707ae12741fb8391031e3ef471986f905fe01d201fc017006f000406f4017813602d46ee80011a3e034c0c78e33006e102400b40379a3e004474380b51bba002c7448301006e194c7c78f91173e02dc2e0884704c9004601f80111b2d03ae323807a81cb) (ReplayFast.packedGroup 6 0x178c2e9899305da156c12182cb0d4615fc0b5817308460eb463689e2816324840e885870c1e02ac4f885e308e9011e4fb860d124207440238587014a3522055c55f13de05bc2af89ef12423e8c05582f3132607dc0e840ab8abe238c49089ef13ee178421f81d080db174c49081d11326161c30785a90ce61edc02389ef03a2146449089930486161c2638cf90e6e19a42bf4047924207444c9824313ee01b42f086730f6e02ac4f780470c02137467487528157248403686730f6e253c4fb81d10b0e1e3c26e83ad1fee1d4c39a8bf4814b253c00287b680db07442c38c9f13ed018e471856913de158c4f880051326185c2648cbf004a074412e892080af27244a78291081900fe02b8e4a807b0afc2e340399dde085a01ac00502ed008e005803f001f222401a88910046225c007888f097615bc04a8886806b2224005855f112615a444b821700720bb436280348073000c4478569112e15ac44381111bc6221201ac86f00c62202005c00b006a00f44488003016200e401ec023112e00f40118471112d00d60058899111200d42b480ab014a224a01ac00b113202cc443806d03a1002e01a88890166002a01ac46b112e008c44880030161002e0058899110e0f3401a8891016a15a444b40b58bfe074444b888700462244001888f0ba63fdc3a9875b084e1c8443a80b50162222205ac66304a2221426a81f3111901b644b80231122000c445888f0c1a02c405a403d807a01b444c40b59112161424a403d8072074401f88890b0a19cc4458e830c1e0d4401e8f99112501b62b781d1111e15a4448806d016902c644781d10162224405e80b3090d02f601f889903a210a43c784cf08d6041c2af88971126174c2f086010b1e1d4c3ad80610d12109c39084d510ea223421e81f3110902c60598023112e11ac036c023112e221c058888f1116137c0368187111902d644880b3006a221a059c56f112e008c1234035911212ec294860d006a02ae44880230ac6225a052c8910046225c2b78887111612fc1a240238bfe008a007c00f014a221c2b780a5110e222444b80b306a211ec44540a591120404395875908e23cf444b4095869a0b1a041c4cd197100d61c188928047008c44c903f006a01061a481d0806b12f4592888e8047225c011889303a2160c30785e10b621594443834f1116119c084888e8047074444b8f3d0ea23b1401188990b1e0bba011c1d10a32160c2f18ed303fe00fc064400f8ac6224a005c467111d000e00180d9017d000e0e880a50016119c2af80030c1e003c30786670b0a1bcc4e389c50c0a1dda007c61d0e05000e052800b0abe000c2f1860f08922732001c00b0c021d6435387530dfe183c052821703fe000c233855f0ad615342c2800f05da26840a98776801f23744e389c512ee0df44e6821f13660e4c11d400b8ad2157c233800b014a18b405a400b964a1eb2001c46708e6045c06c80350ad615a4239845d164a0294233855f001e0de40208003003600bc7888fcd071a030c0058279062203ba005c2bf093202f2001c56b0ad211cc2338041014a000c1348fcd0652085c02b827904c20afc66089c08007119c2b480d9001600d42b58473164a144c257855f06f20104052800f012a09e413e8083000602ac011853d042e280c4e0871901ae339a011c003004618f407989d0815702ac10b853d01e6008c45840ef9b5e02ac10b88870a7a33040798436812b0de415f809f012a3d840c280c1019a101c5f280bc80cf0a7415d403588e615ac2b484670082029406c80ef006a17f415d8e591a6a38540a08eab110e415429e8115042e03ea01ac4670ad215ac077800b08ca345c05285db0082192423f80d9022e00d410b82611bea337c6e98db10282037201ac569022e157c29e80351bd2101403340358866045c21882bb057e00d4326832905ca040c16640ef8732119c2b4856b0082192400580a501b2176c67d80f7042e03ec15d82bf01de338413c803508a60ca429b805e81f709846f440f78c92176c29c845301de39646f481891c7503be15082ba81bb1c6c46340bd8042004650180110001020e0258ffd04c210dc014c587193d002e01486b7001600a42b480ef008215ac22a8473057e19c44e040418ad611cc4184029814a32742ed80970032024c05e856b010600a401282c3008203da014c0a50ad20064014820d042e200a01ac279003200a410680351005002e005855f0ad215ac27480bd0032020c015802909a602942ed823102b2037410b8bfb1c6a009407bc50d0c550376432886d0b1e219a005c0ef0d6e15a427384eb088203dc2af8a03014a327406c84ff01f6115400585471d56396475483fb01ba1c5a07dc55f014a119c00740dd812203741948da307a22bcc41b8593037e35ea07bc6b70ad2390a077c56b014a327410b80ef0dda0102077c0ef09d6139c22040ef814a085c376826901ee157c29e8f4d163e2c9405285ff193a390c07740f78abe029410b8f4d163e03dc64e850d014a085c29e85db0dda09a45ed80ee81ef13b427783d281e714b44278c9e81af07442c78a0a81ab0b6477640a581b20ddc26685db01ae029430f862b0b8a004c29f812301a9029606c8377099a009406a80f301c6102c052801f017e0f2a079c0d906ee02fc1dd40d781ae14f477040d781e6133413680d681e7))))) (q (q (q (ReplayFast.packedGroup 6 0x214817867e809f0af40ec802101ba00bc72d4011856e004201fc46900be019c236805503fe017c235803f0852016c3cc807500fe119c02e80590a86013c1ec815b095e09e428a82bf03b23a5422e84591012027c1f286bf035233f440f8080813f00bc0f58457169a229a03fc4290bba016c02f85fd172e015203ac05b007e15443cc405b80aa11b403a805b08ce01fa02dc5c50bfa030c7db805b169101fe30b86150bfa13f467085f9031a027a03ac0550c2e3c1c236818d00fd0156236846900aa11ac21480750c42113413c8c2f1c0901d602a805f08d601d416180e304f2077467e84670192319c38a8d9d0b861e1c0178081966a1da45438a5d0cea29b203ac025075e020401f87990a2a10a42ee83dd1ede017c235805508ce02841a0815b04c6392c03a82f306120f94064823f0e2a33f43c4802f166a05646c581ac814301d427c408180be019e235857080ab015400e802500a6186c0a7405580aa00940a7405580aa021422582930772182c1ac804900ca019c18f8f470b7a0cac53e80f10cee18fc0f181e50b2a3f642e440679692185c0408eed00cd02065a486170bfa10a42328f0700cd016e151855c80ab020402d8054813f3f745a4408188ce04dc012805f08d6020414c801d00a6013467e8e4b05e60b941e082a507ca027c0648715047e00bc59a85eb14b9027e26786a88103131c22c83610b55017e236805f08d6055202fc469007e027c3cc851f0a4210a4072846b0bfa00942ee82211c2604d405384cb099e131c0b8808102fa0c6c32682311062017c029827901d5017e012803f013e1e64290842901ca384c235851f0bba17f41108135014e132c267808102fa20c4326831b026e048422e805f0142075c13c814d938200bc35f4081803202041d7849b0a76067a053c09f004a104a04fc5c5188611a42368e5108da11a42e28c43013e021403f409f8c42004c30b85fd08520f2419b8c9d085a1d24232407f9692019e151807e80ab009c089403f88d6015401f85cd013e310c236808500ce119c0a8828b050e10a4018857d022611340d5827900620afc05389c1005e17aa053c23f1c6e181c40f875b0e42015c0e8814d0b0a3d444e3409f8ad60156235846900aa019e01f828b05120a1c053405588da00fc0a8828b050e15f40c281530512084c02a876700ce027a0a9c46d050e00fc23380c91382054414480251c9638c40a9815584f20afa0a9c5eb04f200ba053c15308da044c14a403f807e0a241458155012600cc1ad827b014d05664dd8a8d161a2bb43bf88c282ab009401f8289050e3dd4725403f85120a1c012805d007d054e01284290146056c02c8e4a82a3119c13c846d03b1053e2ee8276829b01b40e1802281d703240ec82bf005e000472b8e471a12396c6c3823707aa23f206ac8f50392242a01ec135051600b42fe803c805f1b443634027862e136c145802d004e00bc219801b08ee0c8c0af85db169203940be403181aa14042fb8031028a1a5c075812589e63a5c17984ac81d7051406a81250c2a03ac01284130a561342075c2ed0c2a176c0a285371c02035409282f30636185426880ea828b185417682f306d2104c09280d50ad2051407d82f70a0217dc2ed84910882038c7a68e2b18e605fc81384d1085211b423082bf013d05162b580d50062157c29f856905e60bb42fb86b10a02147c1e285cd042e18541b48413028a3a5c01e846d09a1051609981351fba270420289d1148a0d1a059c169028900c6092855f0ad614041c68031003e053c28f853f016608320a2cdaf0045035609280fb01c60352097c1d10b0e246206ac12505ee14042fb85db08823f1c31c80d507d614dc221844f1a21049617687dd024a12cc03641258ad2200a091c0e11036012c10180f2823b07bc0f681811e1d04562b488e4816f02dc440411183860512081c3b31a7104060808877039221ea080c1c10401031e06389d6817302e41c640ff897e1c8a07dc5010e4903de2c18d4881e7042c46f4035806a197a077c10b0d1903662df80d881b72e6c39940d98b6e09aa05fc003137502f65878a2a814b163c0e8406d808e09e402b40638216275a02bc06313e201b405e80a513ea015c0e840bd814a27d405e89b903a2018c4f889a7017e157c4f78583099e183c303881f0ea61edc393842b0f860d0c226846d0f96378c0ec82bf0bd502fe4dc867313ae091403640a580c6029205ec0630aca27c2031c07b00c627d44fb8cdd03a101ee2b7856913de074423589b90ce609144eb4063817a01ec05e834b017a185405f8047004a059c03187b713ae0d3c4f184250952074205fc0bd0ad2074405e89ef017e01ec4eb84790cb6008a05fc9ef017a238c4e48541134e15bc2418de31372008c0ec834d00ee05740e889c913c625b41d88e631736343a05ec9a70f0a27d205ac60f1a9902ce17b8440816318540ee40ab8d323462036c55f13dd011e02389f500da02962b189f080f715bc4dc406d80da011c2b489f480db07444f78fa300da32d4052899280db248412e88e2808f248405589f1008e27bc2c581d100da183c2f18dff207607fc4a7807b0f6d011e02380ab13e2178c49081d10c1e161c05880b3207612bc3db80db1d0102ce05881d1008e02ac4f885e3124202d40598ec8816b0ba402340b38e6a1b0428d85870c1e) (ReplayFast.packedGroup 6 0x15a413c80090abe00dc037800304f215a4009855f007e19cc5fe833d1c6e30743a9875d0e461b3c02b81d10b0a027c66e89d280df002429c82090416176c30c809b00dd004e03780090a7a000c0a28081000609e4004806f0142004c29e85390412082c2af85db007e380433980bb0202022405482810a66024c04c83ea8153181c3a986c103a21d142c78575058a265a050c06f0026002429c82090416176c04dcd8309f502062af8569140609e4001806d135e01f450580d701f101f6004800300de14f40a2406f8ad209e4004855f006f1b14018c2b70002008409a400980de12040018279006200dc03780090a7e173428f85bf0b960014009856b0bb6347452784fd047a119201bc00304f200c403782df001214fc28f80350b96157c2b483af1e2e0fac04d80a30b3e00dc01e807d02d602043c289b11b661d12040c673140602a40cb868f0d9a0c1c4d74037801214fc03782df075e00c428f80350abe164411883eb01463c5c08b8161036d0026018806f000a15a42af8279000614dc1b38c2f01020284146850b0462009c0838021056e3474501800917ca02f425a8577006e08dc48880d50a9223fa050c03106ce15a42b58003090e000c13c803100de0b7c13d83af06d60d7414780a1185e14dc002856901a633ec0b482b708be093415181fc81a7000c13c803100de0b7c13d83af06d60d7414780a1185e15a416d824d08be0adc11e81688143076c1788e4880df00c4009856b0ad2157c13c80030bb602040698137028e00b429086b1185e00941618fed014207e40c2848700de142c07a8df905f503d60b280f4828f034c0128e4a826f00c4081c4cf1c81034e0408031002615ac13c85db01a6040c29f851f028e00fc09b41478b9a172c35e8a4e826f040c29f85cb04f215ac06980810ad2000c7298df68207009401883e70026104a069c08104f20bea040c025075e140434a84408063157c081803f0ad6000c0188279042e15a45fe867315a2280c04080a981a6179c054858f0e1d020604089d10b0a2c4c54881df158d040e2b48279056e157c2b58235026e2b3c2b58003042e15a42af8001017a23ac0008a03043e287c5118415020504de2af8591046615a413c82b7042e000409aca0301d723ac10f89848153282c2e789ae8113181c3ae86cf00da3cbc4d8404783a224942c3804700060744307903b1a92180c0188a04808f000c25e804680ab18445e340118112000c01880210ad2200c2fa86150852176c00180310abe3ae42b581350ad201542808e2b011200840548569000611b422580111ee603aa054c0030062022415b802100aa17d430a84290bb6157c75c856b026a1404715846d002202a40e6801b01fa051c056853701d502a679080b2802302a47338010826b157c04480030062008421485010bea18542ed81f118e614947a68215071a11b423581d9057a053202ac55f06ce133c00180310a0211a402a8e2507d1022617482ed01120cd2057c005015d040630387530ba61c8c64f81d281ff150c2cc40f585a21a4446d400d801a18fa078c10100ea07aa072c1bb10110376304840480a318b4235847113aa01441a78673058d01464f680dd01ca01442b789ea81cb15ac3458ab481bb26dc06e856b13ca0bb40b740dd81ba01444d2856513ce192c79e40dd8ad626da058c2f3004102be10780c881431324315409180061c52047c9d1013a24a2046c1d113a227ac4cd86331251003600680a103a232b467c8736801b0284006808d015e21a47fb87530d12217c0018ca710a5023605780a1011a1cdc3aa8ff70c0221842f180dc811b02840068303004202bc07287f70bf6183c2e9808d0122023c058855f10c220cc7fb85850ea615fc360870b0a2a16b41648ecb103a2114143841101fe20f2058c0a1001a0c0c01080af01ca1fdc05885150b4a16bc30087530d821c2c2af808d0122023c162881d000a211464282cf107902c605080af01ca1fdc048808f0afe161c2af88610f9a2ee4058808d0122023c360870b0592207416f8005108a32143b2883d078e2132072c0a1001a024404785e30b021804430875300061a24653885c815f1fcc050800d06060084045c0030061003604580a1015e00343ed80a11fee0bb4403408b801a022c05040dd8abe1fda057c16f001a20542f286010141022e2af8f3d0fed00363ed800d0ea61cd43f98cad03a10036072875304f202842ed880b01e20034045825f042d022e16e86190e16001426c80dc801b14a4057800d011a0244045808f1c72367c7f083291a5e0f3400283e71d42038c67d8e9d1f3a38441cb8355027e3792078c2d9006903963ea87530d82023404782c881bb023404887e5190a1fa2058c78d0b7902860508471100102860508800814f11e401140a180f615a425e8091011e1fea04fcf2f14d101fe294820e80eb162c03a820303fe019c064881f0c22184c470800511ad01d62c58d4300cf12f4036405b94da0724573405588da1b8c20d404f88d600fc3b9846d04f2119c2fa8469007e009421482bd03b2015470f80670162016c7b680f50d7217cc02740678036016e0128f6d05ea061202ac467005e076401f82bd1e12389c02d8055003206ca02dc43b133501562ee84291e12119c01f85f508d2009402a84cf14f1015601781d9057a1ae40278e5b0dca)) (q (ReplayFast.packedGroup 6 0xb942f080f10016181c3a985830ba615b448a40f18096181c3a9872719da07fc09885830c1e04240e7806c81af129400540c7883a002a025c04b09fe01d4303875d0d9e02d6797891680ff0eb42a788d6809714a403682e100fe012c17186070ea6031c2e980b4818f185c07a40b58102002a03fc6070ea61c9c06481ff02ae01fc2c4853506a2031c4b28afb123901fe0b780c903fe055c30387530e4e14a40a48f5d1236273457d85fb0a5a09c44b2404b8096181c3ae86cf0ea614a403a807f0ba6035c05a80f1060e24fa06bc04b00ea04dc272404b88ce035c00584b70c22181c3a9807f15f6181c3a9804b123a1bfc19340d782de0a1c03f80d71c8a14540b58467000a181c3a986890e4e14a406481ff0a5e187436f86eb024e042c0ca40c7869a11ec04f407f88e604a4236804100fe0324303875b0e4201d403680c7000a002c09f813c826f14a405741298872174c3038753025203240ff81570292259439141298252181c3a986ff000a002c386846f013d04a6303875b0e4210e4020807500da04a448d891717b204dc09fc07500da1354495413d8ce61422058c0b1025f0b8c097413b836a170a09bc005001504d630681988157083c08b80ab02462c9a079c0f310dd04ce00a8022800f001c30f412f800e29e208fc00708a504660038cb881f3001c15540f7800e07ea07ac0071d9903a60038eb881cf001c15740d7800e127a06ac0071015034e00383388177001c60a40a9800e07c2052c0070c55028600385d0810707444fe8e091b56218a023c01d003e149a01dc4c90015008601d855f0076004c01080410006174c51786010ea61d64398806d03a201ac2138da9008d01ae21388ca804300ec3b980210ec2133c3c78f9d1c81008613e8020807705bc035803b12fd01ae003816f12fe01ac03789ff1fee1d4c3608279045e248c266880b132a34940e8406b84f201bc4ff806d0c1a1794170810880a3101404f400b80160144035848513d501ce1a7809e80d7002c0418073095601ac4d2804113da002c30381010ea21d742c48ec50d9e271c2668307174a3ce2028c0510045020e00189e480a30144039c46700150146028806b134a27ac0e08041198627b2005c00b13d6118c3db81d110aa181c3a9872300e6160c00989e480d7074402889eb00de27b413c891f00d601b42f0800313ca10fc470407d800e020a039c1d10b0e247a035c05113d601bc4f685e10c1a0744084858704f2247a028c471001711e403d846b0ce615bc04f800b13aa07140e1856913ca0d3c035868280170144316800a80a327b402884a680d701dc47040618b16370a01dc2930041001e01d85b700d6001c22e82d2800f01ac00380610b6a16ec33c406b80c201ac09d8073062a400c188807d179101ce156800680d7001c0358133004501ae00380610bb601ac03980a501422d1a052c6250bb6176461783ab04f21e2c7d383f1045d01ce003806100460acc23b8c290dda2d1a035c061000e0c54039806b00460acc0b4900d18510286159827901c101ae01d85570c8a134c003806105da176c2ec82791f4e1dc424b400780c20c4401d8565013e16dc2da8c7f000e157463b8205072a2d1a003c0610bb6001c10785d918523e9c098845519060c5460583770a0601b2030c33f000e3c8471a8cd700d6018423980a10bb6083c2ec85dd014a2ffc7d385df0082330c24b40a58bb6083c81080a516ea05840c88ba0814b11cc2ed80de8143176c1078c0b01be30a2030c5db041e18942ec82bf1fd60e2c60585df00c2038203ecb470282302a01dc03b0bb617641d585708077028401d85d9000e18942ed820f07163fac15f80e10bbe09fc0748c0b00c305040e58bc90d363e8a01dc06f0bb202842ed8007041e177401d80231f4e2cec6148fd117fe050c383403b800e176c107803b062230a201dc00700fa028405285db092e02a4149807d01760c4400082eb062a001c2ed822f046e00ec03084d306ee01d4465403b846e00ec13a8d4b0d4a3e5437086530c4a176c2ec857110920e3c1e9876d045a0e2464d40a9815202ee1888b46815301f418885db0b6a16ec158800108ba08dc3a28c770a8e2432052c5d90bb6083c15d8b47185200047d3823702de2392050c5db0bb211dc2b8407d800e02847ea85db0bba08d4118801d005a029423b811900fa2cec5a380e1054e3f44597813d166d01f6237847701520ab41cf864509a61774339806d004601f40a08143173102a600385db0bb23e9c011838b18522e840a1813f063a0a9c5dd40a58bb617642b840a18462039c0dc409f813e02844de409f8176179c054809f0ad226ec32880a503a2160c7a440a5814a02ea05fc0ef014d02ee04f868b138502a604f84c108d626d2050c563013f270404f80a1044a074405f852901ee089a050c9c1013e089430e86070ea6119c6c489b4813f16844e0809f0ba608943038753025e1c8a04fc09f002626ea04fc9c10ba6089430387550b42193c3a34041964a027c30380410ea5027e050808b013d0286592806f057101063398040808712ac021409f80de008204dc5170a362c6201cc78f08da13c401c404783a2011c17c89128113161c0e84039870200e4267812106ce1b0a040c6111dd501f665e850880df0bb41748037823e0cd2007c00f02162712009c07d0013) (ReplayFast.packedGroup 6 0x60a005c4c7001500ce30b800a8063045c32140038006017c003801319fa09e400c8f7f00cd00ae16a8f311ded00660e885870b0602440164007800e119c08440078982015a002c019164a00cc003806f008a00d404f8047000a00ac2b482350062083c54585df1506284420a821f1ce500c60028035013e2c940368415075100160238007006200dc00280750ad2272a023c045000e00c401b80050066006402389cd12ee08e448d4047806a027c5928007006200dc002894f012900d60038034808b001c0188037000a23740238045013e15bc0104047822a0082022cb25000e00c401b8005129e01141128382808b00644734037806e00ac2b4800b0c2201bc0198019164a27e42ea807b124a01844d54037805617b431c84d30ad200cc0378b25006e3e8c2ef80df097a0c1c36687210a1100de01585ed0c72115401580330ad2083c00c8007046a18242bc402b803201bc00382350055005e1a6809e800f00cc179800705da04ba003c033011612bc003856f0145001e01b80190bee0bdc019808b002e14041c6833b0862004407b90270c2a034c00f817517ca18a4592845d05da0a7400384d90aaa067408d804e802f00dc04f86290c2a011400582f3008e016c26c845900663dac0458b2505da005c23c8609041e036c0e881d9002a03846a7401785da00cc0458019164a005a02dc037008a2c94268803305e60ca40198f6b08d60232023c037008a002c04f86290bee2c9430a804700b6134421480f90bf1016e176803301160064592861509b2024c00bc10f0012026c00b805a812700cc045847901b6182405540478bee0bb401b8045013e18a4019808b00322c9430a85cb0b9a1ca40238ef901f60a9400384d91bee039c2aa80dc800f002c30884af100a1344056824908d60d1c67e8006808b17dc09240379f8e00641bc8501011617dc35a83cb07c2007c04f857108f2021406e40338bea0114018803700661202027c169026500de022803102322c9402784d1082e00dc2d340458026009417b9039008900de00982df207100c601b81a5006100d62b78031803208d400c810f01d6086c000402b806200662b28fc70a0200642af856319fa00240498b25016a002c308809f01ca11041e980f1021a3bcc1a680348033027c0498b25003200ac04c90290016158c2af808903a202840048373082a3ada049c09301ca202459286150ac602c413d802509b219cc2af80092072033c20583eb05520742058c09301620c3466b8fc7020902c62b18b250c2a136433980af8abe028e004810d05cd024e049880901c60e8a035c3cd075a0ec400584dd0275017620a809e806b3b64035403385be004c81c80050dae0a6c08e80350066028c02e83ea8123004c004405b8a522ff430886730e8e06b4380834f00b6275a001c0910006074400980090b06001405880fe8123004c08081d1000609e43078cfd015e024207fc279002633f40e8860f01233b64033407d821e03ac000405b99fa00243868dc31345001e02d8b3500d5000e16f80070016184403e80ff0006002430c83c703a2024428c81070359020604f82bb088e1012020c043010207a40204009801227f2041c0090105026e004809a81d70024075408d80120232048c0090121023e004808e80b7002402d40bd801202f2017c009005d043e0048a02821b00247d3410b801223da084c0091b55041e0048fb88203002438a40ff80121c4207ac0090a0d03c6004814a81ab00244b740c9801218d205ac0090a6102c6004825a815f00246ce40a1801220e2044c00910b102060048a2280ff00244a8407580122742035c00914d9019e00489ae80bf00244cd40578012277a02ac0090f81012e00489628087002457b40418012290a01cc009141500b600489288043002447540178012022c08640118c320a1c0504009802e157c0108011002e017c00880090c0e1d6c3408041002e010c016856b0242043c04f810700460444036402d80222fb430b8021002e31cc7a680fe8013002413c800b0c0e1d4c2e980810022005c01c884e802300440104029805a168a008c009002e09e430387511d8a1d4c38580410ce600442ff85d30f52074402a804b00521c8c48e82c103a201b4427856b0432002c21a842f10d6157c492838d0c62134c6fb405583a21ea4675892a8097074403682790c0e1d4c2e9842705ca2452004c041002e0044303875d0d9e012c02b800903a2161c05a404b808207d400886070ea6174c02581010e46001471b404b80ce0106001801780aa012c0208011002d0156025804105c2327a025c4bd0096119c03640178c0e1d5400b82670ba619943a3404b8022012c03584c100a901ae00b89d880ab005c141404b8082005c0448922808309e400b878513510046592806d0082013c30387550082174c025800b00aa0044020806f100a133c058404b808201bc2638011015e04ba021c6070eba1b3c0218f2f11b2181c3a980430ba609e403581d0808701b400b800311c9005e02180170191010e0ff84e30c0d005e00b82790086015c17e81d08087012c0b781d10b06005c26680070232010a025c025002d010e30387530ba600fc021401783a2012c30387530e4e01bc2948ced092e012c30387530e4e33b40ff87c306861cd409880f100ea3df400b8c1901aa01fa078c04b02de))) (q (q (ReplayFast.packedGroup 5 0x9e4086800903a232d4282806c803711ac00b82bd08ce07640178e4708d6002c02d401388da11ac00b82bb002639ec13c846b00160432009c46b002e119c00e400b88da005c2358469004e119c3c7855f0016004c70f8e6705762d2429b835f06da001408f845901fa08d406381390002031406680bd051e0344030805d0081004e73382bb1692017c05984470175002e234846b004e005c214846d089a002c41880808017005c2358469004e119c3c780130abe11b4214844d0036188415d800508aa116c2f480e9000202f400582bb004620c40598ded00f2084426a83630085006e0138429089a11b4234846b002e117400d80c11e3e020200dc13900360214040402788da009c02c80131e89009e236844b08d6005c15d86b10abe08cc03e401d857a07640178e5c802f005c2b4846d004e005c01f8023003a0d941b38e6708ce00d4142802c806b001404b855f0112028402a82e5021e017401b803c805b005c2fe822a803b10a401f85fd002e00740168467004e14fc28e810f0096002c17280348097005c214803f0bfa0074016853f0a3a128c013844d0226104c1858028805b31cc106811301521884226401d802e15ac233801706da009c01f84290abe0b94087804b003a014c3c7844d0e0a00b2025c0170abe043c01f8467004e0b9421483d9001600d601a802d899e002c00280c90356074403a806d00d6331a00ec36d003a094c016855f021e00140118831007a008601b8020807b07446a88d310b1e0352016c0230206042c01b8831005a346c6958cc900ea096402e804a805b013c0478ccb00ea33940384027802e009c233846d004600f4026805303b200bc037802d02060afc08580371a1100b601781d9005900f600b846d08ce11a43c781d9005e00f4016c2bf1cb9009e00b80270f1e119c236806f007e001c0ec802f015a001401e802d00ea01b401c858d1a4e015c033403d80ea01740364027802e00fc6838027007a1474639853e807b341c236803c80df15ac00bc46b002d00d617282eb0069005e03784cf007e03c467e800908da008c234803f0016184426784cb095e1da43908017009601fc02e82d4802f002c25784cf099601d4308809d00da005c1ef846900b901be01f842908ce11ac236800919fa008c037858b00ee001c002806d007204d426984d50196035a03bc0070012162c0028cfd01ea01b401c8afb038604d438e8f5109a6035c1d6808280df11ac01f802c802f11a400b40619d623acc2468e3e80bf076415e844b0165016e001810c80af023c0e48b6e802317f4008404f8722027a023c395013d01161cb809e806f01dc04f40358912) (ReplayFast.packedGroup 4 0x3e00786bc8043003c438400388f2000a00ec00f03b1006e2b480028027004c7338087010a379c6f580c3003e013c1c68de88033158c001401788e2000a009c03719b5003e001847100da15bc009805d014e002433984790ad2005c46e89c5139600dc039800f0041005e00b8019003600cc01d80a48037000c00280a708e201b4004867308f215bc00d8037003a278421b80730043070c341401d80061844238806d001219cc053801d052e1c7457d8279123900760018471017e01b200dc003000a11c403680a70012237c07788ec8033000c00b8569000a004c0538471001219cc23c856f004a1c7c00385630062006401b80451196239c2c586e68033083c004811719b6048c68c4017800611e400481170ad20014053847100da15bc47289d9103627fc01b80ef00760a7c0038cda8027000c0098003014e15bc01b86091a72000c23c856f1061004e00488df08e201b4053856f0ad22394039802a801715bc00140078c12000e0018019000e00245fe8005007218343b18ec503a2002c578810e8017001c0574009801609e4235846d08ce00242348017057a07640178fd31a12007402380451cb2395c22e805e8017002c107800988da119c2358017057611ac00d82790016008c0098469021a0024723883b00423462004c00b08d6)) (q (ReplayFast.packedGroup 2 0x3464007812c803b0a6c007838c802b0024001800b1062002c0284009802600a401080030452000c5cd8cdb0012008c031801d002a116425c40218016008401b80248043000c0048020804b000c01140138012000c0058019002e0084009822300d202da009c021022e004c0114021822e007407980211b9d) (q (ReplayFast.packedGroup 1 0x1174228845501b2004400e8023001e004c14980b9071a007c18f80851a6633c469d8cdb009201940d380ed025619dc00681e303ca00047f48d288047) (ReplayFast.packedGroup 0 0x38005002e006401080030016004c00d8009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31187 : (runProg 6 (evenMask 217) (s31187,get4 s31187 0) p31187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h84 h88 h90 h95 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4307 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z868,(R (R (R Z5408 u26 26) u90 90) u117 117),Z868,Z868⟩,⟨(R u7 Z1993 7),Z6296,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7166 u104 104) u119 119),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z189,(R (R Z4784 u26 26) u90 90),Z189,Z189⟩,⟨Z1235,Z5631,Z1235,Z1235⟩,⟨(R u108 Z2283 108),(R (R Z6552 u28 28) u104 104),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3437,(R Z7547 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z430 65),(R Z5156 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R Z1605 u87 87) 95),Z5821,(R u95 (R Z1605 u87 87) 95),(R u95 (R Z1605 u87 87) 95)⟩,⟨Z2458,Z6771,Z2458,Z2458⟩,Z3710⟩,⟨⟨(R Z647 u78 78),(R (R Z5322 u26 26) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1788,(R Z6064 u28 28),Z1788,Z1788⟩,⟨Z2745,Z6932,Z2745,Z2745⟩,Z3914⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5453,Z935,Z935⟩,⟨(R Z2056 u56 56),(R Z6348 u119 119),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3198 126),Z7293,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z285,Z4832,Z285,Z285⟩,⟨Z1370,Z5662,Z1370,Z1370⟩,⟨Z2336,(R Z6650 u119 119),Z2336,Z2336⟩,⟨Z3503,(R Z7673 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z499,(R (R Z5201 u26 26) u90 90),Z499,Z499⟩,⟨(R u1 Z1663 1),Z5886,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨(R u7 Z714 7),(R (R Z5341 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1853 108),Z6114,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2937 57),(R Z6993 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4576 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R Z5538 u117 117),Z1028,Z1028⟩,⟨(R Z2162 u44 44),Z6402,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3321,Z7370,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z320 71),Z4888,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,Z5696,Z1447,Z1447⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6716,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3591⟩,⟨⟨Z551,Z5247,Z551,Z551⟩,⟨Z1706,Z5980,Z1706,Z1706⟩,⟨Z2613,(R Z6858 u104 104),Z2613,Z2613⟩,Z3824⟩,⟨⟨(R u14 Z770 14),(R (R Z5361 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1918 u117 117),Z6180,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z88,Z4691,Z88,Z88⟩,⟨(R u88 Z1104 88),Z5598,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u107 Z2230 107),(R Z6454 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,Z7461,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1541 126),Z5732,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),Z6742,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651⟩,⟨⟨(R u108 Z588 108),(R Z5294 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1749,(R Z6028 u119 119),Z1749,Z1749⟩,⟨(R u116 Z2694 116),Z6893,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3868⟩,⟨⟨Z811,(R (R Z5381 u26 26) u90 90),Z811,Z811⟩,⟨Z1955,Z6233,Z1955,Z1955⟩,⟨(R u57 Z3019 57),(R Z7102 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4316,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R (R Z5414 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨(R u71 Z2016 71),Z6304,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7197 u104 104),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z194,(R (R Z4788 u26 26) u90 90),Z194,Z194⟩,⟨(R u121 Z1276 121),Z5637,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R (R Z6568 u28 28) u119 119),Z2295,Z2295⟩,⟨Z3452,(R Z7590 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z447 14),(R Z5171 u84 84),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5833 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6783 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3733⟩,⟨⟨(R u14 Z653 14),(R (R Z5327 u26 26) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u107 Z1796 107),Z6078,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2789 62),Z6938,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4500 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z5486,Z942,Z942⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),Z7299,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z296,Z4842,Z296,Z296⟩,⟨Z1376,Z5667,Z1376,Z1376⟩,⟨Z2345,Z6664,Z2345,Z2345⟩,⟨Z3515,(R Z7748 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5206 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1675 1),Z5958,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,(R Z6819 u28 28),Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R (R Z5346 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1860 116),(R Z6131 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4636 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z5562 u117 117),Z1047,Z1047⟩,⟨(R u108 Z2175 108),(R Z6411 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3328,Z7404,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),(R Z4900 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5709,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3615⟩,⟨⟨Z575,Z5260,Z575,Z575⟩,⟨Z1720,(R Z5992 u28 28),Z1720,Z1720⟩,⟨Z2633,Z6866,Z2633,Z2633⟩,Z3835⟩,⟨⟨(R u14 Z774 14),(R (R Z5366 u26 26) u90 90),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1922 u117 117),(R Z6194 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z7068,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4719 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1114 88),Z5603,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6472,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3382,(R Z7469 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u95 Z1583 95),Z5737,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u107 Z2433 107),Z6748,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3665⟩,⟨⟨Z593,Z5302,Z593,Z593⟩,⟨Z1756,Z6036,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6898,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3876⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6240,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4342,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z5437,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2031,Z6318,Z2031,Z2031⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7232,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4793 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1282 u90 90),(R Z5648 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2316,(R Z6610 u104 104),Z2316,Z2316⟩,⟨Z3458,(R (R Z7596 u28 28) u119 119),Z3458,Z3458⟩⟩,⟨⟨Z481,(R Z5192 u84 84),Z481,Z481⟩,⟨(R u95 (R u88 Z1637 88) 95),Z5846,(R u95 (R u88 Z1637 88) 95),(R u95 (R u88 Z1637 88) 95)⟩,⟨(R u108 Z2493 108),(R Z6788 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3741⟩,⟨⟨(R u14 Z663 14),(R (R Z5332 u26 26) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1819,Z6090,Z1819,Z1819⟩,⟨Z2837,(R Z6949 u28 28),Z2837,Z2837⟩,(R (R Z3985 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5509,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6374,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3232 u64 64),(R Z7310 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4858,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1391,Z5681,Z1391,Z1391⟩,⟨(R u62 Z2351 62),(R Z6680 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3522,(R (R Z7754 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u107 Z523 107),(R Z5218 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1692 65),Z5964,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u52 52),(R Z6824 u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3789⟩,⟨⟨(R u71 Z742 71),(R (R Z5351 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z6146,Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z7046,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4658 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5583 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6426,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3341,Z7416,Z3341,Z3341⟩⟩,⟨⟨Z334,(R Z5067 u84 84),Z334,Z334⟩,⟨Z1481,(R Z5713 u117 117),Z1481,Z1481⟩,⟨(R Z2396 u78 78),(R Z6730 u119 119),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3620⟩,⟨⟨(R u108 Z579 108),Z5266,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1729,Z6004,Z1729,Z1729⟩,⟨(R u116 Z2643 116),(R (R Z6877 u104 104) u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3858⟩,⟨⟨Z803,(R (R Z5371 u26 26) u90 90),Z803,Z803⟩,⟨Z1928,Z6206,Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z7074,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4755 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5610,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6490 u119 119),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R Z5107 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1591 95),Z5746,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u107 Z2438 107),(R Z6754 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3675⟩,⟨⟨(R u14 Z606 14),(R (R Z5313 u26 26) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1760,Z6042,Z1760,Z1760⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6918,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R (R Z5398 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6254 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),Z7146,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,Z5447,Z919,Z919⟩,⟨Z2052,Z6328,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7254 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4798 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5656,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2323,Z6632,Z2323,Z2323⟩,⟨Z3489,Z7615,Z3489,Z3489⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5196 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1644,(R Z5858 u117 117),Z1644,Z1644⟩,⟨(R u57 Z2512 57),(R Z6796 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3757⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6102,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2848 u56 56),Z6964,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5525,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2136,(R Z6382 u104 104),Z2136,Z2136⟩,⟨(R (R Z3258 u119 119) u128 128),Z7337,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1443 u90 90),(R Z5689 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2360 62),(R Z6708 u119 119),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3572,(R Z7809 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z540,Z5236,Z540,Z540⟩,⟨(R u65 Z1700 65),Z5972,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R (R Z6843 u28 28) u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3806⟩,⟨⟨(R u71 Z749 71),(R (R Z5356 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z6172,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z7054,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5592,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6438,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3355,(R Z7446 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1490,Z5727,Z1490,Z1490⟩,⟨Z2415,Z6735,Z2415,Z2415⟩,Z3644⟩,⟨⟨Z584,(R Z5273 u117 117),Z584,Z584⟩,⟨Z1739,(R Z6012 u104 104),Z1739,Z1739⟩,⟨Z2655,Z6887,Z2655,Z2655⟩,Z3862⟩,⟨⟨(R Z807 u78 78),(R (R Z5376 u26 26) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1940,(R Z6216 u104 104),Z1940,Z1940⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7088,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4261 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,Z4773,Z162,Z162⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5625,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6544 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3425,(R Z7525 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z5140 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R Z1600 u87 87) 95),(R Z5770 u117 117),(R u95 (R Z1600 u87 87) 95),(R u95 (R Z1600 u87 87) 95)⟩,⟨(R u107 Z2444 107),(R Z6763 u119 119),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3691⟩,⟨⟨Z625,(R (R Z5317 u26 26) u90 90),Z625,Z625⟩,⟨Z1764,Z6050,Z1764,Z1764⟩,⟨Z2729,Z6924,Z2729,Z2729⟩,Z3884⟩,⟨⟨(R u65 Z854 65),(R (R Z5403 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),Z6272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7155,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4308 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5410 u26 26) u90 90),Z877,Z877⟩,⟨(R u7 Z1995 7),Z6298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7181,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4785 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1248 57),Z5632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2284 108),(R Z6558 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3439,Z7549,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z431 65),(R Z5165 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,Z5822,Z1606,Z1606⟩,⟨Z2463,Z6772,Z2463,Z2463⟩,Z3712⟩,⟨⟨(R Z649 u78 78),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1790 u43 43),Z6070,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2777 62),Z6933,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4408 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z5462,Z938,Z938⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z7294,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z292,(R Z4834 u117 117),Z292,Z292⟩,⟨(R u95 Z1372 95),Z5664,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2339,(R Z6652 u119 119),Z2339,Z2339⟩,⟨Z3505,(R Z7741 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z514,(R (R Z5202 u26 26) u90 90),Z514,Z514⟩,⟨(R u1 Z1666 1),Z5954,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u7 Z716 7),(R (R Z5342 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1854 116),Z6118,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2938 57),(R Z6994 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4624,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z5540,Z1032,Z1032⟩,⟨(R u108 Z2164 108),Z6404,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,(R Z7372 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),Z4892,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1464,(R Z5698 u117 117),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6718,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3596⟩,⟨⟨Z557,Z5251,Z557,Z557⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨Z2629,Z6860,Z2629,Z2629⟩,Z3825⟩,⟨⟨(R u14 Z771 14),(R (R Z5362 u26 26) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1919,Z6182,Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1105 88),Z5600,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u107 Z2233 107),(R Z6456 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,Z7462,Z3375,Z3375⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5733,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2430,(R Z6743 u104 104),Z2430,Z2430⟩,Z3656⟩,⟨⟨(R u108 Z590 108),Z5296,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6894,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3873⟩,⟨⟨(R u1 Z814 1),(R (R Z5390 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6234,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7111,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4328,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R Z5417 u26 26) u90 90),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z6310 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3124,(R Z7205 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4789 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z5638,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2304,Z6602,Z2304,Z2304⟩,⟨Z3454,(R Z7591 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z453 14),(R Z5176 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u95 Z1633 95),(R Z5834 u117 117),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6785,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3735⟩,⟨⟨(R u14 Z654 14),(R (R Z5328 u26 26) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u107 Z1808 107),Z6080,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2790 62),Z6939,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5492,Z943,Z943⟩,⟨(R u121 Z2115 121),(R Z6364 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7300,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z297 u78 78),Z4848,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u95 Z1379 95),(R Z5668 u117 117),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2346,(R Z6670 u119 119),Z2346,Z2346⟩,⟨Z3517,(R (R Z7749 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5207 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1677 1),Z5959,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2579,Z6821,Z2579,Z2579⟩,Z3780⟩,⟨⟨(R u71 Z736 71),(R (R Z5347 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6132 u28 28),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2942 57),(R Z7011 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4650,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z5571,Z1049,Z1049⟩,⟨(R u108 Z2177 108),(R Z6412 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,(R Z7406 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),Z5710,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),Z6724,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3616⟩,⟨⟨(R u108 Z576 108),Z5261,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨(R Z2635 u52 52),(R Z6868 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3837⟩,⟨⟨Z777,(R (R Z5367 u26 26) u90 90),Z777,Z777⟩,⟨(R Z1923 u117 117),(R Z6196 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4720 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1116 88),(R Z5604 u117 117),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6474 u104 104),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3384,Z7471,Z3384,Z3384⟩⟩,⟨⟨Z387,(R (R (R Z5086 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R u95 Z1585 95),(R Z5739 u117 117),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u107 Z2434 107),Z6749,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3668⟩,⟨⟨Z599,(R Z5308 u117 117),Z599,Z599⟩,⟨Z1757,Z6038,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6900 u119 119),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3877⟩,⟨⟨(R u65 Z840 65),(R (R Z5395 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6244,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4344,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5443,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2035,Z6322,Z2035,Z2035⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7249 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4794 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,Z5652,Z1341,Z1341⟩,⟨Z2318,(R Z6611 u104 104),Z2318,Z2318⟩,⟨Z3469,Z7605,Z3469,Z3469⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5193 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u95 Z1638 95),(R Z5848 u117 117),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6790,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3750⟩,⟨⟨(R u14 Z665 14),(R (R Z5333 u26 26) u90 90),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨Z2838,Z6952,Z2838,Z2838⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4531,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z5521,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6376,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7322 u28 28),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4867,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1426,(R Z5683 u117 117),Z1426,Z1426⟩,⟨(R u62 Z2354 62),(R (R Z6686 u104 104) u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3524,(R (R Z7760 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u107 Z529 107),Z5227,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1694 65),Z5966,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6840 u28 28),Z2585,Z2585⟩,Z3801⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5352 u26 26) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1893,Z6148,Z1893,Z1893⟩,⟨(R u57 Z2948 57),(R Z7048 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4659 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),Z5586,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6428,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3351,(R Z7418 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R Z5071 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 Z1484 95),Z5715,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,Z3632⟩,⟨⟨Z580,Z5267,Z580,Z580⟩,⟨Z1734,Z6006,Z1734,Z1734⟩,⟨(R u116 Z2647 116),Z6884,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3859⟩,⟨⟨Z804,(R (R Z5372 u26 26) u90 90),Z804,Z804⟩,⟨Z1930,Z6208,Z1930,Z1930⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7075,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4761 u84 84),Z141,Z141⟩,⟨(R u7 Z1145 7),Z5612,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6492 u119 119),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3390,(R Z7496 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R Z5120 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1592 95),(R Z5748 u117 117),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u107 Z2439 107),Z6756,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3677⟩,⟨⟨(R u14 Z609 14),(R (R Z5314 u26 26) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1761,Z6044,Z1761,Z1761⟩,⟨Z2722,Z6919,Z2722,Z2722⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z6256 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z7147 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z5448,Z922,Z922⟩,⟨(R Z2053 u56 56),(R Z6330 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3181 62),Z7265,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z247,Z4801,Z247,Z247⟩,⟨(R (R Z1364 u28 28) u31 31),Z5657,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2330,(R Z6634 u104 104),Z2330,Z2330⟩,⟨Z3498,(R (R Z7647 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5197 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u88 Z1646 88),(R Z5859 u117 117),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u57 Z2518 57),Z6798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨Z705,(R (R Z5338 u26 26) u90 90),Z705,Z705⟩,⟨(R u108 Z1846 108),Z6104,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2850 u56 56),(R Z6966 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5526,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2157 u44 44),Z6390,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3317,(R Z7355 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z317 7),Z4884,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5692,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z6713,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3574,(R Z7822 u119 119),Z3574,Z3574⟩⟩,⟨⟨Z546,Z5237,Z546,Z546⟩,⟨(R u65 Z1701 65),Z5974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R Z6845 u28 28),Z2596,Z2596⟩,Z3818⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5357 u26 26) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1898,Z6174,Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z7055,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,Z5593,Z1086,Z1086⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6440,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3357,(R Z7447 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1498,(R Z5728 u117 117),Z1498,Z1498⟩,⟨Z2417,(R Z6738 u28 28),Z2417,Z2417⟩,Z3645⟩,⟨⟨(R u108 Z585 108),Z5285,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1743,Z6018,Z1743,Z1743⟩,⟨Z2659,Z6888,Z2659,Z2659⟩,Z3863⟩,⟨⟨(R Z808 u78 78),(R (R Z5377 u26 26) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1945,Z6224,Z1945,Z1945⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7090 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,Z4777,Z163,Z163⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5626,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u108 Z2279 108),(R Z6546 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3427,(R (R Z7526 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z5142 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 (R Z1601 u87 87) 95),(R Z5784 u117 117),(R u95 (R Z1601 u87 87) 95),(R u95 (R Z1601 u87 87) 95)⟩,⟨(R u107 Z2446 107),Z6764,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3696⟩,⟨⟨Z641,(R (R Z5319 u26 26) u90 90),Z641,Z641⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨Z2735,Z6925,Z2735,Z2735⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z6284,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z7157 u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4310 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),(R (R Z5411 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1996 7),Z6300,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7192 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4786 u26 26) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 Z1253 57),(R Z5634 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2287 108),(R Z6560 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z436,(R (R Z5168 u84 84) u117 117),Z436,Z436⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R Z5828 u117 117),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2469,Z6776,Z2469,Z2469⟩,Z3713⟩,⟨⟨(R Z650 u78 78),(R (R Z5325 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1791 u43 43),Z6074,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2780 62),Z6934,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5469 u117 117),Z940,Z940⟩,⟨(R u57 Z2089 57),Z6354,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7295,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4836,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u95 Z1373 95),Z5665,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2342,(R Z6654 u104 104),Z2342,Z2342⟩,⟨Z3506,(R Z7742 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5203 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),Z5956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6812,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R u7 Z720 7),(R (R Z5344 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6124,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2939 57),(R Z6995 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4627,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z5541,Z1044,Z1044⟩,⟨(R u108 Z2166 108),(R Z6409 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3323,(R Z7378 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z324 71),Z4897,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5701,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u126 Z2377 126),Z6719,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5254 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1713,Z5984,Z1713,Z1713⟩,⟨Z2630,(R Z6862 u119 119),Z2630,Z2630⟩,Z3830⟩,⟨⟨(R u14 Z772 14),(R (R Z5363 u26 26) u90 90),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R Z1920 u117 117),Z6184,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),Z7062,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5601,Z1108,Z1108⟩,⟨(R u107 Z2241 107),Z6462,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(R Z7463 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1580 95),(R Z5734 u117 117),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2431,Z6745,Z2431,Z2431⟩,Z3658⟩,⟨⟨(R u108 Z591 108),(R Z5299 u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6895,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3874⟩,⟨⟨(R u1 Z817 1),(R (R Z5391 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,Z6236,Z1959,Z1959⟩,⟨(R u57 Z3022 57),Z7112,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4332,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5419,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6311 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4791 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z6606,Z2310,Z2310⟩,⟨Z3455,(R (R Z7592 u28 28) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u14 Z458 14),(R Z5178 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u95 (R u88 Z1634 88) 95),Z5841,(R u95 (R u88 Z1634 88) 95),(R u95 (R u88 Z1634 88) 95)⟩,⟨(R u108 Z2481 108),Z6786,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3737⟩,⟨⟨(R u14 Z656 14),(R (R Z5329 u26 26) u90 90),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1814,(R Z6082 u104 104),Z1814,Z1814⟩,⟨(R u62 Z2792 62),Z6940,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4516,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5495 u117 117),Z958,Z958⟩,⟨(R u121 Z2117 121),Z6370,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,Z7301,Z3211,Z3211⟩⟩,⟨⟨(R Z298 u78 78),Z4853,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u95 Z1384 95),Z5670,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2347,(R Z6672 u119 119),Z2347,Z2347⟩,⟨Z3519,(R Z7751 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z520,Z5215,Z520,Z520⟩,⟨(R u1 Z1678 1),Z5960,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2581 u52 52),Z6822,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3782⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z7017 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5577 u117 117),Z1054,Z1054⟩,⟨Z2187,Z6418,Z2187,Z2187⟩,⟨Z3337,Z7408,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z331 71),(R Z5062 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 Z1474 95),Z5711,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u126 Z2388 126),Z6725,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3618⟩,⟨⟨Z577,Z5262,Z577,Z577⟩,⟨Z1724,Z6000,Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z6869 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3839⟩,⟨⟨Z783,(R (R Z5368 u26 26) u90 90),Z783,Z783⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7070,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4732,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,Z5606,Z1119,Z1119⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6476 u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3385,(R Z7474 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1586 95),Z5741,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2435,Z6750,Z2435,Z2435⟩,Z3670⟩,⟨⟨(R u14 Z603 14),(R Z5309 u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1758,Z6040,Z1758,Z1758⟩,⟨(R u116 Z2706 116),Z6901,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3878⟩,⟨⟨(R u65 Z843 65),(R (R Z5396 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6245,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3045 121),(R Z7134 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4347,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z5444,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2041,Z6324,Z2041,Z2041⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1355,Z5653,Z1355,Z1355⟩,⟨Z2319,Z6618,Z2319,Z2319⟩,⟨Z3471,(R Z7607 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5194 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u95 (R u88 Z1640 88) 95),(R Z5849 u117 117),(R u95 (R u88 Z1640 88) 95),(R u95 (R u88 Z1640 88) 95)⟩,⟨Z2507,(R Z6792 u119 119),Z2507,Z2507⟩,Z3754⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5334 u26 26) u90 90),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1825,(R Z6098 u119 119),Z1825,Z1825⟩,⟨Z2842,(R Z6954 u104 104),Z2842,Z2842⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4540 u117 117),Z35,Z35⟩,⟨(R (R Z968 u84 84) u87 87),Z5522,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7325,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4879 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5685,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R (R Z6688 u104 104) u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3525,(R (R (R Z7762 u28 28) u104 104) u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u107 Z535 107),Z5228,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1695 65),Z5968,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u52 52),(R Z6841 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3803⟩,⟨⟨(R u71 Z746 71),(R (R Z5353 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R Z6150 u104 104),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z7050,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4660 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5587,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6430 u104 104),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3352,Z7427,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1485 95),Z5716,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2404,Z6732,Z2404,Z2404⟩,Z3633⟩,⟨⟨(R u108 Z581 108),Z5270,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1735,Z6008,Z1735,Z1735⟩,⟨(R u116 Z2648 116),Z6885,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3860⟩,⟨⟨(R Z805 u78 78),(R (R Z5374 u26 26) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1931,Z6212,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7076,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z4768 u26 26) u90 90),Z160,Z160⟩,⟨(R u7 Z1148 7),(R Z5613 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6538 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3422,(R Z7502 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),(R Z5125 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1595 95),(R Z5749 u117 117),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u107 Z2440 107),Z6757,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3689⟩,⟨⟨Z612,(R (R Z5315 u26 26) u90 90),Z612,Z612⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨Z2723,Z6920,Z2723,Z2723⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R Z5401 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z6266,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7152,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4399,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z5449,Z924,Z924⟩,⟨(R Z2054 u56 56),(R Z6332 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 Z3191 62),(R Z7267 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z267 14),Z4814,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u95 Z1368 95),(R Z5659 u117 117),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2332,(R Z6636 u104 104),Z2332,Z2332⟩,⟨Z3500,Z7661,Z3500,Z3500⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u88 Z1649 88),(R Z5865 u117 117),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R (R Z5339 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1847 116),Z6108,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2933 57),(R Z6972 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4567,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5528 u117 117),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R Z2159 u44 44),(R Z6398 u119 119),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3318,(R Z7356 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z318 71),(R Z4885 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1445 u84 84),Z5693,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6714,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3579,(R Z7824 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z547,Z5240,Z547,Z547⟩,⟨(R u65 Z1703 65),Z5976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),(R (R Z6847 u28 28) u119 119),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3821⟩,⟨⟨Z758,(R (R Z5358 u26 26) u90 90),Z758,Z758⟩,⟨Z1899,Z6176,Z1899,Z1899⟩,⟨(R u121 Z2954 121),Z7056,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5596,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6446 u119 119),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3359,(R (R Z7448 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1530 126),Z5730,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2423 u43 43),Z6740,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3647⟩,⟨⟨Z586,(R Z5288 u117 117),Z586,Z586⟩,⟨Z1744,Z6020,Z1744,Z1744⟩,⟨(R Z2665 u119 119),Z6889,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3864⟩,⟨⟨Z809,(R (R (R Z5378 u26 26) u90 90) u117 117),Z809,Z809⟩,⟨Z1949,(R Z6230 u119 119),Z1949,Z1949⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z4778,Z164,Z164⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5628 u117 117),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u108 Z2280 108),(R Z6548 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3428,(R (R Z7530 u28 28) u119 119),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R Z5146 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R Z1603 u87 87) 95),Z5818,(R u95 (R Z1603 u87 87) 95),(R u95 (R Z1603 u87 87) 95)⟩,⟨Z2451,Z6766,Z2451,Z2451⟩,Z3707⟩,⟨⟨Z644,(R (R Z5320 u26 26) u90 90),Z644,Z644⟩,⟨Z1768,Z6056,Z1768,Z1768⟩,⟨Z2740,Z6926,Z2740,Z2740⟩,Z3886⟩,⟨⟨Z859,(R (R Z5406 u26 26) u90 90),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z6292 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7158 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4311 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R (R (R Z5413 u26 26) u90 90) u117 117),Z887,Z887⟩,⟨(R u7 Z1997 7),Z6302,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7195,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4787 u26 26) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u121 Z1274 121),Z5636,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2294 108),(R (R Z6566 u28 28) u119 119),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3446,(R Z7589 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z5170 u84 84),Z440,Z440⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5830,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6780,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3715⟩,⟨⟨Z651,(R (R Z5326 u26 26) u90 90),Z651,Z651⟩,⟨Z1792,Z6076,Z1792,Z1792⟩,⟨(R u62 Z2781 62),(R Z6936 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4484,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5484 u117 117),Z941,Z941⟩,⟨(R u57 Z2093 57),Z6356,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),(R Z7297 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4837,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,Z5666,Z1375,Z1375⟩,⟨Z2344,(R Z6656 u104 104),Z2344,Z2344⟩,⟨Z3512,(R (R Z7743 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1674 1),Z5957,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),(R Z6813 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R (R Z5345 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1859 108),(R Z6130 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2940 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4630,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R u108 Z2173 108),(R Z6410 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,(R Z7401 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R Z4899 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5703 u117 117),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u126 Z2380 126),(R Z6721 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3614⟩,⟨⟨Z574,Z5258,Z574,Z574⟩,⟨Z1718,(R Z5990 u28 28),Z1718,Z1718⟩,⟨Z2632,Z6863,Z2632,Z2632⟩,Z3833⟩,⟨⟨(R u14 Z773 14),(R (R Z5365 u26 26) u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1921 u117 117),Z6188,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7063 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1113 88),Z5602,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6468,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3380,Z7465,Z3380,Z3380⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u95 Z1582 95),Z5736,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u107 Z2432 107),(R Z6747 u119 119),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩,⟨⟨(R u108 Z592 108),Z5301,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R u116 Z2700 116),(R Z6896 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3875⟩,⟨⟨(R u1 Z819 1),(R (R Z5392 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1968,Z6238,Z1968,Z1968⟩,⟨(R u57 Z3029 57),(R Z7129 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4282 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4340,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5431,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6312 u28 28),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7220,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4792 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z5646,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R Z6609 u104 104),Z2313,Z2313⟩,⟨Z3456,(R Z7594 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z470,(R (R Z5188 u84 84) u117 117),Z470,Z470⟩,⟨(R u95 Z1635 95),Z5845,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u108 Z2487 108),Z6787,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3739⟩,⟨⟨(R u14 Z657 14),(R (R Z5330 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1818,(R Z6084 u104 104),Z1818,Z1818⟩,⟨Z2836,(R Z6941 u104 104),Z2836,Z2836⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5502,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6372,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3228,(R Z7302 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z302 7),Z4857,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u95 Z1386 95),Z5680,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2348,(R Z6678 u104 104),Z2348,Z2348⟩,⟨Z3521,(R (R Z7753 u28 28) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z522,Z5216,Z522,Z522⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u52 52),Z6823,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3783⟩,⟨⟨(R u71 Z740 71),(R (R Z5350 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1876,Z6142,Z1876,Z1876⟩,⟨(R u57 Z2946 57),(R Z7043 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5580,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6424,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3339,(R Z7413 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5065 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u95 Z1476 95),Z5712,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 Z2391 126),(R Z6726 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3619⟩,⟨⟨Z578,(R Z5264 u117 117),Z578,Z578⟩,⟨Z1726,Z6002,Z1726,Z1726⟩,⟨(R u116 Z2642 116),(R Z6875 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3854⟩,⟨⟨Z794,(R (R (R Z5369 u26 26) u90 90) u117 117),Z794,Z794⟩,⟨Z1925,Z6204,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),Z5609,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6484,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3386,(R Z7487 u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R Z5094 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1589 95),Z5742,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2437,Z6751,Z2437,Z2437⟩,Z3674⟩,⟨⟨(R u14 Z605 14),Z5312,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1759,Z6041,Z1759,Z1759⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6912 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3879⟩,⟨⟨(R u65 Z845 65),(R (R Z5397 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u118 118),Z6248,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7145,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4356 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5446,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2048,Z6326,Z2048,Z2048⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7252 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4797 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1361,Z5655,Z1361,Z1361⟩,⟨Z2320,(R Z6626 u119 119),Z2320,Z2320⟩,⟨Z3472,(R Z7613 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5195 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u88 Z1643 88),Z5852,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u57 Z2509 57),Z6793,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5335 u26 26) u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1831,(R Z6100 u119 119),Z1831,Z1831⟩,⟨Z2843,(R Z6961 u28 28),Z2843,Z2843⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z5524,Z973,Z973⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u95 Z3256 95),(R Z7333 u28 28),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u7 Z315 7),Z4881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5688,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6706 u119 119),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3534,(R Z7803 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u107 Z538 107),(R Z5231 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1698 65),Z5970,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z6842 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3805⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5355 u26 26) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1895,Z6160,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z7053,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5590,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6432 u104 104),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3353,(R Z7445 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1487 95),Z5725,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2411,Z6733,Z2411,Z2411⟩,Z3642⟩,⟨⟨(R u108 Z582 108),Z5271,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1738,(R Z6010 u104 104),Z1738,Z1738⟩,⟨(R u116 Z2649 116),Z6886,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3861⟩,⟨⟨(R Z806 u78 78),(R (R Z5375 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1937,(R Z6214 u104 104),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7077 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,Z4771,Z161,Z161⟩,⟨(R u88 Z1222 88),Z5616,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6542 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3424,(R Z7524 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R Z5136 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1598 95),Z5752,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2441,(R Z6759 u104 104),Z2441,Z2441⟩,Z3690⟩,⟨⟨Z615,(R (R Z5316 u26 26) u90 90),Z615,Z615⟩,⟨Z1763,Z6048,Z1763,Z1763⟩,⟨Z2726,(R Z6922 u28 28),Z2726,Z2726⟩,Z3883⟩,⟨⟨(R u65 Z853 65),(R (R Z5402 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z6268,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3057 121),(R Z7153 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5452,Z926,Z926⟩,⟨(R Z2055 u56 56),Z6340,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7275,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z270,Z4826,Z270,Z270⟩,⟨Z1369,Z5661,Z1369,Z1369⟩,⟨Z2334,Z6644,Z2334,Z2334⟩,⟨Z3501,(R Z7668 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z493,(R (R Z5200 u26 26) u90 90),Z493,Z493⟩,⟨Z1659,(R Z5871 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R (R Z5340 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6112,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2936 57),Z6976,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5537,Z1023,Z1023⟩,⟨Z2161,(R Z6400 u119 119),Z2161,Z2161⟩,⟨Z3319,(R (R Z7357 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z319 71),Z4887,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5694 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),Z6715,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨Z548,(R Z5243 u117 117),Z548,Z548⟩,⟨(R u65 Z1704 65),Z5978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u118 118),Z6857,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3823⟩,⟨⟨(R u14 Z761 14),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1902,Z6178,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7058 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4679 u117 117),Z87,Z87⟩,⟨(R u88 Z1103 88),Z5597,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6448 u119 119),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3372,(R Z7450 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1535 126),Z5731,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u43 43),Z6741,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3649⟩,⟨⟨(R u108 Z587 108),Z5292,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1746,(R Z6026 u119 119),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6891 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3866⟩,⟨⟨(R Z810 u78 78),(R (R Z5380 u26 26) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1950,(R Z6232 u119 119),Z1950,Z1950⟩,⟨Z3018,Z7100,Z3018,Z3018⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4782,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z5630,(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨(R u108 Z2281 108),(R (R Z6550 u28 28) u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3430,Z7539,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R Z5155 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 (R Z1604 u87 87) 95),(R Z5819 u117 117),(R u95 (R Z1604 u87 87) 95),(R u95 (R Z1604 u87 87) 95)⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R Z646 u78 78),(R (R Z5321 u26 26) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1787 u43 43),(R Z6062 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2744,(R Z6927 u104 104),Z2744,Z2744⟩,Z3895⟩,⟨⟨Z864,(R (R Z5407 u26 26) u90 90),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6294,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7164 u104 104),Z3071,Z3071⟩,(R (R Z4306 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31187 ok31187)
