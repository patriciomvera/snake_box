import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s35497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 7453250302382673575962) (lf 57349)) (node (lf 94569074278532) (lf 819749693805658136) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486466157489704943750) (lf 126450951569460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 1103472077786349576) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 963864884028997643) (lf 107763280150566) (lf 1155211)) (node (lf 1062944631225090188) (lf 1080976068271767576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 7896071256936496496698) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 5903624711100845686792) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 8191327255104513048646) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7527109346167288709164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 963875880487796800) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 114358336749576) (lf 3326217) (lf 3326217))) (node (node (lf 10335977612) (lf 1008922873824018516) (lf 10335977612) (lf 10335977612)) (node (lf 864796144030826654) (lf 963870381587218484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357382309134366) (lf 9150611997831264501844) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244363) (lf 96766955749396) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 136348502523915) (lf 972878685319921696) (lf 1335431)) (node (lf 819750800901554310) (lf 112155286732824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118761216049288) (lf 837769593363054646) (lf 118761216049288) (lf 118761216049288)) (node (lf 15906480301) (lf 1103472078725873686) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 100064886702132) (lf 12349423658) (lf 1187979)) (node (lf 11745452199) (lf 1117010363385823256) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 8265096210403906191418) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 7010438362724686807048) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 1026922978682372154) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 864785693569187884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 9150620994035402981440) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 82472767504396) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 1080981565829988363) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1080966172666970164) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 8486529212276024311894) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408215) (lf 84672461881366) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 116557292929048) (lf 7969759141945038684196) (lf 4630683653)) (node (lf 102816082665643) (lf 1026920777309929496) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 9150503894947532996662) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110620845065368920025317422) (lf 1103478677137915946) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 125353386082356) (lf 122057602613296) (lf 2214731789)) (node (lf 132504104607919) (lf 131948912394264) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933443) (lf 1008908579568877626) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 7010501413119470108680) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768341) (lf 954868679756480523) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 8855392013067104190508) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 8855401037858544992332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408169) (lf 12349177868) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454623) (lf 123153758814219) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505150469) (lf 1026932871938015284) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 7305658333195195957270) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 131950455947288) (lf 8191291207615796346916) (lf 581639)) (node (lf 3288702989) (lf 918839882200645656) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 1103500669920936016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879587985) (lf 136348770959412) (lf 13557497930) (lf 11879587985)) (node (lf 3959873587) (lf 1080958476085526572) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 7896125303430559924288) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884026638398) (lf 96766150443016) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404224882845061103626) (lf 1080969471201902603) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 9150611975841031946284) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950553) (lf 1117004866230616140) (lf 16711950553) (lf 16711950553)) (node (lf 3424567) (lf 8191075026037589147668) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 1117019160754192486) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1035945568885194804) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 1117018059967381604) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 104463671476246) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 107762474844186) (lf 155659)) (node (lf 1026915284114751620) (lf 954857684640038936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335815) (lf 131948912394292) (lf 14564335815) (lf 14564335815)) (node (lf 61030076801067) (lf 16442785800) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155085) (lf 1026915282100977708) (lf 7969930279830390702118) (lf 1155085)) (node (lf 4228259887) (lf 1008922871206674456) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 864793390150582330) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635))) (node (node (lf 29138736029715) (lf 1116992772206690358) (lf 118761215164496) (lf 29138736029715)) (node (lf 105015777091763) (lf 8412553061706957799468) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 8412724209487914467392) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 122054918258696) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 116555346771975) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 100062672109620) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162959) (lf 1035944470984310868) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490125) (lf 999900282278887444) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 3489857543) (lf 8191246169420499304480) (lf 1597579)) (node (lf 8486322024707295297670) (lf 125351036878872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 7896071254737473241142) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574827) (lf 1103475377529241626) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 105557411659787) (lf 936849889374634032) (lf 1695889)) (node (lf 16040452263) (lf 123152416636952) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 954865384040333370) (lf 16174948557) (lf 16174948557)) (node (lf 8523800631) (lf 8191029983444245594120) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 1035930175722176523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 7822338316140471222316) (lf 12886417590) (lf 12886417590)) (node (lf 135804653068439) (lf 105561572851776) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162395) (lf 7969732107153134878732) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 117656804900950) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 954868679756480564) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1026938371241181270) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227993) (lf 7969714098252183502870) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074084997) (lf 117653515730955) (lf 7305703376888051138596) (lf 11074084997)) (node (lf 837765199746654346) (lf 100064014286872) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871749) (lf 954863183674900534) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436235982) (lf 16443113520) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473609) (lf 126450682724363) (lf 999903583229689918) (lf 3288473609)) (node (lf 132504104607889) (lf 131949851967512) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 1026922978078392378) (lf 14430150867) (lf 14430150867)) (node (lf 136905775325369) (lf 6272640657369000624136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233367) (lf 963875882702389312) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 8412679162496524402732) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426865689) (lf 1026932872340865100) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 6051207677487115059220) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454609) (lf 1080989262411497483) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931139) (lf 1117004865827602484) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 1035951068054077536) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 6494019608349008805910) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 136348770959384) (lf 122056797306916) (lf 1630343)) (node (lf 97318390292621) (lf 1026926274868150296) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 9150611981338590085174) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990128) (lf 1103512765085892696) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 9329164340) (lf 14497022040) (lf 1204243)) (node (lf 12550856883) (lf 7084369473998944649260) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 918839885556187200) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260675) (lf 999900281473581064) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 105561572507659) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672799) (lf 9150620983040286703660) (lf 69823216672799) (lf 69823216672799)) (node (lf 14899888330) (lf 963886875604074580) (lf 14899888330) (lf 14899888330)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 136348502524010) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 117656200593460) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 1117018060370149476) (lf 61029808365639) (lf 61029808365639)) (node (lf 3441009) (lf 107762206408726) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 7969732118148251156512) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 1035922479140667416) (lf 6912532515) (lf 6912532515)) (node (lf 14027366537) (lf 131949851967540) (lf 14027366537) (lf 14027366537)) (node (lf 1630363545429098538) (lf 1103478675124649996) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11611021453) (lf 1080958476085461003) (lf 118758396592166) (lf 11611021453)) (node (lf 7449468971) (lf 1080980466318344216) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 7822338323837052616762) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 7969660047360073564168) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 864793392096739386) (lf 8781650096957661364312) (lf 46732801122309)) (node (lf 105015777091735) (lf 9150422824656682041388) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 1008911878103760960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 864793387331960884) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926440472734) (lf 9150666041026793046100) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342673) (lf 7674728321559367811092) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266648) (lf 122056528871456) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 136347495333912) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 864791191127326774) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 134702523744288) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302663) (lf 116557292929076) (lf 8191246178216592326704) (lf 1302663)) (node (lf 4362477613) (lf 1035953265466703896) (lf 4362477613) (lf 4362477613)) (node (lf 132505178579089) (lf 8855401027962940342330) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 6493974564656153624584) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488019) (lf 1080966174210916410) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 8855355984270085161004) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076770979996205891734) (lf 7896161338824648720460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 93467883945996) (lf 3293467) (lf 3293467))) (node (node (lf 53328528793625) (lf 1035951068658057312) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235342531) (lf 1035933474257109044) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 1080981565830152278) (lf 123709957996704) (lf 123709957996704)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 123154631229464) (lf 972878685588357156) (lf 13221601413)) (node (lf 26941055131685) (lf 963872580610506776) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8412679167994082541622) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317645164718) (lf 134704134553680) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 9329000500) (lf 972885284000301124) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 864785690750517292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761491) (lf 1035930177333149754) (lf 1761491) (lf 1761491)) (node (lf 1121531563521802424) (lf 7969741112153366380552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945329673) (lf 1026926274868150279) (lf 48929945329673) (lf 48929945329673)) (node (lf 483381) (lf 9150548925446248644652) (lf 483381) (lf 483381)) (node (lf 14564384981) (lf 1035940071595622476) (lf 14564384981) (lf 14564384981)) (node (lf 3277107) (lf 7010438369321756573716) (lf 3277107) (lf 3277107))) (node (node (lf 2885984291) (lf 125352782102539) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1026937269984591924) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 855785094336987158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9739988966106397196292) (lf 94567060111404) (lf 7969786164642314584102) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 1116998268757737496) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1035927978309894198) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 6272523563778688778248) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 837769595577647158) (lf 15973417070) (lf 3422740499)) (node (lf 12550824083) (lf 8264961094718503436332) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 8486457142587358347328) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023))) (node (node (lf 12550627475) (lf 1026932871938015243) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 94566456573996) (lf 106115691405471) (lf 106115691405471)) (node (lf 122059885199514) (lf 8412724220483030745172) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195205) (lf 8191093040436098662420) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 8456585227) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1080987063388209204) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13208400242012121219110) (lf 9150666050922397696102) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 8781587010278994346006) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 91270202834976) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 94566456066072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882010476680) (lf 7822257256844736544822) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175177933) (lf 1103472078591655956) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758472325) (lf 94567060717612) (lf 828759099868315690) (lf 13758472325)) (node (lf 11879702699) (lf 1026938369496236056) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 918836585679126586) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007253) (lf 6051207670890045292552) (lf 2007253) (lf 2007253))) (node (node (lf 116558232961156) (lf 963872584167505978) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841255) (lf 7896071249239915102252) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653084887) (lf 9150611986836148224064) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1026938371845161046) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272032) (lf 1008908577555300404) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 8486511197877514797142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 114359142055956) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 105557411430407) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 1400875) (lf 918834384642424856) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7822338321638029361206) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 134702523777060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 117657073008692) (lf 114361021104176) (lf 1695903)) (node (lf 7583703057) (lf 125352782102552) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 8486511182484352008250) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 87970057289736) (lf 16577781943) (lf 16577781943))) (node (node (lf 963857191810515078) (lf 102263037575179) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341803) (lf 8265096202707324796972) (lf 4228341803) (lf 4228341803)) (node (lf 53332287348821) (lf 8855392030659290234956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 882806691430170636) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225552) (lf 1080987064931844192) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 105561572507700) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1080981566769725526) (lf 6913040483) (lf 6913040483)) (node (lf 3473761) (lf 90170020102166) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 9060565016) (lf 107763145932836) (lf 1105927)) (node (lf 24741897609229) (lf 102261695397912) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 963870384271835190) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723713616) (lf 1103512763341062206) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940557) (lf 131950724382772) (lf 13289062470) (lf 14026940557)) (node (lf 3691421747) (lf 1008900880973856812) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 9150666026733141884986) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 7969759126551875895304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573015638421454856) (lf 1035933476472012864) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 434221) (lf 8855446056262632734764) (lf 434221) (lf 434221)) (node (lf 16711885015) (lf 1080976068272013388) (lf 16711885015) (lf 16711885015)) (node (lf 3506485) (lf 8191029990041315360788) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 1080990361923141643) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 1117009263874179124) (lf 15369674949) (lf 15369674949)) (node (lf 195719848296484) (lf 8855473108646722584676) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457387) (lf 12349259798) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 837764098019508268) (lf 972878685722574886) (lf 106507)) (node (lf 130303739076749) (lf 1008918473160097816) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 1080963974583681078) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 7674476113383164837896) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 114362363281476) (lf 10403094675)) (node (lf 1387137825643986964) (lf 8855256905078282829868) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098997070630109332) (lf 954868682575216704) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178761) (lf 108860778528776) (lf 3178761) (lf 3178761))) (node (node (lf 10805747853) (lf 1117004867103031372) (lf 10805747853) (lf 10805747853)) (node (lf 105015911309471) (lf 837769590141796404) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701855) (lf 9150593983432754987092) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227975) (lf 7969741118750436147220) (lf 3227975) (lf 3227975))) (node (node (lf 6778429477) (lf 136348502573176) (lf 6778429477) (lf 6778429477)) (node (lf 14430101703) (lf 125351439925300) (lf 14430101703) (lf 14430101703)) (node (lf 127008828350631) (lf 136347898544234) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 130851950936086) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7674611231267590848538) (lf 155653)) (node (lf 125355869642914) (lf 837764092583575576) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027382981) (lf 1080990361923141684) (lf 14027382981) (lf 14027382981)) (node (lf 1108012517094375590) (lf 1103475376321282056) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 1008900883591462956) (lf 8191246172719034187814) (lf 1269899)) (node (lf 1062946280693858444) (lf 1117004865827602456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 8265006138411358617658) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 6051198663690790535176) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 122059079008326) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 7822257251347178405932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106587207) (lf 8855401031261475225664) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178765) (lf 8191327221019652587528) (lf 3178765) (lf 3178765))) (node (node (lf 10738630796) (lf 1008922871206674443) (lf 10738630796) (lf 10738630796)) (node (lf 860289795624386718) (lf 1008906378532012084) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321431) (lf 1026937271729553492) (lf 15101321431) (lf 15101321431)) (node (lf 3375437) (lf 855785094202769428) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597575) (lf 9060728843) (lf 999900283084193824) (lf 1597575)) (node (lf 1035923583015338118) (lf 116553870114840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8855274924974350483510) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 134702523662358) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187975) (lf 102263641554996) (lf 7969903260431649685546) (lf 1187975)) (node (lf 12819226795) (lf 117656200593432) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 954865382698156090) (lf 16174948559) (lf 16174948559)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 1026922976333217803) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8855301941074556616748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1035933475868033088) (lf 122609976631447) (lf 122609976631447)) (node (lf 3408153) (lf 6051225687487578062860) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 1117010364392734806) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1116994970222805044) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 1026938369899003990) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424599) (lf 6051252714582900473878) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 116553869885451) (lf 93469494558756) (lf 4630814725)) (node (lf 102815948431523) (lf 1035927976698888216) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 918834387998048310) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361574202983892762670) (lf 1103500667370799146) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 125351036878859) (lf 130853695766576) (lf 3288473613)) (node (lf 106114751766673) (lf 136347495776280) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 1026922976736215098) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 7305649318299359805448) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 954868683447631936) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 9150539918246993887276) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 963882478899740748) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457321) (lf 108861046964236) (lf 3457321) (lf 3457321))) (node (node (lf 12953329809) (lf 1035953265466703883) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021381) (lf 1035940071326974004) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181459491) (lf 1026943868799320160) (lf 7181459491) (lf 7181459491)) (node (lf 3424613) (lf 7969741119849947774998) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 131948911722507) (lf 114360215797796) (lf 1122439)) (node (lf 3020201997) (lf 954868679756480536) (lf 3020201997) (lf 3020201997)) (node (lf 5436465227) (lf 1008906380545622070) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 16443375696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027071633) (lf 8456142855) (lf 972891881070067792) (lf 14027071633)) (node (lf 3691405347) (lf 1116987273641361452) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 8265060184905422045248) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 855785093397463048) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 1116998269764829248) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 1026915281496997932) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454570708) (lf 8265105231896812109908) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522871) (lf 87970862596116) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 126452897923174) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 117654858416180) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 125352782151780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342703) (lf 8781505945485701529622) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 6125057710773940551712) (lf 548875)) (node (lf 125355869642884) (lf 963864884028997656) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027382921) (lf 136347495776308) (lf 14027382921) (lf 14027382921)) (node (lf 61030076604459) (lf 1103466580496564236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652990688889487364) (lf 1026915279751708683) (lf 114360350015526) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1026937269984591896) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8855301948771138011194) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7010429355525432049672) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 1116992771199516683) (lf 8781623070961850581072) (lf 46732801122323)) (node (lf 101717107957927) (lf 8486340038001930223660) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 8486511185782886891584) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 130851011411976) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 116555346771979) (lf 4228128799) (lf 4228128799)) (node (lf 4362477601) (lf 1080963973643681844) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162911) (lf 1080980466318524500) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178833) (lf 12349243412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 9060122648) (lf 114359947362336) (lf 1335443)) (node (lf 3288653861) (lf 126450682724376) (lf 3288653861) (lf 3288653861)) (node (lf 13758980291) (lf 8265006136212335362102) (lf 13758980291) (lf 13758980291)) (node (lf 62129856929871) (lf 1103486372645683226) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 112155286732807) (lf 972878686393663536) (lf 1302667)) (node (lf 16040583343) (lf 1080987063388209176) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 8265105217603160948794) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 82472499068936) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 102263641948218) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136352328261814) (lf 7896125292435443646508) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 9150666030031676768320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 90169349013516) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 1026943867054456839) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 963875879145439284) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 1035945569153761366) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162463) (lf 8191075027137100775446) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221568645) (lf 123151744958471) (lf 7969786163542802956324) (lf 13221568645)) (node (lf 837764100167843978) (lf 864793387331960856) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 8855392018564662329398) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 134702926594110) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 7113965575) (lf 12752191550) (lf 5435957257)) (node (lf 864788446912544912) (lf 136347898544152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 1035930175990972474) (lf 1745107) (lf 1745107)) (node (lf 136905708437720) (lf 828753600028393480) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 48929945346057) (lf 1008911878707740736) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155389082) (lf 8486466138791496826924) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769369) (lf 8855464088253328293964) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326251) (lf 6124994653782087483412) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880453079184) (lf 1117018060974129252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295802051) (lf 112158642372660) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 1080987063388291168) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 7969759134248457289750) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 8455913479) (lf 130852890460196) (lf 1122313)) (node (lf 130304007577771) (lf 1035933474257109016) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 1026920779055136822) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 16443490398) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 837769590141796359) (lf 1071975470918910040) (lf 1543675923)) (node (lf 12282388643) (lf 7527091331768779194412) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 7896161332227578953792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 12349145096) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 105562445430848) (lf 1269907) (lf 1269907)) (node (lf 96111964126363120197550110) (lf 1035922480751755308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14899888282) (lf 8855401042256591503444) (lf 14899888282) (lf 14899888282)) (node (lf 3506497) (lf 828752501322055700) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 136347495776267) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 1026943867054456884) (lf 56630687948871) (lf 56630687948871)) (node (lf 56631493189671) (lf 1080990361923174502) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457393) (lf 8191246163922941165590) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 8191093047033168429088) (lf 1106053)) (node (lf 3691372583) (lf 94565113888792) (lf 3691372583) (lf 3691372583)) (node (lf 14564237449) (lf 136347898544180) (lf 14564237449) (lf 14564237449)) (node (lf 1630363545428901930) (lf 134702523580428) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 13758505101) (lf 1116987274648551468) (lf 8781623047872106397734) (lf 13758505101)) (node (lf 4228243495) (lf 1117009263874179096) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418129) (lf 7896125300132025040954) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019663920054450) (lf 8191020976244990836744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182836929063844724740) (lf 954865384644313146) (lf 130856380121176) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 837764097147093036) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 8486529200181396406336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 81373255860236) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 116557293273172) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 918836583665713204) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1080980467258097748) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 8191246162823429537812) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 102258473893895) (lf 6272640672762163413028) (lf 1089541)) (node (lf 162730942447652) (lf 8456142872) (lf 162730942447652) (lf 162730942447652)) (node (lf 44535388921925) (lf 8855301946572114755638) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574799) (lf 16442982432) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433735) (lf 116553870114827) (lf 108863462883376) (lf 1433735)) (node (lf 7583703085) (lf 125351439925272) (lf 7583703085) (lf 7583703085)) (node (lf 16175079633) (lf 9150548933142830039098) (lf 16175079633) (lf 16175079633)) (node (lf 16712130775) (lf 828750301493461000) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 1116994971229945914) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644571321) (lf 9150503889449974857772) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061472918) (lf 8265096220299510841420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326235) (lf 828759097855049740) (lf 3326235) (lf 3326235))) (node (node (lf 53328528744465) (lf 1035951066443415563) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 105560230330420) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 1117010363385987158) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375457) (lf 6493992586751244533782) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 125353386082328) (lf 12349374500) (lf 11074183301)) (node (lf 3288703019) (lf 1008908577555300376) (lf 3288703019) (lf 3288703019)) (node (lf 130306155323533) (lf 8486466144289054965814) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 134704671424600) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 131948911951879) (lf 13154844740) (lf 9731940489)) (node (lf 1080969475564880016) (lf 918828887084269612) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134467) (lf 1080966172667363386) (lf 14430134467) (lf 14430134467)) (node (lf 136905573990584) (lf 8191102041038283653128) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48930482233353) (lf 1026926277217255488) (lf 48930482233353) (lf 48930482233353)) (node (lf 483373) (lf 963864886713696300) (lf 483373) (lf 483373)) (node (lf 136903762043093) (lf 8855473095452583051340) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391797) (lf 7305586274501646270484) (lf 3391797) (lf 3391797))) (node (node (lf 3422855203) (lf 125353654730852) (lf 3422855203) (lf 3422855203)) (node (lf 14295867589) (lf 1035944469373550644) (lf 14295867589) (lf 14295867589)) (node (lf 195719848542276) (lf 1080987064327864416) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359083) (lf 891813891356016662) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9731907717) (lf 94561490010123) (lf 96768163708966) (lf 9731907717)) (node (lf 97318390243469) (lf 105561572507672) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1116992771199942710) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 6493884492663606050824) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 864791193073483830) (lf 107764890763326) (lf 5570224147)) (node (lf 3557187621) (lf 8412535047308448284716) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 954868681233039424) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 107761266884616) (lf 3514795) (lf 3514795))) (node (node (lf 10805797013) (lf 1035940071326973963) (lf 10805797013) (lf 10805797013)) (node (lf 106115691372719) (lf 9150666019036560490540) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 8486511196778003169364) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 90169885884436) (lf 3227973) (lf 3227973))) (node (node (lf 6778298403) (lf 9329164394) (lf 6778298403) (lf 6778298403)) (node (lf 13893165251) (lf 1117015860944044084) (lf 13893165251) (lf 13893165251)) (node (lf 13208400238163494748198) (lf 1117019159881777254) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 8191327228716233981974) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 100064618266635) (lf 96767761055776) (lf 1597573)) (node (lf 100617059360931) (lf 100059182432280) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362498449544) (lf 8264979114614571089974) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175177901) (lf 134702523645972) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758734477) (lf 94566456066059) (lf 7674638261661448142890) (lf 13758734477)) (node (lf 11879702695) (lf 1035945568885194776) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473473078771728) (lf 9150503897146556252218) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 6124994647185017716744) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1008908580172857402) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 1026926276613275712) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 7231799293808627335180) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 1035945571099918422) (lf 10805829787) (lf 10805829787)) (node (lf 106115624206496) (lf 1026922976333217844) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 1008923971389489238) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 8191327227616722354196) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 105562176487448) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 58827831877675) (lf 954863182198259736) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 8412634131997808754742) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438324271) (lf 1103500666968145956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695919) (lf 123154362794036) (lf 8191327243009885143088) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 126450951569432) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906966672) (lf 1008908578226700346) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577650871) (lf 6272631650169745866760) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 918839886160166976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341787) (lf 8412670155297269645356) (lf 4228341787) (lf 4228341787)) (node (lf 66526426882133) (lf 954875279644983372) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 909828289194442764) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516176400) (lf 1117015861950873696) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 55530505150531) (lf 954875276826345524) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 8486529217773582450784) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 6494001593950499291158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 7113736203) (lf 108862657576996) (lf 73735)) (node (lf 3020251149) (lf 1080966172666970136) (lf 3020251149) (lf 3020251149)) (node (lf 1062963875027697804) (lf 8412724203990356328502) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 202317723713584) (lf 16443277380) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805715081) (lf 136347495333895) (lf 1071965575314260038) (lf 10805715081)) (node (lf 3959857203) (lf 1026915279751774252) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1080966173606936634) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 828759097586614280) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573015638421438472) (lf 1035933474257109003) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1117004865827848268) (lf 15101272277) (lf 15101272277)) (node (lf 3522869) (lf 82473304375316) (lf 3522869) (lf 3522869))) (node (node (lf 3422904355) (lf 1080990363735162982) (lf 3422904355) (lf 3422904355)) (node (lf 14295801989) (lf 116556688949300) (lf 14295801989) (lf 14295801989)) (node (lf 130307497435301) (lf 9150621013826612281444) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506539) (lf 1071957876451164182) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 999900283486847014) (lf 221195)) (node (lf 792728653582860428) (lf 1026932871938015256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 1116992771602710582) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 7969624018563054534664) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 118760409858116) (lf 12013707411)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 8265105220901695832128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 87971266199692) (lf 112159515197516) (lf 87971266199692) (lf 87971266199692)) (node (lf 864796144299327662) (lf 864791188308672564) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364418639) (lf 1008922873220038740) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260743) (lf 91269397528596) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 136347898544139) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1080989262411497524) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1117024657439916144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 6272631660065350516762) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 972878684917268506) (lf 286725)) (node (lf 1026915284114751620) (lf 864785690750451736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564253893) (lf 1117019159478976564) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720617126) (lf 134702523547656) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1400971) (lf 1008900880973791243) (lf 108862791794726) (lf 1400971)) (node (lf 3288719403) (lf 112158642372632) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8412580091001303466042) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 6124985639985762959368) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 100064887128118) (lf 130855172161606) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 7896044227642150830124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 9150548936441364922432) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 118756383326216) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1035944471588290644) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1026920777309929524) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 1035944469642133588) (lf 15101321423) (lf 15101321423)) (node (lf 3391821) (lf 891813891221798932) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 94567060045848) (lf 12349341728) (lf 1204363)) (node (lf 1035927981061849222) (lf 117653515960344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175202411205714526218) (lf 9150422830154240180278) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 1103500666028621846) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 102263909990452) (lf 855785096081817648) (lf 1302673)) (node (lf 16040452267) (lf 1026943867054456856) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 8855392020763685584954) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800679) (lf 7674521149379438624776) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832446984211) (lf 1035930175722176519) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1080969471202246720) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 8781343810401557757964) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 1117010363385823243) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 102263037575220) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 8855464093750886432854) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490135) (lf 6125039690877872898070) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 117653515730951) (lf 828759099465662500) (lf 9463472261)) (node (lf 102816082649251) (lf 1080963973643681816) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323595) (lf 8265096208204882935862) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192058063) (lf 16443064362) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957261) (lf 125353654517812) (lf 891817192172601406) (lf 5435957261)) (node (lf 132504104607917) (lf 8456585240) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151171) (lf 8855464078357723643962) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 7969732104954111623176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346069) (lf 963875882433953856) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 954857687458938924) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 8486511192379956658252) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 130851279847436) (lf 3522857) (lf 3522857))) (node (node (lf 15100813457) (lf 125351439925259) (lf 15100813457) (lf 15100813457)) (node (lf 11953868503918561476612) (lf 112157300195380) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504023779) (lf 8855473106447699329120) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 8191102048734865047574) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 131950724382744) (lf 118758262374436) (lf 1237127)) (node (lf 11068262641749675245580) (lf 963875879145439256) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 1026920777712959542) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 1103503968992739416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 9060728884) (lf 13960151120) (lf 14027202705)) (node (lf 3959840787) (lf 94566456131628) (lf 3959840787) (lf 3959840787)) (node (lf 1531272257522516036) (lf 918839884214009920) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 891813890416492552) (lf 3195139) (lf 3195139))) (node (node (lf 12550660251) (lf 1116998268757737483) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 1035922479409578028) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967005339) (lf 8412679184486756958292) (lf 14967005339) (lf 14967005339)) (node (lf 3277119) (lf 6125057704176870785044) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 126452293746699) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1080981565829988404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 9150666049822886068324) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375473) (lf 7453367393773962166294) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 6493992592248802672672) (lf 286739)) (node (lf 1368103) (lf 1008900880973791256) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 8456585268) (lf 14564253833) (lf 14564253833)) (node (lf 58830516477995) (lf 1103472078054785036) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9887797105876965343236) (lf 1035922479140667403) (lf 8781587019075087368230) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 1035944469373550616) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 9150449853951027707962) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 29138736029701) (lf 100064618856502) (lf 122059750096976) (lf 29138736029701)) (node (lf 101717107957911) (lf 837764095804915756) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1008911876761583680) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1080980466318344203) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1116992771199516724) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038159) (lf 1117009263874359380) (lf 14967038159) (lf 14967038159)) (node (lf 3211601) (lf 7969849205141493235732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 3489857547) (lf 8191327234213792120864) (lf 1597587)) (node (lf 2617548809) (lf 7113965592) (lf 2617548809) (lf 2617548809)) (node (lf 13893198019) (lf 8412580088802280210486) (lf 13893198019) (lf 13893198019)) (node (lf 62129856929839) (lf 1103492969715548186) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433739) (lf 112155286732811) (lf 12349472816) (lf 1433739)) (node (lf 1450033) (lf 1117015860944044056) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 8412679170193105797178) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 6051252706886319079432) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 102261695397899) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 8412634126500250615852) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 1080969472141819968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 91268860657676) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1008911876090232884) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 8855473100950141190230) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244383) (lf 87970996813846) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 123154362794008) (lf 96768029491236) (lf 10000375941)) (node (lf 837765199679471754) (lf 918836583665713176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 954863185017077814) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317645164718) (lf 134703329247300) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 9060565044) (lf 909834889216999492) (lf 3288604689)) (node (lf 1080969475564880044) (lf 819749693805723692) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916739) (lf 8855473085556978401338) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 7010510420318724866056) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619751945) (lf 1008911876090232843) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 963864885371519020) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691792317210438565912) (lf 9150611993433217990732) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3522861) (lf 6493929535256949604372) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 963886874261880884) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 1117015860944126048) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 7969786155846221561878) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1677795333) (lf 9060728856) (lf 828759099599880230) (lf 1677795333)) (node (lf 95119232770189) (lf 105560230330392) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8855473083357955145782) (lf 6375989323) (lf 6375989323)) (node (lf 132507124760752) (lf 16443621486) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 837769595309211702) (lf 14899675230) (lf 1812111379)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 8265096213702441074752) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326211) (lf 7969849198544423469064) (lf 3326211) (lf 3326211))) (node (node (lf 1532059) (lf 954875276826345479) (lf 1532059) (lf 1532059)) (node (lf 106115691405495) (lf 1080958476085968940) (lf 106115691405495) (lf 106115691405495)) (node (lf 14899822746) (lf 9150548947436481200212) (lf 14899822746) (lf 14899822746)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 136348770959466) (lf 15235113123) (lf 15235113123)) (node (lf 12027664488512300269574) (lf 1035951066443415604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 1117019159479009382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 7674755344256643710998) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 90170691190816) (lf 1138821)) (node (lf 6912598055) (lf 1080958476085461016) (lf 6912598055) (lf 6912598055)) (node (lf 14564335753) (lf 7084387493895012302902) (lf 14564335753) (lf 14564335753)) (node (lf 1630361895557480490) (lf 16442818572) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552868493) (lf 1116987273641295883) (lf 122056931524646) (lf 112711552868493)) (node (lf 7449468967) (lf 116556688949272) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192721) (lf 8412634134196832010298) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040053) (lf 81372987424776) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 954865384912748602) (lf 130856782774366) (lf 14295408787)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1026926275271098432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293455) (lf 6051207673089068548108) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 116556688949259) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 954865381221548084) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018385) (lf 1117009264277127252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 108861583835156) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 102263641554968) (lf 828753601907441700) (lf 872488965)) (node (lf 162730271342600) (lf 837769590141796376) (lf 162730271342600) (lf 162730271342600)) (node (lf 44535388921869) (lf 9150449851752004452406) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 1103475378200330276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695879) (lf 117656804573236) (lf 7969903263730184568880) (lf 1695879)) (node (lf 62126769446957) (lf 1080989262411497496) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206673) (lf 963872583295090746) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 7969714090555602108424) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782210711) (lf 1116994970222805003) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 918828890439909420) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8412670172889455689804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 7969786150348663422988) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293657) (lf 123154362876000) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 1080969471201902644) (lf 15235375299) (lf 15235375299)) (node (lf 123709555343520) (lf 117656200757334) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408225) (lf 828752501456273430) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 126452897726488) (lf 7969849213937586257956) (lf 13221666949)) (node (lf 26941055131661) (lf 1026922976333217816) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8855401025763917086774) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 2007224) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 131950455947316) (lf 972886383511928902) (lf 10805715085)) (node (lf 1080969475564863632) (lf 954857684640104492) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134419) (lf 1116994970223198266) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 91268592222216) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454868) (lf 1026926274868150283) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 532533) (lf 8412724198492798189612) (lf 532533) (lf 532533)) (node (lf 15101272279) (lf 9150621000632472748108) (lf 15101272279) (lf 15101272279)) (node (lf 3424565) (lf 7674521155976508391444) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 126450951569419) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 116555346772020) (lf 15369609413) (lf 15369609413)) (node (lf 195719848542244) (lf 1117015861346893920) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391851) (lf 972878684648833046) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79174032212100) (lf 94567328546860) (lf 855785095410728998) (lf 79174032212100)) (node (lf 130304007577765) (lf 954875276826345496) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 100064014712886) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7231754255613330292744) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 864791193341919286) (lf 8781587032269226901566) (lf 3422773267)) (node (lf 3557187605) (lf 8486322023603420708908) (lf 3557187605) (lf 3557187605)) (node (lf 119311307415701) (lf 8855392024062220468288) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 7969885227341442498568) (lf 3547567) (lf 3547567))) (node (node (lf 10805797005) (lf 112157300195339) (lf 10805797005) (lf 10805797005)) (node (lf 106115691372703) (lf 1080958477025542188) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701911) (lf 1008922871877861460) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 6494001592850987663380) (lf 3162439) (lf 3162439))) (node (node (lf 3557138469) (lf 1117024658043895920) (lf 3557138469) (lf 3557138469)) (node (lf 14430036163) (lf 123153758814260) (lf 14430036163) (lf 14430036163)) (node (lf 13208400242012120989734) (lf 1117024657037197418) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424627) (lf 118757322850326) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138823) (lf 123154362793995) (lf 855785095008075808) (lf 1138823)) (node (lf 127005875298467) (lf 102258474123288) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760544960648) (lf 8412553067204515938358) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676941) (lf 1103500665894404116) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 100059182432263) (lf 7969786166841337839658) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 117654858416152) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 918836587021303866) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 6493929528659879837704) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830433718291) (lf 1008908580441292858) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925158) (lf 8412580083304722071596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1035933474525855808) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 7453160222693544607756) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 1035945568885194763) (lf 10805829783) (lf 10805829783)) (node (lf 106115221553312) (lf 1035930175722176564) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457315920) (lf 9150593984532266614870) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 118757188632596) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 112159246352408) (lf 91270471270436) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 963870381587218456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 918834386655871030) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438291535) (lf 16443015204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581133446) (lf 123151745187851) (lf 118759067680816) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1080990361923141656) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 6493992579054663139336) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870386419851398) (lf 954868679756480519) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576115755) (lf 8486457131592242069548) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106603545) (lf 8412679180088710447180) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260711) (lf 936849886958714892) (lf 3260711) (lf 3260711))) (node (node (lf 12953329823) (lf 1117015860944044043) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021443) (lf 963882476215304244) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 1026943867457142880) (lf 6778806339) (lf 6778806339)) (node (lf 3514795) (lf 828753600967917590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 9329000472) (lf 7969903257133114802212) (lf 188423)) (node (lf 3288703013) (lf 1116994970222805016) (lf 3288703013) (lf 3288703013)) (node (lf 1062962225558880396) (lf 8486511180285328752694) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792661942320) (lf 1103500669249847366) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456905) (lf 136348502523956) (lf 936859785516154954) (lf 11879456905)) (node (lf 3557187619) (lf 1035922479140732972) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369477) (lf 1116994970625966138) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884563640382) (lf 7305703361494888349704) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 105560230330379) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1008900882987483180) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930389) (lf 112158642618444) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359031) (lf 828750302298767380) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1008923970718318644) (lf 15369543813) (lf 15369543813)) (node (lf 1099008066820260036) (lf 1035953267077333092) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539307) (lf 7305766419586253045782) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 12349390886) (lf 352267)) (node (lf 1062946280693907620) (lf 1035940071326973976) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 7527136375461634375738) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 76974940848136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 130855037943876) (lf 14161191059)) (node (lf 34638307581975) (lf 819749698637578284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 8412679173491640680512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227913) (lf 7969903241739952013320) (lf 3227913) (lf 3227913))) (node (node (lf 10738679956) (lf 963886877550231636) (lf 10738679956) (lf 10738679956)) (node (lf 864796144299327646) (lf 918834384642424884) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364418591) (lf 1026937270387376212) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293511) (lf 6494019607249497178132) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 136348771008632) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909063) (lf 1117018059967332404) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846534) (lf 1103466580228128776) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408249) (lf 6493992588950267789338) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 12349292570) (lf 548869)) (node (lf 125355399856260) (lf 918828887084204056) (lf 125355399856260) (lf 125355399856260)) (node (lf 13356277897) (lf 126452293746740) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 1103486371437723656) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 1008900883859898412) (lf 7969903258232626429990) (lf 1663115)) (node (lf 3288719399) (lf 963886874261880856) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8486367067296275890234) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1080963975456096310) (lf 130855440597066) (lf 1220629)) (node (lf 11437512784544503480342) (lf 8264979109117012951084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775720983) (lf 963875881829974080) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 8781623031379431981064) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 1035944469373550603) (lf 2214846491) (lf 2214846491)) (node (lf 4362592305) (lf 1035927976698888244) (lf 4362592305) (lf 4362592305)) (node (lf 15101321375) (lf 8855473099850629562452) (lf 15101321375) (lf 15101321375)) (node (lf 3457357) (lf 972878684514615316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 94560952975371) (lf 104464342564896) (lf 1335435)) (node (lf 1035927981531652230) (lf 123151745187864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 7822284278442500816950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 16442900502) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 105562176487476) (lf 891813893100847152) (lf 1433745)) (node (lf 12819226791) (lf 1035951066443415576) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 9150539925943575281722) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 7969669054559328321544) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 1035930177937129530) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 864785694911365164) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 1116998268758081600) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522841) (lf 7231862344203410636812) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 1117010364661170262) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 918839882200645684) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 9150611998930776129622) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539287) (lf 828750302432985110) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000343173) (lf 117656804573208) (lf 7010555471708161441828) (lf 10000343173)) (node (lf 783720904639398026) (lf 1116992771199516696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 8486457137089800208438) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 1103500667773452336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731785) (lf 126452897726516) (lf 972881985465417790) (lf 2214731785)) (node (lf 132503030833297) (lf 1117024657037197336) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151123) (lf 9150611983537613340730) (lf 5839151123) (lf 5839151123)) (node (lf 25233924184) (lf 90169080578056) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619768329) (lf 963875879145439243) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454634) (lf 8265105209906579554348) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287332377) (lf 1008918475173527628) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260715) (lf 5903633724897170210836) (lf 3260715) (lf 3260715))) (node (node (lf 15101075617) (lf 1080989262411497479) (lf 15101075617) (lf 15101075617)) (node (lf 11953940561512599404548) (lf 1080976068271767604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 9150621011627589025888) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 91269531746326) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 136348502523928) (lf 8781623046772594769956) (lf 1368199)) (node (lf 97318390292645) (lf 1008911876090232856) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8855464076158700388406) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990160) (lf 16443441240) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7674638256168252833928) (lf 8456142859) (lf 999917876880851032) (lf 7674638256168252833928)) (node (lf 92484965266054652776169490) (lf 6863008545114027376684) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531272257522515988) (lf 8855355995265201438784) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 105562176995392) (lf 1302683) (lf 1302683)) (node (lf 69823216672815) (lf 8855473077860397006892) (lf 69823216672815) (lf 69823216672815)) (node (lf 14966939803) (lf 8486466160781729382484) (lf 14966939803) (lf 14966939803)) (node (lf 3309887) (lf 6272631656766815633428) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 131948912394251) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1117010363385823284) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1080989263351119972) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 7674728322658879438870) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 828752502127362080) (lf 548883)) (node (lf 3691307043) (lf 1026915279751708696) (lf 3691307043) (lf 3691307043)) (node (lf 14564335813) (lf 1117024657037197364) (lf 14564335813) (lf 14564335813)) (node (lf 1630363545429098570) (lf 1103475376589717516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 94565113888779) (lf 8191327237512327004198) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 116555346771992) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 864793391492759610) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 7674512142180183867400) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 100064014286859) (lf 122060286967896) (lf 46732801155093)) (node (lf 105015777091751) (lf 8855274919476792344620) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 8855446067257749012544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 100064014286900) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 116556689129556) (lf 14967038111) (lf 14967038111)) (node (lf 3244369) (lf 7453367392674450538516) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 9328558104) (lf 118757993938976) (lf 1597603)) (node (lf 3288653833) (lf 131948911951896) (lf 3288653833) (lf 3288653833)) (node (lf 927853687049044106) (lf 8486367065097252634678) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574823) (lf 1103472079396962336) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 112159514787892) (lf 1071957878195994672) (lf 1695883)) (node (lf 7583703087) (lf 123153758814232) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556881) (lf 8486466146488078221370) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 6125039683181291503624) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 1080966172666970119) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 918828889097732140) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061571222) (lf 1116998269160849472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 7969759128750899150860) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1026926274868150324) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062240) (lf 1035945570495938646) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277151) (lf 6125057705276382412822) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 123151744958475) (lf 855785095276511268) (lf 11074117765)) (node (lf 1417261) (lf 954865381221548056) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436039342) (lf 134703463465030) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5436088337) (lf 7113965579) (lf 936856486981271620) (lf 5436088337)) (node (lf 1080961229026328720) (lf 837764092583641132) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 9150620990736868098106) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 7305658325498614562824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233365) (lf 1008911878976176192) (lf 48930482233365) (lf 48930482233365)) (node (lf 532539) (lf 8855401020266358947884) (lf 532539) (lf 532539)) (node (lf 123709622509781) (lf 1026932873683042380) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309873) (lf 828744804740546580) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 125352782102535) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1008922871206674484) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 123153758896224) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 96767089967126) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1677860873) (lf 8455913483) (lf 7305703377987562766374) (lf 1677860873)) (node (lf 130303739125925) (lf 1080969471201902616) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 9150620988537844842550) (lf 7449731147) (lf 7449731147)) (node (lf 132506990543024) (lf 6051162634893771505672) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1071978769453793374) (lf 1812127763)) (node (lf 12550824099) (lf 7896026213243641315372) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 8412670166292385923136) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 7453367386077380771848) (lf 3449251) (lf 3449251))) (node (node (lf 12550660251) (lf 954875276826345483) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405487) (lf 1116987273641803820) (lf 106115691405487) (lf 106115691405487)) (node (lf 14094516378) (lf 963886876946251860) (lf 14094516378) (lf 14094516378)) (node (lf 3178821) (lf 7969732111551181389844) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 8456585223) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 123152416636980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219142) (lf 126452293779558) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506545) (lf 114359276273686) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 6494001599448057430048) (lf 1204357)) (node (lf 6912663591) (lf 1116987273641295896) (lf 6912663591) (lf 6912663591)) (node (lf 118761216065732) (lf 7527109351664846848054) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175177957) (lf 1103464382010146836) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988677) (lf 1116987274916986924) (lf 130853024677926) (lf 11610988677)) (node (lf 7449600047) (lf 1008923970718318616) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 8486421110491804434490) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 5903633718300100444168) (lf 2007269) (lf 2007269))) (node (node (lf 14295408773) (lf 963872583899070522) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 8855464081656258527296) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 6272568601973985820684) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1008923973335646294) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 963872580610506804) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 8412724221582542372950) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 7674755343157132083220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 102263909990424) (lf 7010510435711887654948) (lf 1409359877)) (node (lf 162730942447624) (lf 864791188308672536) (lf 162730942447624) (lf 162730942447624)) (node (lf 42336231399437) (lf 864791192469504054) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 1103478676735262756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 117653515960331) (lf 7969930285327948841008) (lf 1433759)) (node (lf 7583834161) (lf 1117018059967332376) (lf 7583834161) (lf 7583834161)) (node (lf 16174948497) (lf 8412724206189379584058) (lf 16174948497) (lf 16174948497)) (node (lf 16577781975) (lf 8191075019440519381000) (lf 16577781975) (lf 16577781975))) (node (node (lf 819742003734659206) (lf 102263642112058) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341811) (lf 7896161321232462676012) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 954875278302806092) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 96766418878476) (lf 3211553) (lf 3211553))) (node (node (lf 10625612834976808763408) (lf 123152416636939) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8338874188302428700867) (lf 1116998268757737524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 9150666042126304673878) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 7969732112650693017622) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 126450682494987) (lf 7969876235535350530084) (lf 13221798021)) (node (lf 3020251173) (lf 1035930175722176536) (lf 3020251173) (lf 3020251173)) (node (lf 1062963875027697860) (lf 9150548930943806783542) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856716849) (lf 16443228222) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 131948911951883) (lf 999907981276201030) (lf 11879456909)) (node (lf 1466419) (lf 963864884029063212) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 102263037968442) (lf 1728707) (lf 1728707)) (node (lf 1999084) (lf 6494019600652427411464) (lf 1999084) (lf 1999084))) (node (node (lf 10330573011789929414664) (lf 1026926277485690944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532525) (lf 1008900881645305900) (lf 532525) (lf 532525)) (node (lf 136904298930391) (lf 1035940072937799756) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473717) (lf 7969669061156398088212) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 126453166194790) (lf 3422871587) (lf 3422871587)) (node (lf 13758931077) (lf 1080980466318344244) (lf 13758931077) (lf 13758931077)) (node (lf 1603336999258325028) (lf 1035953265735155812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 999900282413105174) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138699) (lf 819749699241558060) (lf 891813892429758502) (lf 1138699)) (node (lf 130304007577741) (lf 963882476215304216) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 9150666024534118629430) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7453115184498247565320) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 118760007204926) (lf 10134659219)) (node (lf 3557072917) (lf 819749697295401004) (lf 3557072917) (lf 3557072917)) (node (lf 1098997070630109380) (lf 9150539929242110165056) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707))) (node (node (lf 10403094669) (lf 1117004865827602443) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309487) (lf 1116987274044571692) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 8855446078252865290324) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 7010510426915794632724) (lf 3211591) (lf 3211591))) (node (node (lf 6778363941) (lf 1117024657037197323) (lf 6778363941) (lf 6778363941)) (node (lf 15503777987) (lf 1035953265466703924) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 131949851967594) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506547) (lf 122055857782806) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204359) (lf 126452897726475) (lf 891813892027105312) (lf 1204359)) (node (lf 127005875364007) (lf 105557411659800) (lf 127005875364007) (lf 127005875364007)) (node (lf 118761216065672) (lf 8486340043499488362550) (lf 118761216065672) (lf 118761216065672)) (node (lf 15906676909) (lf 16442884116) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 100064618266676) (lf 96768432144426) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1080981565829988376) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 7896161328929044070458) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 1026922976333217799) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 8486367059599694495788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 8855473088855513284672) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 7674521151578461880332) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 117654858416139) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 102261695397940) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 1008923972731666518) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 122055723565076) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 116553869885447) (lf 7010528450110397169700) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1008906378532012056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 8855355989767643299894) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291503) (lf 16443031590) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140957193) (lf 123154631229492) (lf 8781623053369664536624) (lf 1140957193)) (node (lf 132503030849709) (lf 126452293746712) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 828752500516749320) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 954868683179196480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 954857686116761644) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 8486466156383682871372) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 972878683977744396) (lf 3309863) (lf 3309863))) (node (node (lf 15100813471) (lf 123154363039840) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 1008918473160097844) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 8855464099248444571744) (lf 6778806307) (lf 6778806307)) (node (lf 3375461) (lf 7010510428015306260502) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 131948911722503) (lf 7969930278730879074340) (lf 319495)) (node (lf 26941055082509) (lf 102263037575192) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 1008906379203444790) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 202317723467824) (lf 16443293766) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940553) (lf 136347495333899) (lf 972888582535184458) (lf 14026940553)) (node (lf 3557187603) (lf 94565113954348) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 7822338327135587500096) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563509310) (lf 7969786148149640167432) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404224882845061103626) (lf 1080969472745799744) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956091) (lf 8486529189186280128556) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 1080976069211586636) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 7969714097152671875092) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 1117019159478976523) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1026938369496236084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 1080989262411546724) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244399) (lf 7969849206241004863510) (lf 3244399) (lf 3244399)))) (node (node (node (lf 614411) (lf 954857684640038923) (lf 104464745218086) (lf 614411)) (node (lf 1062946280693907596) (lf 112157300195352) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 7822284280641524072506) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 5534689829625983565832) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 114362497499206) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 7084387488397454164012) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098997070629994644) (lf 8486466149786613104704) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260681) (lf 7969930263337716285448) (lf 3260681) (lf 3260681))) (node (node (lf 10738679948) (lf 1008922871206674439) (lf 10738679948) (lf 10738679948)) (node (lf 864796144299262110) (lf 954863182198259764) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393488019486) (lf 8855464092651374805076) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342663) (lf 7969759133148945661972) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 94561490010136) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 125352782102580) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 1103469878763061256) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 7969732114849716273178) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p35497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb640587708cfb1fdc33e46e98fe219f2173c75105cd004637680108dcf1ba400846e58dce0042371c6e50021061e371801081db061c07651e580ce479292ec6b10d954576042915c8da31a54368409d810202722efc6970bbd08860338220885f021c217422580ce0892111c0670445089e0338226849b02141264247810a091a124c0850491092e042824a89f31a6427c413780ca04da09ec065027904fe032813e8277019409d413980ca04e22eec6970bb9179634b85e48bc31a5c2f045e38d2e178a27fc69909fd13ee34c84fa89ef1a6427b44fd8d3213f2366c6950d991b3e34a86cea4b71ac48ba422980ce08a292cc739036d1cf60ce815f80ca1cf2076c07b01da057a92bc61d0dad49562718a3aa363011403291b0a4a7188422b440180d21002928c5910f6313442b747678f621d9a394c70310121ca2927c0790186097c01e808aa49b03ac0a08126a49700b41f2524983f244aa923c1dd040d08160ee8204a48b0ff42984713890a181a04fc713013d490e022913aa483011403191b0a47f012489d523d8aaa16d291dc049229548e60728479017948de072922388f602f203ac0dd00e91c1e00892230e0d01d6010801900e948d625985b4a46712cc33752318eea1be2917c5ef0fe61f32916c085053202f2163c2c7017948ae36c85808e9f027c3a78128a453019c14d80bca44f12b43375225895602f2386c0a905a501c604f870d10121e2c24c400780b6001c03847178e2e027a911c7f90dcd488602d8147025144d62cc9134a3d7051c8f5521f8e1a027a3f9c80d0fe619f290ec1df0505486e02d80708ecb1f843b2472d8e3e1cb2387c011013e1c3c37247498f621d2290cc38f0665485e14f8652a42b01940d5851b02711dce3fc8772a427077c13f521181ee46a23bfc7690efd483e027826d241b077c100472b867e027c395815ea4170e541995135813e126c89a870ca4130a7c3335207871e0c92902c30f0735480e52d8351145d46de0ee91b6a4030d4466251ff8d7e0cba8fdc05b017e47ea8fec6bf066547ee045807123f31bf4383423d867e08f28d1c067234547de14e837ea3eb01f411e51f384661d0c40151f198120d4466951ef86a2335a8f6c351161932261a88355191134a61a78d28a3d7016c0638189036e049c38f8738a337018c023919aa293018c0239148a3d30b14100470b8e921ec438551e786a229628f2c29b04411d0e3f687428de71bcc3cd51a38536468a8f1d1550b3d47861a88b88a3bf1a7436151dd8b3e476e8aa86c48fff20043ff47158e2a027a3d2c7a50f7a20623cac80d0f2947660e3839aa3af1a9c2ba86dea3ab06941c1480f9022203c8c751d388fa02f28d4c065035246a28e8c35115c9473e39c86fd8ff21bf28e6c147036d472e07185ab0395472605c83828e0b202c38251c7a23e1efa8d7c5d50cfa46bc3df51c5838e0e728e1c045008e06028e0cb6b0c522d9a388c711013d46fe04f83ef0e221de63fc8778a37b10d454042bb8576027a8ddc04700e91bae375809e8e3f1fe438f474f8e3e1fe438846eb8e26451c09342bb8e2a0aec375874ea37318dc56e471b90121c6a8dbc2a700ce0c3c110472f8fc21cba8dac2a706411dd640487748e571cac387c80b0e1d469e06681b7013e469c39a51b3814a0b2a8d8c0d300e91cf607b81368e431c843f0873ca35f20443f8420b810a082a39fc6eb0e7d46b640987d5901a1f528d5c0cf036d46a6188813684170a8c12442038406006410551a790121c328d2c0a5014e0e0a8d1c1dd0441468603382a703ba088a3f5c8170cb61bc637887eaa33f1a7437b86dca33b006c0178200a337036c03a51998916115a891c69d22450df634e85370d890dee1be80b706f51d8e34c83d309ed1bd637a8762a32f079c0f486928d971a542af86caa32b139c8c9c79b0d8a1bce3798804a323460c37bc6f7101d463e34e86dea31b1ff43a9c80d0ea51bde37b87fb0d89442e314910aa3171ad434a83270d9d462634e86c4a30f450c01851858b3e12fc3db879709cd460e35486de8ebb20443ae51818b3a1e5440687b4a2ff0d5456d517d8916199a8bdc123060545e635986950ab21b2a3fac7f50cf91e5e40087968e4b1bcc392517781c20b2a8bac6950d9545ce0e385b48ddf1bbc3b08302a2e3143c8b7c7930f3f20443cf516d86920d2c17782468eab20043aa516b873645a616482c10179459e015802d0b9d459604981c502fd458e0e1809302fd45863578541024614428afc6810dad45761508246a2b70f14008876f10121b8a8acc6db0cb2203c40887e4a2af16748aac7ff10021eda8a9c69709ed454625f84e4a29f07840ef834ca29b0d241a6808503be0a8c123514b80c6452606e8074a28f1f843905145815e02d4018514383c2078c349514180d21b2c35886b3080144fe333866f053e44f624480bc9f273e6c7ac85091f251b4635886d0a277036c89cc06300e91eae40487aa8da7158436951378d2a1b4a89ac8090f1514ce14f86508a5b14cc344852ca267100c29651318d46152c362512f8c4244b634186d6a2571b0c2ea91298ffa1f0640687c0a24f188436b5125894212d405e51238d861b74890c7fb223f2044407511d8d42150c362511b8d1a1a2430185fd0552088288cc6a30d89445e26684cf006108a60f282a10451) (ReplayFast.packedGroup 6 0x72c2ab934786521b3a183c0690a590bfe17f8675060d023601a843501191c2e12a870a8e971da43a5534580a60462385c08b0e1647d29a1c0a703954d060c780ef02c14cfe04282a301794cf61538220a677114c04e861b09751bee37186fa8e9f01743a7533980ae00c299bc5cb266b1ae434953338586188404a827ea663068c07f813ea65f0a6c167532d8c224cae1ad8239068d0d0e1bf834324e14ca613b82d581ae0272166c2d5014e0b32993c27d244209fa992c36d26470ba41a3519186ca4642990c09b03054c7e14e8382a6274c4c1ce531da61615d498dc7932633447c36d5317974a0d64589531597320d6458352af86b64aba989d2690b6941d610b9074a62314e48c2530f835e167a986c5b90ba94c2e25f853909cd4c2628284e6a60f17c4982c7910f7d279625f89e4a35f16e48d753038a724c062ba91d7257b167c95ac7bb1031279629c91d709ce277e3cb881493b31ad436649d589a215aa4e1c6290db925ce2658762903f207c4ef869512e61b5a4c3c2a3070125ce4b989c30c3e4ad24b9d2bd13b2279403f807d256a18844ea89730c261f6c3c48986936716142174987903e277c03f8079257610fc4d983b9077e261c97fc56125bd4bf62ae92b8a57b207c4ef8695257a1b5a97dc5d325f31ef43eb52f78c2e19ba97ac0d901394bce8ba86870bbd4ae626584f8903f207c3fe91df13c9207e40f89c30faa4ae2978c7950f82174c33b84e4a5df12fc3ca84e4a5d7132c27e481f903e1ff43ea92ed13ca01fc03e861725d62762976c6970dad4ba61c88348a5b7026c96cc16d03014afe35d8534a54f1aec18f5195a5ca184a4cec3d9099213ea42bc5750a7e167a40fc81f133a215c715c3d909fd26761be89e492b703842d681a1227d215e4c3885725b524a62b986da9193132427c48578a92215a446c3df0bc5207e40f9195257d207e4ce92d913661b5c9538929103e01dc03d807911920d541ac895b111a4ba40b68e2b0ad6382c1b8836f0b0a024405e5195a5b226cc4f2869d00fe01f44ea86290c261f5c3e887d50ffe205c3f386db0ae61964360848b0a6e16b24cec10713ca1a7425e84cb09a2261c4ce853b23294bae4ea86138c52184a974c35b02da0d2434286d6a5cf071c1cc52e58f5e1e0a971c7b50b394b862b992dd82da15aa96cd2d90a96215a8a9c3d922a54b6696e8987020e279434e881f00ee1b043fe87fb100a1d4c3ea911f0f76132c96c86df0b3e0d6c0d78115022e23241a8892902da05fc2b7834b06920b5c34782ef05f200c41ac81f1074e22344ea8271256e178c4e152d9a5ba261c265857325b215aa96fc4cb09ed4b762a289e50d3a1b14083807f00fa1ff43ca87d509ce19dc30a89d4a5b746244f2478d878e1bb43c652d982da4a9c49452d78f6a1edc3ca87ff09ce19cc36252d5836a168a969c11709f94b462e485c700614b3e2a284e709ca041c1dc818308be06bc24585a2a59b132c2b452cb80fe01f430942c7857e0b1a964c67f0dad4b1e0e281bf01794b162ad85aca5870b141cd52c1858a19aa95fc9d9257b186c95a52bb80fe01e495852b993aa4ade03f807d25514ad6446835911914ace3ff87d6a563123c21e52af835e0e62956c7ff0d894aae23d84b901794aa62dd8614a54f0d4446452a585460d148ea52a38102035405e52a1802e0802931c1b724c6022a94fc053040d4a763828776a44706840719222a5371a5c1035231a462486a94cc47d0c994a5e2c6929589a215a2949c62108b94a4605480a70c9d4a3e0d18136811f13442c18568807f031401f8439011d4a362e78692a5171a6436b528981020602943d24102f54a161d883af0d251cae03e828f0e554a0e1fe8a8ca503132427b51bb84ee46ea93fc485080149f603281a9017947e68fc808ca4f706ac09b5279a352005c89c52778cca1b5a93ac2750dad49ce30c86d6a4e30dfc1c0926f85d20d32936c61b050149ae1b880bca4d30a740d69236a27b06b489e52678aa213243b15265873e0fb2931c7050e6d44f6155913ca4c310e404647218e42086292fc5db0dad493634a86d6a473453c100522b874a1002910c2790dad487e0249138a3f70e7c1f7447988f210028ddc45301394506254866e90230aac1c0480d87aa18748af85dc90170364228809c87530eac1d486929013011c89c48018f7616723fcc13906471aec18e431b86361a2c19147478e8e1d941b5423d80fa08f23fbc47524551fd603c91fa8fe31a548a047ed831249323f1c06924711f860c492208fb3014c10046d38d2a1b4a047c079011d08fe03e823e82c301ec0b043ef80c20fba045c0790115109e03f842687db01841f643f180c20fc210cc05f043104be02e812e82530174094412b80ba04aa096c05d0259049e02e8126884b01fc212408d80f2023221dc48f08751f4e03291ba8f9f20043fa47c390021f3a3d1c8010f451d8640087608f7b20043e14785901a1e12372c7f90dc91ea63fc87a88e331fe438c476d9012487a0c3c809030d1d6e3b6875a8e9b1db43a647458eda1d12393c76d0e4d1eee3de87ba8f371ef43cd47898f7a1e223e8c7ed0fb11f2e3f687d08f0f1fb43c347c58fda1f12374c8110dd11ebe40887d28f2320443e547698ed21f8a3b8c7690f210b9e3f082e68ea31f843d7473b8fc21cea371c80b0dc5)) (q (ReplayFast.packedGroup 6 0x227c10b88c6a82f08ac1168edea82b02d4058806900ca440c2c85413845e05447b454119d3a0514743540f80ce0194031940f1d3605447a5540f80ce018c0a581451d09502e0348065099214c24c2c985042e23e2864c0b501621acc2c84ff79fee432405a80b10b22019403486b3220713442984ff7a192443c88180651fed4f9e47f821713614e0e9f38830a2074e0c284806922053aa6034806500c63c0c75485091ded4e0e864938328160194034852d281e0c9c47e821724b6266aa07c065219201a42968945281b0d5445a540b80ca01a4296806700c6423c7698fc50296211a9c1d0c927060194034852d00ce439c86b8fd720f6142436786b10d6a50264cd821711f94e0e05a80b127061642a03cee702923a7aa01cf5d28063a240328063280b050474f540380ca3d740318eb29ebb3d740a3814d1e9d3d767ae81431f4d3a9675281411d1d500600f801302314ffe0a390229d2701940318ea91d263ada864d0c9016a02c42ac855f0b224ffc0318f089f3f02c405a8591003e004c08c806500c63e7c7548e9382823a4a7cfc0651f3e05347ac53ff80ca3e7c7fb53fd9dd23f5c0a18f889f3f050c00f801302323e7a9fdd09527f3440c2f69114a7eb259c1aa88e4a6334c643d953ef80d2435a864c537016a02c4426886d27de276441886cd0d161acc2c890c906b64fd2864d0c906ca20d49fbc16d06914fd64009182a7e7200436f53ef90da2134364853727c620ec19388310d524fbc9f8c6db1003200440c53ef80d2019c312860510aa4fb631b8858a7d708ac77053e982da05f29ead3d522c1409e17e90269eab051c0a68f54a7cf085c42a48c186a220d2444c8c110e207d40fc88889227244c451810f10694f961a888baa7c70d5441551e9914e0d44488501f802600848f483289dcb01a403280631fa63b940a3901ea7c308bc1169044a7bf187c2f253dd845a3c029edc06900ce4f662e28602a14f01a40318ee5045e429a9ebc0130042081a9eac79f0f6545be25f93d322de45829e9c10f26151bfe00c8220800f1bfc3bd800707d94f4617483488ee713dc08c43c588c610cc21283c50e631dcc3c0470ba03608bc80c423d817202a40e5412f8152029c329400da32e0882002c33f04aa00140b08003001a04ba002c7310e5e1d24384823d000a022a097c2850e1503be0c780ef025d4f3e1c88346a79b0ed434953cb80aa0f9427a841ea79310a494b53c786aa2e829e2d2c70b614f0e09c8324918307dc0fa88c09edb3db47b785091e914f060328139004a02f29dfc7fd0f82174a9dec69f0d814eee26493b98d761a4a23cc41d08f210829dbc55f0ec54ed633c82f8a76716ec2e9518da7661f142ea86710cf21b0c8c682f8a7671d5c40182f90cea1b0a9d8c19f267d4ebe30791ad0db54eb60fc82f90eae1d643e2879b0baa19dc27344e18cee13842eb53ab82fe05f4026809ca75317142ee53a78f121f1a97dc6bb0a55492e31485bb25f6183a81fc5bb0f7e1ebc30749db8c4e170430749d78c42026c13f4907879a0f7401848a5802e492a450c2ad0cb519360568027044221d481f88a10c9a241c43c89da8c9b21d481f88a1015e02b40438085114a4284870864d13ae182c87848a5815a21d481f88a1015e19340568027044221e445290f0920b1ef43f448a58c4e241243cc21720f921d643a88a510f14e968508f4104aa42b29d1c7930f3e14429d0c1f70bb13f9e2ac93829e3f021c041856c9e373f9c78f84331e353f9e21a84371fcd4e7e35886cca72b048c7eb487586a621d29c6c4a70b694e1688f86dc8cfb19f4993c79b09c949163cd867c91432284197487586a221d284dc081002a021401382070501411e2ad84f6a07f020404282c5271922be0408083115d22961ac88a4a06f1adc92250338a9e2322791c36522453b060fb88c58b761752457c1c702fd22869c280ad014200540138695227208847fe83950722071c4509033114a3c8c10088751d8207dc46288d104761b5c45f80af0142021430e8617115e12ec46c848f0566426a760c0851d813c8e1ca80851e464c9a819c6950dae0d64791835110f13c8e00a8027272a187c1034ec19e4640cc19f90371d8208bc8235033a07e3ec417e9032a73b02040128015010623c608c818091432284478539b810e020c9cb517b8d5e45ea9ccc4bf0a7a139a7fec0811ff7020c0bf4f23810202140418f231ff609547fe5397899615ba9cac081010a020c13d839502fd4e4e00a802704014e4640c87bb0b414e3e94d8280a71b186c13f538b802a009c10353898d464e22377c6ef10291bee1d186faa7130c0c36286f58dea201a9c3c08701061ec2450c35111414e1601280ab026d4e0e35986cea7031f3c40a537f815a0284167537d85420794111537b85364dca9bcc051013907ae0f581ed0d254dde34981ed06994dd603e82850e294dce0ee8222a6e3164405284baa6df169c2c8536d81ca12ea9b5c0e1072a0b2a9b4c04d01ae09a404e53678d4a1b729b2c19f01794d8e22486d6a6c303849afc1a101794d7614c8246a6b73d0401d8f8a901f203c3fd53598b7644aa9abc5d926ab44a4361430780ca0c1a9a9c4d125b94d462dd85d6a69f4cfc05e808306993c3621a84331e194d269a48330a69b196c9a5c6f110054d26359819f269148c691883eca693) (q (ReplayFast.packedGroup 6 0x21f403f807906b20d5443d861f12e21f5c3ed87ff0f124aec21f843d0772122c44294ab077e2504a5489c113064b7c29b88b7231226f24a0c94d258a2502442c87d06b20d5443d861f12e21f6c3c492bb0fa2205c2b9888512d218a436d894d0d4e160c4a3497180fe01f495b861313a1221643e835906aa21ec30f807f00f21f5c3ed87d10f7a1e2440b92bb087e10f424589710c5222144e0497192e226bc4d2c5bb0fb925c62b988850db650cc3538971116e45ca4b8c583134922164b883bf038e26542ad85b490f701fc03c807d113621ec31486130fb61f443c48817257610f4442848b038e16d42d885610ae650cc44a54ad8ffe1b0aa55c955135e52a60e385b0a94f05b4a3d54a383ba08824b8c89b0c3e274245bc561135e0efc2af898290fb22dc30f861d10f922de45b89710c420d6444548bd86b2224243ec35910f922de1ac88b70c4222cc4ba48b7911e22ce95b88ad8b761f5c3de87dc91530ba418e4873821e4e623eec1f90ba9099645488d704ca1f744568621116d1f763ee94a7118601fc03c843d0f061ebca5147dda94e230c45488d700fe01e443988ad091e22f43ee8787087e0ee41df874d116521ce132862110e6233c95b85bb0fae09743de85d48fbb205c40182651152235c32b848b0fb9529e45488d704ca187c45bc2b310e51f7645b85ad0a6e15842aa87dc916f15cc2c188e7116e1a9c36d54a5a5f61cf2a51d2b7119d52862a884f69153233c30b88c3256e1f6c3c4807f00f21864456843f077e22cc1dc87d70ffe132c27b85370abe15443eec8df288e22da3a6c55b25bd099603c807d1152235c30d861710e6233c46192b70fba1d340fb8264a93f13dca4ec68922e922a646788e70c52527443988a911be01fc03e949f0fae1ffc8ef88e6915301fc03c807d115252843ee87db0e9a1e2413281f711861874456843d2576122c45e81c70ac216d2a50c07f00fa527e30988e691530d5c454549d8c3e186c46188d7119e4adc3ea87e70cb5526e0fb930ca9330a6c1134741846a4c343e08740a92f00ac00b8206a92b0c2c112549383ba0892a48d2b30d89523e3478602a91b197c9a586c6a9171a44190534987224d22a44c351069e287a305d0e121e2182c8505487877e4d42a42c53b097e144aa41c6ab0d421a9c6f954818d7217142fe547f81ba0b4aa3ec9050cb551ee265856aa8f31734018547797fa51d61a88cc6a6eb1a749ba5459869a0e0a8aec1e522b940e681c822f28b151ce07f91a88c970384165943f05a5192632480bb0c9551c631786dd102a1d843e183010cf217c2983c5b9261a18bc983546f8536088aa36c53d0a82150c6bc53bf8d3e16e49df86c2a8d751ac4c0853f12f951ae2a2853b132d51a6426806900ca14e42a2884710ce14b42b9881aa8cf1a0c33f8534a6eb1bdc36d4749a3ea1d249ba52638182498aa32c81b10cd518e3dd876aa8c31a24a2fc6910649517617e88fca8b7065c2868128a8b308b48245457899213f2a2ac06900ce1adc3015453a6961962a28c6b70a69513e40186c6a89b18bc2f7544b80d2019434686870a695126317836126cd511e35086c4a88b4d2c8ef54438a1a265aa20c80f23bd50fe30d86d69df7007c0098699023139e677d84371cf150f60b693d083b30d4449941d783b2075c374543b8292142442340098ef61de48a38711001204a2a1cc5c50bbd4fae34686870a6118169f58ed48c0318143438600a86f02c405181caa86b1adc9ed54338d3a1b6aa18c6210136117aa15d1e30d8d508e36b901f816a008c42949cb912623740fd89ca9fef20140d78f9f8f76167a75bc0b10146072c7ca48538c3210ba41ed3e3107520962af81189037508c2ac94230abe214c412883d0286051c058881b0146072c00f801302323d8a429c83d0162206c05188250396508c05a806510a616447d5485380ca007c009814d0abe04647ad483d8162206c05181cb016a018c75b88252846157c7cf4825a846206c29b8ff709161a540348063109a15642af841b108e21041dc84bf09ca1e643e2806900c6122c20d83b9107602cc0518067104a0f54429927305a6218415b90731dc208b42ec48258046004c41e83e5091e218430b86d69037508c29b8ff7091601a403180230026206ca158327109a20ac41882d90ab2157c20d884710820ee425f86af09ca1e4c3ca87b5104a20f41f2848f10c2185c337901f0bbe16dc3744825803e004c08c882b06b2167c41281af264150be30b85dca83316e42e95403858a0e727cac06500c6500a40dd4231fee019c03294290ab2157ca1586c91f2a206c7e34f95a852508c2ac855f1fee50ac3648f9528313ade2c88eb6a8330194031881b1d553e5600f801302320194117881b1f9e3d6c1ca814d1f59206e00f8013023201a4031941910363e540a18ef8a833019c0318f7b02863b5240dc01f00260464031802110364f6c10394191d2a3b1c0a0822b1d720e547705419828608b47b9481b88ca007c009811900c60164a0494190246048408e881b11f2240c087821504220fa474a80cb285b01b4387542b8d9a432487654298d6a0c9c3665427840e509630f86d6a8473fdc245942180d2018c20f506f821e13b27d2c06700ca052c0a98fa49f5f14247d75039a07208c4837541f8d66502aa0ec3551161506e1aa88f2a833) (ReplayFast.packedGroup 6 0x4ecaaf1d57d235a573aacbd59715bd4c9e99387c6abc32ec41ab8adcabbf1a2caeec2210c0d576e08784e6a2fb1b6c8be859cabb30d645ab55d7981a57561ac8b70aba70d645b755c786aa571aae8c35b2645570eae18bacab9f18dc35286daab9b0efc97855cb83ee44aaae4c35916b9571e1ac8b24ab8b0d5c57155c386ae2b62ae0d5bf164f0d541ac8b26ab7f2b941ab8bb8ab7b152451355bb803644e2adcc67f0d0217f2adbc4b30cd956a6a63861b0c3256a2adac1370a6956ce11c92a889db13b43e355b185d24c941b686b5064e457418e4263877e098aad7c357174d56b61bc933eab5715d436d55a98fb61e1aad3c7910ff54ec62dc869f2255485e2a28beca413482433743e1a42e19ba0b8c171085205b43c3856b0d1a1a448a683490bc60a8c22583e1048e05fc04980212761569617486b90641568e3599174ab43134497d559f86b22edaacecb6f2b370d64605559986b22c72acbc357176523c61ab8ada8127024c4785595895a16c2ac9c6b707fa14aaab7d56f177156462548666a37346e4572558f97ea18dc5f6558d887e4e9c2eb558b83f62bbaac4c56122e9561e8a88be2ab0b1a7c3615583967e0d645ea53cd8c4a19aa1d9c3b327995606a1c86010cda52048d1557f8a7615146cb557d8b8218dc307557b81ca0b2a43dc35510b70d6458b47db90b621ec3c1816d11e1098e3eb87db0f7a1e24a438263087d55e6174836d069155de1ac8b20aaeb0d5c56f557382da181c344856a90b700ac016885aaae3134495f556f8c6e2ec28bec62522f955b62e99129231113b63cd84ecaad71a846835529aa5210baab4c9070bb905c626c81710ad5559e0fc930caacb1894334556388ee10ba8c2c575230955861df9150aa37546c606555f875a11fc217555d8d220d22aadc4170096107aa63c16d298d529622192de8a5b529429655598d62181aaabc6b70c0d5556043911709ee13e41d381150061554e5199131171d4ab634e92acaaa31f5c3de93b2aa9f0d44645554d834a0dfaaa5c545259e1b1aaa4cb99069e2eb2aa3c351194d55161a88c82aa870d44646554186a2323aa9fc3551a3154f6087953b85b20be2a9cc68d0bf954de25685acaa6b0ccc71c55338f5e1f92a98c6a906c21b72a97c02d00360462a96c16502fd4b3e3fe88050f2a1eec967552b8f361f1aa94c3b5074e1772a93c1ed03be177aa48c69f2922276aa92d505296f52dc40a55238d6e17f2a90c68d0d0e14aaa8fc3d527515476317919eaa370d845c4551987724ea2a8bc67b09cd5456241864eaa271ff436155118d3a52b43eb550f8ffa1b1aa86c5452231542e2e294faaa131f54a83c7e70cb15416352862f0db5540e986865b2a0308ac2f84d859b0a362aa7fc6b30ab214aaa7ec0e505a553ee35885fc9a4b34943178d1c9b0b18bc6c24dc58c5218dc6e254f98c5218dc6c354f78c5218dc60154f580620bc4a79c4d50d2553c61a494ef86b65102a76d2f10ff953ae02b8206a9d3034403854e78b764922a72c01b040d538e162866ea327464c27654e183f24632a6fc34f173553761618282a9b7536c1a8835518fd536e5ca834f1751536605b81caa2ab168c8aa86c6a9af0d3c5d2512f82da44bc2b554d58c4e3622407c80f0d89534e3149374a9a315d42cf54cf8f3620148c454cd894e532e2b085aca993447ca5954c7a25a15aaa62c629233d530e02b845ea9831bdc8eb54bf8c2618a4a5ec7d1102e1b72a5dc3e1297307fc2f154b78ffe477aa5ac7cf0fad52ce3179366a963066c05e52f9a5f21752a57c69d225552ae14c82d2a92b1ff43605485a566184aa26c1e505420932a0fc4090c014eee1978398a71f14fc5435371980618dc608536f854a193a99dc69d0d462e3a997c5450a722f9a98ec32b1ca54a3e2a28547146100161448004a3231aa48c8472b83221caa930c6d5271d46ee352944c800f032c00343c587420f128a0c6a72639400e23d937083271a84a42416183260582800c699277526de06c933a935f031493049a183424dba4cfc03b0115263630c91408fef06643fb47f5806a1fd20f3c1e7292925c60ce8138928f0374997489186c2460a408c1ad1021222e07f928e910303648dd47ed80ba1fb243fc553283d1e0e3c1887b013921f621784cb074e13f243dc0190036216e12380bb085d209e0b6856c8f0f05b42b5869106991e0e05380a9048e00bc21742658f061e1c13247b989120a9405e478786b21e1c43e807f00f21ee4448861711164adc3eb87db0ffe1e2421f83b9077e21fc26584f7104e15442af8881223a22523dcc87d00fe01e430f861b13924adc3eb87db0ffe1e2421f83b9077e263426584f710c615442af89a1223a27da3c3c9e70c36223a3c1c26510fa01ec03f807d10f6251c2b989af10b61e0c3c3911f0f720d644b8888f02da267c4db848f0b4206bc0bf82710122025c800900309024cea4cfc5730b06071c4f8899f02fe1a9c13b86df06b647624e0c48f0b39216e43d807f135e21f403c92bb087a26dc245885b22e5251e1328947135f21ec1aa895c928f099443d887d128e26dc95d8783223e25c40b693530ad61a441a4835b133e475c4f8497186a224b24a6c2ad0735251e132885b1283071c2d7485b90f6156c4c585610aaa27ac42d899f116f21cc379911c910b223c30f89c490f7)))) (q (q (ReplayFast.packedGroup 6 0x17043568627244b085c2f8449d893a4892b68c17122fd5b3e0b69396a2ff45fcaccd599175d55deabb8bb2ad9b05b4b2756cbaaee565a42dc85b175145fe1ab917ead930ca47f356c78cde48ec20d5285a50a1002b62d52b0bb159ce00c802b2b7d59660be817f2c67013408c53a385520032597c4bf274505c640681708def02a42c8417182da59640b8961f0dee2cbcb1946f7acb205c437b816d2ce61a5cb6286b309a21634349856f05e25712b62c16d2c3e164405780bb015212048b693ab0ade0e4434486ccad872ddc4f28b50ad830adca4653d5a7aa1672b5fc0e303965af605c84baad770fdc2fe519988464662b5cc62f2cf545f63da881322f95aa632d87e72d521f92b5bc2b30cbd5ad6159865aad674d2c8c456b189a61a4ab57c48f2d5b0acca4656ab8c52589ab54c7d5223e4cb28bec6a70aea45f2af6c5752a092d660b68b58965f05b437b96592ce60ba459795ecad4b18a4a985687861e0d1ab19c9870d220bc42b784812b8b10bc00d95bf823203524c3c34d130e0d22adec2b50cb54e461ee85e096b31a44597c4d92c0e0064b38487b8c4e372237bc16d2cb22034b10887b0dee303c5f98bc9091e302c5718c1302e218a42b98b2f2af22e34b1788170de20acc32e4b2f90f6571437bcb2f2cb205b4406962110f605c42b993912af256f42a286f716b2534c5e58b8f091e1a8c8ab4b59aaf22f1463a96aa8def05b4b398c110d3a1bdc604918f2b9e50cc1ad8b59180556f62b98bbb17aa2f6cb438bd6a72315ccade81af2b7e565cad79655091e4e44b1a55bdac3e05fc9d58081014e02a48b692710f064942597d65910f62f3cade816d2c662cbc40a87ff10f655e488c8b82ac6721ecae14b2facb2588443d8bf117de05c4b528bf490f72034b2c962102da21ecabc81710ae62cbcb19835916862dbc5998b7716e62bec247962f102620643c287bb0b3a168429c81af16a205fc26880890ade108c21e562f8c521aa436d4b5986960d24312915d0d221a2c303955f0add2cbeb2c816d10f605c42b99579101a58845ac83592d52151459796ad2c5e1a8c36287fb100a447c3dd96350b3a123c59a562f95d658bc57e56ad965e59cc57c8b750d461b143fd911f230650ccae7835b0c4a2d9c1a5834922ba1a2c2ff4b2f98ea2db459796ab891e455ab54c573167e2d145948b412d0f1a74314848f22b12d66b2c81710ae658841ac8b5d16ae2d64a56c69d2c6a52b440a487b90f6571ab1fc38122d92c56240842e90f705b4406965902e215ccb438b1b2c7e0d6c43d8545164e463c1aa835910322c5459187bb138158fe0b6961f06960d2404286912c7e15bab43d6730c2e50bcb4383dd079a1a4417782f1228a10bc2b7417182da05c42b656a78ae64d4ab52c5732c695a8e31482b52c4d5a86b11934b27795a7e2e29694ad1f1adcb475523aa465a761548220ad37151c50b569987fa107a3b7c1df26b9061e0c3876f078d5a5e2e285e0ad2b0ff4a9156938c2e50e2b48c6170bc95a3e1fe8602ad1b0d645945157a2ae1b1206ac17d0302035404e568b891e5a263148658ad0f59cc8a685dea66b1a5c2e29334ad0b15ccae75683ab8e5712b40c87b2cd959fe35486dcabd757ac5ec567d9af6152c54a567b8566589ab3cc2ef068d51c63549470acef18a4891567585b21a8c18051338e7a44cab39c68f0b92581ab38c1192c9d59be34f8c06acdb2b541ab8ba8ac3f02acb0f566b8902164200ec083003a592a887d109205e16648875669ac820d1ab33c02103de091405e56658aea45bab31c083004e581a638c69d0d461a7c638566182720c6ab2cc3d92cb1591645f88bb2c89597e1ab8accab5f56bc569565d8b82189c308565b95ae0d5c5d5565989964e6ca53816d09ee15bcb0f84810aa21642b28c06300d2028c05a9650acaf594c513854317b9595657083571769594e2a5853f1449594625d841aac9f58ec1a4819f02f9593614c80d7059d592e1a4834b010a5902b24c083010a0d2ab23c0a10156072c7fe5645ac8200c4b21c1692c0d590617782f100614a260419288ac7f45b41a580a70f06072c0bf563d817602a4167563b82fa060406a81caac7308e41a5562f8c52123cb175637874e10bab1ac629286558ce1ac8b5aac63157ca4f5453a8a64622996c5c10c6e4cb49b3562f900250caa50c4c9294158b60e1839aac57185c92644ef8d1213bc8ba53c386da0ba49e15629897a13dab13d34d23bd5896264855309ed588e3178658ac43185c976561f816e06b48b6551f8c3a547ab0ec61d07be1772affc2392bfd586e8a1820096370d641aa8b1aac331ad41748347069245740b281692785585e0c0817d0f0610a49515615820e584e0d7817ca30b14e48c241718f0e1f6c30e817098eb1a743518c74aaef0d54abb56118c324932b07c29b0cd15716ae28bb6ac1b1ae42e68692ac1706d48ee5609a2ba0d1aaeed6070d16181caee915d054e0d2ab03c34d06920a8c123560586b22c7ab01c619251558061749000abff0d6c1a555a9a94e56a2afec3b92bc957ee89486c0aa235444abe55f989664b12afbc617275157d635b8692abe70ba41bb8346abe3132c02b805309f957be31b957d235a4d9aaf6c69505d21ad434955eb86b22d0a960c61b258157a68ab9188abcf183c8d69432aa7354e429555e5a6aa) (ReplayFast.packedGroup 6 0xee4b1446e181261b82aeec09317e9572e04983cf17e5566e353812311221e963d28510aa67152c29f8a0aa89f0d5458c53bb8d3a4dde40786c4a65f07dcb0448e18b76572a407c7fb100a447c3dd918f0b3e0d6c0d793ba889b1a74407409381262e34226426384c61752226d1ad289e23840b68349069a113499783592c254cbe1ad8359265e2d34956d1d7255a2052997c69d29cd11360b68239079e113429f932f179911361ad869d2a661b143fe87fb0faa447c954918f084615cc2b64093889a566c35d80930d3213249bb4093ab3611343e7816d09a24d4c1a496070ade163c2c6837700320084017842f01264d3aacdd1ad2bba566ca27816d06920d6c1ac95eb2c2714fc2a28b36abd71a741aa94c11631566e8d695dd289e05b41a4835b2b362b5c56a853f26025854b6d559b82da0d241ad83572cb652d45d4444d889a1f6e0b6959b26a511368d6816d2dba0d241a689870d06587c0cf856d0fb605fc22686d6abbb46b4470544fabba513c5c6d66302da4534b03834d22ba2e32aeec2570d325774a2784c90d764dde0b69376abbb05b412b89872c3e529aacdc58f130d513e12b91ad89965b72464c5511191238612b88e12bae15148d696eb225146b62a281f72251458e1c082ab054e1802470cb45112f0d645ed443fa4e6557caee4257adea0f3cb7983cf2bd6513c12b88e10d221a14345868f05d22bec1e78b6f0b76225c5bb816d2dba4b742b785732c3e163421195e316d210fc8b6834b054a08e48ae91ad0c0e2dcc939955e887f225c449835b06de460c05e881322c6070c3c28b3302fe0efc044843e91c30f3c44b816d06920d348a6960706b645744708b8d82da0d340f6802f06920dc49a984d10b1a15bcb339163085d23865bb96c316a2041cb09930284af513caf5959b05d21a1434883cf2e020d641e78b8d079e302c2dd816d2dba4b742b785732c3e163421188e104ae2f22470c8dd11c2458c93980bd181e0dbcb1c91acab37513c1e7959aab231864ac8559bae02566c2dd835902da0d348ae9607229a598cb39816d2af22e341a681ed04720d241b891632cce10a42b788270d0615cc93991ad181d5c061ac8c12ab3f0ff420b544f879e567ca27478182da1a4417482f12dba4b749c3858f2c7e029c3c056ff8c32117ab7ec4d30b9657d212ec62904b946b6314962f235a1842b7dc4bd25b95be659d835917a15bde1aa8b84adeb0f3c0b895c796c20d645fe559f86ae0f3cacf544fab8e2b8a131c7c5289d096eae687fc84af0efc131861504ae096aaa8d5512dc144a689486c68e930a143a456f396b60d645f956e786b22f3aaf5c3cf2bd5590e5e68359166d58263609129a2522312ae1c5490a762a5aadfd62d017921fea959486879f05c443f83cf2b632d54ac6c35917d54e169c287e482af08b40ab43cf90fe0f3caaccb5706b22fba922d24509d5374e04f87510afd096e12d958c9b8b0ff43004b5985d258244544b1b86b22fd23e7c02b2c851d5658d8bac8dc32c6cae143cf90fe1a540b686e10d664e1c9a984d126ee15cc2c6858f24a20b5c17482f11036108c1e786d7026e56fcb089163089a02f40c0836f020e0d2c11c92a90fae1f443aa88170f9e07e417c47cf97062fd4b178bf0879f4d4c34a84d102da1acc9bb82f105d216342c79251270e58fc05396e3026e1e041e795be8f03072cb2c46e182da16ec43f869502e22d64ad886d70f9e5b7431184bd0d1a1a448b1966306920d34b03835b06e20dbc11c915d004202f421488270ae61224242955910f61b84b708c631b3e2fd43c087d690f7371443d8dd2adbf0d54676561783f65baa3e7c16d2dba1a44b0384cb2c2259ca3c0c2d90d5e1f3a212c6e508de1e04212425d83ee2314482825c90ff45e443f55bf8d66557c21785310036154cadf487f82e221fcb78817116b256c4b7396dd0d121a4426584d902da581c010801906920dbc1b8835b069a5964b6f8119035e1b3cb0b8537104e15cc95e56f196c60d645ff52bda57a1b7ab77c6290db6471c46256ed83ee5bae0fc8ae4adbf0d24b0383910056596297cc5392ac121fe5ac816d2dba12f434686910996598c1a683492c0e0084b39837106b6457411c816d2b62458cb08933f0852209c2b9913d090a556443f92f92a660d645a68af72dbe2d9435382d9102616e43f9553397c62f54a5ad3032c2a279297cc6e10c5218dca7b835916cd1b86b7091ad0dc121fe97c887f2bad4be6608835916e921fe2dd887f06b22dac57e86ad0c4e0b64a5a96e090ff2b94603862704ba54ccb70425d8b76196c129825d25f25b821e7c6b30d2a1324b12887f022e0f3c9bb56e986aa5952b6ad6d517694c6635386292632167ab73c6a70d523142b72cd1b06aa2ffab71c17d2c7602dc0cf916ca97b52f4b70c5bb0c215b7e8eb8b4f29662d2ab6cc3551a3d59c6a7b93438c4e301a5acc69502da4d0c5ac86b326a613442c6856f26ee10bc178801b074e0354b128118a68705b434a96710d664e1c9a984d10b1e15cc2b7881b08564ddc1749641013258fc9a1817ea6ef4ddcb03567182da5b64348960700321364265967096b32d64b6e47db82da1f6c2b656dd82da4b742b7961f2cd55b6e57289e515ad2d662658b58adb305b42b792dd0852587c2c843cf879e5902b6bc3551a2d5b561ac8b22ada7)) (q (ReplayFast.packedGroup 6 0x1afc174832d05de045c1e982f1066a0f2c8a2842f21be52d432a84b3246a438c0b981790e7a118c8028f3f1faa4d0406284350e661dc424c54b58d3252d293dc53124f614aa828c41f2ab644e25c3c13f2ba604fc34c94b5170e04fa4e5c13f0ab6024a394c2392aa510fe09f8729087e1a4434582ef05d213e408b934704120cb482889cb2aaa575e0b6856e887f10fc09f95d38d3249cc4d955cb8d6a45d221fc43f2d0526ce04984cb02da581c01789b2970f024c0b694a70692581c1a69165170e1614010933e88a706fc0b98986887f1ca421f868b05d24d1a21fd24d0c4604fc229843f2c724932ae2c44f0b69114e09f924d0c461a640b684529367529c4d9856eaaa7108c30a44538126261cb0f81bf08a54d3e19983208973129425c934ea6c716ec3074729812604fc2ae9682895f12cc20f413f812604fc25782f10e5112be257813e971b129ca5444af82da12bc5c64c7586b6253209fcc75027e1a1493995528897048c7ea413f98ea1a1422586bf01264eec09f94b498eb31d49b155838966560a63ac88718e956c614e8380ab1f0d545c455838aaa567aabfd32b2dc14d8e225816d06920d6c9b19575add25b52aacc6b90bfd4d8eaac936306aa55d2aacd57726c75314ae047cf8f9e0d1a868c629269a46224d7c3b9277d114e229817e8897024c22582f12ab25a0c394c1c70b5305b4b2c44538dae114c2d8413f85d20bc4342869101260cd40b692dd0ade161c043842b027e58fc0599641065a596401980990b4e16a479f936321c63f5480290d1135e1ca49a0555981261a2cac4487d90fa33caaa9c2f10d22024c0b692dd0ade1614ae2550d802a046494455078d1615849a354d386aa2f6aa60c5552469112e04993bb089552d631186d6a777160c9a9523d838e48f2987c7c12a0d155e359855722e9112e2258c74a5070d645e551ad8ac248d263ac16d1719315e35a9588971b59ccb03444b889612bcb414b8782ca587a4f4c6a70f4a1b6a443c619012605b444380212c0d226635386a918ad221e0b694c706920d348b285850b0e4cfa441c573295121f61aa8bd490bb1ac4ac4485983f630423e7c2392dc1112e049844b0f03071c370c561271912be0b6834906de0dc41e7444b84ae10feb0c837706f20f3eb31809302da581c8b28021017a10a42c2882684af1f3c049816d130e06fcb2c4171895e127c05e40938126095c0b895b084af1b8442c8171087e1e0417482ef0d161a4412b8093079e05b49a9856f0ae61634225811725064eecb78485982e2095c049885902e2024c12b87812de21b849a985730d3a1b140b682f110f91b8637087818f0246b421f4781887e2e340b8809304ae1e040b6834906b65bc434e885d06b253045a4485d97a252d45ef48598a8a5be23c0d57f0a7e359221fc0932da1095e0b88093079e571a049c7812ab21e0404982f105de1a4412b843f0a6e13e427b811710b20d6444188872db5216612b80930d2210fc29b84f9022e13dc3c082ef0796591221fc43f10ba577221fc43f2bb9095e44c835910b2095c3c096149133095c3c0809305d22b645c186a311c1216642c825710bb1e0404982e90d2205b496e856f0ae6108c1ac8af116ba1a8ca86485984ae10fe3c0809305d22e0c3518bf50b760bbc34786850d2205b496e856f0ae6108ca6993af17e2189421f958e8f03024c17882ef0d220f3c3c08899170e14dc27c84f7022e27a42a583cb10b22174b2049e993da27a4b6d4b8781261e0444c8b8705d21a4496e8573079e31d4b6e86c52b96203caeb4b87970e1e041e795d2970f024c3c088cd11320bbc348816d2dba4b742b7858d0896045caec48998f02095c44c85452b052266049878104ae1a4496e857302da0ba463a82f10d8a21f640287bb0b3e06bcb2c478190fa577404982ef0d161a440b693530ade16343c0844b022e2e1c44c92838a6e502caaa489982da15bc21193530ae60d64aff88992bb12e1e34893530b1a05b42b7844b022e108c2b993870b760bbc94195e72bc6554c3128b87226220acaec4b8785d2227cb618b86a5072394aec478182da024c348856f084621f49a9858d0b1e15cc9c387812bba0ba4178868b261e58a429b854b0a8a4a0ab71d16907394a0e09b8a950a62578c941562982da1a442b7842305e259640d781c306b2167c3da87b30faa447c954823906960d6c1b7918f113202f2affc69d2a1b554c362530f82da024c348856f084621f49a985732bba0ba49878ae515aa2b34aa9950ca61f577498785452c522f6a987c09305e20ba4aee816d10fa4d4c2b986910ade108c98755538ffa1fec3ea911f2bfe4aa2987d659261e1ed43db87b30faa1ffc88f92a92aa657feaff918e8f0321f43c08092adb70f2c0184781ab961e02b61c2f105de1a3c34581170062599e1ff85fcac73499c31155dd90fa095c04982ef0d220f3ca53816d0ade163422581172bba0d6444995d8abbb2374aecc5512aa9572eb2382e905e20bbc34894a702da15bc2c796e32c7e045c05980a70062072c215809d02fd21f604986e18d225b72225c4fd0302112c43e4093812646b437055c98d6e1a4ca3cc5cb28f1024eae580932bb216ec12b95cb2b921a7492455c9ab96024cae451ad971a46b2ae5c09317de024c56c95cb2bba58a634e88e0ac2b2ce42a48a0cabd7) (q (ReplayFast.packedGroup 6 0x15ccab893e688db0aec4d8869f0d861fec88f89bf016a02cc0348065132e26d432986372b9e3fe4286910485770aec23647cfa3124bbc3fe42bb8caa2074059806900ce019403180590042180431289bf136a477c87191230ffa0d6c0cc87d5288623fc791836106ce246c4a587cf0d161adc1a38997048e15ecb68824f058a5b0c06482ba8f9f019c03486010c4a180c9ed868f0f9e26b2a21c06900ce019435c97490d1e0c92236c46d016a02cc32749b9855a0e5a236c9b908da26ec40d89bf2ece26c4317806900ca45e47fc944322094f962dc8813102a205c3e087c30de2540a236c9b92ece26c44df869f0d861fec88f88030de21f2c3fe87d52a0a18bca5981992cf64f9402c89b503ab18bc34f89db0b821844b11962708da17c40ea976981a21d22bb3c06700d21802ba3c61729770f649d4546b8a0251ac4c7853913754c1e3529306a827026c94952318c4252ea446c61d1119267e060899e92e3187cba347e181ee25c2375c05d0dd5002602e8008800f08b4a094003828e001c8a387e1001e000c91857658092461a8f0c2c3057a02f2610d1e11841563e3e085d89863563c618576381c6474abb0c24106954d8614f936087c30f84333575f9f0e3b9c0a18fd4aebb0a0c14082bd04995d6e992836d04ce0e6aa6ec09129b95d66040808708b95d5e04180870add5ba60998320a4e35b74b74401d8106021405580ad24e20072069c0d30139030e2e383d10bb900160618004aeab05340a08e9caea71a3c343831eaea3066c0e5574f838e060aba6c35f14695d2e2b4856f252e069c05e57498d72180aba3c5c903fa177aa93d5270499536605394d8ae8b060c0bf80f926895d0e9c3970700615c26b848d2eae831724b31573f869e0d845bc573d806205a4b2556b186aa2dfaa5ac6bb2d61520ea4194b4ae774194782822d21215ce60cf89869a67152c6995405869e2b3a7aecf5d1d6650147444c9d86a23272b9bc3d1099a13f2a79c6b729e55cd60cf96f303955cce04180850699598e30b85de825f04bc336509d810e598a79ac1ad06913cbe797909d1e6a09648254f2fae66094412f8f2eae673ca412a9040ae635b749dc572f8f6215b4b96c47b0b215cae1a88c80ae53028405682caae4f0d745c7555382d6554a9dcc4d127715c96928856cae3f02ecb8f565f86aa597ab91c35b22455c860d18138a36702dc8d9571f81520b2a950c02b254142ee1b6832ea16b3c0c847822f2175421e8438efd045e42d2b31c3a70061476e34e91daa3a30d64b314f5f86a64742748d7191ebe3a440a38f56825303ac094571d858a0a0ab8dc545149d5c6675a8ea7029a3ea275ac14102863ad2b8bc32f28055c56151824cae270c8418e81a902715506aa0835529ad5c461538222ae1f59ac2b7570d8556194ab85c35517315c2666e835d18f51fe63fc831aa1d7431c87386d921d55c1e26c816b2e065c1658a856eae0715a42b5842f02d645129f0c1670ad53bb67768f8c986b1ae4b6e8692984b309461a5035997e15d46594037806e486a76dcedb1d7e4f8481a570197520d4463f56f986425bd60818692ade7029c052837eadd71aeca8356e98d7653cab6ec2eb2db9202e03380b32afd147e028880a8a2f147c28b8692acc70d4458351eb81d647aa76dd6631db55b761768030adb7194c33656d19d56143477c56c39f9e1434859567386aa2fa2b37c2a90445551633984e4991b55145d64c35991a0d9461a556faade2ecab31c23104563b2ab30d137110f1ad4194445388a6221ab2aceeb215a08bc83e44d58d7613541768692ac8b445c018811509f1551eaa38bd8ac7f0d545e55629ac5232a27efc09b08b53bb67768fdea0db0d7452f4eed82863bb276dd06d27c23b6aaa1c05502312ede5db8355069e2e8a5dbd543176d58e663f8365184d30961b0835f184958a61a88bdaaa8355045dc561f8ec2205207dc0fb01fa1a4a44cc69d113158660d08590ac2b067c1bf55ff86660c72af3c351124d577648d8575122d57661aa8966aba70d3c5d055c581f205faad6c35f296555fe03280b106fe0c6aaaac09102fd554e26c856aaa0f0cccb3054b78d86477c35094b58d3e36ba9c6c6c323be59ba9a3c35119b149ae5bd8365172145961aa8ce6a1c752dca1950df86de49aa79fc091058609fa443c88719ed114e229853b08a615245324257812604fc29b8257079f071c9c64257827e14dc1e782569b6f55fc4e14b51890a107a24fcb510a76152454e43cf85d2024c0b683cf22ca0d34b038349093e0084ad64b878a862a42229cceb0a86298a1e7c16d069a581c2298245079d28066c88ac70a7a36da443cd050a7a29c212bc257087f49cc342888684af04fc29b897304ae04fc5c396cb087e152450c8a01142a28141b09676887f2d1421f8b171e7e2bb25c3cb872d953cfe1b09122970f570412e83592ca92cde59b853b0a92282a59bcb370a8628225a8cd690a862a3a12bc2572d05272e22286d688a7024cb0f81bf0b65095e09f85370126493412b89cb0d121a2c27c84f708a657124e5c537268d1cf625e87f284af024ca838256887f2d143148b4085df2d0c5a8853d142d04fe049813f0d320bbc36b843f0c46156c0498733838e48d221fc0930ab6024c34c86d7038e16d422792de85df04fc21f8b8701261a444e584f709f2) (ReplayFast.packedGroup 6 0x45d44fc94470ffa1e549e992b913251b2605a80b10b221b24472940112570d44a53893692234b7447ec16d2ab91b2600f80130d920462460c9bb20f51b2615d80b501621644265856b1222206c47e8ea90d92237429f80651fe605cc495882a8d933aa440d84cb0ad60aec03288c10d9205cc7f988671257051c81648c19d5214fc265856b00ca3fcc96e8173205a051c46048fd899623f2488c4cb016a02c42c882bb0aea23f645a844586a240a210ac2bb042a111447e86bf10361acc45388210a82503247ec2bb088a23f42a5821510760aec22288fd0a964f8a47ec215114e111434586c913461aec3ed834f12651b2615d854110cd111610a8445114e1b2440d88ed86aa2372364c215088a229c15d80b3016215cc47688fd0d6a1acc1c088a313520d8487b86b3042a0aec05880a3003e004c2af86c90232072c7ca882091fb24ac4d148ed91da111415d8501116123b610a8445114e1ad415d8575121a140405880a300ca072c41081b502463e9c3648fa8914f0aec4b1881b0d66259c28cc5751289111610a84450a3215cc34488a706a24b74488444586aa146415d86bf042a1114472889f057602cc05880a306c20e040e5882b065a06d480e44458d76111445a44c781d6131c28845198d7e08540588067003e3b4c226835b2dd63efc15d8ed3042a23b422680a30162072c35f8067003e004c1968ee51f2a046447e86b70a3206d44ac85511d1a41e228cd0230a32408247ec94506c223f27dfc21511da028c05881cb0d7e02d403280630a0216447df832d1dd33f5c9ff8ee89f7f140476980b1042a1afc033801f089a0d6ca8348ed9da6085441d844d06c223b44184ed3842a0aec34d89672c1621b2476c6b910aa4fb49ba480f9fee0aea10ac2bb042a203c7fb80b5101e02c42c88ed30d1223b47e0493180ce019484782fd1fe523b610a89311f7e11347f582150d7e203c05a80b10b223efc03288ed06ca245c41a832f272923b683a88ec9fd702d440780b10b223faa498c0b5101e02c42c88689042a1a6c35c86c50ff6447c96e80b5101e02c42c886890ad23efc33f9075124e5414498507586a23b4a814d2dd122d407ea1f809281e703cc07584e693334efc4cc4ff78a7e152c4234fbf9da6203c80f89a91fee3efa80fc2bb0aea3b4c7f18ff78ae63fae34492dc9fc70d4449b4fc186a24b7449b4fbf86a257727cdc2e106013bde25f850e9da70aec40788b5016a02c4034806700ca018c2c888e50aea3b4c7f58ef7210620ac9f7814720520e5411790b09da70aec40788b511ca15d410a853f1f36462440287bb057622d4472857500ce019405a80b10b223f140318ed31056051c2cf4f9b80d2019c74688c70c0218949ba4e8d8bda4dd24ddc06505fa3f5a10ac80f0576085446e88b51303206c222c57511c906de06381b7239e486a10ac80f042a111415d88b1016a02c42c889a328d6263c00f801310ce04642b1810f1f3511163448023002600848648569249a11142249702888b407c034806308361114b28482190da15d442342158d12085486493b70d1202d401183eb885e15a210ac80f016a02c40338065134626ec10a8fbd0b22260210ac9bb10ce203c0328fd91346208415d80b5016201a403180590246047409089090d7227742c888b10422085477483eb21ad26ee40782bb016a02c403389bb0b2222c484a49bb901e0aec05a80b3016201a419786b913ba1644458865327f10fae1f483eb00de50b24dac2fb065d2486034806700ca3f8c7df85ed1fb922c64fc85751345228e47e85751219203e35988a3101e23743598689016a008c9338351116224ca407c8a30d661adc35d8689016a008c407892124ce0d4445889269243228c35986bb101e154493392df07720f649df8689016a008c1a88921116310bcaeb480f8576239444f882b0a9644c42a883070ae6203a451c6b30d360aec0328063003e004c45183070ae626d446e88b10a8a20ac08c8e91035e26fa4dac8a3057626d44dd83070ae61aec359869b108221b42a29376937f15148ee49bb857626d445183070ae61a6c0328063003e004c2a581190d8a3fdc74849b591461aec359868b0576028c0328063131e5004433810f0a8e3a440ec8f8726924fda451c6b30a32228c495c8dd26a60762451c5190d6e1aec35980b30162019c495889f11ca231c9a9838311460d9419790749257146435b89b51256146433f868926a615a41a88931a84624c24dac35126a6249a495c51906a20d644959353126d24ae34d85370d8a1fec88f88030de21f2c3fe87d50a320164a8e9505033207549a9892a93631544a0549ad8de222824cbd34b0d852606034806720ee143483d48ff8286050475c48bb80ce0194426c68f0d0e0c820acc0cb019e056215dc0b10146007c00982bb1376206c8bc899711fe50a435a88bb0d9621340e589810232043c7b1894b00d2018c28681471d19252e0328f5a91ff23fc15d89bb22f2265c40d806900ce01944268123135a497436593e7129614147e049ad857626ec8bc899711fe21340918065003e004c4c088bb0232043c7ad494b857626ec03380650d624f9c7de86c91f85246e2868002903b5b840f8823904f911b630d82c50cd10aee23682bb13621a7c36187fb223e26fc4d880b5016601a40338065136a194c31b95cf212e))))) (q (q (q (ReplayFast.packedGroup 6 0x5247554efda80e054c0a38fd49deb054c7fa47a98f52054c0a38fcc8f533bd474e45eb8f52054c2f54ef582923b7a3d4cec502923a6218bc22704460c5c8cb46fd806a022a2a6d441157106ee1c28593018206ec39c86fd23fe06bc8fa84f50b6a431c201916d09b6164c1c281bb0e721ea42a6446b9d4e3bd477e818908d61db22a6ceab1e0a153477c51ffa3ea13d40d785af035603dc2c18138a3eb0224ba751cf8312051c0db429385261db22a6c5090a990e8e1d1846b07dd45b601a921aa20b11dcb1b510195c243de1a88b0ea1af06ac09e46c98d925d5474350c7835e431a864c4110b69431683b82fd2189431e20884130b6942c602482070402423e30f85dca107289c512857514650a8606d819d039507960f282a1044141e6a51804920eb029c89c502d8d621acc11380b7027940a6b1d9023833a05f280ec0ff2e413fde02381189fe7036c0e5447f88fe0eb420047eb8c5e52cc15b87ea9fd70e9c58a4fe388ea11a42ce464388ea190a7e2c05d00be0c127e0c61b04f93efe31985770db53eae07b813a9f530aa41134f93835204f27c6c79510e53d86156865e8de7454437994469eb3118c24c4f538d66154c8ba4f4d821e281a769c53f25593aa625f853b299e139a749c69f0c6e1b6a747c68d0ad615bc1da8b149d1b4e0436f4c618d221a2c2974b37966e28342a28a0896872d0cb4d8b5a966f152c2a48b3885df2cdc17749bb8c5e3c8a4dcc629286658bc63049818c524c3c46249058cb224142e9494b996e0d9462d4747a246589c1ad89b8867b445c27b41d58c521a742e091df2246438cb3d87fd100606643ea87cb0de218442f78061067207520edc33d03b61d1c8fa481d8b761f143e8881d0ba924c6314972307360ab4b1343d78952186416389d72862026c1eb828303be00c2495d5090c1d245e02b909c8f9f14ec3e7490380ca592c07f8030918f17b486c48c18f821e542ec82f709d522c61a486850696021436b862122d9209612080928dcf0e8402186e6901f198c36b473fa32e0892367c1e708024a140178317044904a60cb850702511b260a681471e9917ae0a38fb68bd341e417e90c6888b15cc2cf41d9836a167a0ebc215057601a4033806503ae14dc0ec8445288e1fec88f85e911ca15d48eb937506b618942f5889f064a1a3c30388c72b9e23322f5c5e9057602d4058859103ae076422288e50a6e511c3fd911f0d9e1b222f4c5e9042a075c0ec84450bd614dc15d94470ff6447c35f80b100d2019c032801f06660cbc9e18fe30aea475c9ba835b0c4a0c9434786072bcd1c861ec861f275117a610a81d703b211142f582bb0d7e02d4058859100ce007c199832f27863f8c29b94470ff6447c350806900ce01942ba91d726ea0d6c312832505ae4fe4034806700ca420c7e285e90a161ba2367c1d905f647fa2f5c5370576511c3fd911f0d7e02d405885910bd61b2449585628bd714dc2f582bb016a02c42c88067003e1b3c48693c31fc51b3ea2387fb223e01a403380650aea475c9ba90d720f60d6c3128e8d0636180448145eb816a02c42c885eb28360aeca2387fb223e5764364c0670aea23048eb45eb8166019c03286cf2afd11160eb81d9116a1afc05a80b10b22158c265844483b3075c0ec89a30bd6007c00988248bd7076442381d9134622d40eb85eb021e157c4be45eb83b2268c10a86cd03b222d410a80b5016216444d185eb129622d419486c907220d4422288fd122d1b2640d82bb016a018c0098f630b32051c747924d136e060a2f5c2bb0162028c2f58327128a072c0da8f628bd7019c03283210d2211120ecc2bb03b2260446e41d983b21b240eb8215057601a403380650e421abc16c81230e7e206c2ba855f132612fc08793d31ea63d2c3c986e90b6e17ac30189e28e7f1b243908123016a02c42c882bb00ca22c44da8fd68e43076436481d7016a02c42c8821505761c8445889090e7e26ec033806512620e4440783249377019474989bb1ec2051c7ac49bb828605347d5473f857602c405180650396258c74981b51ec2050c7d5472181620aec051881b0aea228c39081cb12ce06d47b1855f021e264a390c2bb103615d4193873e83b3075c15d801f002604640ec855f1161076636480b50162164410a881b11ba24c44da890903b202c4033801f27861c82377c6a70dde475a498c06512624e54484493191ba019c0328321101f0ba40ec473f80ce019419082e91fc51c861aa89628d9f0ba419046c9901e0aea0ebc0b50162164410a82bb00ca018c36481d70e421b3c39f880f90ce208440d473f8a825d7a367c6cf13451c8603280630e42211c2a5975e8e430194031853f2ebe208487341d78d9202d40588591057601a4033806513763b4c34e880f23121fec88f8f8d0aea475c7549101211e3fcc7c989310526142c74680eb032a050c09381d70e41086639f82189f1b3b4c4dd880f23121ff43ca86c9016a02c42c888b5257225f4423810f06a2139c25e9028901f203c769c2bb13763b4c7c685750a8251927c6ced305761b2495c897d0a8e51a2769c9bb0d9202d4058859100ca018c76988b513464ae44be8847021e3d5c74880b10146019c42381cb021e0e441938f8d28ba3de2769c2bb00d201942ba881b1d523fcc7c9814310cd26ee364821511ca26a415d886d0a82) (ReplayFast.packedGroup 6 0x41f4baac22d1dd55d361a681a5068d00f679b803d1cf95c96ba68a368e171c2c75c572389ca447c33986daae43105430250279f5a409c80c570386be0d8460d56eb9f0602f2b61cf811d2a08bc7bd569b989a32a41ae8cf8acd3015407b8118abeb1324afa509b8c36426ab28c48f0b45592e25f853b09cd582e30e960aac5f156c91a560b87be5d62afdc3d9294138ae2ad8e2aa4db0204042926caa1b00949cd950c9f0702bc055808701065c927bbc25904aa3da275ec68b0d1e17f2739c1431f0539c60a18f769cdf39c475e8e6f04a239ca75ec25504b23af2af3c61f04fd523e345948eabb3028400a9138a4df0214041926e9daf13242a785309d770d847714e719ce23aec12f8ed6ab9f18a4b3d557f8c3a1772ab8c61b24995476afd93b2a43b117c22d83b90846492a0b5c09b0c4205ac0b380312a3a48744eb555dae7a090cb34551d8c420af48f084290ad248dc22d5509885216142b455078c420af48f081710852116aa5cc61f07c652e2a67c6972849129634b84a4a8170efc9d953a7955a123c541534997b20efc5e452618d0a009c042801501025ccc9308874a55748a42ff412b81d604aa944c1f91b01381e12083469c072fac0fb8ad88a2707e40fa8b5489bf11049d385d8894b09cc10143d787ae053c71983d7094a15242a58151029e041c28992ab09be37fe34b86991ae207e45e74dfd82da55e2289c3d702a23822252c151029e05140838dff299e4a2428984a50305144e34c869517b21a5c6c081f92556381470083911c0e4d240ba920f1bfa144c70153498d321a540c0816d2a8d4aae91f8e3ca5131a541998e231c620a847024dff820e137e34a84df0b430ccc72a44df838e5d3c252d2411bfd0f5e34a940b15421a5451886991526137c2718697156e07e49448537020e129455683d7158e17643e3878906b22d0c2d0932103062a0c044848f0881168634a8a310d2e2adc55681f90bb20d4452e87c70f76219c33f8683035e51ac955852b0ae6168424792db15050f5e34a81070a6e4a2434c8a9309c6137c51884a50d2e2adc0fc88670cfe1a0c1a88a5d27d251ac955852b26920ccc11e83d6a6934d2423d84892582024a9a4c1c30d0a0f5c05e8825279d4aae342869507f2395419993cf0386209405e44a58d2a28c434b8ab703f2219c9558ac7094a06fca8352ab8d2a1a5c55b8a310d322a4c46087e72aba5472252c6950daa12941eb9349065e45a40e385b50b5e0e6c1b992aa87af1a5c34c8e4d1c72080ca4b8057040e00bc1eb83e4a81714dc34a86992816288c9478a252a12289aa05c5370cfe1a64341957f2ae22a1c0fc940b15224ec454683fd0a5615ccae78a94ab7f4784adf55cf8d3252b4547540b8d3207e4a0593b11519502e29b940aaae355fcae784df09c655c455155cf8a8a55fcae78aaf09be138cab855cf8a6e54262719508aaff14dc34b869915322a2c2718545154a54262c1867f0d0614aca8485acaae31a744609512aabb1a5456586291585547634a8659091616d40e3835514e154262018e5aaa0f162c2d744a58b1212942d6513f8daa199c904942d0cfe1a0c89f80bd090e14aaa81c0b90daa11ec89f54cf8d2a151c0878bf2a8d719fc34181a1033a14ba6b9cd730a962a32a32ca3103f62adaa2ec5450a922a9a944c1072511510e2a285491555252e4a58dc2a85b19fc341806500d214c24adc6d512b540f681e866692b712cc919895b2469508e2a48a98a81b12dc337540b8cfe1a041fe85fd0d0614ac244853103561b54323940b2819506e3239762a81b019408392890179502e25b866f01ba107aa03c5b90d3e49229ffc3fd2aad48963569224a7f33ea4a4c8668a7df41f47ec82fd21954fb60488282a7cf0ab440e53db8d320c7419081a92df2400409c53c3a5e252529dbc24306994e5630f8282a703187c2ef5361944e49c61a88a52a0e749c4018503d89124d8237ac3650d463e6c37a91de9e6b069c79a4f9b842e3e6a302d03d0c0a3b1a81ed03d045e08b4826503da07a08c483953778ab60f929a4d24d06653a8e02d8ea2a53f2b745ce823b18013a8e02e80611d451e960ee929e8dbf1a9c3d286de8e6312fc35391d70aea14e43d244278742109c39883c681a7011406952ad809e4bd2942cb0903f22b3a90dc69d2bc947fe819854f22e3015427b50c7a2a212fc8b84ef58c521842764c6a30d85265e24482848f5318742f247378c5e1a948ac43b788560eda39ac18b019e1c5a384c2a50499144e11c815d067e0d2c653446ba0a642b4115907c850f19ec28941bb83ea07dc5fe41b9932e197a060c0c1170a07d457940c183f207dc566406d8092586a01ec22f1e5900060d783850b261a6404480c1218e47d427a85af23fe06ec77e817f0dae159c00085eb007a0e3c3d4924f0e1208c439d81b903123aaa01ec0c1218e47d427a91ff037606bc34c86d70b5e02240bf8567000217ac01e85b5089e0e142c9839b24ee0f640368623049e022c384873b0372062c0c48ea080db051c77a4001835e176c000839b04ea080a000cefd035e16d406083850b260e3c8db87a900da00040dc81891d56054c1178fc2850b0aac327400184de093c3d480c10e6e1c14000808b050a0a1c01a8ec880db176c22792350c45000639b87050e6a030403c824f01160004036840308d6)) (q (ReplayFast.packedGroup 6 0xdf460488cd11a23004352862f2d960d3c81e8b9f06b6546c2d685af05d206fc70391249ec33d841ce512fa5be110c9664121891644bc9628bd4823b048408e870ea25f122c89785acaf9345e45f155f98b724892ac3d179181544beac38bc5091616c40e38bb3069e0d5c5cf912f15bd561e60685610aaa302c5f19587038e1f3cb6583bf299e2fe2ac3c48b0b61532e2ad8bd4a98311f4826444b8a86112a899d13309ed0df6a65837d18154f161df95612a56174a1bec4b329824f1430b86192bf20df42d68bf9178a2f543fe85370aaa0efc3ca9586a78b12cca6088cd11a248cc3339209278a16c407080bd09065f1e8968568a99712cca6094ca86fb186cbe28c0d298212cc1be85aca78b02e405b94c1119a234425993c4a98312cca6086672f8e302c2b986252f9214dc9ba8c0caf93530446688d11e2e16d2be3c56124b65304259866709120f82a60d7c729825f248d68c0aaf932f8c6068619178a185c5fc92350ab62f541df87cea9835304be3c61b038e5b2abe2cadf06a6024c5cf57c3af8637c431b8df4af8718a43178decaf8337cc6fd86271bf15efe35b85308ff31fe409b57bd8b8218dc2f857bb831a062c22657b98b1e4f82a3ec2b328f95ede2e6824caf6b12cc2b157b387aa50ba9c2cd6f0a922a8a987c629261e4eca81ed3850cb13ec631789049e2f40f43374f159f623c5478b51338b5a44cc2d757b181c2072a93dc53101ee49eabd7c12306095eb611382a7068d5eae2ba9160aeff0c7c19082a72efd5326a6487beaf530adc85657a78b725172bd2c35513fd2c461a88b10af471fa43e19224af431d6c17c579d8a964622bafc10f16755c3629f9608adc7427c2ff566797c62ecc5cf835f23ad3fee10182070c36484a4cbc51b20390aae24481ad02fe599c0c1979d1ff60aac4cb808322d21a6407c8ff7096e039a331c4890c9d0aae15581ad02fe5d7cbce8ffb035a05fcb33818301f2020c24485652e1a1b5c35c86630d260c24b718996a68f4d1c607579daf3a060abcfc55b02315e76034806300460aac244864f1df61b5c33086170c324f2c20d575f82da0e0ab86c4892e19198ea3c9291008e198433180e69cf7051c0a48e7a800711940015667855606b40bf816d06fd3fee7fd913cab87146c86b4fe58d1e0bb41758907285d3bc61ea87a89ddf3bc421a8eee9f933c6c7f24fb181123c547d8825f1f91405e31496e0809b05fc026817c8ae3014c027818082bb05742b98570a01b186c945500b82da4fa49b4817e9d63161c9f04eafa0163abc758822d202d3abe118822b1d5d402e8068ead045e402aa3ec62f28fa526a7cfc6a72b5627a48a0881902823e7aa71c48f0cb14ed63e08753276a17529eed09720d608b47855095a12a4054834859920c542569ee94e3045a40642cc9094a9c73ae42cc8f08a7bb4f7484551f38d860adc8f9546d8c36538aa2ec3bf0ba54e462e29390a6bf172cb33433fa196428419f9006a08719cc2734f3787fa4f625adc62105052cce5b98b5b091e2cca6b6d46d1ada15242a58d629ae751746b94f31810e12049af4d9da0863cdc79582511e6135b6a368d6d1b394e3e253845e9adb51b42a38d6ca183195c8604e9fa71e2ab4549853915413a26baf8e891e9e054474f4e8982960514744538fa71e570c544538f8a8a4e3a53cca7514f21514541579b86a22932bccc6890d220c7a77ec2c5072d24162dc89049d673bf4759579785d259aabcac61f0bc5454e3449152af2707e45cc57918772108ca09578f86a22f3abc6c53b2ac15e2e1dc87ceaf130ee40f89350af0f0d4c5cc566ba5ba575c79a966aaf0b104491d866eaf0706b42c853658c42024a7efc6211fbd427e3478687063941b623381990ed9413615593649f4f018c209964494973e9c836836106ca292a821d043213e0964826504384be0954821491b818e246a78cc1891e315e062ac8332a9d30a64a7451a383ca468c140577fa32e088abbec04b227147ee23291faa3a703948e9577b813e5bd63a8858082c3058419a824ca26b063489a43ef88e617b41f751d3853e474a004c00907d953a613382cea683121c20053398cae53a2080c1012de944d62339134a20b018c06e80bc8e9701f414787108e5b0ea499c4291835604e211fc291047e1d2c320444388864412077c0ef0e5a4d02809c59b0b2a404abbcc5490a9635c2bbbcaff06a60d5c5c8572584624192b84cc6b1a360d746645489a91230b41b28c84a9130d841af8c1ca0db3e9c8368a729f4f5c945244eb3a0423acc0a58fa6984b3094b8452a798560d9464151cd96ee2d742a28b449e8f052c0a881531e8d3c6606391cc9e2b3c5412c82511e313c5678a82551f652d0e59b8b429f2f5b74953452f826a1aec2974aff86aa0d641a88afe9f235224788ca4b06aa2872786cf0d1f213c3e7878f97086e3c42787c43908663c3a213c433084d5dd634b9246aee749040c146eb81d61baabb8c2f71c355dbe28483d6aedb015c1f24e138d2a0ccc70955358d2a54d27acc4331eb15dae16285a18d2a168298ec69526395d9e34a83331c354a261eb86950d324a24bb385390a7e2f62bb3d2890d2a5d9c6ff52898d2e1a549448dff0a7607e46e052898d2e1a5434c85390a7e4a22bb3c53b17e5381634a83331c091d3e3a78009001f003c1f65763a0a6) (q (ReplayFast.packedGroup 6 0xd74b564521aa365f220b5c12117de05ac5f188cf0e32302460686df181604845f7816b17c615d4353852111951b7e4688c0d02d62f8c38c8c0902422fbc2ba86df178a123c2ce87b3223e57b460087b70f4628b48b084bf15bf49745ea46df945a1b7c468cb89231605ac5f18c0d0d4e04845f785750a411b7e0b58be30dbe12fcb338bd48dbf05ac5f181230d2a04845f78c0d0aea1b7c1b28b9f119b4d9436b416b82422fbc0b588cd2fa2302a466c16b0a6e568a0b5cadf02425f148bc8c0b2d9a1c6481e8c0d23121ff426893e1252a10ac2b593c92b0e1f0446688d10c42026c8f0816b13ae0a0c9b7944d03e207fc9ff8bf90b6e1752ac3d17918165b349a94adfa2f2302c38c8c09180240f460686490c5e59ec56f86211cda1b5a7cdc6ad1f3540f65e2958702422fbc38c8c09091e1b1c40287bb0b3a15cc81e540d8592185ca065597824647ea8f1d1e3288d1c66acb8be302422fbc38c81212f8a186c9268c0b201a2f54acb8be3070a044c5f756a18c360b147fd971cab2f45e460581212f8a186c162959717f251b44c68bc52d9a403494a8bd508861b5c1df8e5aab2f0484be294ff8c364bb281ec431252a557c9a98b9f09a24f84aa9812117de123ca7f8c0b2b2e300434f96a12b4230345c483650c5e40f2b50d4ff181614dcb508c0cab2f53fc605812117de1adc29585350a6e154409b8bd5181a46243fe88032b9a1bc45fc94e30c4a5202a85c57517c60d3c9a98b9e895712ac51653f18d62542c9ec943924b30aa4a5144abaf9204845f784ab0e3315d460644ab897e04845f7854709562fe4a8f8bc5091e16743da87b70f2a1e8c8a8916107722e249d494290c3e565a255c12117de151c38c8bb3129a1ed43ca93992ac245441ab8107178a0ee456f943101364c84255975103011c6625f812117de151ca148b8922c21e843d195cd25e21edc5e283b90b3a122c09093f0898f085c11b4113897e1a842a286c5137e1ff43fd88050f2a1e7c3dd964b22a21444263859d008206240a08113019e1c6492c40e78122039ab66c573181a1a740ec522b884248ac20f56678abe25caa8dc12117de233e2a08a2c86fb19dc28841d982420df42808c0d17de2334468852103b230244658c0b119e2f5426592b925be25cc02a83cb178a2c54247856f0e6e069c07c8c010b2251e4244848529f507661be81210a0214845f78a2d181a076460591750d121a2c35a8b89024647ecb358b9ea3f70d9417086ee83b304845f78541223a47ec4028bb30f760762290c12117de28b42a08501181a1484265855f1816447476987fb223e599c60491fb2a35599e0908bef0a82447440287bb02422fbc2ce848b091e2f141e993f1a8625f128fdc121181a4dd431293f08a4304845f78a2d0a8214046068bd50ac6233c6048521097e04845f78a2d0a822ecc0da959b260646145c4835f020e2e7c17496cc919f12fc0908bef145a150428088cf0b3a1ed43db87b30f2a1e8c88f930b22c2143caf695ab020e2e241f38c010c4a50a475e96cd2ccd233e0908bef091e2f1492681210c425f12465c12117de14fca2388050f7616740908bef0a7e511c3fd879f26ea18d431786331da6232c467848f178a25cc5ea84bf0f9e26fc28787350efe47eaa8dcbb32cce5e5ca8d437d86fa28b29f8c46d2f891486be2846d28da189424593f086fb0df40908bef181a1484be7861b08da51b4312848b0db64a2c40c8bd50f76151c2ce57cf82425f12290cbe3176630340908bef22f2302c199854b2f9e51048748e5506b6546c28d97530a415f3e35f8c0d176651041ad951b06be1aec5cf82e9068e4df419988a886fb2f8c1be8bf922f2302c6048c0d02422fbcbe78c010c5e4dd4be8c54b14595f3e35b83fd0beb17149ec85f50bf9148635b8c0b181a2ecc87194410c4a546c1af85fd173e14841748692929b06d42a3859e8beb0aa4331437d97c630241be8c01129a2f540908bef181a499c5e2848f0bea04845f78a2d0a96497460555cb843a07ba4a6c12117de302460695cb091e2f14245894d22f2302c8c497c50ffa4bc41dc9430929b04844a68beeab9704845f785f5129b151c51645f582422fbcaf4958686fb5f346064121929a302cac4837d181204842b9894d181630343588c012a0a20543e1862f0c921accae58be30d6a2e2434d8561042e17d47fc850922255f3631793e52a095ab6170917aab9704840d596ad027a2534ae58c0aad5b04842d38997242a03dc0be5313a6264b9a4a6c94d1819532e310928aa69b4d34361494d824215cc46688d128820d6c4a68b9f06be2ecc0e3839b06a62b7cb56858502412536090857328820d6c4a68bb3287a546a4a6c37d181204842b991df10061bc4a20835b038e253432f848b0b6a532c090858327d22f8c0838ea8ad5b161c8f055398d6e0ff4a9c4e078c5e448a090d7d317f204841be8c09181a381c29b97cd1816462440186f10cbe0ab43fe97d117665ab456f97d5178a188436b8699038e5f3abeac5372b9a532abe9d4cf06fa3024be68c0b0242381c29b96ad15bd5f461be8c092f9a302c0908e070a6e5b02be7c09b2e8a0a0abe6c5611c0f381c4a08bb2af970ff435b84c90a55221e89b888722e9381e1be8c09181a381c605869d0d86200c37881210cbe0df415b8c089c0f21741c28121181a) (ReplayFast.packedGroup 6 0x2cc05880a300ce01940e5855b01de0bec1c0880b0bd23f52405c0b3016203bc17d83810146019403181cb0ab63a240b9830700d2019c2a1880b1dae1a2c4c3893f02963b8c17e8eca9017019403189a91d760d840a58fd081df0c1c0778355113d03be05880a300ca018c0e5855b1d1205cc033831b176622ec405835b09ee0cd4b0095a507720f6407785431332266a077c06900ca43547ea900501de143422693f4928b01a4033806517664afa49fc065069e3f441b0893689eb13d4aa148f380d2019c03288f2927715642b081d691e743147ee48a7840e3b6a41dc6d31fce075a183c83b060e02cc051806700c60b4cb2a483b914e256447989671076004c01082072e8e50d4afb893f2f162512479c30700ce018cbb148a7860e229c03480672e39229e032830700ce24ec1ad831b114e23ca49dc6251076448c4b348a7860e019c43c483b92c60c1c36988a70d99206e31386588a33019c03190b4860f259c28c881b060e5c34bc08944860f075c0348065060e4fac2b994151076229a40dc81b0a3224ec199495384623b4249dc655016a02cc42e856112b2194431791129037146429b893b1036251249dc06900ca0c1c9f585731076155c4b1483ba8aa54944ac481b8a32206c41d893b12c520ee29b885d0b5a20ec4ac848b0a7a24fc5f789531f62257e1dc92de903714dc28c85731276258c42e89592a0a204c3e0883b0a7a24fc96f8bef077250644a9451992be206c28c493b8a8620ea40dd6ad066514664af851912c60aec49d970d128a50842a8943728024fa48f44519857645e428c881a927712a449d848b0d3a5d2c49f85450d8a455c3fe85730aea2514183944b081e50bcae68952ae971a74ba591570ae615d44a28551060d5d2e2a5883aad5b12cc03185612d595c3628081d6aaab070caaa53a38d1e1a2c348860327463af2b09c3d52afd52d608280d4a96345d434385e0a37f5d2c32c50a38b9207742ef5031ac262d1c29d8b389c07151456a491ba1da436423890d9204a43947ec891b1dd5144e2898e028e9f1b54333471d810652c22cdc3511605002e818859b221900263a7800b00111bb635d853127d61a4474f43c78e3a1bb41e3507985620adc5b950738c3648ca7f6c55b09fd3f2688b84fc9d3f52d48394d6d9ada3a7a239c06108e646fa78ec6a12e193c6e34985f989b2135c01845f79e363f247f68f1c840b012489c80a726e608140ee85f90bee42c22fcc5f920f2012489c80a721464dca7f6c4391fd917e60249139014e4dcc10281dd0bf242c29c7c621271d491e67a835517ad428e0ee9481040d41d603e807f2145081602481dd040e081402480a1227108162ed82050552528c0ee804900c637441e682a92ea1081602481dd20f2081483a449b88d2195c24d5075a0ea088a102c6b92f82104c20380492902491c2fe82050c421a342e584f907c95f0683c97c101fa0bb40ee80492272029cbe19372af83012489c804903ba018c05097c0af874cd410357c1920e081a923d7c10092491abe0d481080e4ea2168c0e107260b42bdec5b5034216b2821c79520855dde36187fd0faa4d341288610aecb013c10356d19b7e36942ba8de69e135b447844e739ce63b8aa90c68d2a42557c2b44b878a762e1aba8c0670062088c11084d926694a769af929d007d1ee604287b8ae9710cc3075121a2324484a9852b3a77a4accb2e5727ae4e40ac2ca910eae4f165c887571da1e2231c83e570997d214ec5ed533988d24ce27bbcf771e255c1e6ca85471ba95be6be197c0ad9b187cb668971120d13b61df84ed28b93d46247865e8a5f162c2974e8b9d16052c7a84e7f829239fab66c5dd25a207fc2f2556992e255a2b56c069083d46d6bcc82a717653e5e05696dd0d7646d47cb564dae4e2e92b06d11f26cd57d67b188ff1f5956ae347977e9ba31a3c17695689a6715246994d919ba2151c6c85587861a14c2ac0c40f08064faaa8dcd1706aa2feaa44d4892e11542e347868b0d2207aca2687090bfd53b61b291d6a9830d948c1548b97be0d44656548386aa0482071c0e3298151a635297bca7c31a9cad553c98d3257d2816c6b52059302e0158c0a84af174412b413f8ba204fa9e1c55b12e500160c88004a6bf119493252cf84d259328ffc6b726bd476e1279776a2db02fc8b64fc1858a3f028c3c48326dd04a60a28128933b15444ce401d805200725fcc6bf17f1455630d971ca22313248ff503d80c65d9275ac4d12e95303617696f89817005cb834c098a6e51a2600c1451d69007600a801c97f31a74a414bef87b258c25f1c2eb2c192f5602991868dfb095437e4bc580ba065438a420980a600c49a2820907a20cf25d9c68929152e7e25186170c8a0fecac04b898aba16b256fc117022a51e2465c61d094e0f5422b41d9854e089a0b5c3bf0a8a4f0a090c1d9181604845f7816b17663034b66950b03b2302c0908bef2fa23034465812117de167c0ec91db1815232e0b58bb30242232c5f7438b87164552516d4ed0d8d234625f92ce919f0ab4245865e8a4315cca5344ab8b724be4a95945c83b35f242558c01181a1a94290816b176604845f7857503b2233c60486490c5e57b488888190abe1eec5ea894d1459233e09095712f8912ae09097c5095655c460444ab89562b7a465c1b514591c662ba93f28dbf)))) (q (q (ReplayFast.packedGroup 6 0x162037c6a910ce21044df857326a6208202cc0a3035e008c15d84af00b2210443680b30ae62084037883109a2096a059c69d137d016625780a3035e008c15d854b00b2264cbce88050f76167c02c80230146264c03780b311f1016601182bb095e028c0d7806900ca016408f869d137e15cc03784e91145047e15d854b035e2434037859f25ae043c472406f81de01a403380650ae6075c4a286bb257e0e44a2f405980460aec257854b014606bc3519119137e1ff440187fb100a1e543a1875d0f76168c24580b3126e0b841b1806f00b2047c0cc938880df01a40318563135210641dc898680b3140441184670ae601a403280590b0213443a88535013e1adc03780d1098e278a059c0230ae601a403280b306ca5774274c4d1042a14d2059c023057615cc05980b105f60e0c257854b014601a40338063233e189427495dd13aa512c0b99557124e085c4908e711d9913a601182bb095e152c8cf862522321fec3ae8573016602c417d83830d46028c03182e1060626d48758e730ac605cc4ea44af81de028c2748395095d1b2610b9470895f263c433801f0026046401088dd021e12ba274c0ef0146019c032806309d2242418d839300423b6a274c93313f202cc05882fb06ca0e0c8654247931e0aec433854713f202d405885630b22268c2ba90e68147008c00f80130146075c08c832f1f2a219c42088311812091c4364021802600843ec820086c70b8410983630601096e03480650a6a4d4c35b88350dea2152123c06900ca4fa426888350dea464442a857328a1028e01180b5003e004c0eb81190306091c4db80a3285a1b5a051c183002602d44db80a300ce008412d84a92c421b5c04e82072ed65c8212dc0b50166028c03380630026008425d9321059e1bca123c013003e0464011821505f6091c12d87d90306019c031860501de019c03282770dae1a1490384e884b703bc009801f023202cc0518021059e080436484af073603bc1b6825a848f03bc0c183850146019403180130042588410382471112027430c86d71c3238bc70091eb1c41091ea3680ee804703bc01184b328da008c033806300260084123832f04025d8a257c06700c620ac2578e8504563a1a257c22d04623dd2123c0ef00ce019400f8013038e58bc08c89990d0a19fc2748325071e12ba011c023048d096e1a88912848f019c03180210026080405980a3059e1812011c24701de096c033806500c61f6401186d70d0a19fc192838f0c09008e077825b0fb202d4034806700ca018c011801f002618842178871072a09dcba781190996023c2ad84f70afe0004b9d8f2128763d0a438c7d900ce018c30247d98026008494d942684b7091c03380630026008427487d90dae187c12d88a68fb302cc051806700c6004c01082cf04023b6a274c06700ca1a1433f832084b7019c03182752ec5091e2748909048e240407781c700ca018c3ec832f10623e547598efb0a6e156c89386c711f2096c47b47d990ee0d6444f424781de02cc051801300421a5c36b861f0c3a0b3c43b809d048e5d3c3ec8d9c9057019c0318f651d0608bc7b446c98166028c167806700ca018c00980211056080443886c91d5d23567ba8e87045a3da2438c8d5056621c2479c2ad037113a64da84e890c301a403386250c5e555c4ee44e980ca2ecc2aa855b10c2246c27488f31345246e00f80130b4e04647ca44e98a6e44642ad855500ca13a4479c1231fb113a640287250ffa1e542c9806900ca25f448d8eb71d7613a47e982fd11e53aee08f8fd7031a055275bc0ef00ca018c08381c71eb913a62c980ef00ca018c27481c71dd123ce0778ee511e60e4c853491b80d2019c03280631f7a41dc765907b023e050c274c47109d1218643088671d92200c3788eb701de071c034806500c6246c76880ee9d6f2ecc43380ef0ae6169c436944106b60e625d9ceb71766218476488030de23aec07785b51da3122c7b04ebb838e03ba75bc867176703bc0328063038e3aca5adc5612315266607780a300265d3ca1f9273013926164c2897d133223e24cdc067281e3de24ccc0ef00ce01940918fc3038e019c032806302463e9474d49878a7a4542257c06300d212cc20d84af0046004c4c692f726ed20f674d822b1d311eb61168fba859739bc797814b1e2903be010801301de019c03180a301660b2c379c2010c0915fe0338063060f405475c822d203103be07783072ed650fa183c0ef0c3648cc18340ef8166028c033806305a6181407793d6860f20f418380b10146019c03182bb039606d438540ef81de018c05180b500d20ccc194893b0d6a107420f95890de513a62bf87ad0ef249941f684c109d1259e04e817a92c7187c94544af80d2018c257493f8d3e24fa4acc627024124fe313934c91db14fc8f148bb81362d6a41dc61f2499202ea31838c8de70f5425d45e98a761bca077c30727c620ec18380b100d20194031801f002603bc26d81191d123d7475b91cb0b4e15542f488dd1346043c7a78f850a1a3e222f4c06500c6004c00f84db02323a242aa8f5d0b4e17a41aa806509b6019c44f88b5176644743fe8795069e592c96e89128bd301940318013003e136c08c8e890aaa14dc03491190ffa1e541aa88b522a20ee420d40ef90760c1c476830700ca018ca0e80ef1d6615442ad81d681df) (ReplayFast.packedGroup 6 0x16d47de85b08beb5a5c2da85af080617d2866c02f2199263e30f898ea1d702dc873c0a5059d4336016801b233a187c866509da13a088a86fc29b01ca0b3a86ed6d91805435605380bb09753e967d285e09f7b10142fa43e38b8a0f8c7de5021843e193a79ec5552d310f8630b83e08187408406186972a1a177434686871e7914be264854f0a5d433eac0866ca19b543443389010bb9302e0168c0aa18b2dac1ac8c06a16b088cb37960ea14f2eac851c34f172d427614d827ca0f74d140c15077993e14fc650504dae562eaa333d3410ccd40a63479028a04354342f285df1f0f0f8c4804ee79dce3e1c0a69020a0531a1c81440e3a8065434236946d01c63bf2814c32120520c7a18bc29b062d40a68519710a00b459c07d4ee99dd2508c6b24fe7869e0d545cd4fe586aa57827eed16709a93f5e552854515153f561e5887699a32dac1a98cd09fa706f40b393aa9fa31344bdc48e5837a23927e4c35117fd1bde05286f69f871a6426586929f770f6c7dd84209f7b1a643a889069f77011c27d4fa5840a106a7d1c4a3096e02f27cbd2ef10253e561a78b949f130ddc1bc80bc9f0b035c0bf4f798b22069c2b7458185d216027bac27d2eca09fa7b4c23d085d3d86bb591b29e9f4ae44c296009e8745c427c495baa1a1864256953712b639c279ec99b09f93cee79d8a230a862f3279dc53b0a92289279cd3851e6314ec2a18a949e43108c9664f1b86a6333278bc3cb006107263ec81c90179044e2ba81129df70f6c96946ed82661bb2777c5832b413ba62a1853b15153b965ff8ed786a23322768c6b9053a0a7cb714ecd86a22fea2c0c58106913aee1748ebb06913b2e2c285692a1252a421695629d7740741924eb7843a5d2275ad50d0d32528446483db079626144444eb3822a00c2009c11500253abe68a89c31a35303660697129d5b0dd405e4e9f8aea14fc9ba44d389a624ca743cf052e765c948f290bc91e7071c34e80a30b6a0d6c24588f323b139ee0e393e89cf318649134e73899239ca73bc3b91ceb153c9404e73a066153c8994e71895a16d26e8c1c7238a4b9ca01931f035a0694a54959502fe013497a4c35865e25f2604c09b02fd1bbe09186ee93f307c44fc42478c52091a4bec1c7115e25f44a040a3814651025ead00d01252ece11d96e095bf1efc3d796e093f30ee49ab49f5833a04f22f5c5eb13ea40440a58fa293eb17ac756443593ea27e421a84331e7127e686684391e75007e00f8e79086610e473b49f59e7a437421b90ce93c74bd42da49dd865e4712467c8cf286126fe13e8281136f035c16949b5a28653aa4d8c88b205126b63108246839307242da401380263f223dcc0130f711c76009871c8ddb004c37649a980263c6a2fcc0130bf1268e0098e9e9337004c5ea499980265b324c9c0131f2d263e0099568930f004c6e8498580262b7a071c01301c525f6009931292b7004c78b4209802608224a2c0131fc924ee0098f30926f004ca3c493380265722493c01322d51cb6009872c922f004c48b49218026474a48dc0132099244e0099506921b004cadf490980265572483c0131869240600992d091fb004cb7548f9802653d247bc0132a050cf6009833c91cb004ca0d48dd8026256a45ac01323c1229e00997429147004cb9e489f80263ad2449c0132139222600997309107004c86f4877802659120b8c01302e112e600984b890e3004cb6e449d80261272436c0132c81219e009890690c3004c916485580264cfa163c013058d211e00992a29083004c96348358026488a418c013227920ae00992689047004c91b4821802645a205ec01301791f6600991248063004c01847518026445a379c0132235168ea1f813e8b03407418f457f836a594228cd12704ad0f161e2865886230c447c944e98cee5172263c621249912be17987f2888b0efc0b586710ce64c9c2e94363900626b41cd42bbab9a52520ebc54903ad096e310809b0501091e37893e70cb508561a8812083af5734a87411f8916220a080c8fd2bad03be34895d6816b05b41a540b3aa565582034c0130f0e4b7412185f880cf0e4c325406581c252aa031c21d2ab1008e07b81388043040409c401f9dde39d2009c0b30046155c059802301de019c032811f064e004c423885d2706007c01085091f8d00860778023023e0c9c00980b310ba4e0c05a80672121007e03480672109004e05a80ef0046047c19380b3003e004c8ba86b1004204644c281d7116a5024087899a8043008c05a80ef22ea1a24059802100ce0194031801309ee49340e385b50c0a15fc44080011cf63c820ebc0b501de02cc0328063003e004c26d853d0232071c748411f816a44dc01140b59276008a059c02322f2075a058c57329dd028e2b9894080b30b8c3f9402380b2008c10a89b103ad01be1178fc680b3008c051805900de02c407781af05764d4c2b9816d2af223e448480b3121902c601181d680df008c0eb806f00b2028c0d78023057627e435189932d4e26fa037c059014606bc01182bb00de047c4c7854701624d4c35482bb0ae6167c95e816d0f660d6c88f83490db62374342868f10c20d644fa943f112502c615d80ef016a02c42b185911346091c2ba83950a31047e01182bb014606bc02c806f2262152c40287bb04b6047c0eb425b835e111415d411fa6a6)) (q (ReplayFast.packedGroup 6 0x555a8c8d19119dd0a8635186c10ffa1f0495989a50541540e35186c10ffa1f0435f83312a0554261e99430aa0743a42a889b11fb2048c67e94df934a2eaa478d62111e152d608b81151201004e993899907b225c40ff8012a65f5a4cba0822521d25a44829907d08265d5298ec21717614776a1888931fbd3b9e1ac8a0e91e33b9ca84931d23ba23c45148bd10d461b043fd879f0eba52d45ef932f2ab22faa997c6a30d8220143dd932f129952d65149503097e048c28885732b52209a997d6a729bd4c7680694b4a3bb0d54a844ee7a96a542498e83551dce556435186c10ffa1f54a87955d069e4cbc8ee93ccaabb288c15d8a20a79b2f3c15d8bbea3bb1a8c0da96a723b94cbe5ca82bb17254c7677386a30d821ff43e093b307725282853c10725d53b9ea8486a30d821fec3ae87fd2aba0d5477390a7027e4cba853c6c110061afc30d931d2f6a50fcbb593cd10390a8635186c10ffa3b9c3ea86bf0ac60a8451182bb2956543c5104ee7a14e2f32150c6bf0662112c77393311f560a84943532fa9ea1b7c9978aceaabb4034a5555098d461b043fe87c12a9e5424aae919119de557435186c11a363214a50895792ae1fec88f87fd0faa49a41e583db1a2621b4996555d8d461b043fe87c12a9e1f542dd88c5276607c41dc87292aae55662aa931da63a50faaabd3b3077216ec35194a124922eb45d3816b1751553eacc88c52a6f07e40fb8ad0aa13186c351950914d24a2c95955098c361b043fe87d50f2a1f04462950f251607e45d58ba72f1a2ea2959d50919f9233e46788ba986730bc61993bd0c4e4acc40182390de2228413e5371a6e254c4608552385c22e428c8c6a30d821ff43ea87950ea629a426d8baf05b2043c17c9191190a07c4aed83b926a613447e893bb02da575c33b8729162a54bcb1d551d8c4e538aa8bc6a30d821ff43e094a107720d549d99494aa1f58242dd951d2a1707c41dc8728a14f1f54b0485bb2a3a57340f883b9177a1ca409f90a6a04704f49988fab2045259e09e93311f5602940ce8966aa1333bc45b8bae9dcf112c09e8fab033a3b9aa83c72916f9540e51486df17353b4614d8ed080d33c7c03444458a8a111224dc0d109351bf6342950a8b171a94be640c7817e1bf2001c0c7000514be297858a81fb13cc07e40638b9a018a168c29d05a123de05488f6823b017408e415d884605727d3c04b1f4d4ce614593389147592445146e780fe1b9a0edc28f03b5240eb2489029213592448448f7815e23da2bfc1230afe2f924d8cfab136115fe5de857f17b953d61a78a1ca96b52ac8bf4ae986b22ba2a55c13f15fd1ca612d8729282552565ff8b8517f650145d75359a6b20482a44cbc7174e2df4a028bcaa8f351e458b835318fd51e61ab834f160551c630e85de993f327c29d854914a1327e5278543193d1c263848600a8c70ea4a2fc05507c951568ef8247100551460f89608a70f050c7fa4933a70e1344499517b8a6e16d46b6428782460a1c8bd544b9ad2048c54754438c5256f2757d4891d5d50ee5eb8351194950de1a98359174150d60e395c52e9d50b634980fb2969509e2cd8ad506a62e522cdc3590b353f967f296052bc1508e430834694df29bc1aa8a2ea843156c61a541d8ab64f5c225541badee30b288dc09322364782a0ac093124d503e1aa8bf1145e06d4290859ea78f4f1caa78bb4a78f0d3c9e34fe794d20d545144c859fce3214a04c351175d0f2631493e0876f172c1fb83c909ae0eda9c2c5552709501631491209fa702947e954019e6e5a74b4f53f594ea150c69853e782422ec4b528c06a7c729bc2258d0293cf279c95b89c8a6e34dc409042d584e60b529ebc13b1f56133c27c53a3827a3e4c0ce8398a7131544be5538589a2160cac94b87970e35ac2a48a9ea5a74b4c2a2854b14754cfeb4f8f3705524cfa9c1c5450a762f729bbcbe50a8628ba8b1c6291bb93af675e860122c607941a3535787fa25c42e295231e6d4cfe23e864e8fb70f2c43687daa64f0f64b48416982d200c298bcbeb262715145e84c8786a20d54643416f82de4c4c2b686911e694c4e0b7856ea5eb0b1c133974ca5df56a42b652d78d0a4e8a75ecebd0c020794ba652d3947e152462252d186b20d4c5cd4d899b12152455f52c799e2152453552bf9b1215146e45217a42e2f4a623cc5d0a8a311a7ebd7791fad4af60498afe9ebf3d7c98b527ba4f60d4c951c351159949ee573835916f149a635b83fd0aa2132493d88c8a4cb22dc5e551db9fa21344aa995b4989b318c2a28c4c924f45ac5cd835315b50e0e05380a50152070c1c1892695ff2bfc8ed940515a148deaaf93caa467191c300522d9956150c5295227877e33a279bc6b71e6d39ce2c18e72a44744c45ce5207ac6a184c8f5c5731e4147a619792e6a3c72e2c1a88c22a3c32b848e9c3531741162e2c58e72a3971a7436e51b395f20d4c611519386c2270a8c8c2f7232545c619780e2a2d70d441ac8b08a2d3071c049509da6fa42721f1c04f00a6060a1e8c3d107c5459e2fc8568a27b0ba49965133811e557c7774b9d95ba0d4c0498b9ca2630d641a8809316154496a218d770a962a4288dc35906a2024c5875119899a11e488bd19b0b6a12d440446c58d8a1ff43ca87531f7b545c17c45f5ad2e17d42078fbc81fb03f4aa14fbdad2e) (q (ReplayFast.packedGroup 6 0x10623aac5bb0ba657ac374432d86ca53120c9c4cb2e0a51ea009c0131a26004c0c9854910fa0cb4009812106aa064c29b84c909ee0ee400992692bf634749df8d14865b064c2a1801329063402009c32d00262c8a196c1930a92150c009832d0eaa004cb5847558326004c2a18549065a1d54afd88f48eab064c00985430a92152c196875512ae39d41dc83552836486c5c749578a8623d61aa8b8091230ee408384fe8eab316c6279269294226bc62e432d9852309c93494a118e20ee41ec95e51859004e0098754856b0ad45c340138326152419680132d010cb6196875580260a8658b82a0865b0cb4afd81930026150c3aa835506ae2b5a3aac32d0326150c00995fb050d0cb6351832d0d861fec88f87fd0f821d544488e7507724ecc1aa8bff24d254c431b8bf69123064c29b854312ae0cb23aac01325790cb60c9854b0a86004c3aa86a30d861ff43e082871cea0ee49d9917e850f2eac1ac8b1880271a8c0c98537050e1b0c3fd911f065a004c47a8f3b14662244a9885730c4a18dca9c8a2a91eb0d5414348b99446151451340138d461b0c3fd911f06aa20bc45c8a29002628bc8c98a32917314dc47a432d83260a1c1a7832d0a9222e46188355172930c61aa93bb1e7522e62a585490aff0d545e7432d8326150c14385370afe0cb4afd8c3106aa22e2618c3d91c56411c08b868d067a07f4bca432dabf60cb22bfc1930a861a8c14386c30ffa1f0429b857f186240344ab8e7524d20ee41aa93b317fe53dc7918b9a9863064c143857f0a861a8c36187fb223e1ff43ea87c10a6e255c73a911124d20ee41e5801d06aa4ecc4368bff265a2fda4abc6a306aa2f7c47ac95f2bc915fe2a586a30d861ff43e08537065a132427b83b906aa4ecc5f5432d86aa595a143c2871f220a1c0c986bf065a298c22985452776299a196c287143e0b643518193065a258c2bf8a68865b299c29f8a652bf65284afe8a68850f064c2a488f52e02064c2a585430d7e0cb43518c3112ae403436188030f960a1a618c8f51cee1a8c618900d0d8615fc3fd911f191939de16c9522991b3abc68b4c3191ea064c2a58c8c91eb064c2a486a30d7e23d45d484530d86200c3e594e719de1a5c9ab943f258e5b4c67a48f58326152c2a186bf065a1a8c34c88f50d86200c3e58957287e0a1eafd8721050e5b4c67f4957abf633ea47ac6a311ea1a8c5d694e71a1123d647a82d9175e2eac73b95e491eb1b0c2bf8cfd1cea255c68d457f8d861ff42dd95e50fe60ee42bf4193832630c40c988f51a27520c53648f5832604841aa819311ea55da619c359024123d60c988f5299e345247ac1930d461b0409087fd0ea60b640fc82f92b1e041c08783b925d633ca0c9c19311ea2c8e51b8355143523d647a819315d3597c5748b7a91eb2c8c47a819318660d5447a4b23a9fe23d40c98b2306aa30ce5c582b721a22e3a591c8f503264034b7b86c70ffa1f543e085bb1362098c9d98b7f03e20ee4ae6950691eb064c5bd88f5164630b430f86c70ffa258c613810f20861b140f89439186523d60c988f50d7e0cc45918c2d00262dec61386c7021e1ff482186c503e24cba591cb7b136316ec0fc82628dbf17149e442878ab657ec9eb93e28327064c14389b10dbd2c5e1ab97a4936350141aa8a3291e32a9c2478a7c8dbf064c68982a1940a0d6450f4287832623c4537419391e21afc1988b17050e064c16697a883272c5c143940513620a8435186c110061bc43e582b72da6196c31283550d461b043fd879f0eba447c9f3935717b62fa436f8123174a064c1f392d71d790a1e4789575162e0a8447886a30d821fec3cf875d223e0d549b88c110b8a224489085730c4a0a1c9ab8be4850f0d8436f8123050e2e8417f83e7041a55ca58bcb23136223c435f83311a260b34b6a8b1715a20acc8564b1786b22c5c45b8aff27762c62689d4cf0541019645d806504b52c8e1508697284a4af24d8c8f10d7e0cc44d88b231a260adc8c882cd0ab642aa8c8c6a30d820a844d88d1306aa200c3e596d30ff6447c39093e69a2726c415088f10d461b043fd911f06aa55d43909370936323c415089b10d461b0440187cb2da6344c5d8872115a2573c5dc4d1385421afc1988b2306b2344cafd941d1631344e4b182a0936326c45da4b238542258c95e49b186b2258c59145a9981616a2150c8f11a260a841aa949485431a8c36087fd0f82231468988f10faa07dc1aa82a113625014a55950f0d4623c45ed82bb291126c636087fd0faa2b844d88bd685431a8c36082a10ffa1f047f3d3b30e9b0ee43a64d13854223c435186c110061f2c3fe87c11fce345cb698d13279a29a4aa7919125654f3653486bf066249a4a0e8cfc9fcf1a8c36087fd0f82540c15086a30d821ff43e093b3077223140f885bb0faa1afc198954f0e5207e45d395cd17525284a0e8baa8aff12f482342a191e20a842bf86a30d821ff43ea8355257a29bc7f38a272a1e5b042478a208aff0a8435f88f10d460cc41aa92bd0afe503ca0296c1292a1b043fe87d52a1e4f342478bcaa81f1a8c36087fd0faa491ca8d89b18576543c5e3457f86aa1a8c36088050f76545c4d8940f2d82122ca84857f1fb1503ea0793c685431a8c36087fd0f820a84a81ca69134a287a150d5030d461b043fe87c12a9e1f5415091912a1e) (ReplayFast.packedGroup 6 0x2d3a6b9c6172cc65034b489741288a42d4347868726f20e5419296690305344ea8182ad11d6543c7578b9d1a2635cc89294172699543e35d86172cc65034b489741288a42d43479379072a0c940c181332a85540e8ec80932c42305e60b8b9d81262e72a7ccd850cb650eaa4ac68d2b5519be30b866f2a1a3e8aa0bcd850c5e189ca0b54458c2e598cba090b5213d24feb55893f1b115076b4f941d27224a4489c53f586a20d6450151efa3de04829d5d4f902414d2e0e393aa973b3d7cb598b9ca437540c09051e3885e4b32898c2eb2b950ffe26980310d220ffc29a4e959ee63e041188e94a1ef51349c089712e2a427a818cfeb25bd40a640186f1173b024c5ce911a9e2b0db4b8a4c47a052177a610c36d0735306678a83532061305e6b9869f224a1afc5a18f5f0c5e4662484d3f5243614ec53b48eb91d6258ca8d48efa88a5a2a475d0f7226258844848c2123c6546c30f8013070a302c7c1950f2f2a0ee44758c4d2872075462348eb8d8e1ff440188050f2a1bc43dd934b06a230644758c17183623bca4a534b96fa4d2c5c14909aa3644c4484551ba1ee44c4049927aa2631a5ca1296210026071c87b91312a360d640908931171d546e57b893115f944c65c5835915f12e765ce835106b247448988b0d2a3a2c025cec12129aa542ca8e8b9ca91304844988f5ea1ef522487b951b2a46258c04995fb18930d446245523aa3643dcb10948912c61a8c36088030de20d64049911b06a22c345808b072d162c4aa8dc0132a0e43daa87c61f0b92240404b975ca1ef533ca4483592a1e522487b801306a23d7c3a38b0ca1ef543cb1090f72911543e00994ff012553e61ac91eca98b1a8c36088030f9653147af5489a99e53e4a8794892bf6595aa44d62129f20484a448bc7267a2f0ca8bc3d92d2d5226b1094f92a1e048488d933d07b25a5ca4496af15b9543e00995078d7e5082a7cd4cf29f124260098c0b1f0605b4747979507ba0f344338069121221b412181ad06de5162a7cd6210d46541c049812129f21b0c401911b1ebe1bc4ae7968b15b1541eb109506aa172b4c1a98b92aa0f004c09094ff1ebe1d1c8f0550397ae24c45ed54ff838e16a2855c32f215553e65698bc72b9e2f2aa79c121271a200c7af8b9d0f962c8aa6ad78715b14d2e99d8b8f0d824d2cb4554c5964644c23a3c6bf0c520cbc3a354ab8c3e50e2a4ad06f186152265f8933d17d94796197976291f31adc47c49bf8a8a479210dd37d043626faa0ed33f2d31506e99e8afca82f1524562540fa6fa5a1a2b6d35d071e0d1a010c021203a0a4405c842f0ad9501605296bca51b0ea494653ed893a117a9f3c54516754f8e0f48901015a088a4d4c90113514f269e48692a79b0acc8254027804e00a42e753c983de1d42864d241247609fa83cc04b2276432276ec56320a13b3e13591d89a5740e4767822b1db9317e83c8d2b20f2317a56fcadf11894a368a1928ca70f15c406a5383a9320e6a16ac04f05a94dc62a5971a92af186c4ab53579aea123c69b522d8de21eec61851db8a92294a62fc2b3164931268ed922c987b31946248c5f088a30f299ecec92b4e5b4a0cecf93027a067496152c596a24b1299bc2bd072a4cbe3ec85b4a54f1e4c3ae8304a3b7152c29f8a50a02b3e8c9604b47aa6628342a18b469d8f40547dc81471d8d4666159934c9a23105c20e84771a21366e6cd8543155141de35b83fd23b5116e6338ab5024636920b8c17108b53d56aa6961502fd2d465a8922a9d4b3d547524f678772411a6c0cd810a8e370278fcf771ecd115e40d91992921106620c84569e2b41dc29d854519553c3635182ba8aef3f8c2bb937486bb0d74b8192a69d6318642548e8587a6117a384d44d0e1117de75880bc87030d1cba68380803f3a1400f81430bed28065c38a00889f113c3114e6f9e2a050c7374d9395862b1c3148aca91ff3c3447f8e949487222cae1947a94833c7c2fc856a895728f451d8a43147229042558a3e934308f44d04d859b2653e46c24d1181be12ea1aeccc11a220d7463152c7814e02a43284d939b2653546c752b3ad3658e41af836118310ad617782b508a549b62ec930d077e354a912c5732a49486e2a493f4a3cb152455751638c4e458a8e4d70f0ad542e6b838aca9b233644563489f9fa2469c44f4f9d9dd640940a38fd89f1f31c43614f5ba172422c1159062966709645994f0f87fe4b5a782cf9d270e3c12786d5f5029a051c7ad44d3a9e6134c0184e859e1e3c347c74e839d0608ac742510b95862b1c8858aca91ff23fc75551a7885a02f28c9c29d059d41c687290d308723d02817d02f1e0a051c7fa503ba3ca4cf41cd495392a6505c762822f2095254e838895320751dbe133876ea07f40fc462519188f616ba385c70b000200f2899c8b504f542f688990bd0cae442286dc50d21b5448631486271b5d439e05d91c8a1570e741cc931f053a439a79dd7a329c53af62dc84ec9d5f155489943a78996064c1d3856e9cef4cdc49b89069a271a7c34e92be991b0f4c9754c7d9176275ca188fdf03be554c48b4c5dad62309a627c67709d523060b68e8e89d313a44604c31891e538cb2889c10cbe3f8c145818d234d30b62dd95e52a162312591c5c10c6e48924d7c35118f9255e93682c727da02f243ed383179a14fc5e7441988fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1340b580211782477c40186f11bfa1d1c5f588f30c363f048aa92410dae51342c447478042071c3a38bfb15e324c4090416b804205ac5e049d5996e5a2c661416b82d601340108beb13aa00848ef88030de2403447949d5804205ac5f5804d23be20143dd88030de24c5c4ea8bfb091e2704b1185730aea2fdc83b8bde93ab477c3fd911f0d7e0b147e0893306b64a94a2091d70ae627545ef48f397f6225eb4581208e8f22bc0e3861b09664b0c2d894dd10624b020b5c04d004205ac0e386bf2e2d05ae5fd87470241013644b8af3112e05ac578804d11e60d641a88b1306da4c94abc816523b20a646244af1912e2bc4579c0931ebd2bc644b8ae502d623cc0e38af10f821f9c2ad962f22e6304424596b695e35bb456cc8c5024123ce4798ad906b22cd256cc8f32c2e0d645a283bf0bb21f1c3cd8ad90a922862479cbdb15ca2f2c1df93a10f8e1e6c4798ad9877e551415d48f38a9228ca44bc16b112e23cc569c1f915e2477a337c7c103f24ed42ec81070cdd23ce44b804d02d62b5456988f315b227fc2a58dfd159e04848ef87fd0f821fec88f87d50d3a4ecc1dc94a115ae475c2ba833922ae10cc95448f3838e156cb1788f315c1225e0b5889706b2477c3fe87c103f223149da85d9167e0efc7a64897912e2b568ef87fd0f823b0409048978d3a2b4c56a82bb0a9227fa0b5c04d004205ac0108dfd25a105ae56d8dfd22d501360108af302d6225c02696ed16360d6499d88e096372bf457286a30d862bc657887fc809b0084579816b009a1a745af889695e34ed458d958e809b00840268af302d6225c8ef87fb0f3e447c34e8af1165249ec9348b3d06a249245018b050cee5eaa59ecad729da2b3a594c04d15e605ac9348b28965b07e45704b2989963f4c0b691c895e3477c3fe87530f82144c56c8af10bb254ec58dc3b9214d225eb788897167a2cb244bd1df10061bc4689958d16524b441ac8bd517f505ae579802102d65bc46b988972506111458d4d7396ba2cd42228b4482d70084579869d282a2d7c0b54b2985663d420b5c02123be1ff43e0869d0d7e0cbc0b58b2915a6281c0fc810f276905ae0b58ad503f2414a0b5c16b077e144c2ec4d1395b6024c8b544e9877e13a2579d50700422bcc35f96f11ae60cbc4be8d13112e15549d083bf1a8649945424d7394322bf459a8b450a923c32689c7c510062fe6361835926752d7e1ac88e095e72bcc0264b5987fa1554bdf4b3d86b22f02579c1c70d7e0cbc1cc839d12fa0d6c29b844d233e15cc31294a90966437ca0f409d877e1762026c02115e6013463891df10061f2c010809d16b22cf4470c8e102412d668ef87fd0f8207e49d888c521692cf656e8b3d159902768ef88030f962d641ac8b5f012602725accbf7170a2cf6591812095e75bc4b7693b12189013635f9421009919be1dc8fec813b2bcc37a8b08809b013463880210cde4d5404e8b550bb24c3490b92bf23be1ff41ac93b509c62cf25aac51303ee07e47014933865e0e5a475c16d298e1b5c2b9868529e11f860ec839a8cdf0134049927b29e60d64a6291ec8beb089c15383968b1338f471f8375845a3822026c6bf065e22bc0e38fd325ce471414e931f20164fa40b6952f28b2013443642b583f2048204ed31706b24f9c5aa4021813a52ac04e951700410a469cd84cb120d008604e93912d2e008435f969311d60b3419990ad052214dca0e82b485231afc19986b90b8a43a42029749043a19ba10dc89322cd0276a67809d00424af20d4c1332efd027601088eb0d7e06a41ec855b1c5657ec8238117022a0ccc344868d0d224f6cbca915d04360a44bcc91b52de602747aa42918fc20a442d7421b803a2d64ba6834d06ee05cc99741a9a99e008457f9621035214dc01088eb0d7e00741ba86bb06662d641bc821a86eb127c5c3845305de5a8c79c421b86ee1f642da85ad0b1221020d4d621004223ac34b86bf1a262fe430f83752f2a1a3c34385c904360ccc49981a9213e5c4c09885f486eb2fe468980210d7e588447583dd273a4e0448093810d0e187c34b83331266086c87b909f02620dd210dc21b21392fe65fc8d13804223ac34b942505d2570436387fb223e1ff43ea96cb265a3f9260bd1910b692fe60108afe973b0d3c5d34933866652520d4d09d0d76525484f81a90beb5c541bad1f704f9008647583750b8a5a5c9c886b907b24e042fa80930042082c898866fa73a0f3434b8871285a219a010c3cd07b21ae42e28697273a21c4a1688671266008410e83248beb1ae4b4981c70be90dd633789630cde0f64a50932711d62fe41b9836d06ea312460b8b9c9893071c4578c198ab64cba5fcc66f07b24c9c5fc937f127e17825fcd1d9012619bc1ec94a117f2305e624965697f319bc8ec9327173924fe34694b509f919bea6788eb127e0dcc1b683750cde0ab41c783931ffa30641678c1701ca1afc8bd8bf89833185ca0696912e82311c9bc886701ee060a337c8eb127e0dd41b683730cde305c6898c191739344e475836d06ea0dcc1ad88af0fb252a42b994411ebd305e60b88af0fb248f249fd50311d61afc6898d73127e35b45ce493f855a1afc0e38dfd17f2280449f849e97f32fe436088030de21ff43ca8f5f29f23abc32d948921a218bc85ac35916c93abea1b8eaf142a21cc5704eafa86e) (ReplayFast.packedGroup 6 0x30c21e2c88b026e0bc41a442bba4425d12109d21128e605f2094c5d10252083e34c943f11e504a632a86bf12f60b14008893303e20d6c4c38129078a1412094c5d10d3a477c89194410ffa1fec23a87c10ea61d744628121187a0b64b3a953b276244ac2ec8fc50606084c107804101d616f432087df0e3e1b94094898b057625d24c3c6bf12f60b144ee497b8ba223ce101801091db318c626853f24ce3162475c4232b652076310881d100523a6310881d858a207431284a92581238e8ef87fd0f82269456748a7a3be1ff43e08359024216ec46291e1113f1a7431497768edb0cbc77e4769a256098c351854b14911d362ba89c08e6b44ac13186a318991c66986960d0f7d1c3e0f8933b26b119be89481208c8707c49ac463b877e13aa2bbc6f11ea114be5a383592cad14863fe88030faa1bc48df450597ea2f6c2228bca89bf541428291ba898b526c4ff44a5a3a25352239c0cf2269019e14e8066887b1a9c38c43c18ae65c9a1ddc2eb130d04361e58fa6809b129436b4043a7622d92008c04300420f0421e804d08e600444bd8d471aba07e42dd8f1d27624924131810d1a86355c35185371e9e310a008c011021b07e41a891ef198216ec131854b14bd00460fc80110b762314131912b0f9214dc33a875b05f2041c95c401197aa07e49d88dcf1bee27cc4f789f1091e46341dd8ac50d8e098ca468109021a200c33885bd0b7e0abc37891570022538c3b4864288e73b5c6a78dc317aa379c55c854b0d8e20143dd84c4809b10f41e08043009a0f161e281f908e6351c69d8d5d0a8a44a2239c1f908b616ec131912b0d4637f4626445b9b9e11146c7404d878210f4021804d070a00846a789cf13a2378c6e18d830a8a1b1c3fe8803100a0d443ca86f10f76332422d8de729c63d444e09651186218b431582b9031a4f4cbbd445b8042274c30d8fc122aa53741218241012e2ae49e98da9113e229a21ec43d009a010c239845b078207e41a891ef14be16ec8c68263020e40cc2a18cb4887b10f422d83c1008632740fc835119520efc0d88a2d0bb21ff429b87c90d8645cc3ad867509160be426f810723e9116e02183c100423b5c21ec04d0086071c21e845b0a5e09dc274c16d02fd116e21e81c7201510f635f863a878b32741a88cc1088a32a21e0c043004210f41e283c108b6477c3fe87c115a613a226dc9a51975116e900845b23be200c378835113a9116e1a88c9487830f1421e804300420f04569845a877714dc1dd854b15763d3c93444c5ad9e529c2b98feb138214dc96f445ba3be1fec88f838508b6352c2628d4888b7477c40287bb0ff6447c26d845b098b1484b1a445b866a477c40287bb0ff61e7c3ae911f0d3a36fc4e489c7156a19bc2a5944121c63a4c2bb859f22ae0a5c6ec97bb03661cd438a877f0ece0dac17d82d924d2369422d9161060a145426283ee89b7377c6de8ab30a9614844e043c1887a0f148ef87fd0f82010c3b6874d023b1a74a7391df0ffa1f040d884db0ff6447c40186f10d3a2a3c08e898b13124d5c0fc92490a963d447df94e322ae17649da85bd0b7e0a2c15c857907820424387476da3be1fec88f87fd0f2a00847eb876d1a9629ec6a48d352c6a576c2b996fa8edb3f5c8ef88050f761fec88f88030de21ff43ea87950d3a1db447488e3138618a4b55968b2c6a4b2c32c828913562a940cc848d092621cc6e948e39fae36fc33788e30b3d23a66ef8dbd2ca2238e0d785a88edb35c46bf968b1af919be2b993532da10f1621e91df0ffa010c0268021038e0f1423983510cde1db2239c6bf08e650821e2d1df0ffa1f0402194ff11c623a40d883c491d30d440fc88c51945238ea7f81c7087a010c01083510edb33144988cc28bef22bc76585f68e9b07e446293b514fe043c69b463ba3b242ec8e2452f8dae0a04342834d068e05dc1c797711c7113a61e291df0ffa1a740d8835129ce328a26dc9a51ae910f60269155248210f47e082c5289a181221ec04d0c3623aa1e2c35103f2231464c41b18f8213a2021c043009a00845ff88e71796238c1e28bf5088a2f6c519854b0d8e1ff440188050f821e1437887bb201a30442478f512ca22704a7182af057206c42b98fe30eda1c0c09088c5249e3c8421e43c5808600845ff8bcb11d201340908a33078a075c5ed84db0d422fa42a7852f12fa4cdc624837323b1136e3a695e488e74a2c1b68ecf26490f1699d83c52bca0efc5ed43c594661afc99d8b8f065e57941dc8e7517d23fb42ad8fab08950eee6cd853f0a962a720b5cf350b2104766e58d59088a362a021c16b009a093c8ef87fd10061f043ea86f116522cf409093b3118a010c58d84db023a2f1c31483c526c504768ef87fd0f824ecc462804307721f5495b85bb100a1eec3fd879f223e200c378869d11e60eec5f894a103e6594c5f28a2f0aee4f842ba88ed0c6e18ecbdd81b3023a11cc28a4b1ba3be1ff43e088c50ff6447c40186f10faa1a7458d88ab177e2f1c0f98fbf295a405c31489c32d56066432c83392ed12cf6594816b23be1ff43e08b3f167a3f9c0904b3f838e2ca45788bc6967b071c8ef87fd0f820484a05921a965301340b591df1652200a59ac32f07392ca659481209637502c58d968b179d2ca630d82c52aca207258dcbf1088a2f5a479c629237d1d1e162907282d7)) (q (ReplayFast.packedGroup 6 0x13cc32383330d32045c5f1880f040e348408b913901420432055d6030b7a174435f824d041e13dc26684c90d22045408b8699066625bc10e821f10ee451405080ab2e664f041bf424d822a045cb0185bd0d321744278824d0c8e2f8c42c89852d7600c242cc0291a25191e08a86991969093634c85bd022e045427886452c06174435f8cb5049919169378858849b0ccc32286470d321744689802f04f2093469580a52de6255c2e8880f2142414c85690cb2a6e5bb4128835f250934ae08b86992272203c690ceeb20a608c48564d1389e2344c2ad96469a27045c34c8985120d32d60088263a716098a124c0930491199e333841a993b05240a58eb891db23b4a824441877e521c0f8946d08da3f048aa848b0c4a08e404496e125ca1102287c3bf261d0fa62aa8940878f12fc35285750a724f8448d89e91026205440c87950f461eec985850f0b3e01043f683e9078d318e29c8575097e3e7a626ca1704762972403c5b90be514a629b8529034e14dc294880725a60d446fe8640900f14dc29481a7189a14dc29486a303e2318c3ad88070d85318e16c82f906a2041c9f48640989b0bec0218fd70eeb3bc400845298b0616ba291c5230a52450a373d22125590586373872f02c1003e38d87750a1a11c4007945a989348849c34c01827604f400b80a522711eb63d68c01186a08ac69585091d3530d676185091d31300681c8231045e3eba003c151000e052c7a54b43816e30d20a7ce911e8e2d0c600814f1d2d2d0e7a38e7f1d011eb65a185091f661eb474e4c3d8a1a3c0a61ac0a505a52fe67bf8ed902863f2a386c0bb0e192fde1d9956297473bb47458151028a3a82594c183165206025c6d7b1016e2d1a5afd6c31e0a05140a88eaa96af0794a4c827a96ab5ce41a44b4781c20b4a5a1cd2b20911ea61ef87a8967f156c9624b3da8ca285a4b7c68912dd1c4e2448712810b021430589ec8bc7178c3a8904693270f741e6899310cd2cb69d38ac68b8f0f6449f85dc83531a5c34685c70d7621c40d48030932704cc17689930445178e30f85c903fa178a3a8c68d29721d421bfd1b506fd2ca60cd97b0963715cc8ac42ed8d760bb2297c52f28612b4e1ec904684131a5c99384c9133a154495091430411115e36088030de2115a53cc4cb0d3257c4b0d49f38aea27562ce92b52a09274e7c3893e939315ccaa949c78c5e378a475c16d069a23ac3d849bfa61e5e4449549ab8c522b7a4cdcd0313ca34b24c5d4e319bd0ac615b82b115c126260fb8b2c930f3c4c7bb825f1ef925ee0fb81f913fd1c6631b871926562b7a176c2ed2dd125d62a8833c92df1a343488c0c92db5324a0c433d9e860cf2499c93315c60d4c5d1493386b22c4248dcf9727c1244e25f86ab0cf923b68e3941891c734841aa8c04917335841df8d94914f404c830489189964722445d3b3024121d634e956a90b30ba473b47dfa9ee04823b4d7b7289a5d2239ac2432cf11c3eb8a944d06390dfe1bf979889bf1f3440984de867b3f5419e45bd8086004a04cc099298514be04d932108b71c3c0bf432d881e43a208ec9bf2cf90426665835316c9010e02181092996010c084811d065a186489683d309fa05e4758432d823a010c084832d0d32071c466432d823a04240e385bd0ff6447c3fe804324ce1f0429787691ebe231445388e30fbe0cb4951411d80861a6408486bf0e6a146408e845a8fbf4404453885888b71afc39a80430d32042428c845a8ed304841ac8b57161a2d3457b94ed2ba91cd608482570212010cb01876927551c3e07c95428087042402186bf065e395489345bda3be1b1c36186a311d9098e13c899a8087010c13141298c32457a021c12901260d8c2de80431ebe446c45388e3065a49ea021c129012616f40e188750212186402190e70726246c254866a808704240de8129012621d435f89331042010c3229590808704a463886c10ffa1f04387804286c7024c9d542638252024c39a93ab2236098c1ad96771ebd098e09487352236024c9d586bf04c60d8c3fe91df17f247321b1c5d10f822d5446242638b761b1c13183630c525bb23b4cf5f1262446a39ac1090d7e04a40498619225a0cbc1cc839d263e06960d681a50ad5010e462812106b2010a387c0930ba203040fc94f28b7b1afc1e7cb4306b2069e45c85490a962f3a094c109025205c65c681c7013605fc0d38621115e244c2b389d723b20a8c0b84129821204a429b83ce825304a40e386bf027e42aa22dc1c7215504a60e38109095a5654094809b25860aac9604129838e042473885370d7e04fc08ec32f1ba1042600881f1021214dc22d811d025216f433886c30ffa4ed4448958e8b7b44ac34e86a30ed2318a094c6bf1869047622d8109025225d43ef801103e216f42dd811c8b7b52bc39a445b8e1e0042084c01103e21b1c3fe87c111164ed408385d907724bac0844279805e5392084c01103e204a413c86c70ffa222c9da87c1118a116c13185d90b7a16fc53f80410212043c4b7896d22b5116e00881f10d8e1ff43e088c5023b047422d488b802219be0f8866e84f3222c2e8801103e223cc36387fd276a041cba78279251625d635f80110ba223cc0e3832f2e8a09cc8e2488b802207c499d960902411f7e35f8d3314f119069b891db1941141640287bb10061bc43fe87852576) (q (ReplayFast.packedGroup 6 0x3cdc057804f03fe06a44c7404f815a3cdca86899321a6034c83e80252caa02bc10082cd2c7a013c0298533133a3e2c8788d852e9e138c874851d118e488a069c0ad004a5954057950d05da1aec42683210636263c4a282eb05a20f8a056d50d0159031e0c8874a815b1a5c05685c5015e0774a00802509aa0ff443395f7267e106a056c0af29264dcc05681dd13264df48d0937b018e177430f83972be62bfa063c0af292600949b980ad03ba59bc8d0937d26f61404ba981a90266013c0298f411dd6432c85690a121e23e2c9d280c70fea1c0c0a887ab21d248543fb90ec815f009406996912cc65a4c30b83dd07c202bcbb18c4702664f8a057c3e101a6598c2e496932d22009405786052cde0c5486740af855245e4778802101a65a4c05a96630d1a009434b831707f202b405789ed0ca618dc9ee43f981a6598cb4883dd120245e406996932cc61a3434b83170d1e0f84343813324320c921f0c02501a6598c2e49693044a1794bb142a981a60094b4991792cc61724154822523c90aa6069969107ba598c778802122f227f448086870d1a04cc15483f90b1a14d2154c0d32d225a4cb3183dd1de200848bc89fd120204ccac083e081a7543434b80d30d6e5a7cb4b93910b8a3cdc15483cd09a20036483800c81a73bc401091792df2009406986490781034e778802122f2034c01282cd2c7a14cc9ee915d29324c9449943c1a1863c2c118906a81a73bc4a86897127be302c4334025804a034c1ee913b0826101c8bc86972efa037419783330d761bb41cd91a92205034e0129179066610d4afd8ef127be034c8bc80210bc217243478025078220240c1839118de45a412543c181b603fe069821c81ef0e748c98398804b009421a8ef1004245e407b80ff0bc25a5c9ef85c92cde51bcb88839716d103fe07b9241004a10d4778802122f21044209977d01ba036c9ca915d073a16d462f90a9208a42645998f3281ef490401284351de200848bc8f3701ee44e4bbe801b0bc24f7cafd8047043a11ac05a82cd059e58f41c9974f053e10bc84f89e081ef03742354025886a5a44b31840707ba104c9f5913b004a240407b80ff250d009621a8617004a177a005c3c10016443a620c32b188131be1a389329883309486549e198825be44f04c418d3e40a43614c05a482087221ac4352bf648fc920907a886b081479b804922f21a5c21a8407082630143768c4118de44e419892c72e3931be024840708261bb400980b498831a5c0248435080e104c3769179247648fc59a46ed804a00ac37648c7918e43c2602c4350bb65e124f0d09721fa3d148838217086e310221ac20513c20bb40168f37009245e492091390152037c950861f08be10bc0249139247648fc10280df073a490400980b520fa10d410b8c4096d35be462f90ae93c300b40128205009245e42f286bb026621c4192924124760ccc0158f152bce4a822f2d179065d177e2f285df07ba5df40508900937f029c14f92aa93530d14b8a452d8a5a16ca471d16d017e47e2418c0f709e91e1e8928d908edb387c36b449d8b76026c90e848b137d0c8e32490f085fb07f40ff89a884e721c419140b591c60bf45b48d2d199e02d4139861b1a8627841979403038620c4a6342fd96d234b466780b504e60dc41b789e1202909ce5b480b51a861db20d5c24104fd02d624e8d2d199e2da40d58241016906ae24e8df11a5a333c5b4864905fa029405c8165037a09cc6e38c091aaa12ec24781aa85fb12746a191e90f0d06ae6968ccf093a05941a58d4304520d243488c6f2df2423487a82fd1fe206ac96e4787893a34b46678b6913c24fdc0b686912aaa472496e858d017912766f88d2d199e2da46a18c6f06b60dbc1b88df30d5230146ed8ded1386204c3ea8787047252fc77a85b70846278424e8d479816263a3c3cd2d199e2da430f89e11e7e02f43c38d470d2205b41a6478789021e1a6a3cd2d2bae333a24ec49d1fbd30166f88df31a8631bc354835b180a37b44e188130f531f044d240c387be187406192a10f51313e2eb879b189d350e6fe8d2d199d34ce3e482d92f412da65b48c0484e730141398b6986b22da2139d1d9038e05fc139827725da376c0fc8e3d0dad34b61a88c049a5743bc86d8fda85770aec1014d21aa3e54a2689d089216e08bc77f47ad8f5a254a400c57510024f8251cca3f1472123c5224cb5950a2b242478aae97a33bec7594b618a7a14e451349879cde261c78f42ab906202041554b3b98ee010c6334985920255fa244c921091216c24b7c203037638f21f1c3e3040106ee4b781bb03f22b8a4b7c1bb16c1255e0148f0f09a5224e0d688549113220c0b6955490b31aa4180961f2305203e9d4840527e11e360f880108e1f0d947cd464785d2503c75d45a38cf21f7227fd471004113ce0ff81fd0061133619486b5066511be58a856a86ff047485c41378272222409b424da1663be41179084847f10cc7ac83a10f1908760c1817f01f23fda107d537175e07d458e410d967607d45e840ab8b7a1ae480680ab2c061a642e8820300222bfcb6585a30a6e570427f869d2bf902ae08a81172c0616f434c85d10d7e02ac27986450c8e0ccc0868be3040e224c32a85bd0bce414c10786fd0e1d083e87890e108de428430581d102420d6411f410d8d7e17442de96030156) (ReplayFast.packedGroup 6 0x48492d853703e604fc312862908da28ba299ca3100221a743214525a4ba28aa291d5f9260a506228ec35f06c2048450e913d1435145e5108121144e145ca7187e90ffe1b1cafd81a68a2f18a451944e389a6008434b925f1ce9134e4178a250d420f6426985e313fe12c48cc44d3944a1a845108829144e595c360850510060adc2bb44b194661276314812088e7071c578431f94421874a8f83d514561a7c18f845702410c7e18f853707aa547c30e9657094e117c9208418863f547c515853724ce069c2538a33063e5492226c9f51f260e6a222c8831f12004a21fc30d065d08b67958f2d045a39f221aca1706b228c2215c28d1de110a61b8839a848b0914af94095812a10fa212d6ed16c607d45ff40af92f602ba163c6d70d0a0d1a04ac0950c321b5c34195d6812b10d430c856708520b1c36b86852ed63cd41a4834d10aa02542588424858f10d421584290ace021c30c802b002e0bc44518f35069a2154163809505065884a4b4435ab521864be344258c3209fc14196ff0486245a1fcc16d0c52405c9b18239084603be077834c87df18a4310849c87c31a9c25f924487bf16349a943b184fe05fc12189a886ef15042ba93188637310c2478c7885cb2cbc4394291ac3a0f7cb05893e84370b9434b821b286e1b5c30f8ae08437086c5f8829117ae0c6c172802102da4eec8a7857114822f942b9853b18223aa4226810706b64b64907834a843704841488bd705ca164c2a2911b0c3e1b1c3fe88030ff61e543ea87cb223e086c5d0837717ca45441dc93a918060ec460843779822086c5d0829117ae151417286c70ff6447c40187cb0ffa1f5409083b118061714b53837687634cb459182e91715086e1488bd70a8a0b9418d80210b26446c36387fd0faa23640fe81ff0c3e04841a78c0b120230440898be506ee15cc94a821b084655f49d48c0286ef0a445eb85450d8e1fec88f81211d264dd460186252d290c6e40682e485db09041b7834a85cb0a445eb88d311ae2fec1768be50a7612fc35094470ffa1fec3e087950faa55845e38121064216ec4628c2d07860ef43748ae1027e074c5d0823b17660b94212861485db0c6c601958505da1ff218fc5730b590bb61488bd717f60c6c60185b90f8251745e3869f05d90c6e18d8bf117f60ff42aa8eef0b790c6e1488bd70a8a164c5fd84450d8e2f1c3fe87d506360c7c1dc81210b761ca488d431f85222f5c2a28a2d17f50c6e1488bd70a8a19bc5fd429198220c6c5fd82912bf62f92148c29117e2446c74f87210fbd0c6e18d829117e20c7c1bb8be5002207c478e812086ef0a445f88a2f0a961b1c3fe87c129420ee4445431f85222fc45da831f17ca28bc0da854b0d8e20143dd859f0ae652849c483b9277e300a18fcbb505222fc429f9447100a1eec51781b50b3e15cc26592dd278d0a461489377063e2fec73a83b918221a74190d5e502410c7eafd937705230c6c18f802106420ddcaf886990b8a43341484377982246243fd911f0ffa1f546018377259a5a140904377884655f4090432197160c6c18f80210d321afc7398be50dae176c96f8a43145e048c1978fd8863f2fec2de8bfb063e2ed460884cb064216dc2dc8c030d723f0c17495d286433d9cab6431f98221a745fd831b00225144090431b9822477c3fe87d50f821a74090831b17f62314616898886374f0c18bd4cf22350bb63ea87c1024230b4570825723a50aa6314945283e74974358885d22f2288c8ba8a27144a0efc29b891a82c327fc1a9815d8126287207aca1f29ea004c50f812105525a4c51486bf0666414c2dd8a3323be1ff43ea87fb223e0b4431280630d3a57940f9882905da0d6c1bb94410ae656a4870860b1352401c0ae8161097a03d437442ed85d21894031882f14661ae486588a90b024f4418f86d9043e47fc0d190ed1206149c28d8fa32ab50b468e581a90c220d6c50e823926450aa609081f1055228a42dd94af14650aa635f83331caa004c35c8a1f105e1714afb80571466477c40187fb0e86447c1548625239606a41ad8a1d1152160417481dd09a50aa6afb85c503e21ae42fe85ff041a08cc15684030cd90a3697b923b0c2e50bcb6383b10ccd09ce2af976c843304e4a30420987de17b410c877c83c72f3cb6f81e183c60784b738b39098e35d40f08a89188a45e46b18123179e5b9c59c86950412187c6b881f9134a1f241a8875b194254ec083902302da4b646248fb8841349340f041e3a85207860f18d711af2064402181e083c75b9ca678b38832306440f0c57f19d906a61af9122832335e46ba81912f1e328480f86971bfe35c42dd94af1af506466ba838505f625fc4c18d771af6477cb5586291006438c89186f103320a2432c846701a2027c3b2978f06d5034e06982030666414a069d575041e0adcb41957522fe5bb4b5582b4815f283c0fa8a28815b158c6b68e6680cf08748e180730e39014e7da8ebf028e403a027c0ad015e0094b2a876f01a604d405680252caa3bac79b80af2a1a41f402f82ed0d761a5c850807d051a013c32a8617128a26643fc8209053a019c9a28fa3009a40947c590e51e824d6c0a6847311c643b483885231325013e06980ad004a5954a8686bb015e1a5c0278019005e078c0f08971228609cc28b963d0a4a0a7493e80e5083d013ea8680ad05da)))) (q (q (ReplayFast.packedGroup 6 0x10c417f86550a6e2ae42de838b02c229ca18fc5370d421b043fe82ff063e2b1455c87a900810c7e2ad951f0e420104049979a85ff14dc34e82ff0d821fec88f831f07420f24af68a7f2a3e2aea1d0c3d90aa214dc53b8a9d0c3a547c22b8a9a863f14dc2a8831f0742211454e825d8d3a1b043fd911f1f7e1ff43ea87c1118a0aa480b963521a2270c12e849503a20ce42bc874887430c7c29b869d0d821fec88f82ff079229fc646810729c2010218fc5370d3a1b043fd911f0aa22a641e48ab285ff14dc24785512bd20aa42ba8a9c85c7156c2a88537152e214451f8aa5288e0f6401087fd03e21d4c020953b06b2041c50682d189fa07f43a841618ab614dc36387fd0ff61f5488f82d102c22abc9b093250472481c554416185a214dc36387fb223e15440b08a77150a0f2453f416185a214dc1c2855102c10b462ad85370d8e20143dd83850aa22a7c540886310be2aac5648ed31d3e15d414b8fe32bd2534424897bb013e1cec8d541f386a201020b0c6c702c221ac28241618d8e20143dd89c10aea2114282415d954a2a6453d8ab50e9a2ae208fc6c70ffa1f0407ac78d118903ce9fa804080b30d4452a404180b228bc020815d146203d451480f309c6047c26940f381e605760ae8f53008105760208059145e28cc0b08a2902ba420c2c5852482bb01645178161145205742458a3300822e242b9858b05a105865f7804082bb01040ae8bef145105760208059145e28cc0ae8a2b0b163ec484183b925fd057692e8040823f03d451480590a2e28ba020c041145203d45188a2302c228841df8059145e28cc08f885d14561a9431794190a464f943df8a1b0dba1ebc5ad851d143d047e0208a2901ea28c40ae8a3280830164517811f143e0adc519804114621274b134041a2f21334020411f946607cc0ae81f31466047c29b918b14361aa402c8a2f10ba28ac146c62f030d07ce08f853700b228bc5198a310d3a069c24e8187a2e625042458b1a823f047c02c8a2f146645e4020885d0ac2562451586b50c5e286c88982171f52424208fca3314621a740b08a2100b228bc41486c110061bc4a678b170962287c282865926ea047c513416181e628cc0b0804114662894353885d0dc2129ca668561145615cc0c38a290c3a3bc41ea923f0831061e02c8a2f2f9a28ca0b0d17901e710c402c8a2f146203d418f8a2880b303cc51980592c4214ec02084cd0ac21cca0aed179008103ce519815d00b203cc5108bef0abe49745148161096658bc59f919b25f90586079853303e50576b338058824b0ccc02740f3a2f2016651880f52c4228a2020ca23144e28948418b61097e01040928a2900b213943ca917d0c36057495e40598caa12fc353882d10520ef41e183bf14421864ac8917d0c4a1e549f0880113d24c2c40a881901e61e8c3dd8ef70b3e119406784990f1e1c7c37287ed0b7e0162092ca250c2e45f43ca915107724ea4b488a2b051a04842458637100101065178161144628945b09083144e0104090862904ba0f244ff89ad102d010621884bf0d4e20b44148a292a3e584c51585b70c5e57b4090891b078e27a440995e3024a1e543f983a126160b8c020818682c3288c5128b61144e2884247849d100105765118a2516c2420c51382ff085628c40ae848b28da05820aed4291436288c5128b610d4e420c513880127e618941b2846d02b910ae51280f51452185c010917d0f2a45441dc93a92bd2122c14642ff944a288c25482ff146203d42f48a290772547c21542ff89521a54a3689ff06a6233450e41f3944a1a9c8418a27086203d451885d123ae204c3e0879525f2288c2af8535145e07cc8ba8a2b0d6a286c17f848b0a7e51b4262453f97aa3e4217fca2723ae20543e1876127e616e410b85f30a120bfa299c0f5146245d435a8a1b0ba20d942998a1c8a6b03d45188a27091e3d4c841853483e728a407a8a310d6207cc3658a2283e728a407a8a310d622884ac48a29144e0efc07a8a3124b614dc8bc81f3144a420c31286a72ac2431c3ca83e70f6a45f4a7d86010b3e186c2e681af257a50a481d453b945203d48bc8a30899b562426686d289bf0efc2dc9419278a1f0426f45358e6e149207ac6bf01ea1afc09085bb0a7628bc519853523be52bc40181f111d2004229dc6bf024203d42dd8a330a6a52bc0f894550c420042168c85d145503d65198a31143e14ec51581210b7616f48ef87fd0ff61f5488f82d10c5203d4517453b824216ec51885bd0a76287cac287fd0ff61f5488f8a330c6e0b4229dca33146256143fe87d5024216ec34f912b03e214d431b861104723f040ea8a2e8a6b28c434e88e113fd14ce514853b145616e421881210c6e14d4518853323be16f450f87fd0ff61f5488f82d08a6b1a5480f8c570da61b5c194861b0a6914ee29d853f145d14ee514853b143e0adc09086292d56196c51887e70fca21743e0911f144e4ecca0583c90772288ca508a248a7f28a42aa8577091614fa2bbd46d0a6b02bc29a4555943e03d451886b124b61b2c42e91790a6e288c5138a25162e573430d917c8a7f10c429986b124b61b2c42e91790a6e288c51390832b9a4b8a29dc431145228cc299925d10ba45e45118a27144a420c2478b6123024be229ac431145228cc29994291436048446287bf0f222c8c5158a331452) (ReplayFast.packedGroup 6 0x4940d4c35106b9049629f812503522fc40599171034f02cc5f981a917e2049429f83d117da1a7c2588beb0a42580c09081a7103a1b021e8c0b317e604940d48bf10a7e22fc35c8bf523be1ff43ca85230d2e57dcb4985c5077207fc0fe846d01c618941e890e309e615cc26a89a3087e0ffa291c0b317e604940d48bf117ea477c401853f17d6148447481208a3b524c1148fc0816714fc09281a917e20b1430d9429131a45e45c18041033a2efc5ee81230a3a2fb492d925d101e048429b81e317d602cc220451d970614fc0d48bf10c36179c10b93f91f8d06a60908125035214742918beb0a7e049435f85210c4251545fa452383520494291942917e6195429a853e8a4706a409285330a3b50a45f944f383c62f7443e9150835306a45f584b1a99e14fa0d4cb83024a010c5f981a9096249745f686270a3a148a258cbdd09622efc263853e8963078c2dd8b61278906a6092804322f22fca092c1a917d604840928bf1096213cc5d641a9896206a45f6853f117e17146a3457f82863fba258cbf5024a2fc429f8121299e0fbc5f541258a7e186c926853f03522fb45fa857f17ba1a9c090812517d616ec2588bf28aff04840928beb0b7614fc0d48bed17ea45e45f9869d0963477ca5783210ffa07c41dc87c10faa12c43948bbe8963517405581e2824b06a45f6853f12e212c45ee940122f20492258c1a917da14fc30d94bb03c657dc1dc8b9f2d2622fc5fa87cf17e6496c407840f128a4bdc97a9548835312c45f980130bce12c45f9938d0ffa1f545fa8bad0242170431b86110352448c11c95d106b912c65fa85e7175a15fc5f88581289256b4a598b8306ba0ba4090932d0faa1f9c1c384b08b03205c378857f17e2179c5d68121056e12c22bfd5710a7d15dea4d8555a60a2c8a29fc093094914ee1e693a88a6b2fd48ef87fb223e17145f888bf024258d44e4898e8a672fb45fa81d50241148609085bb17e62fd43c694ae8a3b0ee4b1844f3977e13cc3148bf48a2f13244ba44f389e6145c5f9851d0d3a2fd228ec5bb0d86148419045178b76157c15b865b0fce1f044af85d289e70e140f1940b0f7e1ebcaa483f917e906ae15f81aa89c73f3c77081431f01136e7c4942286bb2e641bd8cb709b6294c65d8c1b03f226941ae87c903c61d6ca9e437b8a3a2e621aec4db06f632fc92e835c86f70dec26dc4cf09b6588465b44db899e5c2c6419429197e2474bc9931528da11b43128cc122460d6c9d892c311ca32e2267c4cf197e2e64a1484e2899f2e6427185331732133c46495fb020e538465b44cf8a66294c5cc8cab223a1ff43e08517020e133c26d8cb6899f24741ec9737127e13f421584cf09e6129228bccc1173232f4a708cb719561a8429a91990a2d14d63148cba8a6732f40f18b9914a6190408786c7094a1ff4401879520861bc483786c5077207c446780108a4b043c276451d86b2145ea678b0686bb0d7465e8c1b1972085c5cc81f9260e3302278c3050eba1efa1aeca53183632e47a98cab0246085c1ae84a508da06747d48fc686f72e6402184e286bb157c60d925b0d9632e410b835d06f641fc8168fe089c70d5464144d3842e41f4266d4990be913163179626896359c432d4499a2e61b5c44091d8892f2c4457144958c52200220cc959181d0e86049893285a307e455b40f381e6157c02082d10ab62f5429b855b0abe03cc56383a108322a0c2a88aad15422b0c4e087b3223e0f24565441981e6157c0208419156e533c22b44198abe15442ad83d3074203cc20c8aa088af0d6450b4419955a2b0c2dd8ac71596364c35383c9275e204c21187d52d9e504c6269016874303cc2af85730082529c168c35114b90586312880081e70e84079816105a229142a88419156a0f642ad92eb09e25e5a168c16101e614dc2a88a9f0d42106455a86c10ffa1d4c1ec886500820b6449f842b03e20d6417c8a15020e0b42215c88d004110661d084191bfa05840798a6e88330584079804314dd0e860798161240503ce0798617251503ce079855b0741016602c8040874301045ea805881e703cc2de426186b2281a079c26109520f4c2ad9431012603ca130c2610aa20e840208f9106aa299418f8a72874314dc36387fd0f82156c5ea80410f1a0e2e46291e6863f3b4c17fc35b28790b8e1ac804084c3156c0b08aab04c22a9442886170b8d09862ad8161155609840558aa684c3156c5548551152e1a8429b86c10ffa1f54130842300825b3c9384261aafa2aba0b0c55b02c22abc2ad8161155214dc2a88a97288e1fec88f87fd0faa1a84427884b055258d431490d11386122c233857305120344966906d08461e2ca4893630c1e125c5538aa50b6e10c41ec955f05c63e94ba441618aa214dc0b08a9d0082098454d82ff14ee547c4d88a9885ff2114424848f0d8e52344018805071648b2130c55102c2010454e85370d3e4ef431394910ffa200c21187c10de2206ca71848b14ee0e841e992531532282c0fd88c482c30bfc29b86a102c20c7c13085370d82200c37880410ab60d4432c848b07aa542454243d580820d640498a02878f0d54020426185fe0584130431f8d421b0440186f129c609865628627157d058629b86a10d8220143dd88030de21ff43c282ff063e3d444e0857302c24b343908423143209849584161891e)) (q (ReplayFast.packedGroup 6 0x37c8b9966a8013085c16c86ad0b7207e43ee87bf0f921d743c887450eb60c0418285f1100e08cc11a953b032a0a5c31882b9028600220a5c0ff028a179c8c59179249a187c8118649029636e462c8da91b6a16e43ee93052da5052e251862f1ff23c2c889814b147a0bbc54c44a398aa36946d881f90aaa4c3224fcc59154635bc6cf82170a8e42421f9c2792eda11e21cbd241243e0a0a164c0a7015212dc16496da87070d6450540ffa2ea584434491790bce462cb1092c92ae2080c1cb83830716414433284b30cc2128c07f961907e6107430283c126f208a46ce845396a618dc5a643f3a272006c429856881ff462c1cd81d90c0a104407f880909f50e5e049916923590e2e8ba96212ae2080c964868922f2462c1c1838b005e006c1f98225227248ac3328604871711fc93f856886230d441234145ab4605120a4d093217e08ac1179067247e3c1a0a2c5e723162e045f4838b17ca05149fc851d0c2e2b5c5ef85770241051689b918b1702085c020814507220c448488fc7029240620a2cbe923162e0410b8145172e0d9483f4145a2ea1a2c8c58b81042e01041a4933121223f1c0a2814b02923dec76a919b204d0e2e5f491750d16462c5c086c906b60d949fb8b9686f3525c9a24267872e099c1a342fd877e5b1431d42f3891e0d72177c1f9042e4c1a15fd24100925a8202cc5410879015602a86bf1ada3ce417982ef121214dc8ef87fd0f8201645009621246a12cc77485ad0b7a502c2b9944121c60d6c31281c7287a56dca3c82bf2ed6192a02cd1df0ff6447c40186f10d7e35b429b86292c6a19642b9848b0b59015629b92df07b2015417783a702da522c2a1805880ab14dc96f83cb25720bbc1d380f907720154265939b0d320bcc2de93b310e239dc3e28803296d0bce1778537093e4b7c1ec82fd05e62b142a18db485fb368c2a18ab285e74ae496f83a701f20f2c1dc805509964e6c34c85bd23be21c473b87fd0f8205b409083512832332a177c53705e614dc4b98f390d3a1afc6b684a70a6e45cc8ef84530ffa200c3e087d50de20bf47748c2d06ae0bba17ec6bf0a6e35b4253917308a65884a678b8728860bba179c973093d001e17e800705e6051441e431f9f9a050c76f42fd91aa3a0c118822f1ec90bce0039410852b0acc15b8b2084130a5410442e3acc21b2a16ec54127a903be0b680ee851b54fc5fe425da34a44e2123c04104ba0d7452f81d106b2280c2638a4d048e296212ecf9103a215840e88a5f0d2a462c51a86a922ea1ac40208a5706b2280ca1f828d14b5094e29c891a83a30b7452a831f0ff6447c40186f10ffa1f543e0825d14b6094c5288a5f14ba20cc52c85bb0c5258d446290170cb619642bd857d113e0744bb442dd863e1fec88f88030de21ff43ea825d14b6094c5288a5f14ba20cc16e82e314b218a4b1a86132d56183c2bd857d0cb203442e1874885c7296412e8a5b063e200c37882e314bd0b7618f88030de2097452d8a5f05ba2964171c6292d690b76211831f14060b7452c861f0d2e1fec88f87fd0faa097452d8a5f14ba20dcb1a965d0ae6295c2b494390d121a4426c82fc85bb29740208423063e1fec88f88030de21ff412e8a5b04a6294452f869d1066296431496352d5618342b9857b0afa196406887490ad20b7439e425dac4209747888a55063e1ff43e08a5d058a0b8c52c88c51cf21e32171ca5f05e6297212ec2e31405094e12e8a5504a6588452d42f386ba047c52c4253863e200c37882f3149a097452a8a5f04a60d74a7186250c5e5a7c52b4253811e297418f87fb223e200c37887fd0faa0bcc5268a5f1066108c52c869d0c5258d44e1860f0c26196432d81990b86094c249848d0e910c7e52f91df14b90bce12e8a5514be297452c811f06ba547c4658a570846544212eca5d14be01048ef87fd0f821fec34e825d149a06c45278a590716091c179835d0a9e1d5212ecf9114ba297c02083591406477c3fe92670136188402087c1149e07e49da84e1020e552cba7835c848f047c52e80410b26091c52d86292d161f9c3f287c1223e0f549f094cf14a229542dd85d303620ee4b128a4e848f010408f8a5d06b255c4501411f8b9a1f543e0869d023e23140f88247185a00447c885cd0faa047c2de87c10d3a091c61685bb0ba60ba412e83bf063e23ac53b425d8b9a1f5408f91df0ff6447c2de82e90b2605b49fb88eb06b60de444891d7150d091e2e48593048d047e2e48593023e091e04985c6823f533c0208247023e186c2c9835114aa0d545348bd50dae302c0b694c70d06596417695551276575a123c11f00820d44a67809514a9047e2c985df0082477c40187fb0de2447c2f186292d565a2cb1a8659055a0d442b9848b07aa047c63e8a7a823f177c2f191df10061bc43fd911f2d561a7431486dd070e58d432c859504ba01041a8859307aa091c310811e8bc7177c020869d29ce2ad212eca69107209722efc59300820d44a6783d48bbb533c50a45cd8d3a544a2e4c353049e164c1ea45c783e6280a2dfc791100d16de15b96aa8b030d94b3f45359bfa16f2062c0170dd90236062808c8a67524c5ab45238b9a3ada290c21b181d13cebac93ec89ab5de46c0438381420e0a258c6ef0cf6566a21fcfd126a616340b682ed12190ffea77832482d35ccc0b4960687a3) (q (ReplayFast.packedGroup 6 0x12fc16c887b0b8248ba0dbc5751529061600a8001000a03fc280918b027a113405c803ba6da48aa016c14501fe14048c59493254204ec9a282ba802b58840a2800501fe140489b918b070a00b4452813b2a860fcc00a802f00520e94112841f0c0a0aec1ca82c1058a02bc183851f1d0e3db4116803b0309005689b8005028a00b407f850107e645d434588a52a86462c09d8001070a0f9400c80150066014411291550c0a0aec1ca82c1015e0c1c7438185080649fc11d856d0949061620f8fa3030a06dc61a402da31644dc07f8501000a00b40a291750d160fcc23c841d005e54bc0a4860505760e3c162935d00820d1c188402d827600b423c4145a93e0c048c5917509de1a2c34386b109f23d0c13592412efa45248cd83cb014258b40bf814510ee09741a281ee84d7462c07f850100020c048ba86b109de13e408a8f4307960e2c135845b02e606f48e4426b89de3d0c8ba92c90d0e1a2c1808001000a44dc8c58695072a09d407292771ffa12ecb1e887704d607ba1c5d17525921ac4343868b0602000407f8501226e462c915841f017602a48a2814903de181413582cf17aa0e2a180c301293a13dc2ed924c8603527c13c800524b6080c07f8501000213bc27c900d06020ebc8018b50875f4b348979236860309e400284ef01fe1404000921f01521bdc1f542bba26e053c1ca8b5e84eb496ca4c41498d2a496c0a4423b8b2e229a0a5c8830691000634a81c70602000415d81c70b6a0c040008203249a09d442e918b29261a5400286e7075e1c2c96f4001875e0c0411d814b038e03fc280918b226e0f1442e869508f20f041ed81450f5a00041c7849880030c1c000822c878300141f2945f00a25d3a1d7d241222e5d3a180c1c70b6a12d41809079063f487ca584301800a071c2da84b501fe1404a67823b10ba11e49bc8bef06025d3a11dc14b038e16d425a801b227208ec1e6841c8477071c2da84b5003644e48c5885d005e08940a580ff0a020f1434a82790f5a1b5c440823b079654bcba7423b8036071c2da84b5227210740a5c1c70b6a03fc280918b226e217434a814b0292102c201802d00360ebc3b9823b04f2181436b88812e9d08ee0e385b50806052ca67919d2961052e42e80ff0a02087420084a10b59052611380bb0d9d00163c080ff000a010409285410a02462c34a90230292233440696110242052c2638005008203fc8c5823b159e0b2e566959715c908ee263820301fe00140208541231608ec2f580c1084a07dc125c12323f62e6a11dd137000a01048c5839502f2254c0f282ca829744dc2638203000a010407f918b029e0f040038391072a0c7c0f28ba317f2052c11d82b31741052689b924101fe001402081250a82131c8c58695119a2034b0881210892080c92d8183072a44ec32480190496089479791b9029111264b980f8800b1e0400243c593ea435c2d741f58a7a15040f04005898e1a544668311226e127c406918b01fe001434a88cd0a02408c22481f50406043c0f085411f6e0f14b088123072a2bb49e68c4a83eb07d40fc975f015d1126101850108a63dbc7b68f490a0e3dc4242821d075e0eb47bc421d890a1fc2002c695098e03fc4668005094a15041884005893e03e44068695119a0014263845281f349048cd821c800b1a5489b84a301fe14048c58fab1f6e017492684c72c223b140029543089e1154224802b01d203e482f905d04963ffc0bf80cb08c641041c8872b20a9128e9a291272541127ea4e876288a707e44934005a0ae44dc07f850123163eac7db83851d8a00e48e7901107220e540bc817320aa254c8258f291ffe07940029040887f3aac0a98fac833b04ec0ce801712cd0f1608397732e310f061018f571ede048c0604293a8ba19dc31d4229887e4d4c2c68888800f053c1ca800680bf017c14941e78452079cbd6436586ca1b220bdc3110081052e5668acf06ca2b9207fc17b2c2205ec92d80ff22f22f848c58c5305b22a6c69f814b1ace043c19e962b1b410cf60fc83bf05f21d5c3ac87c5189d052e0bd925b01fe45e45f0900d0295001e0038952845743ac214417bab4605ea0e1c3591421061e6368abd1bb2361c0fc810f1a6649b20bdc0ff02f6496c5f0417b82f603fc34a91750d361ac48938dad1a7e533c6d081f91b5636bc8908981030e123c6cc417b81fe45d4358814b86b22d2a0a2c1d9270503fe0a580ff028a462c8ba91790d160e0c0bd924106b22d3c5a98aef0d920d6c1b28b05069205941e2817502ee23fa0bdd18b028a03fc0a5917922ea1a1c0bd822b038648fcbbe85e106b22d3c5778009169105ee8c59137028a052c8bc838322ea179c0bd8fab05720cf41ca86051f5208a41e082cb08a505ee8c59137028a03fc1c185e702f60e544fa8b5f1f5208a4a4983c1130e2d3c3178b5282f705ec998814e867b08ac7fe91750d0e1a2c3449179029603fc2f3918b0572116ca4c90eb2c7a48ac072886103de0cf4180445b8fc21812180d52f08b611e215cc2032542454c9a2422b8296462c0c188092292037c1cd9173012646920a5c0ff028a179c89b918b02964904299917922ea1a2434382b92e9e13e424f82ef04560e540c1422b8bce4904299839b247e4e0425186490c5e425c835822b21850bbe1c88182857345d43458689231620248a4962d234a) (ReplayFast.packedGroup 6 0x1e6116807783d601dc36181eb0d3a239c0f5869d0d46243c1a881eb0d3e207c34e80770d8e01f403f82e900f221bc4e885490dbe265203fc1eb0d3a24e203ec05503d501ee02a86c680f322cc4f8407784ea1ff43ea82ab0572279c03b825d0a6a07aa03bc1eb00ee01ec03f807900fa091404a816d04ca1b5c70594c70d0a38b4714848127ee1e0c222826d29b90ae6b1088d7299e22f2155c27505561ff415c82bb03d6010c4e294cf05710aee0f580430faa01fc03e8613299e274215cc7fd05721f5403e807f0c26226c1ac88e6857330cc44742ab84ea37f43fe82ab04bb1f5495b825c85570ae409082ab0d2e0d6444286d685730a0447383511bfa24e2155c9c513a20a060f5807f00fa52148ef42758502258403f807d04ea1ff43ea89690c26257213ac27503d50a06b10895503d6257495b87d70ffe09d68ef896883df533c04941eb83de237c0f581ef06aa259212ec215125909360bf947b03422242122c92306a2230a11dc355118508b61aa88d683eb0d54473417982f2278a0f5c1eb03ea08762b0800083eb27ac46f821d03ea0d6c0f581c700fe01f41a8893506e20db41b789fb12161aa4a5f89f7287e186c1628685076212e404885b1055619aa0fac8df03d6071c03e89fb03ea4b0ca6789f7139a07e44d589ea83d707ac0f7c69504ca1b5a0f5c8df03d627ac4de89fb00f601fc049816d1bfa0bb4aaa890b0d5207bc4fb943f25de1a147168f35090223f20f7c16d13f601ec03f807900fa195431481ef297e25dc1ad809b02020d2c8c38f24843b237c0fac359112907be03f807900fa465495841eb86a224d20f0c351175107361aa8bd2835706ac1ac8ad48357093c049824f1ebd06161b98eac828b009c9348185028a009c8b88551257219240c2814524ce009c34c81ab065e43c4b7c9275002106ae0c281452942499c01383a702e62cd20c3d213050506160c290332942154493384c9011e160c221955f0a590616a5083d9030a426c30d8145004e0f6c1e585510992061c27c8517022a2edc436824302920e040bb81aa830f009c0094185828a52841ec83b924ce009c0c28355024a061c0098bfc830f148400980b51792123c20c8904830b0514a5083d90772061c5db8c85030a4efc5d84187804e5284b2383db0fb506165db8c85277e321a0a2c551004e0514b644149806221b49db4027804e1a64afd94a10d7613244da4027abf6052435d84c90d323ad40c280270d250616a5083cb09923bec46481150d761a640189197099252840c38551030a073497d840706665d8a0e6c187030a052435d934f24ce52842648efb0796232408a8031030e57ec0c281490d761a6409a852703d61aec19995ff039a0d341228177050209ec30d947f10464f2a0e6d6f323ee5df476d418791923ad4afd81492002009c2a892670d76132434c851703d63f44747952102ee163489941858aa61aec8ba414985d64e6c28b40ff83e60742059d02f193a10fa01ec35105f2509c08781d080771cd4049402d8d2e3cdc2e2804f06164ee200ad2050739001e1978001a4b60002002c1dd2ec9000689b8007248200041ca91490305000607f800500020054003802d2272140401d900300360874aad403b81fe140401e847f007645d201ec0050002001c00a802d2efa44e4aad840b22ea344401dc6890ad100b689b80ff0002001c0a292410a021bdc01682ef2c5900b6aa98ff6802b005400386170075005607f8001028a00540fa918b0a02001c600802d02463fd201dd2f30592487a016c007005a0afc101402d81fe00040a2801503ea001c920918b22aa03048324015800e490403581452316010400a82c910125df490f803b22aa02bc77381c30e82419482c8f73042e495200ac0050002005465a918b1472122c0208007028a03fc2808385016600ec01e802c8167029c06d86f7258e089c0058aab154e085c317909680775df418f4015a31603fc28080071802000400a803b22123fbc2838509221a43fc10e86f72b7500ee20880df063d005602081450002001407f918b070a00b400a8ab1151a29f40fc83bf0a72419487d82792ed9005600a8ab500762a2a01ec03d002a2ad42478a7a807b23c40c3401583f21aac28084ab002a559c16c8217108629d441f8a910f7e1f1c3e087910f761f9c8d788070a0630c201dc53913e62ae2016c0b303c212fc0168dbb1a8a2a9c0fc810f05f900b63558015154a316c43982d90246085c95340158d5612fc28081f92ace1f1c3cd887309560b648d74007802a0514000800501fe140489b918b22ea1a24016803b07e61814003900326da11dc2b44007a31644dc07f8501000a00040a28015005a00ec1f98605030a0e548ba869b083e2d4421083e7074a4254a2f80b3000e07ba016c0150002001407f8501226e462c016803b8292089c86a841e805b03fc28080050002005441d803b04ea45d40a2918b0c0a00b415c919d27264a8402096c308f204ec43381cd03be0aec20190d520064ab4751824d253208b412e803d0476558c088810b210e41d437d916c85771404302919d08f2107c5a8922b08fe4d0411680a90a724de468990bd210e46f401e403bac7a00ea13ac83b000202cc1a8826b81260d7212ec539151a2a542ba93fa847730f4753422d952a36142ba911483df078451f8aa9154e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c014810301d21b1a014c6c30d42477c014967310e900a609a81030d8e14dc361869f0d36477c014938d1b120d64093402989660ba4b10958312b60ff4291955b00520f940138168805300a446e83a8826b477caa04127804e2daa081c07b0d861a7c36391df020604766e4854b157d040e01680fb004e1b1c29b86c30d3e477c0818b6b03563772082cdc303562d72081c4c90d320ff481b852302e2031409a939b09923e8c7dd8f172b3d03ee36391df023903a6b10853711e612b48b9407780ee1baa065c0771861031e03b8bc4813f01dc6e9408d80ee4ce2038c07700e1021603b86e2810701dc38b408180ee027a031c0770e21013e03b8714807f00fc7294039a7b217fc1fd8284801b171434b80630a460034b4b9391079a543443384d9120d00362e280632e92013c86c800d0072547c2f382051dd6020c23e808507b2103c19696370da243841d1877f0e02023404089a713223d0429e916c811b018c86c85e7001a020c23e951f010a58dc87083a30ef6451c1ee83cd0b8a5d241028eeb0a461a5c35c886701d2241a042c5c5285e07ca041c5c500c65d2410290d90a46003420f80830835018e00685fb07f617140318405081a50bc042406380c6101c00685fb07f65884042d6551da2193a031c6d100720034a8f955f21c2018c87285fb07fa0fdc2e286970d725a5c8698421086601244bc88711819018e2fd951f0b8a102420584030da25a5c847942f21a64ab47a084372caa25e48758920801b00e4a8f85c50d7217fca408063043e557c006840908061b44b4b908f285e437c956915d274a182c5b7400da1ca0fdc2e285ff2a3e557c0428405080e0032042d0e12a3e171484790d322ba10cc305939f1ab500362e285ff0d2e1b4421083dd010a0034433810301f63a2403c403980725a7c0fa4039807218942e284ff2a3e148cba490d902de43a4041908f285e434c7d290df255a457424593a51e821b1c8ce88032ac61bc48708659086e2cc2041c2051dd6103c2ed90e5010643842418d208107032c23280610bce0e8c3bb877b0ef21c148a3808d05d20eec37e83190106428486580c7200d02362e286970d724cd40748867010202347a040e985f603a4081810501f63f648038f8b031e050c093416f809e015201cc04f03ea1894a8f83fb07ee17ec0b7907d21ca01542e890e9080a10348698eeb085e00e406590e1047e1b1c40186f1045e196a0fac5c509fe547c2e886b921e217fca40820507f60fdc0b78eeb21ca11a402a90e9080a423c869915d085e00e4305842721c105be204816e83e71ae4ba490210bf907aeb7e88f882e3087c919416f80aa43a20b2c3bf03f20cf433c867b0bae54ac31d40fd9a36489c67c40eb8aba000205fc87f25f1022e8ec81c70ede59e41f1405f80be096412f8e4080bf38d412a8e36807f0f5c70d4035875a0ed43034033806600fc9cf9429099a1a549109762806701dc9cf9429007e133483e8eeb00661b3435993a31fb2093c7a08035017e595415e8393219603f40ca81bd01162434381846100bd00fe03b80010066104c86994290d9a1acc9d18fd900ba4e7c12784cd247e466c920841520fa414c7c5935b1e82103487281cf01d6436401f839f0e0d00cea1486cd0d664e8c7ec824f070a0e7481282c30312059492091391e8200cc0238f8b0282498a0b2d39f28520e74a4c907d0d9a1acc9d180e302ca3e7410b8a49148a18bc191416582ca0b0c775939f28521334366868b0d66038c9d18fd902de050c7ce8f8b07264fbcbb194e904ce05cc19f8c1e82df2afc55e8abb0c520c8a0b2d39f28521334b2a40fdac92193204accef19f2162c678408fa61a085c2784089816e0dc40b2842902fa05fc4589369069501fe247849480f30104044807909960d440e894a72bae03cc81840798112580c03f8ab71b262b1c03c8acb15860fbc0498b3d189a2b7a044c435299e023c044842300820c4404d929325b603f4aeb408f80f2023c1e38a710112108c59681f303a2575c0b6816f104e1344176972f0cc6158c6b6910a811f2adc04787c70f360f1c538808908462a4c03c8aad008221a404a8a8325f22a841148310812b0b1430d809b11764a4c0c394ea811f0f1c53882c50112108c5498ac308822a0c04d88bb2f124a4a044c089086a01045618239011e533c55b408f915a4aa2044c041011201fc1684089886a533c21a8ac3156e0f1c538804106a20744992832f0112364c81f40898c363f0416294031eea09fc0ba914e80f301fc020807902da0c4203cc079099602541d3904680f30f1c53881c700f202240bf8ab7012a2a0c54983bf02e254bc0838ac30b7601040b68acb048e0b6c1f08aa10b06023cab194a880f305c404a952f28be2adc5418a93077e01e40208c0b2c6607e47934171878e29c40e3804106a24fa40e8409580820f1c538817108ad01e6020831100f2041c1e38e7b14e101e604a81f1078e29c402081f303a201e40f587c90eb6071cbad953b148d01e61e38a71012a071c03c41eb80fe2adc56181f126a20ee45419487152603cc96f4095840601fea67843480fb4d8c8f586da80f3532c04d974480ef01e40f58077256e1f5c3ff87bd23be1b1c9d9853700aa0ee494089950a9221ba03cc07900ef520c03b407980ee01e414081f480f301dc03c96210475) (ReplayFast.packedGroup 6 0xc05ccf611685000e33f86850d2a000c14e829b2bfd000e001976b2e3e55ec8bb9729220a1a5c101869506663814a9a8e31041e054c0574003968e00ac34b869501a653f44db947f049e179c28086950d320ff41998e051c2638c47288e4f08ca4a7400183f11c9a388c3bb81330e0a550c4cf9766816f19fc3428695053a0a6414f831d068e3094b7c8e58807f1a5c34c8fd703562cda015c03f0056019a03ac6970d2a25ba033c6950c925be4736403f8d3200ac34b86491cda3614033876f1c7a01d401f85bd005a1ff43e087d52f4e0ad42dc82390daa18dc3138615276630446af8423077207ec22e826916e900fe01f86370c4e379a03ac6491cda1a5c03a80b91bad01d63b78e3d04721a643248e6d1b0a0ab436a85bd005a1ff43e087d5056a4ecca0592a9077201d421192cf08b9019e01586990c9239b46c282ad0d2e391403380b70242375c6f78deb06b21a748ef81b916ca1ff424581b11aa2096c4fc9430816f1a5c05b80b9a2c6376205bc6991b0a16f401687fd0f82502c03a86090b7a00b43fe87c10baa07c49d983b90faa1ca412b91c106b24a7a03acd572d56354a033c69700ce18dc3138de7280e3042033c69f0d2e00fc2dc9249024100fe4e38dde8057543403a80dd005619fc34286950daa019c01f80b7220a2084430829d064a0b1c0098c40816f02ec47b81fd28cd00fe03a80dd0fa6019c36a803f082a48243a7910509064a5a01fc06700ea037401585010cfe1a1434a8683227e102c29588f710562084aff832b007d019e05c80b700ea1a648a5924100cd07f63f184870e9d054e0a38153036a388c72985130a3616c203ad76b0d2e080c2c4802b80ea4dec14d8699044e088c00c802b02325dac14d86971caa38f418a936b11fe02ba03ac07528dd07d631487d7102a36da0f5c16d05da555447e41e1adae086a01cc03906aa26ba0e4d65b06b2513a0c7c5b9278901beb61814300de138a0b8c57f1e0105be6488351177505a664a8351178104d6a4b8010824f5ef40e4411d86a20d645804113aabe344207dc001110d02560168f8e811f023c67f835517c1023e5f0808f1b5e1a546d580951b32488ca678da103f223141a887c1195e1f9c28c8d3f2d1655c46d64095843a023e5f080951b4207e405a80951b42010c01687fd0f82023a04acbe106b2533c5a5408f918a36aa014c3550013250c004808f19e2216c04a8cf70052044c34b85c5001a008407d8ba903fa0d4463f82e903d5044e6778009012a33dc01687fd0f822ea44d28cf28053216c01494cf19dd00a6004809519ee00b43fe87c100520ee49d98cf2805300a467a8009012a33dc01688030de21ff43e0885b119e07c44628cf2812b216c0478cf1005233d404a951f19de33e41f78cf2812b337c0148cf5011e33c442e81e3091e496c8bc853719d633e424a8cf2811f00a467a80952e025a0400482e919f200a467a811326ce204c40a87d50f8633ccb5482ad011e33bc30f8cf90052179c67a965d0c9208e413e9469045e187c8648f0a822733cc08e8289022504760148cf500120ba4b548cf88227002417d8335005233d467c82e906b633cc2e08347047218443e888172a0a06641b587670faa1f9c49e8659009f0344233804e812b189c679408f99f200a467a85d10bce044c0478094822700a467a86a50c5e4f949b3408f805233d4317808f02261962047c02919ea18bc047865b02271f9c3e095671751023e233819900120bec49e828901a2013c3b381e106d500260098cf719f200a46138cf500122174ac48cf10d161b241ad93f725650026047801319ee002467c802922f233ac67a81e30aea4f8440b88190de21eec08985371382203466f4113805233d48ba86872c26262a047ccf9005233d43148cf2801333bc00485bd19ed00260048cf110ba023c004925b19e1023e67c8c2717520b640f1855914c633acacb86ef18fe0d6c0b693f702020d2c34882f1104a4b74b2c86f7127500266778c27005233d45d482d90d5a085c00481f92ace46bc04787bf0a1616fa014c0292ae25a02014ccf72c4233bc5d48cf3002600a43d487fc82074c745bd40e99702085c5f0403d8d421452006c5c509fe03a4006803d0d220bac77d8200807b171435c8fc2801b03a42e284ff001a00f4174816d229900f61a88c9f005a1ff43a981f106a21e5435f803d03a219ecaed942681d3003401687fd0b8a0d443ca8721211e0ee402a80e924de24648a8891481d3187c2e2853b09fe07f407d86970bf2241a006c5c5001a1c8421586b914f1022e572835317490036a8f800c80732e745c9400d801a049401687fb223e200c37880390c2e187c090821b15e601ee1e4968b177900e6016800d10fa04943fe879500f600e4b10821a807320143dd87fb223e200c3788039112e2ef201cd1d729a215d44e0838902262eea006d6210116171435c800d061e00e2045d51f0042533c07495c101163d7a074d4cf2c42086ca1e847315fd01ee5f4970917b654648a8402d80f61b0c34f91df01d2009c86280e9005a444401384c923be2d6409986990c8a3d7a016c0e9004e477c081802d020a1714b0084a4805b03a401386c723be152c0168a1903562ae2016c02d02071b1c361869f23be047207dc1ff24620082074c0fb23be1b0c34f86c7270a3622014c1030052)) (q (ReplayFast.packedGroup 6 0x15cc29383fe80e7000caec8055004a1aec29b86bf018a4bec29880750ae60c3418a80b70c0224dc31280730096011caad90e30106515c253837e816f000c056913901be105c1dc83ab0b9e07b4946914b248200b43fe87c11b3a09ec4458ada815b006400d85ce811b15cc04640a18006487c050903c811b015409080410a92152c092904717b650cc74986251b8a2f4a041c6bf243e0044199407580061aecac3869280e30d645044067821e410c362406380061b5a02fc35915d50176001943e80b70dac0d98767018d015e8eb89df25f101361b58767009d00fe156848b0ae631f201bc5390879008e0de952c801f000c9394005a24e000e01180050d321b5407c80030a020f5c3b640038daa001434c80f9006e003c001866b00461a5c34a917b1ada036c1cb81c701a500de01b8023000a1b542058e5f1c4e5dbc3b640378046003c00280030d2e1a5434c86d50cd203e401b80df243e0e5c0698e550eda38f493c91d9251100de34c800f00061b5433480230d2a39b47248e631caa195c1998787247a2802011c00f00061b5433480231cce001434b86810daa104c01b90b1007e080a01bc005082610540078e6d000a000c7248e630cae46c471e8e5b1cc6000c72486d508be0a0c70a843904be2cc2011ce670046001401b8415009a164c2d3800f000639b47138e491cc6397c719805d03120a2c24d80d108ca1dc4041404d806e003c00280230006105420986950d32158c280804d01b606840e58e6d1c4e39247318e5f1cb6395402e828b01a211949af83910ef2015c72b404d801e000c7368e271c92398c72f8e5b1c660a2c234805d01a24d7c0c48152806f10340024023800a00dc011804d000a103472f404d8046003c00186d50cd600143418e691c8e38942d68e651cc23974145847500ba065c32b80d10ad2101c03884310225008e73383e728ce1a5434c8563000a16c472a919b0045003e00286970daa003c0248203253600fe0ef90c8801f003c00280030daa490414180748047001434a92412e9e0cca007c005001e036c91f8023000a000c34b86d5072e109471e40239caa001400780db00061a5c34a86d500460e5c920977d066623cc22f8037882a399a011c0230c4a477c40186f1006e14dc0118005001e48fc001867f0d2a1a6436a86831ada00fca35852b050609f424382a5108d00de29b80050cfe1a5434c86830b5a122c259840b0a56196450040238c4a15cc87180030daa0014007923f01b606843dc827d0d32008c0159243006d00ae50c85491689008e0118005001e00ac8cd8e1c8057000c36a8005001e48fc06d81a10f7209f42b981af0d2e016a011c0030daa0014007923f01b606843dc827d0ae606bc34b804d004600ac02dc5a728560412026c62521c500ae00186d504fa1a640118e471c76390c1288a19168a043c57240238d323cc41eb400f8d323014002c0031c9200140118e08800b000c002937d1c12392401580030d2e1b540ee8066800b018c02f800f0d2e17ec7048e631cda016c1188e551c7a013400291b7015a396c70a8e57011a389a031c0631c11023621c81950119018e02f800f08360134015405f8006392202bc19500c5013602b9774806f000c02f8e111c1a0944707400f801e000c7048e49005708c471e400f8056000c34b86d51c12392400780370ed9003e00784091cce0f5c2808e0902a21a5402a8078801f395400186d51c121074724804d0eda003c7138023015b000c34b86d503ba0c540f280679eea080a026c0031c921a5c01bc7a5004708bc71f400f800639240648e5f028600dc37c871b001e39ac2d2804d05f604ac2808022809b013403394931c7d019e001822f1c910136340867f2b724964301402b80ae000c34b86990daa080c13c929b07ca11440c34003a4c2000a011c6950d3202b2001c6950006482c72a40039caa00ac0118695000619fc3428333065e0e3c719804d1c4e0c940dc922902f602ec323404d8d2a0cbc0018697062a04e471f8017292e452c1ba8e3c805700ac05c81bd034a38cc05c869901120134b2c81a31c4e06e40bd404d8d2a0cbc71980b90d2e04d4a4b81630262302471e8e27037202ba015c02b017206f4015869500f21a647198e5503720cbc71381a302625962015c69500461a5c01581bb2ed6013405e82d3016e019c05dc02300061a5434c83fb2b7211f42448edc8057008c03a976b009a0b4c01580b7872a3952026d76b0d0219fc34a80bb05360af44df8333016d00ae34c86d51c7a0134ba240238d2a000c34b8699014e029405480dd01c2039406b917b0b420b0c01581fb00f206ec7178e01025a05340118e1883f71a5c36a801109e638f405786d51c1238cc733814d028e1db44188e26834b1a0c0d283988357337466c862919a9054e3bf808280571a5c9c588b50405000e00181ab005504b634b8699029a051c70b83791c41000e0a9820d05f6000c1c28501055a1a5472a838f072a0c5472b8e331c4e062c0dc8079025a00b438f88030e721d0c78c823683731b540a381411c1245243b641ab8d025a3a0a9ce550d2a0cba001c1ab0006054cbb586d500561a0414e89b723465a3a0d5c00302a65dac386802b0d2a0cac72586810daa004c61282c703ca4dbc9ff415381721a541958697040638e410780c12b6210941b08e4a8007) (q (ReplayFast.packedGroup 6 0x4206dc0d3008600b43fd911f0ffa1f543e082fb070a036c06f80e50b762314b76869d0c5252b480b89c326c615cc0cc81db08461ba425e856881cb034c06d80e1808604841a88dfd1619037e06d80d3008600b43fe87c1131223145b640db81b6037c0698043005a1ff41ac87c115b20d6424e96ec81bf0d6410d40db86b21afc29080d3008600b440186f12d69034e2de80d32b821a74b408aff005a1ff43e0813f2d96095c2dd93b328162314ad784dd095d034e57f800b257a156c06981c901b60ba44d940db81a61afc574833127ae112c15040d3a7762bfa059d4cf01664904a1a974f222e011cbcf40b381a6476406d81c7238a084c45780b301b616140e380d301ce4764457818501a608744ee40b38ae60d6c10e85a508f612d4059818500f2010c2a640db81a608748ec91c5115e52a425a84a1030a0cba069c2c3057a071c031827702fe22bc0b385f70fb21594a5440b7851a571c05b947701be034c6e040b781be370402e8bfd00f2036c26584d506a202da06dc07917fa036ca3a816d25ba575c1769555127616a206dc0df1b8205148068da70a82036c05bc0b7198d037e02e8de51bc237a4314838501be47a4634835b0d52270c40b86f11142277206fcd191bfa51da06dc35117f902de6f28d4d091e37a40b68de11816230424a8da709a24d4c3d88573162a2754017801b016a02e405b40d38b2600aa066c5590001012e280804b18d6273c6a786a301a61b0440188050de21eeca718f5113825944315862d031a0334b7a808081a7152c55c404b809623bc64a80d30c525a9c9ba40d38a96047a025cfc9009618a4791404d82d2249c01687fb223e200c37882fb01a6332448f86290d3a5a24b5590e30dba15e41c382890099034e013835126260d4406982ad2d562ffa069c3510132122c1548bfe8133026c310818705060264a4b91dc81a3369c6568d3d00aa36a431490d105524dd4156848b0ae60d4c63e8b48818f18a474f80551a7a123c15440c3852a2db2042c0850eed02ee05d805d050d02ee6808bab1a0e034467e80c719c2340c06180bb0fce5a2c67d40d1850e031c4a4904d181623044c740c797560d640028b188177031c42e80ba8193195ca8040c79a0a031c0648cfc818f004c5d5835119020034047802d0ff6447c3fe87d5018e3402064c6bf1a0234142de802d0ffa1f04a6f40c7a27a341a062c1f91755030e0fc87c1118a340205dccfd03f2023c05d93b11a0902ee67e81f90176041c97e8009021e299205dc08f261a1f243ad953b18ae30a2001c003026d02e60018644816f000c4ab40af80062fda056c00328c5028600183b2811b000c28c408b80061cb2041c00324ed01d600183a88017599c005406d8d5e5eba035d58b18a1012e1a88b848057000c466400b8006449c4b9855b012600aca8f800b074216f4493402b89960f4c975926700564904035841b08fe012a035c4cb07a64bac223804b82ee15ba015c29112e603cc005832f1d62156c933902307a64bac8698fd90006132c35e80170c92401439f90d921e25c74131907d073e023c82981cf02460822005c0030016129c933802b02ce5cb44e592cc8057132c12684470add0056185948e8017532c00183d327364bac265800b076e2f8c5e8400b8006495cb33960301a600541e993c325d6499c00b841b2482011c8cd914b22723a141ce80a726ca09240058d9d092d005e265847f259a12147bc40158186080a005d1fd005600b440287250d7e4904aec800b00223ac4933806d227644e405380a5015230642c8929100060f4c9209139014e029406f913b2bb2306475892670096005c035801507360c24189836d04164f241e880ff0d1a13f40838d9d02b644047ad859921824452036c00b00220f4c02392ea802f452c1c79149128e43ac00b821909f9012e1e992410c424a4c74284152949002e91f923b184248fc90f80a52bb2029c60c80df009207c401687fb223e200c37887fd0f821afc02581a70016104c2a8807528da1484036820703be4ccc0908ad900f62ffa036d21f014e01b203ac203254250344c28521024201ec045404ba47e487c05295d9014e3064054804906a20d7400584130aa216440258203233a4a844c291e28097487c0538049009601b630f95272191012e0548279040e077c99991e2801748fc90f80a52bb2029c60c80df0152012c2c8800a8097000c35d84c9028a01b2015c02b23fa57640258075009248fc90f8351014e029460c8083048e152c1ae4083a64a48340a2805480eb012c8fe853712e60042025d1fd00961dd403a91fd247e48ec90f80df184214dc8b98640809701d48fe95d90a6e012c0248207243e077c05380a901be049c9928640809701d48fe924100561afc04181d105d20db4abc8055011a012c89d8528811b0044920808d015e07e49c78fd6811b00b43fe87c1011a151402a86bb0a6e01ac4018743046a083419281331fee02847eb84a70b5a159c22c40a18f822314ba78aa8811b2a2c4d28a8e8107004429b85490a86152c0f184a720f216b49c785832c8501d61a8802a80e707e4086402b80aa13440018055004a1aec29b802d0ff6447c03983f507fa101c2058fdd01425284015869306160c340468c608057490402a86bb0a6e1a3c2e780ad03da07a489d914b1b3a09ec0158b370b66) (ReplayFast.packedGroup 6 0x200c3e58c71004a46cc1a98054804304a4bd94017807600b40068017070a0044b108020807b2c4c5918ae6804302543fe88050f76200c378802103e201341a8837b007a15140338043007e24940274043984624bc03d403f90061bc401f8043193101ee04a88050f76200c37887cb009e01ec8f880cb193101ee01f80559646336a027cccd0196325a026c6bf012a200c37881250a420484025803f1785010e40186f129c6141431789ee807f075499e831b1035009601281d5283500ee0068013012500b60068027005a200c3788017002237f4a678af300760134092403b802200340138017007e37f4a67802d0ffa509c02181f10042200c37887cb05ee547c01d4043805a1ff457988030de2010c026835100ce091a026c6bf0a420484ae781d52d162b74a8f950a8097538cb459342807f003400886bf299e0f3a01ed43b2c52361432c94e326ae075406d403b8f2a509c27386770ce62bcc88d9223098a07543178659024203243624027ac42004200bc011299e4af4006c0170022533c010800d004e3d7a012c6272331004ea678010801b0044a678011002e00848ef88030de2588401f80252cf60acc312865f091600ec009803d2d3e003201ed5cf2cf60d5c692403ba95245cc2b9855b28820d6c8ec82d5286a00ea012c017007e0044b10802103e2477c3fd911f004a012c01e82ad238a47641ad91b70146463c8918e070ae618945b2941f295100f6b10804b23be1fec3cf88030de21d0cb138233098a197c312820d16ca122c79b94a900aa00345a686010ae6284c57b812307ce00f2025c69d00262c8406191f3098a08345b28f370019009600b803f0022477c3fd911f10061bc434e85b72d5607544e19689055a0d6c24591d900262c7c00680251e7900fe0089621043600440108351004e0d64587403ba68a5d3a001c003002f203400840038022533c008803b07b20044010919d0326059c013939b1816274caf884cb09fa000c0b9817b2bf600fc0259139002d012e05486f723c5005e00895fb0d7e106c7ce8017001a0cba01fd5632e5a15a201dc0110042132c82385db00c50046027803b1bfa004401f812106a2330a01fc07b009e012c01d803f23be1fec88f88030de2004435f809d06a2331402684ce813b477c3fd911f10061bc400886bf0a420494026d68b07920134068403f8022071c0598dfd013a08544988ecc8077012c02786bf007602cc47984a7065e52a405892e680770044a0a8011007601ec027804b1b7a02ac6618ddf007e0d6c9fb80350d22375c91292dc807f477c3fd911f0022463c769857326a6368a01dc0110096477c3fd911f10061f2c027807b0d7e3e0c062803f1676031c5918cc51bb205b4aaa803506b6220c8c783df2da100d60b682ed27ee040401d834b0d221a2c347918704424b7438993ff006a58646048b14807f477c3fd911f10061bc4b1a96ab2d1200fc05c40c58d3a004435f8dbf1372270c2b9835b1222252a025c04f00220314059804b1b85031600896f0809700445ff804f009637f476b404b8b2600445ff804f18d65bc4764804b0c42026c00583511b0633244688023018a36a2025c07b0022379c6358ec9100a1eec5ff8de3139e013c1c28d4f0096123c02a8da91dca167428288b702da15cca3d8d82818f00448ef87fb223e319ca6086f50ae65b4483b8dd8818b0f7c0f540b98022012c06340aba3be1fec88f801118ca530437a94ed0ae6375c83b8da2813b00446618cc52b9e2c22027c0112dca01ec027801103c216dca41404f8d3a01ec009802d0ff6447c40186f105f6004468a89511a2e5aacb4489c32c6a0abc0cc804f0ece0dac1a78011281101ee02e800f002223cc8bf402782da009a021c1a9034d009e2b892388023027426585bd002200b43fe87c1013a038408b8115004e13dc1dc93b3283202e2013c09d0086009c070807b022a13d4823979680f70274070811509ea037c0218027002200b440287bb0ff6447c40186f102f607e482383d101ca0d3c0628121013a034caa0807b27c24f1c055956e81cb2e445cb81b510ae5502070c0df013a00b43fe87c109fa0ee49d982b481bf00b43fe87c10bb20ee406f809c802300b43fe87c1013a034c00881f10bb20ee406fc4fd15b2041c9da40b9824232241aa80b91a3902762de80d301be00b4070809d01ca1ffc01c82e901e603d407c963f01cd03e634e81f481eb459410d40f3a9063392072c02d0ffa1f04a2e867101e50276070802d0ffa1e543e080e505260efca2e809d0ce20bdc19040e581a60044069802d0ffa1f0407281f1118a37f464c40e781c2034c67481d714e5039607080df005a1fec88f87fd0faa034c07280e70d3a03cc07a834f19ce270c19c901681eb0d3c67240f3805a1ff41df81b10641039e0728d2901ca034c01687fd0f8217449d9834f01f9039610a802d0ffa1f0406980f481c3038406980df1a7205bc69d869d005a1ffc17481f51a6d038606f80e101ca37f492340e581c237f400494831bfa002401687fd0faa0fe4a6940e181be00b440186f100861afca6d943b01660644070889717b5038601688030de2037ca1d86bf0086536c059819106a232a4b458ca281bf017402140db992e0d445e140d3800a010e0218c3300860384069404381b6034c021802d0ffa1f0446281f1001e)))) (q (q (ReplayFast.packedGroup 6 0x197201fc05d003500d60a295fb1ea6006e00d80c8804300840684025802600bc061401b805a009400d402386b2008a00dc0b7002604fc29b816d00c600d4311803f0d2215ac2b78b15003654bc06a403f82da5ccc1a4834d2c0e0a8c00c80d502f205fc0df8841097216142d64035899651ec2b784f70b0a58da012c0130049008e0098023005f00b40098052805b004c049402380d20d5401140218186004e0b68012803b043c03c4013800a00840c08013104e554ca3d856b2a863fdc3448691015e557c20d4013802602cc00e802102fe00b40e2802e805b0d2c1a482410d2221042c2856a8043004c059801d012e02440168585006a161c0104035802602cc00e8097005a0244017402daaa600b42b5402f802602cc00880050b0a224c0268094802700ac02e94cf016e005c2dd816d006a013c17695792aaa00fc44c805506b600bc413856f0ae612f43488e8d069a08e4a5e801105b2004a017c05506b605b402782ed2aaa55e400b80350846021caaf95152bde220c05a842d090200bcaa986890d1a052437f860680ab013c00b816d006a0d24348856f0ad600bc21185732bc602d2027c16d00c6013c1a5834904e21a44178817f030215bc2b58b150902006cb0c81450231013e0b6803506b60134138834102fe2d540cf804f104e08f4928404f802e108caf780b50d7202847b4404d86b6005c0b6834d0d221a2c34782e90ade15ac211955f00ce2044af782a70c0e02d201ac05d00aa05b40158035017255e4aaa802f0d220d340a5824307f61bca017c2ed2aaa00fcabc856f0ad6557ca8a8b15090200bc2e595df02d500fe268803f0ad500d6026816d016a533c05b843100ba013c01a8017018a01ec4828423272e032a026c02b0099015602a8355002101ee05b80b50b72013c01a80c51255019e1a6834b035a0d0a01fc58f0b1a23f201ac04f091e00fa013c0b3016a019c05b80b501a64c3403d87bf0f2257e4013802328fa00d2013c359008a009a033c07b0c5e019a03dc07b06b21482029cdfd00a60704214858701060362029c079000e0cbc06b80b70406034c7b5815f038e02340b691c500a6037405140d7ac42071c0b680d702fd03660e0822a8107020c2d84007843a071c00381072e9e49041f4817d203a23fc03c406780ce0d6401a40d7838e0cbc06b4007820e071c0be80072e9e08744cb924100f23d74059832f008b37f40644007838e001c1cd974f22e6071c0be8063110201140008079029e160c80e4007ae9e45cc06c81c7182e22bc0c2800712f9035e1ce806301ae09dc07b40c78a8215d41b084b0817b157c000409d85d20272055c0eb284102260de8088814702cc9a5409f81ce036a04ed73309b5012e29e82e48023004402e85208023004400280a280231954218804b01e6034400880b3024a123c2188035299e02dc04f809d018e02f4055928f01de15cc94a842308761e243f7865881df27043da87b30f2a5c8a05ec5391001027e0a280ab00f201f62a088008097028ca6780b7006a02d402580d10166049424787371f6215d41dc80c7294202aa025c035016a18bca6780b7014602f4025809d018e005c26f8fb111da25b4aa8848f091a124c0cc828f013d012e05180350caa533c05b80170022051405586a701e601f405a80ef0fca012c09240f3814603e432a8011028a02ac265803501e60ee482392df024a14dc07a40f3806a533c05b86550022051405586a701e6005a07cd4cf016e00d404e80c7002e03f405586a7097e03e429e807881fb028c04e94cf016e005c01a9385024a123c28740f98b76139433e879705ae07d207ac48f100101f688f87af00f903ce2dd85d324961efc211911f12524b32077c4cb208e0ee4a0c88ed0f7e15cc3d792cd0846276c00b40e780ba032204ac35500a9005e00b94830129000e0019546816f000c05b40e5800606aa070c0030741037e001903480f3000c03c40db80064d1a05ac0030169034e00181ba81a3000c5db40cb800622e2064c0031265031e0019348818b000cb7c40c380065a0a05ec00311b502e600189fc8163000c65940ab80062f9a051c003179102760018bd8812b000c693407b80062dca034c0031649019e0018b7680ab000c697404f800637ea026c0031ac1010e0018cdc807f000c6ea403d8006326a01dc003194d00d60018c12804f000c57d402380062b8a00bc003002e009c6fc89ed016605b46fe8dcd05da55546398035012e048401192d9017a045c03c83df1b1a59946d940358006005c01389ed006a03bcaeb82430bf100d60018027002e05b4176805d00d215ccaaa8df5016637346fe8df913da120449d88831812356c2478737006a02d2016c4d70291009e001959c804b000c12b880d016d0086bb080bc802f000c10a8cd48027000c6398c770c5231ea008c00318261274290400d83ca08940ec96788007000c00894cf001a0d8c00680931ebe005c009800d0022477cae788030de200841bd968b2a3e2c02010c6292b9e00b41a88f231599005e00680272235004e01680110076005c0128013004202543fd810919a2447c01e8f1b16cd00f6ae786291616160457a4025802e00ec0168011299e31c4010809510061fec3e5875d007e010c012803d15f21c3c5ba404396da2dc457b89bb161900fe01f835319a65ae466b403f812a) (q (ReplayFast.packedGroup 6 0xc01381f9001e00cc01280010a02001c32a8327005e046c09188fb0086418c20a840921aa3b1c82d88350a1a41a2021c003001e0c9c0128007024623ec08d837900863e640b88141247e40aa021c003001e00cc0008655064e105420490d511fe528c1ca883500de3c22017c003004e07e40198655001e0c9c0008025005e0de4a4b813b1fde105486a8eab11fe528c1ca806e805f000c0198655001e0c9c8318fb9280a04f2003c027005e043c188802f000e00f6083803b80c6003c0b6804302fa06043488271279d001e013802f021e001c01683d4805f00bca678003007a00bc0138351000214dc01d95db0006001405987950f6a1e4c88f87990de21f1400080270a6e008402f8057019a011469e8d97091e59440d78da31b521aa4314804c808b000c3ce875b004e0be439387930eba000429b804480af000c0078327000214dc02b405f80060014059800f064e0004013853705b2015e60e8c5b18762704635857525c2134462840458246055c036403b804e0d4400184bf097a009c0028043019a00ea021d757000a05b404482ed2aaa15bc8d3804e807b000c0178027000214dc0198005007a010c273867b097e4eb40668a988087000c0138655000214dc3cc87950f8a1ed401080cd02b900f6a67802e80670874001402f80060874001802706a203341ea802706a209ac001802706b20d440078327000214dc01788730f261e743ca875d0e4e1d6c3da803315ce2bf4015857513822baa019c003004e000429b82d9024601b40ab953a805f009c049802e80471a94353808e801f008c001800f006645a2011c0032852008a01dcc9302ca32b201ac0cd1961008e00186cd0d66009c0198023005f0d441ac8b048047000c0198025284e000c019802706a2009c123802324f500b61a88026801f00bc0168399073a0a740078f85059d00be0198002805b000c0198003005a0874049402d80060e641ce829d28524752007c003273e009c0669429001e0674071802d005e00d401e80430076070a021c02500e2009a01ec0032c563b9c013403b8006000429b818e806b0e0c013402f8006038c9cf962b004e1334101802f011e21e40359052805f000c071962b040600bc0609052805f080c01380250046048c0398fb4805b009c1308027005e00b41ac8b2a805f017c013402d804e0094011968c804f000c0178035004e4e7c01d8bc30d6a134c5be4027800600d40178041043a04940128bbb004e2f2c6318575097e22ac01680010a6e0c9c5be81232b2e0b748b08731172611a43d087a70f460d9c1b487950e4e1edc0ac80810e5e4e642cf80ed02da408c7d0403b8d9a000a01ac003004e010410e8125006a00f4b15942917fe2e1401d8093049500f6001803d043a446c0018121004e087409280010a6e01fc579403d800600d40908027043a04940008537007a01fc01fd4cf17fd00f601a94cf17f500d60018121004e010410e8125004a000429b803517b601fc5eb803b28522dfc0499597172900ee0018027043a0494000853728da11b42458160806b000c09085bb004e010410e8125000214dc25f83bf2ac21e4c3cf803500761abc8b0867d0ae60b5c1708ba5000608740129553012605b401992e92cb100ee0019429171d00d60018027000214dcab087950f6a1e4c3cf821d024a50a41df80bf097e16ec02086a70aea015c12980670b3a45842cf8511052e062c31c833701e2074c1738491113a0202013c003005a000429b80272c562f7c02e8ad7027e00f2013c003005a00bc5de821d024a2f94a148b810242009c04785c10c4e3cea013c003005a009c1dc8025179a00bc5de83bf17be087401f93a8804f000c10e8125005a00bc5de8be5004a2f3402080010a6e50a401384150812103ca028043027a2f7c9788ef31fd21ed40a39650804f000c016800100820874092802f177a123c01a939f0d6250a4012803b0826101496b807500862294056827302763a940b880268087000c10e802d006a50a49f8803f8c3e2b5c049803d86a62e5a01dc003005a0874092802f177a123c87c4035800600b4047821d024a00bc5de848f000250a45c080e909a600d40f38b9706ca2fa201ad08b081e4202017c003000a00d4017821d00562b3c092804128520b2a01ac003043a2034002802b124e000c10e802f008200ac4068005005a0d4c101942903ee408c5bc81231f7100be001821d005600140168b9706a62b5a016c0cd0005009e7b183951d29009605e80028047000c357812305b2000429b810f1f1a1c8c3af8155255e0c0a010c5a3275900765f28bb51822031c5c5401ba73e000a009cee3209e08c4852401181f6000a005d25b0007008400580b3008a000c055800b805a03240098003001600b40088079006a0d44017835d0162010c072807b00f9004e02e801b00265d1c0014013802600744b18002803b004c001803507b203842ad8e2b22322b4a009c01b002200741a880130085007601f802700360044016802f016a02dc00180350b160d4406f40178d4e4c6c9cc40038006009406440038022000c011801306a2007401d40038046004c03483510086000ca6780b702ca00f41f780168047008c064407b86ba123c01e4069804200be017809e80cf12fc35386e880ab15cc2b540538d1a13644c7404f88de15ba026c6dd18ea) (ReplayFast.packedGroup 6 0x3dc00580150b56017408b4015802a03b404980f9002b001c0768015001e0ba400f81732336017403193d1069a0454187826f0c09007e00380ed002a003c174816d01d5005600580db000a017400380ed0016003c7c1806b01ba045400f88a5080a00542918075011600c4028870904f5007e005804d020a03b408c806b003e03f407d8039077e402487990f906760bca00fc0ed02e6066c80e817501e2106caaf801e808f010458b804680d7001c00580ed01de1714b10800f00d610140f9406b81da171484780f680cb428c05d4057a99e0de40324049a99e0262023c359010d00b601680ca803f05ec00f8038805f003c003402d891e02d200dc35501764504004401986aa02e2003c02d01c6001c026813b2b86554a009c05d01d100362dc80bb017e002425f89130fe60efc8be86190185001e00d812901c6013406d802f00d6001c05d80090026006402080b7016221e4acb800d00dd006600982d922de02b40248879042e003407a88588027038c29b80a3013e025c355835110e601c43c9800d223e1e7c83e8ef70bda4f8403e400781c6036c00c800700260732003c0e301b6001a00cc0e3009a015c04788f500270064009804680af04a400c802f00d6038c0268355008225343da87952732041c7ae805727f900be094802f00d704941aa812501ae02041a88879001a0d72017c0e3009a0064017804781c6036c02680470176002403e8049816202e416c86af02463e343af8305042e01ca023c04706aa301c43c834f001a2e92023c355171d00be2ba80bb011e23d4009c21706c2004c83e4019825204ac0178019022a01ac04a4019808e0064112804908d5011e09580e3082a43940949139009a103405380a50152089c2c886512e3a023c0938d2b0cae42b2017c0e30252011c02680db005d04ae071812b008e452c096412ba48204a408d812b01c604b400c822508d504b620a812f227104aeb109241009248ec7fd401383b25264a49801282530394071403b971e0d5403e401d80765934058400180020072093c00121b9047e000966c8073000401c41038002040a08ec00129b1046e0008b2882330004b9a411780025afa08ac0011719044e000870c821b00045a141098002266a082c00129b5019600080648203000457440ff800229ba07ec001190903ee00093c681f3000457f40f780024af207ac001149503ce000954081e300047f940038aae000a077c001047903b642e800281d70004b2740e98002596a073c001164d03962b0800281c744dc00140e1a2ea000a06fc6b500050376358800281b7157c00140d9800233a206bc0011a1503560008d1481a7000464740bb800202ea068c001129d00260008008819b000467140cb80022e9a064c0011a2d03160008d088187000453040c1800229a205fc00114cd02f60008a6c8173000453940b780022ec205ac001176902ce0008bae816300045dc40af80023432056c00114d502ae0008d1e81470004617409f800228da04bc00116f5025600082cc811b0004568408980022c72043c0011409020e0008b1e81030004615407f8002343a03ec001186d01ee0008d1a80f300044b540738002348a038c001182901be0008b9080db0004645406b800a060c0318097265100a6000802880d30004004834f287a2e5202fd43d172d015e00089a0809b15640014045a2f2000a021d589000500f662b800280770004b9f926a806b0004004836116fd00ce2b5856f09025e0a017cff722721bdcaa9402d93b2000a013c0030002157c171402580025702007c0010651001e62e8001800608740018001000a5844003911a8003000c01280270002043c0178165001e0174b159414804b0094007805d004e024c2cd40018006003cb158001004e14dc0168ee706a204fc123402d80ba003e001802f000e009c012800f15222aac0168ab503f2033454f80bf158100b60138007001e0d642ee400f800600bc0128007001e0c9c013802d1896043c0b2835118ce07bc611402d805a001c18b402d8006009c01682d9005e001c019810f067a011401a4033804e00b43ce875b06b2001c0128d7f168207e4a9d803d287500b6001802f004a001c0078327004e00cc01680431afe07e40668d6b024600ec8118fb8807700940178007005a010c1bc8203007650ea021c003004e00cc16c8007021e4e6419e8035819a3692019c003000e003c1938027004a312c0879399019a3152016d4cf012600b40018007004e0094652810f273200d2017c003004a001c013802f1a722a040878043273200ca021c003004e001c0078327187e0b6454080251a72043c0228033819a3502017c05d012604740134007805e00cc0f7802f000e0094013802d06b2533c581402f805e001c012803300560014a13402f800603340018007004a010c01380331a6a003c0f181f9064e30e453a8d31005e1abc69d85752dde4d5a021c003008601340668007004a00cc0f1848f1ade000c01381f91302001c01280cd1ad101360018043000e00940668d648087000c00380250066078c00085370086360c03f8d7c8087000c2808007004a00cc0f1848f001e0c9c01380010a6e00bc51d86af009a16743da87b700861f043d1837d0fb901360038025006606dc0f140438006003c0138025000e07e41938a3b0f6a1f04462944a805f))) (q (ReplayFast.packedGroup 5 0xb602780b0803f049400f80ef2c322442015cb8f012e2e040da802186ee0482001c0070005007e063834f27d22e92001c027003e002c001812518222f5c2a38031008a2f9200fc0270016000c00f8025004204940168009005600c63988141260100b615881b50fd60e34980876b0f76167c2b9835715ae2b7402684d12b25007e013800b00060494083802d17b602c42a382b7003e122c2478bcb0136046c024402d800600840228027024a00c4245802d0a5e0454024403180b202ec15b801e805b009c247802d177a2eec0da9302804300bc06f804a8007000c01e81008007000c0188021007a2e02018c03d171d00860138021007a2dfa010c1210d4e008436e80ed29ed008629e88130f2a001401e8b7d2ac2533c5c24017804e00d45ed400b801e010c0138017001600cc3ef812500a600bc174800f004200dc5e98c630062023a01bc037002e048400580330fbe014c01782e92d520adc02840338042005c01f80270066164c01b800b0042005c6038bdb0162151c0da82b71d7a01545e5811500ae3e02019c017001e00ca005c0370016005c076812500a206d415b8055805e0084029901b0226043404e809109d1014e00b800f0086049402881b5002201340298065230a535a029c0271f29014600b800f006e02c407080270012010c092804d0176013e24e8c62809714dc070403781f6009c007802f002e2f5c608802105d200dc021812513ca00c45f2403786b650f4017403380860492010c01b01ed005e00b801b807a00ba00bc0f7002e0d54007802f003603ec1748021006300c40194021804e002417f81088037009c1a8801706aa00240108007008a02ec00d86a70aea279431a86332622012c0c5805a806713440b6856f0142013a018c027013605b4274805701d5005e29f802706aa002403f8021002e03140b280cd07de02ba00bc02700420d5403f800906a20d7406880af002e00ae02280ba802f18a400b816d00a60152010c04506aa009c003800900fa01e405d80df0a7a010c1a8939901a61e6417487c5004201ec012816d0692014c019401f836a202c96a40158c6e520c006c0070c6e18f4317863f0c4a00bc06f8043001a02d4070807f0a6e013406d80bb00120d4400f82ff00d900360219621004e0114ac880e1001202ec29b8015001a00ac9e987990f8a559c06a402b8166063c065400dac42002435280c10082030c2dc84ed05ea003200fc0370e624c044f280cf0312050403b4015818a049405f80cd0b721492007c0df005d001e00382fb001d002e00f8015095200bc00580150b56007c015811d022a10243b489d701ed007e00580150b56) (q (ReplayFast.packedGroup 4 0xef41e1800f01ce001406c400d83f20034ab3400f90261f3400a86db0bde17c42388061042202141f6400d8f8e1f243cd875b1f790026004805d00010026004800d00162b6a004c001005e009c008800f008a004c004803d0082049408f835715ba2b5c00a8c6280230094007c01b0082049430d8045005e003c0708011004e003c0708537008a004c5ed8be9180e16e49e280051795004e076805d01ed00460098027001206d429b857522fa4c042cf879506b61ecc88f93e10c4a564403492f9287a00e2006c3570013002400680ed01ed003600580b30012023405b85b929361efc88f8791008a02c405d8023001a4f842f88125007a040a004c009001758840004009816602c40088027001214dc072804d0002010409280bb0c3645f463187950c4a4be4ac880ca80071954000c001299e000a000c001008d000e0008047000a009c00080030082003c00580090172030406181b10fce005c02180be802f5a2c05e400b80020f1a001c0ff0003009c000800b021e00a2000c045004e002c001801b00020d6c0348003003604940058001002e007401680b4803b000c00d800b0002005c1ad943d01e6006c09281b500060d7c0108ba0802f0d6c5f480bb06be017a000c12506b6041c00e8017000200ac00f8be906c202ea00fc125003e) (ReplayFast.packedGroup 3 0x483550006000402e80f7000a002407680ab00ba0d640414005800a001c006800b00060174064400d86aa0022003c00906aa002c002800906b20222002c027001200a40038009000a043c00c400780120014087817b000e002400281f905d2043c1aa87190179001e00481f9261a1f043df8009000a042c08880070b720bd401d80670d4a003c26086e8800b002400281f9276a16e4ab387bf0f8e1f243cd875b05f20d5433d84eb077a0f0c05c88130f9a1a9400a86db0bde003400784bf2611003616f84c30dd1001600495670012003429e81f9276a05942dc87c70f921e6c3ad82f906aa19ec33a82df09d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35497 : (runProg 6 (evenMask 217) (s35497,get4 s35497 0) p35497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h76 h78 h84 h90 h100 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,Z7337,(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4769 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1817,(R (R Z5408 u90 90) u117 117),Z1817,Z1817⟩,⟨(R Z2662 u116 116),Z5974,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4219,(R (R Z7610 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4856 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z5512,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6733,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4346,Z7827,(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5224,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R Z5621 u117 117),Z2189,Z2189⟩,⟨Z3359,(R (R Z6876 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4562,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1604 u127 127),(R Z5318 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2427 u45 45),Z5777,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3665,(R (R Z7126 u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3967,(R Z7449 u28 28),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z4788 u76 76) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5427 u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u126 Z2818 126),Z6178,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4256 u90 90),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z4874 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),Z5544,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3021 57),Z6755,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,Z4398,Z500,Z500⟩,⟨Z1391,(R Z5243 u117 117),Z1391,Z1391⟩,⟨Z2226,Z5645,Z2226,Z2226⟩,⟨Z3427,(R (R Z6915 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z4611,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5337 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5802,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3718,(R (R Z7186 u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u76 76),Z7508,(R u1 Z44 1)⟩,⟨Z1051,(R Z4807 u76 76),Z1051,Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),Z5462,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2848,Z6450,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R Z4290 u90 90),(R (R Z7730 u52 52) u116 116),(R u7 Z336 7)⟩,⟨Z1217,(R (R Z4898 u76 76) u117 117),Z1217,Z1217⟩,⟨(R u57 Z2091 57),(R Z5571 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6797,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4431,Z547,Z547⟩,⟨Z1484,Z5274,Z1484,Z1484⟩,⟨Z2249,Z5722,Z2249,Z2249⟩,⟨Z3509,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨Z794,(R Z4671 u127 127),Z794,Z794⟩,⟨Z1731,(R Z5367 u90 90),Z1731,Z1731⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z7220,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4038 u76 76),Z7558,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1090 30),(R Z4827 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨Z2907,Z6674,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z368 71),(R Z4308 u90 90),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5205 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5599,Z2145,Z2145⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6837 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4459,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1560,Z5301,Z1560,Z1560⟩,⟨(R u100 Z2285 100),(R Z5752 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3575,Z7079,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5385 u90 90),Z1757,Z1757⟩,⟨(R Z2610 u116 116),(R Z5858 u117 117),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3823,(R (R Z7263 u52 52) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R (R Z7375 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R Z4774 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1849 100),(R (R Z5412 u90 90) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2732,(R (R Z6022 u52 52) u116 116),Z2732,Z2732⟩⟩,⟨⟨Z247,Z4230,Z7623,Z247⟩,⟨(R u7 Z1137 7),(R Z4861 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5517 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z443,Z4362,(R (R Z7844 u52 52) u116 116),Z443⟩,⟨Z1368,Z5229,Z1368,Z1368⟩,⟨Z2198,Z5632,Z2198,Z2198⟩,⟨Z3376,(R (R Z6881 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R Z4573 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1609 30),(R (R Z5323 u90 90) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2432,(R Z5782 u127 127),Z2432,Z2432⟩,⟨Z3677,(R Z7134 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3985 u76 76) u90 90),Z7471,(R u65 Z30 65)⟩,⟨Z969,(R (R Z4793 u76 76) u90 90),Z969,Z969⟩,⟨(R u109 Z1899 109),Z5434,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2827,Z6246,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R Z4263 u90 90),(R Z7692 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z4885 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2068 100),(R Z5550 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3031 57),Z6761,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z515,Z4403,Z515,Z515⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5258,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2234,(R (R Z5649 u117 117) u127 127),Z2234,Z2234⟩,⟨Z3441,Z6955,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R Z4618 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5342 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R Z5806 u127 127),Z2489,Z2489⟩,⟨Z3727,Z7198,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4015 u76 76),Z7515,(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R (R Z4812 u76 76) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1956,(R Z5469 u117 117),Z1956,Z1956⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6526 u52 52) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4295 u90 90),(R Z7738 u28 28),(R u7 Z340 7)⟩,⟨Z1228,(R (R Z4902 u76 76) u127 127),Z1228,Z1228⟩,⟨(R u121 Z2112 121),(R Z5576 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3107,Z6806,Z3107,Z3107⟩⟩,⟨⟨Z553,Z4436,Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),Z5279,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2258,(R Z5739 u117 117),Z2258,Z2258⟩,⟨Z3524,Z7039,Z3524,Z3524⟩⟩,⟨⟨Z804,Z4683,Z804,Z804⟩,⟨(R u100 Z1739 100),(R Z5371 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2542 121),(R Z5846 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,Z7227,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u76 76),(R (R Z7564 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z4832 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5497,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6698,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4312 u90 90) u127 127),(R (R (R Z7764 u28 28) u52 52) u116 116),Z387⟩,⟨(R u121 Z1274 121),Z5209,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),(R Z5607 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3323,(R Z6845 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z631 78),(R Z4467 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5757 u117 117),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z4714 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R (R Z5389 u90 90) u127 127),Z1779,Z1779⟩,⟨Z2625,(R Z5862 u127 127),Z2625,Z2625⟩,⟨Z3828,(R (R Z7270 u52 52) u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7407,(R u1 Z18 1)⟩,⟨(R u20 Z921 20),(R Z4779 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1857 100),(R (R Z5416 u90 90) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6058,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z287 78),Z4243,(R (R Z7628 u52 52) u116 116),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),(R Z4865 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2045,Z5532,Z2045,Z2045⟩,⟨(R u121 Z2963 121),Z6744,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,Z4370,Z7850,Z460⟩,⟨Z1373,Z5233,Z1373,Z1373⟩,⟨Z2212,(R Z5637 u127 127),Z2212,Z2212⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5327 u90 90),Z1638,Z1638⟩,⟨(R Z2452 u127 127),Z5786,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3696,Z7147,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u76 76),(R (R Z7486 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z982 20),(R (R Z4797 u76 76) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,(R Z5439 u117 117),Z1924,Z1924⟩,⟨Z2831,(R Z6310 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z327 71),(R Z4274 u90 90),Z7715,(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),(R Z4889 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2072,Z5556,Z2072,Z2072⟩,⟨(R u121 Z3046 121),Z6782,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z531,Z4410,Z531,Z531⟩,⟨(R (R Z1445 u76 76) u84 84),Z5265,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2239,Z5708,Z2239,Z2239⟩,⟨Z3447,(R (R Z6980 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z765,Z4654,Z765,Z765⟩,⟨(R u65 Z1701 65),(R Z5347 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5811 u117 117),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3756,Z7203,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u76 76),(R Z7527 u28 28),(R u65 Z68 65)⟩,⟨Z1077,(R Z4817 u76 76),Z1077,Z1077⟩,⟨Z1963,Z5475,Z1963,Z1963⟩,⟨(R Z2876 u127 127),(R Z6550 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4300 u90 90) u117 117),(R Z7744 u28 28),(R u7 Z344 7)⟩,⟨Z1232,(R Z5195 u90 90),Z1232,Z1232⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5580 u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z3121 u116 116),Z6814,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z561,Z4445,Z561,Z561⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5283,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2270 100),(R Z5743 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3559,Z7044,Z3559,Z3559⟩⟩,⟨⟨(R u1 Z817 1),(R Z4691 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5376 u90 90),Z1746,Z1746⟩,⟨Z2560,Z5850,Z2560,Z2560⟩,⟨Z3789,(R Z7248 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4190 u90 90),Z7584,(R Z163 u36 36)⟩,⟨Z1112,(R Z4836 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z5502 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6719,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4316,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),Z5215,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z5612,Z2166,Z2166⟩,⟨Z3335,Z6858,Z3335,Z3335⟩⟩,⟨⟨(R u109 Z644 109),Z4531,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1582,(R (R Z5309 u117 117) u127 127),Z1582,Z1582⟩,⟨(R (R u109 Z2347 109) u125 125),Z5768,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3633,Z7092,Z3633,Z3633⟩⟩,⟨⟨Z864,(R (R Z4719 u117 117) u127 127),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5400 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2635 u52 52),Z5866,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,Z7286,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R (R Z7421 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z943,(R (R Z4783 u76 76) u127 127),Z943,Z943⟩,⟨(R u100 Z1866 100),Z5421,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2812 126),Z6114,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4250 u127 127),(R Z7633 u28 28),(R u78 Z291 78)⟩,⟨(R u71 Z1158 71),(R Z4870 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u36 36),(R Z5538 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6750,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4388,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1378,Z5238,Z1378,Z1378⟩,⟨Z2221,Z5641,Z2221,Z2221⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4598,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5333 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2463,Z5797,Z2463,Z2463⟩,⟨Z3712,(R (R Z7165 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3997 u76 76),Z7494,(R u1 Z39 1)⟩,⟨Z1023,(R Z4802 u76 76),Z1023,Z1023⟩,⟨Z1937,Z5454,Z1937,Z1937⟩,⟨Z2839,(R Z6362 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R Z4280 u90 90),(R (R Z7725 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R u20 Z1201 20),(R (R Z4893 u76 76) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2076,Z5567,Z2076,Z2076⟩,⟨(R u121 Z3059 121),(R (R Z6791 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4419 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1449 30),Z5270,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2243,Z5714,Z2243,Z2243⟩,⟨Z3471,(R Z6993 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z782 u14 14),Z4662,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1712,(R (R Z5351 u90 90) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z5815 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3761,(R (R Z7213 u52 52) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4034 u76 76) u117 117),(R (R Z7544 u52 52) u116 116),Z88⟩,⟨Z1082,(R (R Z4822 u76 76) u117 117),Z1082,Z1082⟩,⟨(R Z1972 u110 110),(R Z5480 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6598,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4304 u90 90),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5201 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5584,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3231,Z6825,Z3231,Z3231⟩⟩,⟨⟨(R Z571 u28 28),Z4450,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5295,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2276 100),(R Z5747 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3569,Z7050,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),Z4699,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1752 100),(R Z5380 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5854,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z4852 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z5507 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6726,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R (R Z7810 u52 52) u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5219,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2185 u110 110),(R Z5616 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3351,(R (R Z6867 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z689 78),Z4548,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1591,(R Z5313 u90 90),Z1591,Z1591⟩,⟨Z2411,Z5772,Z2411,Z2411⟩,⟨Z3645,Z7103,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z879 20),(R Z4730 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1796 100),(R (R Z5404 u90 90) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2655,(R (R Z5871 u117 117) u127 127),Z2655,Z2655⟩,⟨Z3854,(R (R Z7292 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7338,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4770 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1845 100),(R Z5409 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2663 u116 116),Z5982,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4226,Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4857 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5514,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6734,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R (R Z7830 u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5225,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2191,Z5622,Z2191,Z2191⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4563,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R Z5320 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2428 109),(R Z5778 u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3671,(R Z7128 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3971 u127 127),(R Z7450 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z4789 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5428,Z1871,Z1871⟩,⟨(R Z2821 u117 117),(R Z6194 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4258 u90 90),Z7674,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z4875 u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2062 100),(R Z5547 u117 117),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,Z4399,Z503,Z503⟩,⟨Z1392,Z5244,Z1392,Z1392⟩,⟨Z2228,(R Z5646 u127 127),Z2228,Z2228⟩,⟨Z3433,Z6918,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),Z4614,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5338 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5803 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3719,Z7188,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4011 u76 76),(R (R Z7510 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1054,(R Z4808 u76 76),Z1054,Z1054⟩,⟨Z1951,(R Z5463 u127 127),Z1951,Z1951⟩,⟨Z2851,Z6478,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),(R Z4291 u90 90),(R (R Z7732 u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z4899 u76 76) u117 117),Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R Z5573 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6799,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4432,Z548,Z548⟩,⟨Z1485,Z5275,Z1485,Z1485⟩,⟨Z2252,(R Z5724 u127 127),Z2252,Z2252⟩,⟨Z3512,(R (R Z7020 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z798 78),Z4675,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1732,(R Z5368 u90 90),Z1732,Z1732⟩,⟨(R u57 Z2525 57),(R Z5842 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3778,Z7223,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4039 u76 76),(R (R Z7559 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1093 30),(R Z4828 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1981 7),(R Z5493 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,(R (R Z6682 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4309 u90 90) u127 127),(R Z7759 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1250 57),(R Z5206 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z5601,Z2151,Z2151⟩,⟨Z3317,(R Z6839 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z626 78),Z4462,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1564,(R Z5302 u127 127),Z1564,Z1564⟩,⟨(R Z2291 u76 76),Z5754,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3579,(R (R Z7080 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),(R Z4706 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z5386 u90 90) u117 117),Z1758,Z1758⟩,⟨Z2611,(R (R Z5859 u117 117) u127 127),Z2611,Z2611⟩,⟨Z3825,Z7264,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7398,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4775 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1851 100),(R (R Z5413 u90 90) u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2735,Z6038,Z2735,Z2735⟩⟩,⟨⟨(R Z268 u14 14),Z4231,(R (R Z7625 u52 52) u116 116),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R Z4862 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5518,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6739,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,Z4363,Z7845,Z450⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨Z2204,Z5633,Z2204,Z2204⟩,⟨Z3378,(R (R Z6883 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R Z4575 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 Z1620 30),(R Z5324 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2434,(R Z5783 u117 117),Z2434,Z2434⟩,⟨Z3689,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3986 u76 76) u90 90),(R (R Z7481 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z4794 u76 76) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u109 Z1902 109),Z5436,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2828,Z6258,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),(R Z4269 u90 90),(R Z7693 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z4886 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),Z5552,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3032 57),(R (R Z6762 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z517,(R Z4406 u117 117),Z517,Z517⟩,⟨(R (R Z1442 u84 84) u90 90),Z5259,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2236,Z5650,Z2236,Z2236⟩,⟨Z3443,(R (R Z6957 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4649,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5343 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,(R Z5807 u117 117),Z2498,Z2498⟩,⟨Z3750,Z7199,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4021 u76 76),Z7518,(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R Z4813 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z5470,Z1957,Z1957⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6534 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4297 u90 90) u117 117),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R (R Z4903 u76 76) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5577 u117 117),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6808 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨(R (R Z1497 u94 94) u125 125),Z5280,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2261,Z5740,Z2261,Z2261⟩,⟨Z3525,Z7040,Z3525,Z3525⟩⟩,⟨⟨(R Z809 u76 76),Z4686,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1740 100),(R (R Z5372 u90 90) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),(R Z5847 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,Z7234,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4045 u76 76) u127 127),(R (R Z7566 u52 52) u116 116),Z141⟩,⟨Z1106,(R Z4833 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1990 7),(R Z5498 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2928 u128 128),(R (R Z6702 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4313,(R Z7765 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5211,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5608,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R Z4468 u127 127),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨Z1574,(R Z5306 u127 127),Z1574,Z1574⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5758,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3618,(R Z7085 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R Z4715 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z5397 u90 90),Z1782,Z1782⟩,⟨Z2629,(R Z5863 u117 117),Z2629,Z2629⟩,⟨Z3829,Z7275,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,Z7408,(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R Z4780 u76 76) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1859 100),(R (R Z5417 u90 90) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6062 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z288 78),Z4246,Z7629,(R u78 Z288 78)⟩,⟨(R u7 Z1146 7),(R Z4866 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2046,Z5533,Z2046,Z2046⟩,⟨(R (R u121 Z2964 121) u125 125),Z6745,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z461 u14 14),Z4382,(R (R Z7851 u52 52) u116 116),(R Z461 u14 14)⟩,⟨Z1374,(R Z5234 u127 127),Z1374,Z1374⟩,⟨Z2213,Z5638,Z2213,Z2213⟩,⟨Z3386,(R (R Z6899 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4586 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5329 u90 90),Z1640,Z1640⟩,⟨Z2454,(R Z5787 u127 127),Z2454,Z2454⟩,⟨Z3707,Z7155,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R Z3993 u76 76),Z7489,Z35⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z4798 u76 76) u90 90) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1925,Z5440,Z1925,Z1925⟩,⟨Z2833,(R (R Z6342 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z328 71),(R Z4275 u90 90),(R (R Z7716 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u20 Z1195 20),(R (R Z4890 u76 76) u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u100 Z2073 100),Z5557,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z3047 121),(R Z6783 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,Z4414,Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5266,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2240,Z5710,Z2240,Z2240⟩,⟨Z3449,(R Z6982 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z776,Z4655,Z776,Z776⟩,⟨(R u65 Z1703 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),(R Z5812 u117 117),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3758,Z7204,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4026 u76 76),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u30 Z1078 30),(R Z4819 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1966,Z5476,Z1966,Z1966⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6554 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4301 u90 90),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R Z1233 u84 84),(R Z5197 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5581 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6815,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5284 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2271,Z5744,Z2271,Z2271⟩,⟨Z3564,Z7046,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z819 1),(R Z4692 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1749 100),(R Z5377 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5851 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3801,(R Z7250 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4191 u90 90),(R (R Z7586 u52 52) u116 116),(R u100 Z180 100)⟩,⟨Z1114,(R (R Z4837 u76 76) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5504 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6720,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4318,(R (R Z7774 u52 52) u116 116),(R u1 Z402 1)⟩,⟨(R u30 Z1293 30),Z5216,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2171,(R Z5613 u117 117),Z2171,Z2171⟩,⟨Z3337,(R (R Z6861 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z679 78),Z4535,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1584,Z5310,Z1584,Z1584⟩,⟨Z2401,Z5769,Z2401,Z2401⟩,⟨Z3635,(R (R Z7093 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4720 u117 117) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1792 100),(R Z5401 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2637 u52 52),(R Z5868 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,Z7287,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R (R Z7442 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z954,(R (R Z4784 u76 76) u90 90),Z954,Z954⟩,⟨(R (R u100 Z1867 100) u116 116),Z5424,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u126 Z2813 126),(R Z6130 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4251 u127 127),Z7638,(R u78 Z293 78)⟩,⟨(R u71 Z1161 71),(R Z4871 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u36 36),Z5540,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3018,Z6751,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4394,Z493,Z493⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨Z2222,(R Z5642 u127 127),Z2222,Z2222⟩,⟨Z3422,Z6909,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5334 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2472,(R Z5798 u117 117),Z2472,Z2472⟩,⟨Z3713,Z7167,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u76 76),Z7497,(R u1 Z40 1)⟩,⟨Z1032,(R Z4803 u76 76),Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),Z5458,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2840,Z6386,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u90 90),Z7727,(R u71 Z332 71)⟩,⟨Z1206,(R (R Z4894 u76 76) u117 117),Z1206,Z1206⟩,⟨Z2080,(R Z5568 u117 117),Z2080,Z2080⟩,⟨(R u121 Z3060 121),Z6794,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4426,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1450 30),Z5271,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2245,(R Z5716 u127 127),Z2245,Z2245⟩,⟨Z3472,(R Z6995 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z784 u14 14),Z4666,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1718,(R Z5363 u90 90),Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z5838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,Z7216,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4035 u76 76) u117 117),(R (R Z7550 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1084 30),(R Z4823 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z1974 u110 110),Z5488,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6622 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4305 u90 90),(R Z7753 u28 28),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5202 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5585 u127 127),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6829 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4451,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u100 Z2279 100),(R Z5748 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3570,(R (R Z7051 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z828 1),Z4700,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1753 100),(R (R Z5381 u90 90) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2605,Z5855,Z2605,Z2605⟩,⟨Z3808,(R Z7256 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4853 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5508 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6727,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4332,(R (R Z7813 u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨Z2186,Z5618,Z2186,Z2186⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4552 u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1601 u127 127),(R Z5314 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2418,(R Z5773 u127 127),Z2418,Z2418⟩,⟨Z3647,(R (R Z7105 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z882,(R Z4731 u127 127),Z882,Z882⟩,⟨(R u100 Z1797 100),(R Z5405 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2658,(R Z5872 u127 127),Z2658,Z2658⟩,⟨Z3858,Z7308,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7358 u28 28),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z4771 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1846 100),(R Z5410 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2664 u116 116),(R Z5990 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R (R Z7616 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4858 u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5515,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6735,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u117 117),(R (R Z7832 u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5226,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,Z5623,Z2194,Z2194⟩,⟨Z3373,(R (R Z6879 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z705,Z4570,Z705,Z705⟩,⟨Z1606,(R Z5321 u90 90),Z1606,Z1606⟩,⟨(R u109 Z2429 109),(R Z5779 u117 117),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3672,(R Z7130 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3982 u76 76),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z4790 u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u45 45),Z5429,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2825,Z6218,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4260 u90 90),(R Z7688 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z4883 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z5548,Z2064,Z2064⟩,⟨(R u57 Z3029 57),Z6759,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z509,Z4401,Z509,Z509⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨Z2230,(R Z5647 u117 117),Z2230,Z2230⟩,⟨Z3437,Z6931,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),Z4615,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R Z5339 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z5804,Z2485,Z2485⟩,⟨Z3722,Z7189,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4013 u76 76),(R Z7512 u28 28),(R u65 Z62 65)⟩,⟨Z1060,(R Z4810 u76 76),Z1060,Z1060⟩,⟨Z1953,Z5466,Z1953,Z1953⟩,⟨Z2857,(R (R Z6486 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z338 7),(R Z4292 u90 90),(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨Z1223,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1223,Z1223⟩,⟨(R u57 Z2097 57),Z5574,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6802,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4434,Z550,Z550⟩,⟨Z1487,(R Z5276 u127 127),Z1487,Z1487⟩,⟨Z2254,Z5733,Z2254,Z2254⟩,⟨Z3515,(R (R Z7036 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u78 Z799 78),(R Z4679 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1734 u36 36),(R (R Z5369 u90 90) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2535 121),Z5844,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,Z7224,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4040 u76 76),(R (R Z7562 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1099 u54 54),(R Z4829 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1984 7),(R Z5495 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z6690,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4310 u90 90) u127 127),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),(R (R Z5207 u90 90) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5604 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R Z6841 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z628 78),Z4463,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1566,(R Z5303 u117 117),Z1566,Z1566⟩,⟨(R u109 Z2334 109),Z5755,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3610,Z7082,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z4707 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z5387 u90 90),Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z5860,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3826,Z7266,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z7400,(R u1 Z15 1)⟩,⟨Z917,(R Z4777 u76 76),Z917,Z917⟩,⟨(R u100 Z1853 100),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2738,Z6046,Z2738,Z2738⟩⟩,⟨⟨(R Z269 u14 14),Z4235,Z7626,(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),(R Z4863 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,Z5519,Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z454,(R Z4366 u127 127),(R (R Z7846 u52 52) u116 116),Z454⟩,⟨Z1370,(R Z5231 u117 117),Z1370,Z1370⟩,⟨Z2207,(R Z5634 u117 117),Z2207,Z2207⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4579,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5325 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u109 Z2438 109),(R Z5784 u117 117),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3690,Z7141,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3987 u76 76) u90 90),Z7483,(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u109 Z1908 109),Z5437,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2829,Z6270,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z325 71),(R Z4271 u90 90),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z325 71)⟩,⟨Z1182,(R Z4887 u76 76),Z1182,Z1182⟩,⟨Z2070,Z5553,Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6779,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z518,(R Z4407 u117 117),Z518,Z518⟩,⟨(R (R Z1443 u76 76) u90 90),Z5262,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2237,(R Z5651 u127 127),Z2237,Z2237⟩,⟨Z3445,(R (R Z6969 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5345 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5808,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3753,(R (R Z7200 u52 52) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u76 76),(R (R Z7520 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R Z4815 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1960,(R Z5472 u127 127),Z1960,Z1960⟩,⟨(R Z2874 u117 117),(R Z6538 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4298 u90 90) u117 117),(R Z7742 u28 28),(R u7 Z342 7)⟩,⟨(R Z1230 u84 84),(R Z5193 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2117 121),Z5578,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6809,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z557,Z4443,Z557,Z557⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5281 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2264 u36 36),Z5741,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3534,Z7042,Z3534,Z3534⟩⟩,⟨⟨Z811,Z4687,Z811,Z811⟩,⟨(R u100 Z1741 100),(R Z5373 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),(R Z5848 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,Z7244,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4046 u76 76) u127 127),(R Z7578 u28 28),(R u20 Z155 20)⟩,⟨Z1108,(R (R Z4834 u76 76) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5500,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6710 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4314,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5610,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3327,Z6852,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),Z4513,(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨Z1580,(R Z5307 u117 117),Z1580,Z1580⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5759,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3620,Z7088,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R Z4716 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u36 36),(R Z5398 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,(R Z5864 u117 117),Z2632,Z2632⟩,⟨Z3830,Z7278,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R (R Z7409 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z924 20),(R Z4781 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1862 100),Z5418,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6094 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4247,(R (R Z7630 u52 52) u116 116),Z289⟩,⟨(R u7 Z1148 7),(R (R Z4867 u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2050,Z5536,Z2050,Z2050⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6746 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4384,(R (R Z7852 u52 52) u116 116),(R u78 Z473 78)⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨Z2214,(R Z5639 u117 117),Z2214,Z2214⟩,⟨Z3388,Z6903,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z4587 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R Z5330 u90 90),Z1649,Z1649⟩,⟨Z2459,(R Z5788 u127 127),Z2459,Z2459⟩,⟨Z3708,(R (R Z7156 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3994 u76 76),(R Z7491 u28 28),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4799 u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1928,Z5441,Z1928,Z1928⟩,⟨Z2834,Z6354,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z329 71),(R Z4278 u90 90),Z7719,(R u71 Z329 71)⟩,⟨Z1197,(R Z4891 u76 76),Z1197,Z1197⟩,⟨(R u100 Z2074 100),(R Z5558 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3048 121),Z6789,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z538,Z4415,Z538,Z538⟩,⟨Z1447,(R Z5267 u127 127),Z1447,Z1447⟩,⟨Z2241,Z5711,Z2241,Z2241⟩,⟨Z3469,Z6988,Z3469,Z3469⟩⟩,⟨⟨Z777,(R Z4658 u117 117),Z777,Z777⟩,⟨(R u65 Z1704 65),(R Z5349 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z5813 u117 117) u127 127),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3759,(R Z7205 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u76 76),Z7535,(R u65 Z70 65)⟩,⟨Z1079,(R Z4820 u76 76),Z1079,Z1079⟩,⟨Z1969,Z5478,Z1969,Z1969⟩,⟨Z2878,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4302 u90 90),(R Z7750 u28 28),(R u71 Z362 71)⟩,⟨(R Z1234 u84 84),(R Z5198 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5582 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),(R (R Z6816 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4447,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5292,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2273 100),Z5745,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3566,Z7048,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z4695 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),(R (R Z5378 u90 90) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5852 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7253 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4192 u90 90),(R Z7588 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R Z4849 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6723,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4320,Z7790,(R u1 Z404 1)⟩,⟨(R u30 Z1294 30),Z5217,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2177,Z5614,Z2177,Z2177⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z680 78),(R Z4539 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1585,(R Z5311 u127 127),Z1585,Z1585⟩,⟨Z2407,(R Z5770 u117 117),Z2407,Z2407⟩,⟨Z3642,Z7096,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z875 20),Z4722,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1793 100),(R (R Z5402 u90 90) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2638 u52 52),(R Z5869 u117 117),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3837,(R (R Z7288 u52 52) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R Z7444 u28 28),(R u65 Z24 65)⟩,⟨Z958,(R (R Z4785 u76 76) u90 90),Z958,Z958⟩,⟨(R (R u100 Z1868 100) u116 116),Z5425,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2815 126),Z6154,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R Z4253 u90 90),Z7639,Z296⟩,⟨(R u71 Z1163 71),(R (R Z4872 u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2057 100),(R Z5541 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3019 57),Z6753,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z497,Z4396,Z497,Z497⟩,⟨Z1389,Z5241,Z1389,Z1389⟩,⟨Z2224,(R Z5643 u117 117),Z2224,Z2224⟩,⟨Z3424,Z6911,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z4603,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5335 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5800,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,(R (R Z7168 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u76 76),(R (R Z7499 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1044,(R Z4804 u76 76),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5460 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2842,(R (R Z6394 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z333 71),(R Z4287 u90 90),(R (R Z7728 u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1210,(R Z4895 u76 76),Z1210,Z1210⟩,⟨Z2083,Z5569,Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z6795,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4429,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1458,Z5272,Z1458,Z1458⟩,⟨Z2246,Z5719,Z2246,Z2246⟩,⟨Z3503,(R Z6996 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z787 78),Z4667,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1720,(R Z5364 u90 90),Z1720,Z1720⟩,⟨(R u57 Z2515 57),(R Z5839 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3763,(R Z7217 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4036 u76 76) u117 117),Z7553,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1087 30),(R Z4824 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z1975 u110 110),Z5489,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6638,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4306 u90 90),(R Z7754 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5203 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2138,(R Z5586 u127 127),Z2138,Z2138⟩,⟨(R (R Z3233 u61 61) u64 64),Z6832,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4455 u117 117),Z599,Z599⟩,⟨Z1554,(R Z5297 u127 127),Z1554,Z1554⟩,⟨Z2280,(R (R Z5749 u117 117) u127 127),Z2280,Z2280⟩,⟨Z3572,(R Z7072 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),(R Z5383 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2607 u116 116),(R Z5856 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3809,Z7258,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4854 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),Z5510,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6729 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R (R Z7817 u52 52) u116 116),(R u65 Z422 65)⟩,⟨Z1358,(R Z5221 u127 127),Z1358,Z1358⟩,⟨(R Z2187 u110 110),Z5619,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4554,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R Z1602 u127 127),(R Z5316 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2420,(R Z5775 u117 117),Z2420,Z2420⟩,⟨Z3649,Z7107,Z3649,Z3649⟩⟩,⟨⟨Z897,(R Z4732 u127 127),Z897,Z897⟩,⟨(R u100 Z1799 100),(R Z5406 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2660 u116 116),Z5966,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3859,Z7309,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4773 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),(R (R Z5411 u90 90) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z5994,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,Z7619,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4859 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5516,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4360,(R (R Z7842 u52 52) u116 116),Z440⟩,⟨(R Z1366 u28 28),Z5228,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2196,(R Z5624 u127 127),Z2196,Z2196⟩,⟨Z3375,Z6880,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),Z4571,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1608 30),(R Z5322 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u109 Z2431 109),Z5780,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3675,(R Z7133 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3983 u76 76),(R (R Z7459 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R Z4792 u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5433,Z1894,Z1894⟩,⟨Z2826,(R (R Z6226 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4262 u90 90),(R Z7690 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z4884 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),Z5549,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3030 57),Z6760,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z514,Z4402,Z514,Z514⟩,⟨Z1427,(R Z5246 u127 127),Z1427,Z1427⟩,⟨Z2233,(R Z5648 u117 117),Z2233,Z2233⟩,⟨Z3439,Z6951,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),Z4616,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5341 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z5805,Z2487,Z2487⟩,⟨Z3724,(R Z7192 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4014 u76 76),Z7513,(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z4811 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z5468,Z1954,Z1954⟩,⟨Z2858,Z6518,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z339 7),(R Z4294 u90 90),(R Z7737 u28 28),(R u7 Z339 7)⟩,⟨Z1224,(R Z4901 u76 76),Z1224,Z1224⟩,⟨(R u57 Z2099 57),Z5575,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6804 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4435,Z551,Z551⟩,⟨(R (R Z1495 u94 94) u125 125),Z5278,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2255,(R Z5737 u127 127),Z2255,Z2255⟩,⟨Z3522,Z7038,Z3522,Z3522⟩⟩,⟨⟨(R u78 Z800 78),Z4681,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1735 u36 36),(R Z5370 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),Z5845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,(R (R Z7225 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u76 76),Z7563,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z4831 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5496,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z6694 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4311 u90 90) u127 127),(R Z7763 u28 28),Z386⟩,⟨Z1256,Z5208,Z1256,Z1256⟩,⟨(R (R Z2159 u46 46) u58 58),Z5605,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R Z4466 u127 127),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1571,Z5304,Z1571,Z1571⟩,⟨(R u109 Z2336 109),Z5756,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3611,Z7083,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z4711 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5388 u90 90),Z1765,Z1765⟩,⟨Z2613,(R Z5861 u127 127),Z2613,Z2613⟩,⟨Z3827,Z7267,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7401 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z919 20),(R Z4778 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1855 100),(R Z5415 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6054,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4239 u117 117),Z7627,Z270⟩,⟨(R u7 Z1143 7),(R (R Z4864 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z5520 u127 127),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6743,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,(R Z4367 u127 127),(R (R Z7849 u52 52) u116 116),Z456⟩,⟨Z1372,Z5232,Z1372,Z1372⟩,⟨Z2210,Z5635,Z2210,Z2210⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4582,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R (R Z5326 u90 90) u127 127),Z1637,Z1637⟩,⟨(R u109 Z2440 109),(R (R Z5785 u117 117) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3691,Z7146,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3988 u76 76) u90 90),(R (R Z7484 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R (R Z4796 u76 76) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1920 u117 117),Z5438,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2830,Z6294,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),(R Z4272 u90 90),(R Z7696 u28 28),(R u71 Z326 71)⟩,⟨(R u20 Z1189 20),(R (R Z4888 u76 76) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2071,Z5554,Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6780,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4409,Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5264 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2238,(R Z5652 u127 127),Z2238,Z2238⟩,⟨Z3446,Z6978,Z3446,Z3446⟩⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5346 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5810 u127 127),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3754,Z7202,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4023 u76 76),(R Z7522 u28 28),(R u65 Z67 65)⟩,⟨Z1076,(R Z4816 u76 76),Z1076,Z1076⟩,⟨Z1962,Z5474,Z1962,Z1962⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6542 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4299 u90 90) u117 117),(R Z7743 u28 28),(R u7 Z343 7)⟩,⟨(R Z1231 u84 84),(R Z5194 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2119 121),Z5579,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z6811,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z559,Z4444,Z559,Z559⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5282,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2269,(R Z5742 u127 127),Z2269,Z2269⟩,⟨Z3550,(R Z7043 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R Z4689 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5375 u90 90),Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R (R Z5849 u117 117) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R (R Z7246 u52 52) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4047 u76 76) u127 127),Z7581,(R u20 Z158 20)⟩,⟨Z1109,(R Z4835 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z5501,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6717,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R Z7767 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5213,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z5611,Z2164,Z2164⟩,⟨Z3333,Z6857,Z3333,Z3333⟩⟩,⟨⟨(R u109 Z641 109),Z4515,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1581,(R Z5308 u117 117),Z1581,Z1581⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5760 u127 127),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3632,Z7091,Z3632,Z3632⟩⟩,⟨⟨Z859,(R (R Z4717 u117 117) u127 127),Z859,Z859⟩,⟨(R Z1788 u36 36),(R (R Z5399 u90 90) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2634 u52 52),(R (R Z5865 u117 117) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3831,(R (R Z7285 u52 52) u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7412,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z4782 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5420,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 Z2809 126),Z6102,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4248,(R (R Z7632 u52 52) u116 116),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),(R Z4869 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u36 36),Z5537,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6749,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4386,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨Z2219,Z5640,Z2219,Z2219⟩,⟨Z3390,Z6905,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4594,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5331 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,Z5796,Z2461,Z2461⟩,⟨Z3710,Z7158,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3996 u76 76),Z7492,(R u1 Z37 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4800 u76 76),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1931,(R Z5442 u127 127),Z1931,Z1931⟩,⟨Z2836,Z6358,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4279 u90 90),Z7723,(R u71 Z330 71)⟩,⟨(R u20 Z1200 20),(R Z4892 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u100 Z2075 100),Z5566,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z3058 121),Z6790,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4418 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1448 30),Z5268,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2242,(R Z5713 u117 117),Z2242,Z2242⟩,⟨Z3470,(R (R Z6990 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z779 u14 14),(R Z4659 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1706,(R Z5350 u90 90),Z1706,Z1706⟩,⟨Z2507,Z5814,Z2507,Z2507⟩,⟨Z3760,Z7211,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4031 u76 76),Z7542,(R u65 Z71 65)⟩,⟨(R u30 Z1081 30),(R Z4821 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z1971 u110 110),Z5479,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2888,(R (R Z6594 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R Z4303 u90 90),(R Z7751 u28 28),(R u71 Z363 71)⟩,⟨Z1235,(R Z5199 u90 90),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5583 u117 117) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6818,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),Z4448,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5294 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2274,(R Z5746 u127 127),Z2274,Z2274⟩,⟨Z3568,Z7049,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R Z4696 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1751 100),(R Z5379 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5853 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,(R Z7254 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z194,Z4194,(R Z7590 u28 28),Z194⟩,⟨Z1118,(R Z4850 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z5506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6725,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R (R Z7792 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R u30 Z1305 30),(R Z5218 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2183 u110 110),Z5615,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z683 78),Z4547,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1590,(R Z5312 u127 127),Z1590,Z1590⟩,⟨Z2409,Z5771,Z2409,Z2409⟩,⟨Z3644,Z7098,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z877 20),Z4723,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1794 100),(R Z5403 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2652,(R (R Z5870 u117 117) u127 127),Z2652,Z2652⟩,⟨Z3840,(R (R Z7290 u52 52) u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R Z7446 u28 28),(R u65 Z25 65)⟩,⟨Z961,(R (R Z4786 u76 76) u90 90),Z961,Z961⟩,⟨(R (R u100 Z1869 100) u116 116),Z5426,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u126 Z2816 126),(R (R Z6162 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4254 u90 90),(R (R Z7641 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z4873 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5542,Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,Z4397,Z499,Z499⟩,⟨Z1390,Z5242,Z1390,Z1390⟩,⟨Z2225,Z5644,Z2225,Z2225⟩,⟨Z3425,Z6912,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),(R Z4607 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R (R Z5336 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5801 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3716,(R (R Z7170 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4009 u76 76),Z7503,(R u1 Z42 1)⟩,⟨Z1046,(R Z4806 u76 76),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),Z5461,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2843,(R (R Z6442 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z335 7),(R Z4288 u90 90),Z7729,(R u7 Z335 7)⟩,⟨Z1212,(R (R Z4897 u76 76) u127 127),Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z5570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6796 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z545,Z4430,Z545,Z545⟩,⟨Z1461,(R Z5273 u117 117),Z1461,Z1461⟩,⟨Z2248,Z5720,Z2248,Z2248⟩,⟨Z3505,(R Z6997 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z788 78),(R Z4670 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1729,(R Z5366 u90 90),Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z5840,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3775,Z7218,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4037 u76 76),Z7557,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4825 u76 76) u127 127),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R Z5490 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6646 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4307 u90 90),(R Z7755 u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z5204 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2140,Z5598,Z2140,Z2140⟩,⟨(R (R Z3234 u61 61) u64 64),Z6835,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4458,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1557,Z5298,Z1557,Z1557⟩,⟨(R u100 Z2282 100),(R Z5751 u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3574,Z7078,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),Z4703,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5384 u90 90),Z1755,Z1755⟩,⟨(R Z2608 u116 116),(R Z5857 u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3821,Z7261,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R (R Z7603 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z4855 u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z5511,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6731,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R (R Z7825 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),Z5222,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2188 u110 110),Z5620,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3355,Z6874,Z3355,Z3355⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4561,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1603 u127 127),(R Z5317 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2423 u45 45),Z5776,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3651,Z7114,Z3651,Z3651⟩⟩,⟨⟨Z909,(R (R Z4768 u76 76) u90 90),Z909,Z909⟩,⟨Z1805,(R (R Z5407 u90 90) u127 127),Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z5970,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3860,Z7316,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35497 ok35497)
