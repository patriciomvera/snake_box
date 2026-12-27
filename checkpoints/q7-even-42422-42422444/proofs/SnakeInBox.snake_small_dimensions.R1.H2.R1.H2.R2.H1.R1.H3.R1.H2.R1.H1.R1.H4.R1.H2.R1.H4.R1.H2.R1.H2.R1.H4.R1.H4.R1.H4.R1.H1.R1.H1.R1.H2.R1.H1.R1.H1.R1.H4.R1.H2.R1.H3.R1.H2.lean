import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s28077 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937272601968724) (lf 90117) (lf 90117)) (node (lf 1062946280693907596) (lf 116560715481146) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308438262711230546) (lf 104463939911706) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 679987)) (node (node (lf 1695889) (lf 900825483422728216) (lf 1695889) (lf 1695889)) (node (lf 4094124061) (lf 8412670172889455689804) (lf 4094124061) (lf 4094124061)) (node (lf 103972048137830297584074776) (lf 127556100358206) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293453)) (node (node (lf 102815008792731) (lf 8412553052910864777244) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (lf 15101321377) (lf 3391829)) (node (node (lf 1008894837821505680) (lf 918828889500385324) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 7969849198544423469064) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584161895) (lf 136348502523928))) (node (node (node (lf 4630585349) (lf 126452897726554) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 8412634137495366893632) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 130852622024736) (lf 52232641470535) (lf 52232641470535)) (lf 16712130775)) (node (node (lf 3288473609) (lf 963886874261880856) (lf 3288473609) (lf 3288473609)) (node (lf 864796144299327662) (lf 1035940071998275660) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1117015867454554312) (lf 127557845188696) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277083)) (node (node (lf 10478164998020239958028) (lf 9150485866255372320796) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118210990497987) (lf 136354877866086) (lf 118210990497987) (lf 118210990497987)) (lf 15504007363) (lf 3408225)) (node (node (lf 1368103) (lf 1035922479812231212) (lf 1368103) (lf 1368103)) (node (lf 15906480325) (lf 6272613637970259607564) (lf 15906480325) (lf 15906480325)) (lf 136904835915977) (lf 954857688062918700))) (node (node (node (lf 13422895238) (lf 15436177510) (lf 13422895238) (lf 13422895238)) (node (lf 105564995961004) (lf 1026926275673751616) (lf 105564995961004) (lf 105564995961004)) (node (lf 122609976533143) (lf 118758396592166) (lf 122609976533143) (lf 122609976533143)) (lf 140754200477912)) (node (node (lf 1728659) (lf 136347495645208) (lf 1728659) (lf 1728659)) (node (lf 140750441922720) (lf 9150593983432754987092) (lf 140750441922720) (lf 140750441922720)) (lf 6241755165) (lf 3440941)) (node (node (lf 6375596059) (lf 123155772080156) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 855780694075883568) (lf 48933166964745) (lf 48933166964745)) (lf 1892455) (lf 3457393)) (node (node (lf 162734700625958) (lf 112162400469046) (lf 162734700625958) (lf 162734700625958)) (node (lf 13893198023) (lf 118756651761676) (lf 13893198023) (lf 13893198023)) (lf 130857723052202) (lf 1035927978913873974))) (node (node (node (lf 95118293082253) (lf 900814488306286616) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682399894) (lf 117661166649416) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332287348761) (lf 108863462883376) (lf 53332287348761) (lf 53332287348761)) (lf 17249018049)) (node (node (lf 819742003734659206) (lf 16643981336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 123159664394326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123160269340878) (lf 3178821)) (node (node (lf 53328528777241) (lf 7379562415175108132908) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638012101) (lf 87970057289736) (lf 15638012101) (lf 15638012101)) (lf 135805726941351) (lf 3441021)) (node (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 123159128408208) (lf 104463671476246) (lf 123159128408208) (lf 123159128408208)) (lf 1957999) (lf 12885426187)))) (node (node (node (node (lf 1138823) (lf 14228217940) (lf 1138823) (lf 1138823)) (node (lf 7449485359) (lf 1026922977138868282) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 127553684439066) (lf 119311307530437) (lf 119311307530437)) (lf 1859795)) (node (node (lf 1302663) (lf 1035933474257109016) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 118760409858116) (lf 123709622509769) (lf 123709622509769)) (lf 3260687)) (node (node (lf 711654513434574986) (lf 7527136358968959959068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 1035951067114553440) (lf 125908377247941) (lf 125908377247941)) (lf 17248821465) (lf 3539285)) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 8560262102494514708488) (lf 51132458639373) (lf 51132458639373)) (lf 66528037642341) (lf 819740903148535836))) (node (node (node (lf 319495) (lf 1138778) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 954868680159297600) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8560181050895361425440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577650871)) (node (node (lf 11879456909) (lf 116555749425176) (lf 11879456909) (lf 11879456909)) (node (lf 860289795624386718) (lf 136353133035596) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 104576584825608357357895706) (lf 130857453863016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490077)) (node (node (lf 10805813389) (lf 112160655638556) (lf 10805813389) (lf 10805813389)) (node (lf 127008023044291) (lf 720652914447876108) (lf 127008023044291) (lf 127008023044291)) (lf 1876069) (lf 3375461)) (node (node (lf 100617059360931) (lf 136350985551916) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854107422429315212) (lf 91268860657676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 128108541542600) (lf 11543863340))) (node (node (node (lf 221195) (lf 1138800) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 12885819456) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 7305793449980110340134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 1286291) (lf 123152819290136) (lf 1286291) (lf 1286291)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (lf 14832804045) (lf 3359035)) (node (node (lf 10805829787) (lf 126454307012636) (lf 10805829787) (lf 10805829787)) (node (lf 57729259970569) (lf 14496522328) (lf 57729259970569) (lf 57729259970569)) (lf 61029808136231) (lf 3375481)) (node (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 8191246158425383026700) (lf 16040714439) (lf 16040714439)) (lf 7584194661) (lf 1116992772475125814))) (node (node (node (lf 774704907479523466) (lf 94565516541976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638576115755) (lf 8486529204579442917448) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287332425) (lf 130853695766576) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 7822194192156302082076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042054213) (lf 126458199326806) (lf 55531042054213) (lf 55531042054213)) (lf 1008928926440472734) (lf 3211591)) (node (node (lf 87045020344130017658339344) (lf 8412580083304722071596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128106595131529) (lf 8560036922513145774088) (lf 128106595131529) (lf 128106595131529)) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 11068316686594672508940) (lf 7379562422871689527354) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839167571) (lf 122055857782806) (lf 5839167571) (lf 5839167571)) (lf 16040911023) (lf 13422878792)))) (node (node (node (node (lf 1204363) (lf 1035945571368353878) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 12483166266) (lf 7449468967) (lf 7449468967)) (node (lf 14832836821) (lf 96767761055776) (lf 14832836821) (lf 14832836821)) (lf 958549)) (node (node (lf 1695903) (lf 963880277192015896) (lf 1695903) (lf 1695903)) (node (lf 96111964126363120197550110) (lf 13690945612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930389) (lf 111063962566726) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 1035953266137808996) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1859683) (lf 3342681)) (node (node (lf 1859747) (lf 117659287601196) (lf 1859747) (lf 1859747)) (node (lf 13758980293) (lf 5903651734897633214476) (lf 13758980293) (lf 13758980293)) (lf 8121032805) (lf 85771235835932))) (node (node (node (lf 1368199) (lf 125353654616164) (lf 1368199) (lf 1368199)) (node (lf 4362477613) (lf 963875879414054976) (lf 4362477613) (lf 4362477613)) (node (lf 122610110881943) (lf 93469628776486) (lf 122610110881943) (lf 122610110881943)) (lf 1693419988264583272)) (node (node (lf 1187977) (lf 1008923970718318616) (lf 1187977) (lf 1187977)) (node (lf 1441187619047702560) (lf 963886876006727764) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241869909) (lf 8191327254005001420868) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 990879889489084556) (lf 117658213859356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466154191170060422) (lf 909804098797781004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13134604257418382426180) (lf 3506533)) (node (node (lf 1035923583015338118) (lf 9150422830154240180278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 6494019602851450667020) (lf 7449731147) (lf 7449731147)) (lf 16040960227) (lf 954863185621057590))) (node (node (node (lf 1269899) (lf 774704900767711256) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 112163608428616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 8560289140584953397286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 892989)) (node (node (lf 14228357266) (lf 125351842578456) (lf 14228357266) (lf 14228357266)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (lf 1826911) (lf 3350935)) (node (node (lf 10671579287) (lf 6863008545114027376684) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147973) (lf 76974940848136) (lf 128106595147973) (lf 128106595147973)) (lf 135805726957799) (lf 3473785)) (node (node (lf 11745468587) (lf 12214550582) (lf 11745468587) (lf 11745468587)) (node (lf 15101190345) (lf 84672461881366) (lf 15101190345) (lf 15101190345)) (lf 7315693613) (lf 900822189384204346))) (node (node (node (lf 647185) (lf 954863182198259736) (lf 647185) (lf 647185)) (node (lf 94905178115550791936065562) (lf 1035937872975020104) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48933972287513) (lf 8191246178216592326704) (lf 48933972287513) (lf 48933972287513)) (lf 3211529)) (node (node (lf 48930482233353) (lf 774704905331245084) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926090784102505085681668) (lf 1026943867054456922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1585320401457348696) (lf 3342663)) (node (node (lf 106113677910173) (lf 105564659515436) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107668906121) (lf 104462731952136) (lf 128107668906121) (lf 128107668906121)) (lf 9076870067985174806694) (lf 116557292929048)) (node (node (lf 11068532865974057410572) (lf 9150449853951027707962) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14430150867) (lf 7969849206241004863510) (lf 14430150867) (lf 14430150867)) (lf 1657386792527921200) (lf 1008918476045942860)))) (node (node (node (node (lf 1597587) (lf 14362001419) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 8486403099391829803072) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 108862389141536) (lf 1761367) (lf 1761367)) (lf 8121147447)) (node (node (lf 1140957193) (lf 1117002666804314136) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372719) (lf 8486529206778466173004) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008925627905638600) (lf 130855172161606) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3490073)) (node (node (lf 51129505521677) (lf 105563585773596) (lf 51129505521677) (lf 51129505521677)) (node (lf 98530627489893313900199942) (lf 15301738596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876195) (lf 3244383)) (node (node (lf 15369347235) (lf 8486529189186280128556) (lf 15369347235) (lf 15369347235)) (node (lf 121509793849541) (lf 7231817308207136849932) (lf 121509793849541) (lf 121509793849541)) (lf 7584161865) (lf 10470121500))) (node (node (node (lf 79791760533807327459983364) (lf 126453166243942) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7583703057) (lf 8412724209487914467392) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631495) (lf 104464745218086) (lf 122609976631495) (lf 122609976631495)) (lf 136905775456473)) (node (node (lf 1204243) (lf 1117010363385823256) (lf 1204243) (lf 1204243)) (node (lf 141300197744801) (lf 14227816532) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321741) (lf 8560289158177139441734) (lf 6510321741) (lf 6510321741)) (lf 3457321)) (node (node (lf 4228128799) (lf 8412724189696705167388) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 11141029926) (lf 48933166964805) (lf 48933166964805)) (lf 15906709733) (lf 3285391)) (node (node (lf 3288653833) (lf 864791191529979958) (lf 3288653833) (lf 3288653833)) (node (lf 1695947) (lf 8560081960708442816524) (lf 1695947) (lf 1695947)) (lf 16040681643) (lf 100064886997046))) (node (node (node (lf 42334217805837) (lf 1035913683047514136) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322647) (lf 9150539933640156676168) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 118758665027626) (lf 66526426882133) (lf 66526426882133)) (lf 2105565)) (node (node (lf 84022336846697872777953286) (lf 1117019159478976536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 117655261102166) (lf 14161600707) (lf 14161600707)) (lf 53332690001951) (lf 3473729)) (node (node (lf 14966579351) (lf 7822257251347178405932) (lf 14966579351) (lf 14966579351)) (node (lf 13490512009) (lf 82472499068936) (lf 13490512009) (lf 13490512009)) (lf 131407143526599) (lf 3219847)) (node (node (lf 11745452195) (lf 1026920778115612726) (lf 11745452195) (lf 11745452195)) (node (lf 15101141137) (lf 91269531746326) (lf 15101141137) (lf 15101141137)) (lf 1941677) (lf 900825483422728203))) (node (node (node (lf 1187979) (lf 12214255640) (lf 1187979) (lf 1187979)) (node (lf 104466155389082) (lf 13422690376) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769369) (lf 108864402407486) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 15301640282) (lf 117111478853827) (lf 117111478853827)) (lf 15101321437) (lf 3391821)) (node (node (lf 123705863938193) (lf 109962706092076) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175202411205714526218) (lf 118756383326216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 57731273498697) (lf 9328869400)) (node (node (lf 11879686285) (lf 112162668904506) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 7453205266386399789082) (lf 14430134419) (lf 14430134419)) (lf 1007715) (lf 963886877550231636))))) (node (node (node (node (node (lf 548869) (lf 1035944471588290644) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 107762474844186) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 111830139851395718072385586)) (node (node (lf 1302667) (lf 954868679756480536) (lf 1302667) (lf 1302667)) (node (lf 4362575917) (lf 954875278705459276) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 130854635290686) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747322053) (lf 1026943867859796064) (lf 117111747322053) (lf 117111747322053)) (lf 15101305049) (lf 3424597)) (node (node (lf 1008911880453079196) (lf 9150503889449974857772) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1679437) (lf 7969876220142187741192) (lf 1679437) (lf 1679437)) (lf 66527500755017) (lf 1105944))) (node (node (node (lf 4630618117) (lf 136348502523994) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 918839884616663104) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907527) (lf 7969849211738563002400) (lf 65427317907527) (lf 65427317907527)) (lf 16712130743)) (node (node (lf 3288604689) (lf 1008922871206674456) (lf 3288604689) (lf 3288604689)) (node (lf 864796144299327646) (lf 126457528238156) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909840411) (lf 130856380121176) (lf 52232909840411) (lf 52232909840411)) (lf 3375389)) (node (node (lf 10805813403) (lf 109961632350236) (lf 10805813403) (lf 10805813403)) (node (lf 127007083520195) (lf 16643981424) (lf 127007083520195) (lf 127007083520195)) (lf 15504007331) (lf 3440993)) (node (node (lf 3691372583) (lf 126455380754476) (lf 3691372583) (lf 3691372583)) (node (lf 13758931085) (lf 7010483400919983849484) (lf 13758931085) (lf 13758931085)) (lf 136904835899593) (lf 963864887317676076))) (node (node (node (lf 109960827576454) (lf 136348770959472) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318457409680) (lf 125357211287616) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804653068439) (lf 122056931524646) (lf 135804653068439) (lf 135804653068439)) (lf 136905708339416)) (node (node (lf 10403111059) (lf 737304) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231053472) (lf 123159530176596) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15101305045) (lf 3457325)) (node (node (lf 4228112407) (lf 8486529180390187106332) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 1044931878828441648) (lf 57729259986953) (lf 57729259986953)) (lf 61029942616135) (lf 3482023)) (node (node (lf 162734700544008) (lf 7896161326730020814902) (lf 162734700544008) (lf 162734700544008)) (node (lf 14966972619) (lf 127552744914956) (lf 14966972619) (lf 14966972619)) (lf 129757540335786) (lf 1035927979182309430))) (node (node (node (lf 112710479126669) (lf 954857684640038936) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252212498582) (lf 13422510152) (lf 135252212498582) (lf 135252212498582)) (node (lf 66526426882121) (lf 118759067680816) (lf 66526426882121) (lf 66526426882121)) (lf 17248821441)) (node (node (lf 963857191810515078) (lf 7084324429206577840156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 9150611998930776129622) (lf 1613893) (lf 1613893)) (lf 1008928926440472734) (lf 3195205)) (node (node (lf 53330676293661) (lf 7527136367765052981292) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495625) (lf 7010483398720960593928) (lf 13490495625) (lf 13490495625)) (lf 131407143297191) (lf 3473789)) (node (node (lf 26941055131661) (lf 1116992771199991862) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159128375440) (lf 107762206408726) (lf 123159128375440) (lf 123159128375440)) (lf 62129856897103) (lf 12886040640)))) (node (node (node (node (lf 1204359) (lf 117656804606038) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 14564368595) (lf 8191264180520473935898) (lf 14564368595) (lf 14564368595)) (lf 16510632146)) (node (node (lf 1433735) (lf 105560632983576) (lf 1433735) (lf 1433735)) (node (lf 35738356244535) (lf 1008918473160212556) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 122058944790596) (lf 136904298930391) (lf 136904298930391)) (lf 3293455)) (node (node (lf 837756402579759242) (lf 7822284264148849655836) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 954875284611965122) (lf 126458870415456) (lf 954875284611965122) (lf 954875284611965122)) (lf 15101272225) (lf 3359063)) (node (node (lf 2886000675) (lf 954857686519414828) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285601153092) (lf 5903633720499123699724) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129454227529) (lf 819740903416971292))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (node (lf 3288719405) (lf 8265096213702441074752) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748167) (lf 8191327234213792120864) (lf 119311441748167) (lf 119311441748167)) (lf 1117028512710705334)) (node (node (lf 1187981) (lf 1117009263874179096) (lf 1187981) (lf 1187981)) (node (lf 1581121) (lf 8265105231896812109908) (lf 1581121) (lf 1581121)) (node (lf 104576584816600607743361050) (lf 7969885260326791331908) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178785)) (node (node (lf 14832378013) (lf 8412670146501176623132) (lf 14832378013) (lf 14832378013)) (node (lf 127008023109831) (lf 765688910721662988) (lf 127008023109831) (lf 127008023109831)) (lf 107598678076773038304280644) (lf 3391845)) (node (node (lf 127005875298467) (lf 7084387493895012302902) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 7453232280287582666764) (lf 1695823) (lf 1695823)) (lf 1117020816129425608) (lf 837769595577647158))) (node (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8191246172719034187814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007725)) (node (node (lf 14295474323) (lf 1117015860944044056) (lf 14295474323) (lf 14295474323)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (lf 14832803997) (lf 3391803)) (node (node (lf 10805829783) (lf 1116978477548830748) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745161) (lf 5682227753418909384712) (lf 57730333745161) (lf 57730333745161)) (lf 108203214782563847118798886) (lf 3408249)) (node (node (lf 10994466657705893576714) (lf 8412679167994082541622) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 7969903243938975268876) (lf 16040845519) (lf 16040845519)) (lf 7584194637) (lf 12214919222))) (node (node (node (lf 918820095555379338) (lf 1116987273641295896) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 34638576115739) (lf 1026930673720262728) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 7305793455477668479024) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)) (node (node (lf 18143619768329) (lf 8264916049926136627228) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 1117010363386036310) (lf 55531042086981) (lf 55531042086981)) (lf 122609909481630) (lf 3227975)) (node (node (lf 87046200935750735069642768) (lf 8486367059599694495788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638143177) (lf 8781415865796572561416) (lf 15638143177) (lf 15638143177)) (lf 8781695141208057757862) (lf 85771235328024)) (node (node (lf 11068532865974057410602) (lf 7527136375461634375738) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6107603027) (lf 127553416003606) (lf 6107603027) (lf 6107603027)) (lf 131407076245678) (lf 13422911560)))) (node (node (node (node (lf 1335435) (lf 117656804786262) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (node (lf 14564368581) (lf 8191147090228696973344) (lf 14564368581) (lf 14564368581)) (lf 2023543)) (node (node (lf 1695919) (lf 109957203165208) (lf 1695919) (lf 1695919)) (node (lf 106115691405495) (lf 8412724216084984234060) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762026697) (lf 118760544075846) (lf 136903762026697) (lf 136903762026697)) (lf 3227927)) (node (node (lf 18143888236557) (lf 8486367050803601473564) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964864197) (lf 9150621013826612281444) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 6913040483) (lf 3359067)) (node (node (lf 11476983971) (lf 11543461932) (lf 11476983971) (lf 11476983971)) (node (lf 14832738507) (lf 6272586616372495335436) (lf 14832738507) (lf 14832738507)) (lf 7047258185) (lf 1026906486276390940))) (node (node (node (lf 1630343) (lf 1117018061242564708) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 117660629778496) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415303) (lf 96768163708966) (lf 135804250415303) (lf 135804250415303)) (lf 1693419988264583256)) (node (node (lf 11879587985) (lf 1026938369496236056) (lf 11879587985) (lf 11879587985)) (node (lf 1441187618913386528) (lf 9150548947436481200212) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869901) (lf 8560262135479863541828) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 1302559) (lf 1026906483659063324) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093574) (lf 1044912087619141644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13134604257418583777348) (lf 3539301)) (node (node (lf 1035927981061849222) (lf 102266795671606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 93467883945996) (lf 6375989319) (lf 6375989319)) (lf 16040960203) (lf 954863185889493046))) (node (node (node (lf 1400971) (lf 900805692213133336) (lf 1400971) (lf 1400971)) (node (lf 11437512780695877238806) (lf 7896161336625625464904) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 8781650069469870669862) (lf 1777753) (lf 1777753)) (lf 761917)) (node (node (lf 1237015) (lf 1117018059967332376) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1117009263874408532) (lf 14161584323) (lf 14161584323)) (lf 53332690034775) (lf 3375425)) (node (node (lf 12819095707) (lf 7084369473998944649260) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 7231754255613330292744) (lf 110514274869385) (lf 110514274869385)) (lf 131407277777095) (lf 3506553)) (node (node (lf 11611234467) (lf 8486511180285328752694) (lf 11611234467) (lf 11611234467)) (node (lf 15101173961) (lf 7453178242589612261398) (lf 15101173961) (lf 15101173961)) (lf 7315497005) (lf 12483354682))) (node (node (node (lf 253963) (lf 963870381587218456) (lf 253963) (lf 253963)) (node (lf 105015911211163) (lf 9150620998433449492552) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 8191327243009885143088) (lf 66526426865689) (lf 66526426865689)) (lf 3227913)) (node (node (lf 1261056276323049494) (lf 9150359765465805717532) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 97926681079912863791333380) (lf 1117015860944044122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 12986944728738600517664) (lf 3162443)) (node (node (lf 123705863954589) (lf 7527172396562072010796) (lf 123705863954589) (lf 123705863954589)) (node (lf 8560262138234951729288) (lf 107761266884616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1908841) (lf 116557561364504)) (node (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (node (lf 14295916739) (lf 8191246163922941165590) (lf 14295916739) (lf 14295916739)) (lf 1007735) (lf 1026932874555457612)))) (node (node (node (node (lf 1597603) (lf 14362435670) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 9150485886046581620800) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 118757993938976) (lf 52232775721031) (lf 52232775721031)) (lf 7986798647)) (node (node (lf 2214731789) (lf 13422362648) (lf 2214731789) (lf 2214731789)) (node (lf 106115691372703) (lf 1026932872743518284) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117015867454570708) (lf 118760812511306) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522841)) (node (node (lf 10478020867438799962124) (lf 7527172387765978988572) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15369789635) (lf 3277151)) (node (node (lf 1876131) (lf 1026915280557473836) (lf 1876131) (lf 1876131)) (node (lf 112713566560397) (lf 7453178237092054122508) (lf 112713566560397) (lf 112713566560397)) (lf 8121032777) (lf 837764098019508268))) (node (node (node (lf 9664798854) (lf 1117019160754192486) (lf 9664798854) (lf 9664798854)) (node (lf 106114751783085) (lf 8486511185782886891584) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 107763280150566) (lf 122609976631447) (lf 122609976631447)) (lf 141303956185305)) (node (node (lf 1812127763) (lf 14362001432) (lf 1812127763) (lf 1812127763)) (node (lf 141300197630113) (lf 8412724220483030745172) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321693) (lf 8781650087062056714310) (lf 6510321693) (lf 6510321693)) (lf 3522857)) (node (node (lf 6375612447) (lf 8486511165991677591580) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 11141079078) (lf 57729259987013) (lf 57729259987013)) (lf 15638241477) (lf 3309935)) (node (node (lf 7046832167) (lf 9150449851752004452406) (lf 7046832167) (lf 7046832167)) (node (lf 1695943) (lf 107761535320076) (lf 1695943) (lf 1695943)) (lf 15235375275) (lf 1008906378532012043))) (node (node (node (lf 80999653353768227677749252) (lf 85769423388696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 127554758180906) (lf 48934106603545) (lf 48934106603545)) (lf 1941725)) (node (node (lf 84023517438318590189256710) (lf 15435874328) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235342531) (lf 14362034262) (lf 15235342531) (lf 15235342531)) (lf 105784551419033653416149022) (lf 3506497)) (node (node (lf 14966841503) (lf 8412553061706957799468) (lf 14966841503) (lf 14966841503)) (node (lf 128107668906183) (lf 7010438362724686807048) (lf 128107668906183) (lf 128107668906183)) (lf 131407143526567) (lf 3375485)) (node (node (lf 12550791339) (lf 9150611981338590085174) (lf 12550791339) (lf 12550791339)) (node (lf 123159128408264) (lf 8560036930209727168534) (lf 123159128408264) (lf 123159128408264)) (lf 15906676941) (lf 900825487919087680))) (node (node (node (lf 1187975) (lf 954865381221548056) (lf 1187975) (lf 1187975)) (node (lf 12550750362) (lf 136352864600136) (lf 12550750362) (lf 12550750362)) (node (lf 66526426767385) (lf 111063425695806) (lf 66526426767385) (lf 66526426767385)) (lf 3195149)) (node (node (lf 50031738724379) (lf 7379535384781250838556) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571876035) (lf 15435874394) (lf 125907571876035) (lf 125907571876035)) (lf 15101321433) (lf 3490125)) (node (node (lf 123708011454621) (lf 7822338316140471222316) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893214411) (lf 122054918258696) (lf 13893214411) (lf 13893214411)) (lf 7047274597) (lf 123154631229464)) (node (node (lf 15906250925) (lf 8265096210403906191418) (lf 15906250925) (lf 15906250925)) (node (lf 963886882651390098) (lf 91269800181786) (lf 963886882651390098) (lf 963886882651390098)) (lf 1007699) (lf 116557561413716))))) (node (node (node (node (node (lf 548875) (lf 14228185172) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 12482986042) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879364) (lf 111061009776666) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023651)) (node (node (lf 1433739) (lf 1008911876090232856) (lf 1433739) (lf 1433739)) (node (lf 4362575901) (lf 9150539935839179931724) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 108864805060676) (lf 119311441764553) (lf 119311441764553)) (lf 3211535)) (node (node (lf 102815008776339) (lf 102265050841116) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840344261) (lf 9150612004428334268512) (lf 125907840344261) (lf 125907840344261)) (lf 123709890961569) (lf 3473749)) (node (node (lf 1008911880453079184) (lf 112161729380396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 51132458688581) (lf 7969885227341442498568) (lf 51132458688581) (lf 51132458688581)) (lf 8121032807) (lf 196619))) (node (node (node (lf 73735) (lf 1106010) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 112163071557696) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 8191210140623480274976) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 9731940489) (lf 1026937269984591896) (lf 9731940489) (lf 9731940489)) (node (lf 864796144299262110) (lf 1117004865827897420) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 104576584825608357357961290) (lf 127558247841886) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391773)) (node (node (lf 10537361549) (lf 8412634117704157593628) (lf 10537361549) (lf 10537361549)) (node (lf 118211393167559) (lf 675616918174089228) (lf 118211393167559) (lf 118211393167559)) (lf 1859779) (lf 3490145)) (node (node (lf 6912663591) (lf 1116987273641852972) (lf 6912663591) (lf 6912663591)) (node (lf 14832738445) (lf 7453205258689818394636) (lf 14832738445) (lf 14832738445)) (lf 1117020816129425608) (lf 11543085063))) (node (node (node (lf 1138699) (lf 1106032) (lf 1138699) (lf 1138699)) (node (lf 105564995960976) (lf 126456722931776) (lf 105564995960976) (lf 105564995960976)) (node (lf 135804116066455) (lf 127554489745446) (lf 135804116066455) (lf 135804116066455)) (lf 140754200363224)) (node (node (lf 14161207443) (lf 1026943867054456856) (lf 14161207443) (lf 14161207443)) (node (lf 140750441808032) (lf 8486529211176512684116) (lf 140750441808032) (lf 140750441808032)) (lf 15101305037) (lf 3522861)) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745221) (lf 12751642686) (lf 57730333745221) (lf 57730333745221)) (lf 61029942616103) (lf 3359091)) (node (node (lf 1333122667527847944) (lf 8486457137089800208438) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 16040714443) (lf 7453367388276404027404) (lf 16040714443) (lf 16040714443)) (lf 130857051963562) (lf 100064887177270))) (node (node (node (lf 112711552868493) (lf 963864884028997656) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220062870) (lf 9150593976835685220424) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106505241) (lf 122057602613296) (lf 48934106505241) (lf 48934106505241)) (lf 141303889002688)) (node (node (lf 963870385950048390) (lf 7379472334386467536924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412161093) (lf 125358687682646) (lf 46734412161093) (lf 46734412161093)) (lf 123160269340830) (lf 3342661)) (node (node (lf 53328528744465) (lf 7822284272944942678060) (lf 53328528744465) (lf 53328528744465)) (node (lf 128107668906181) (lf 91268592222216) (lf 128107668906181) (lf 128107668906181)) (lf 135805189808295) (lf 3506557)) (node (node (lf 33538124898317) (lf 12214730806) (lf 33538124898317) (lf 33538124898317)) (node (lf 123158994157712) (lf 108861718052886) (lf 123158994157712) (lf 123158994157712)) (lf 1648378493358686254) (lf 918844280247222283)))) (node (node (node (node (lf 1335431) (lf 1026938371845161046) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 1035930176393625658) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 91270202834976) (lf 14295916741) (lf 14295916741)) (lf 991349)) (node (node (lf 1695879) (lf 12885426200) (lf 1695879) (lf 1695879)) (node (lf 35738356244527) (lf 1026932871938129996) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762043081) (lf 127556503011396) (lf 136903762043081) (lf 136903762043081)) (lf 3326223)) (node (node (lf 837755303000948874) (lf 864776896402423836) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1026932878649893058) (lf 15033303136) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 17248821409) (lf 3178841)) (node (node (lf 1368227) (lf 9150539918246993887276) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601153036) (lf 82472767504396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7584161893) (lf 963856091224653852))) (node (node (node (lf 1122439) (lf 15033171979) (lf 1122439) (lf 1122439)) (node (lf 7583703087) (lf 954868681635692608) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748119) (lf 8560262115688654241824) (lf 119311441748119) (lf 119311441748119)) (lf 2039929)) (node (node (lf 10805715081) (lf 14227767320) (lf 10805715081) (lf 10805715081)) (node (lf 35738356162593) (lf 8412679184486756958292) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810525) (lf 8191246189211708604484) (lf 1810525) (lf 1810525)) (lf 3211553)) (node (node (lf 121506840682637) (lf 8486457122796149047324) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 792710508083281932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13134604257418583777378) (lf 3424613)) (node (node (lf 127005875364007) (lf 7822257256844736544822) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 8191102043237306908684) (lf 5302214727) (lf 5302214727)) (lf 136355080093896) (lf 918834388602028086))) (node (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 918844281186779208) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 8191327237512327004198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007677)) (node (node (lf 1745043) (lf 15033171992) (lf 1745043) (lf 1745043)) (node (lf 5033746499) (lf 1035944470044786772) (lf 5033746499) (lf 5033746499)) (lf 14832738461) (lf 3522875)) (node (node (lf 12819112095) (lf 10469900316) (lf 12819112095) (lf 12819112095)) (node (lf 13490512069) (lf 6124949611188743929864) (lf 13490512069) (lf 13490512069)) (lf 128108608643271) (lf 3424633)) (node (node (lf 10994520702000933650442) (lf 9150548930943806783542) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214409) (lf 8781559983183671934988) (lf 13893214409) (lf 13893214409)) (lf 7584194605) (lf 12214255627))) (node (node (node (lf 918828891648401546) (lf 11543085080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638576050203) (lf 9150611991234194735176) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 7969876242132420296752) (lf 53332287332377) (lf 53332287332377)) (lf 3514795)) (node (node (lf 48930482233367) (lf 8412490002516081475612) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734412128261) (lf 14362214486) (lf 46734412128261) (lf 46734412128261)) (lf 1843297) (lf 3260743)) (node (node (lf 87046201075363972919820304) (lf 864785693971841068) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270217) (lf 96766150443016) (lf 14564270217) (lf 14564270217)) (lf 9076843046387410583718) (lf 100064886702104)) (node (node (lf 11068532859376786292748) (lf 7822284280641524072506) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933443) (lf 130851950936086) (lf 5704933443) (lf 5704933443)) (lf 1657386792662171752) (lf 954875280517398604)))) (node (node (node (node (lf 1597579) (lf 1117010364392734806) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 7822320312737077985344) (lf 11879702699) (lf 11879702699)) (node (lf 14832804037) (lf 104464342564896) (lf 14832804037) (lf 14832804037)) (lf 8121147495)) (node (node (lf 7600842271574581133446) (lf 1008916274136809496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691405487) (lf 9150593979034708475980) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 122059079008326) (lf 136904298930377) (lf 136904298930377)) (lf 3277079)) (node (node (lf 33537319477275) (lf 864776897878818844) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 126459138850916) (lf 1630279) (lf 1630279)) (lf 6778806307) (lf 3391835)) (node (node (lf 15235080355) (lf 9150593961442522431532) (lf 15235080355) (lf 15235080355)) (node (lf 15906480331) (lf 6493947545257412608012) (lf 15906480331) (lf 15906480331)) (lf 66528037642313) (lf 10469212167))) (node (node (node (lf 1122313) (lf 15301640203) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 1008911876090445888) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 7969786164642314584102) (lf 119311441649815) (lf 119311441649815)) (lf 1693419988130267224)) (node (node (lf 1319057) (lf 1035945568885194776) (lf 1319057) (lf 1319057)) (node (lf 106115691323553) (lf 117661971955796) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869853) (lf 8191327255104513048646) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 2214846491) (lf 1116978477548650524) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 765696606900404250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15638241507) (lf 3457383)) (node (node (lf 1035927981531652230) (lf 7379562420672666271798) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 96766418878476) (lf 7449731143) (lf 7449731143)) (lf 15906463915) (lf 963870384875814966))) (node (node (node (lf 1663115) (lf 85767946993688) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 8265096218100487585864) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 96768432144426) (lf 53332287348821) (lf 53332287348821)) (lf 14020074998952721350716)) (node (node (lf 30238650343447) (lf 15301640216) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235326147) (lf 14227996756) (lf 15235326147) (lf 15235326147)) (lf 53332690034719) (lf 3408193)) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (node (lf 14564270279) (lf 7453115184498247565320) (lf 14564270279) (lf 14564270279)) (lf 131407277777063) (lf 3539321)) (node (node (lf 12550774955) (lf 123157516910646) (lf 12550774955) (lf 12550774955)) (node (lf 13758963857) (lf 87970996813846) (lf 13758963857) (lf 13758963857)) (lf 1941733) (lf 12482723851))) (node (node (node (lf 647199) (lf 1035927976698888216) (lf 647199) (lf 647199)) (node (lf 12752216234) (lf 126457259802696) (lf 12752216234) (lf 12752216234)) (node (lf 66526963769417) (lf 8560262124484747264048) (lf 66526963769417) (lf 66526963769417)) (lf 3260681)) (node (node (lf 1261056275853262856) (lf 94568469331996) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926681115941660810297348) (lf 15033172058) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1585320401323098144) (lf 3195211)) (node (node (lf 123708011454623) (lf 7822320301741961707564) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 108860778528776) (lf 1663051) (lf 1663051)) (lf 62129454243941) (lf 117656804573208)) (node (node (lf 11611234445) (lf 109963645616186) (lf 11611234445) (lf 11611234445)) (node (lf 14295916691) (lf 8191327228716233981974) (lf 14295916691) (lf 14295916691)) (lf 974947) (lf 13690830859)))) (node (node (node (node (lf 873787397950750854) (lf 123154631229530) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 122056528871456) (lf 52232775720983) (lf 52232775720983)) (lf 7986667575)) (node (node (lf 3288473613) (lf 112157702848536) (lf 3288473613) (lf 3288473613)) (node (lf 105015911309487) (lf 9150611993433217990732) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117012018962530504) (lf 122059347443786) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162395)) (node (node (lf 10478164998020239958042) (lf 900805693421453340) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768226848774) (lf 1117019159479058534) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15369789603) (lf 3318163)) (node (node (lf 1876141) (lf 9150611975841031946284) (lf 1876141) (lf 1876141)) (node (lf 130305886871693) (lf 7969687071156861091852) (lf 130305886871693) (lf 130305886871693)) (lf 136904835916005) (lf 900814488306286603))) (node (node (node (lf 109960827576454) (lf 15436144742) (lf 109960827576454) (lf 109960827576454)) (node (lf 106114751766673) (lf 1008911877164236864) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 108862791794726) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186392)) (node (node (lf 1237139) (lf 123151745499160) (lf 1237139) (lf 1237139)) (node (lf 106115624206496) (lf 8486511196778003169364) (lf 106115624206496) (lf 106115624206496)) (node (lf 6241820749) (lf 8560289168072744091736) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 2080595991) (lf 1008892085954936860) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 11812118576) (lf 40136939708425) (lf 40136939708425)) (lf 15906676933) (lf 3408241)) (node (node (lf 7046750217) (lf 105565330604086) (lf 7046750217) (lf 7046750217)) (node (lf 1827023) (lf 108861046964236) (lf 1827023) (lf 1827023)) (lf 130857723248842) (lf 1008906381418037302))) (node (node (node (lf 81000833945388945089052676) (lf 10469212184) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104465886920854) (lf 8265105225299742343240) (lf 104465886920854) (lf 104465886920854)) (node (lf 53332287348809) (lf 104465416306736) (lf 53332287348809) (lf 53332287348809)) (lf 17181802716)) (node (node (lf 118209782145171) (lf 136347495825432) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 8412724221582542372950) (lf 14161633475) (lf 14161633475)) (lf 123710025162959) (lf 3522881)) (node (node (lf 1318945) (lf 9150422824656682041388) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 84671522357256) (lf 128106595147913) (lf 128106595147913)) (lf 127008828350631) (lf 3391869)) (node (node (lf 12550758563) (lf 125356540198966) (lf 12550758563) (lf 12550758563)) (node (lf 1008919579920498832) (lf 93468555034646) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 15906676909) (lf 963875882433953856))) (node (node (node (lf 1302673) (lf 1008908577555300376) (lf 1302673) (lf 1302673)) (node (lf 4362575931) (lf 954875277229064268) (lf 4362575931) (lf 4362575931)) (node (lf 103971162662587912732344344) (lf 118760007204926) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244301)) (node (node (lf 85231410240267290920763402) (lf 7527109337371195686940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 917594) (lf 117111747289283) (lf 117111747289283)) (lf 123710025179297) (lf 3539277)) (node (node (lf 123708011454609) (lf 8265060173910305767468) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758980291) (lf 127552476479496) (lf 13758980291) (lf 13758980291)) (lf 66528037642343) (lf 125353386082328)) (node (node (lf 130304007577741) (lf 8486457139288823463994) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 93468823470106) (lf 1744981) (lf 1744981)) (lf 811091) (lf 1008922874092453972))))) (node (node (node (node (node (lf 548883) (lf 14227767307) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237843) (lf 118757591285786) (lf 121510599237843) (lf 121510599237843)) (lf 2023635)) (node (node (lf 1695883) (lf 1026926274868150296) (lf 1695883) (lf 1695883)) (node (lf 4094009373) (lf 116561923440716) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 111063828348996) (lf 136903762043093) (lf 136903762043093)) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 7379562406379015110684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377215173) (lf 125359358771296) (lf 125908377215173) (lf 125908377215173)) (lf 15101304993) (lf 3490133)) (node (node (lf 1008911880453062800) (lf 7896161321232462676012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 42336231399437) (lf 8191327221019652587528) (lf 42336231399437) (lf 42336231399437)) (lf 7047274569) (lf 1138712))) (node (node (node (lf 188423) (lf 737291) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 7896161332227578953792) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 8191246169420499304480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 864796144030826654) (lf 13691125836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 104576584825608357357961242) (lf 130856782774366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440925)) (node (node (lf 14832345243) (lf 9150503880653881835548) (lf 14832345243) (lf 14832345243)) (node (lf 127008023060679) (lf 720652914045222924) (lf 127008023060679) (lf 127008023060679)) (lf 1859747) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 11543642156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480269) (lf 6494001588452941152268) (lf 15906480269) (lf 15906480269)) (lf 136355080093924) (lf 11543085067))) (node (node (node (lf 106507) (lf 917515) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 1116998268758130752) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798002144061571270) (lf 130853024677926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707)) (node (node (lf 14161240211) (lf 1035951066443415576) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 1026937270790029396) (lf 1597507) (lf 1597507)) (lf 15101304989) (lf 3359031)) (node (node (lf 6375858207) (lf 1035913683719208988) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 14496473176) (lf 48933166948361) (lf 48933166948361)) (lf 57731273252903) (lf 3252619)) (node (node (lf 162734700625928) (lf 9150539923744552026166) (lf 162734700625928) (lf 162734700625928)) (node (lf 14966972615) (lf 7453376395475658784780) (lf 14966972615) (lf 14966972615)) (lf 1941613) (lf 1116992772206690358))) (node (node (node (lf 112711552966797) (lf 1008900880973791256) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 127555160834096) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 963870386419851398) (lf 7527046286976412385308) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55530505183301) (lf 9150621006130030886998) (lf 55530505183301) (lf 55530505183301)) (lf 123160269275294) (lf 3162439)) (node (node (lf 53330676293657) (lf 8265006130714777223212) (lf 53330676293657) (lf 53330676293657)) (node (lf 119310502109321) (lf 7969741112153366380552) (lf 119310502109321) (lf 119310502109321)) (lf 9076870068535266394310) (lf 3539325)) (node (node (lf 59926403964941) (lf 136351656640566) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 118757322850326) (lf 1728595) (lf 1728595)) (lf 16040911055) (lf 954873077803057163)))) (node (node (node (node (lf 1597575) (lf 1035945571099918422) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 8560036935707285307424) (lf 121510599237829) (lf 121510599237829)) (lf 958565)) (node (node (lf 1433759) (lf 954873077803057176) (lf 1433759) (lf 1433759)) (node (lf 34638576148527) (lf 112157702963276) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622493385) (lf 130855037943876) (lf 123709622493385) (lf 123709622493385)) (lf 3162391)) (node (node (lf 837756402512576650) (lf 8265006121918684200988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276696404162) (lf 136354475212896) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9445746397716005191840) (lf 3277145)) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601103884) (lf 7453160222693544607756) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 66527500738633) (lf 85770967400476))) (node (node (node (lf 1237127) (lf 1035953267949748324) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 116561118134336) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881991) (lf 8781695102167609573408) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466164312)) (node (node (lf 11879456905) (lf 117653784674328) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702576) (lf 8486466160781729382484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321755) (lf 8560181070686570725444) (lf 6510321755) (lf 6510321755)) (lf 3244321)) (node (node (lf 14832345229) (lf 116558702215196) (lf 14832345229) (lf 14832345229)) (node (lf 8486430125394151096454) (lf 792710508485935116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13134604255219359170628) (lf 3457381)) (node (node (lf 819750800901554310) (lf 8486340043499488362550) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 8560036924712169029644) (lf 6375989323) (lf 6375989323)) (lf 136355080077512) (lf 918834388870463542))) (node (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 9150503904843137646664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 8560262118987189125158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 893021)) (node (node (lf 1745053) (lf 1035953265466703896) (lf 1745053) (lf 1745053)) (node (lf 13356277955) (lf 9150621005030519259220) (lf 13356277955) (lf 13356277955)) (lf 1008927826794610844) (lf 3309887)) (node (node (lf 14966595743) (lf 136349911810076) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125765) (lf 6493884492663606050824) (lf 119310502125765) (lf 119310502125765)) (lf 128108608643239) (lf 3449251)) (node (node (lf 102816082665643) (lf 117659958689846) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101190349) (lf 8781650055176219508748) (lf 15101190349) (lf 15101190349)) (lf 7315693645) (lf 12214951990))) (node (node (node (lf 918828892453707914) (lf 864791188308672536) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 94905178124558541550665754) (lf 125357748158536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 7969885249331675054128) (lf 66526426865737) (lf 66526426865737)) (lf 3178761)) (node (node (lf 48929945346057) (lf 8486276978811053899804) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115943860034904130) (lf 136353804124246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 53332690018337) (lf 3293511)) (node (node (lf 87046201075363972919787536) (lf 9150449846254446313516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638012041) (lf 7969786148149640167432) (lf 15638012041) (lf 15638012041)) (lf 9076870068535266164902) (lf 112159514787864)) (node (node (lf 90673421238059478307651596) (lf 8412580091001303466042) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107619411) (lf 7305766419586253045782) (lf 6107619411) (lf 6107619411)) (lf 13577312605488510992432) (lf 112159246467148)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 8265042170506912530496) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217476) (lf 107762877497376) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147479)) (node (node (lf 1187857) (lf 109958679560216) (lf 1187857) (lf 1187857)) (node (lf 106115691405471) (lf 123158993305676) (lf 106115691405471) (lf 106115691405471)) (node (lf 9150593986187843240136) (lf 127556637229126) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326231)) (node (node (lf 51129237069837) (lf 9150449837458353291292) (lf 51129237069837) (lf 51129237069837)) (node (lf 56630687899719) (lf 1117018059967430756) (lf 56630687899719) (lf 56630687899719)) (lf 15504023779) (lf 3440987)) (node (node (lf 1417379) (lf 123156845821996) (lf 1417379) (lf 1417379)) (node (lf 13758980237) (lf 84671790792716) (lf 13758980237) (lf 13758980237)) (lf 8121098345) (lf 10469212171))) (node (node (node (lf 4899151881) (lf 15301959780) (lf 4899151881) (lf 4899151881)) (node (lf 7583834161) (lf 12885639232) (lf 7583834161) (lf 7583834161)) (node (lf 135804250415255) (lf 8560081975002093977638) (lf 135804250415255) (lf 135804250415255)) (lf 141303956299993)) (node (node (lf 1450129) (lf 117655261069336) (lf 1450129) (lf 1450129)) (node (lf 141300197744817) (lf 1008922871206723668) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 8560262136579375169606) (lf 6510321749) (lf 6510321749)) (lf 3424553)) (node (node (lf 2214846487) (lf 10469720092) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 792721503199559712) (lf 1646665) (lf 1646665)) (lf 15369789637) (lf 3539303)) (node (node (lf 8486322024707295297670) (lf 7527136373262611120182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 7453277316283856453644) (lf 7449862223) (lf 7449862223)) (lf 16040878251) (lf 100064618561590))) (node (node (node (lf 1155085) (lf 1026906483658555416) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 954873079682203720) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 108863060230186) (lf 48934106603593) (lf 48934106603593)) (lf 2105581)) (node (node (lf 47832447000599) (lf 126451354222616) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624729795) (lf 136353669906516) (lf 13624729795) (lf 13624729795)) (lf 53332690001999) (lf 3440961)) (node (node (lf 12819095703) (lf 7527109346167288709164) (lf 12819095703) (lf 12819095703)) (node (lf 15638012103) (lf 8559919828922833928200) (lf 15638012103) (lf 15638012103)) (lf 135805324288199) (lf 3187075)) (node (node (lf 102816082649251) (lf 8486529194683838267446) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101173905) (lf 7010483406417541988374) (lf 15101173905) (lf 15101173905)) (lf 1941709) (lf 12483387450))) (node (node (node (lf 81605370723245044590002182) (lf 1116992771199516696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12752216218) (lf 1117002666804641864) (lf 12752216218) (lf 12752216218)) (node (lf 53332287234073) (lf 107764890763326) (lf 53332287234073) (lf 53332287234073)) (lf 3326217)) (node (node (lf 1261056276323049480) (lf 9150404801462079504412) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 112713432342723) (lf 125351842578522) (lf 112713432342723) (lf 112713432342723)) (lf 123710025212121) (lf 3375437)) (node (node (lf 106113677893777) (lf 9150485875051465343020) (lf 106113677893777) (lf 106113677893777)) (node (lf 99739700883462732043010058) (lf 111059801817096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66527500755045) (lf 9060433944)) (node (node (lf 15906218155) (lf 918836586081779770) (lf 15906218155) (lf 15906218155)) (node (lf 14430134467) (lf 87971265249306) (lf 14430134467) (lf 14430134467)) (lf 974931) (lf 13691347020)))) (node (node (node (node (lf 872488965) (lf 125353654517850) (lf 872488965) (lf 872488965)) (node (lf 12819226795) (lf 7822338327135587500096) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 127554087092256) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791)) (node (node (lf 2214731785) (lf 13690830872) (lf 2214731785) (lf 2214731785)) (node (lf 105015911309471) (lf 125358016593996) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454570696) (lf 122060286967896) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195163)) (node (node (lf 85837127663781805736280076) (lf 8265042150715703230492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113812943986883) (lf 15435956326) (lf 113812943986883) (lf 113812943986883)) (lf 1892579) (lf 3375457)) (node (node (lf 15302230178) (lf 125355869110316) (lf 15302230178) (lf 15302230178)) (node (lf 14832738501) (lf 6125039685380314759180) (lf 14832738501) (lf 14832738501)) (lf 128108608659657) (lf 900814492802809900))) (node (node (node (lf 109960827576454) (lf 15435874315) (lf 109960827576454) (lf 109960827576454)) (node (lf 864788446912544912) (lf 123158187999296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653068487) (lf 111061815083046) (lf 135804653068487) (lf 135804653068487)) (lf 140754200477928)) (node (node (lf 1269907) (lf 7516930072) (lf 1269907) (lf 1269907)) (node (lf 140750441922736) (lf 1008922872280514644) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241820701) (lf 8781695136252470034526) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 4228112411) (lf 9150593952646429409308) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 11812167728) (lf 57730333745223) (lf 57730333745223)) (lf 1062977070778040516) (lf 3441009)) (node (node (lf 7046832137) (lf 109963377180726) (lf 7046832137) (lf 7046832137)) (node (lf 1958095) (lf 111060070252556) (lf 1958095) (lf 1958095)) (lf 130857723248810) (lf 1026920779927552054))) (node (node (node (lf 81000834017446539126980612) (lf 864785690750451736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252682399910) (lf 9150548940839411433544) (lf 135252682399910) (lf 135252682399910)) (node (lf 66526963769431) (lf 107763951239216) (lf 66526963769431) (lf 66526963769431)) (lf 17249018081)) (node (node (lf 118209782210711) (lf 917528) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235375299) (lf 9150593984532266614870) (lf 15235375299) (lf 15235375299)) (lf 123710025162911) (lf 3547567)) (node (node (lf 35736342732825) (lf 102266124582956) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564270277) (lf 7453178234893030866952) (lf 14564270277) (lf 14564270277)) (lf 135805726941383) (lf 3416479)) (node (node (lf 6862972516324592599178) (lf 1035927977370370102) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113263389507728) (lf 96767089967126) (lf 113263389507728) (lf 113263389507728)) (lf 15906480301) (lf 12886007872))) (node (node (node (lf 1433745) (lf 12482723864) (lf 1433745) (lf 1433745)) (node (lf 4094124077) (lf 8265096220299510841420) (lf 4094124077) (lf 4094124077)) (node (lf 103972048106303450790821912) (lf 122058542137406) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 7822257242551085383708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 16643981402) (lf 125907840311491) (lf 125907840311491)) (lf 17248821471) (lf 3375445)) (node (node (lf 864779649745649808) (lf 8412634126500250615852) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13893198019) (lf 130851011411976) (lf 13893198019) (lf 13893198019)) (lf 62129454243913) (lf 126453166161944)) (node (node (lf 15906218125) (lf 954865383100809274) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400632900) (lf 96767358402586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 811059) (lf 1026937272333533268))))))
set_option maxRecDepth 524288 in
private def p28077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19563b386548ec71d9432a475d8eba19523adc75b0ca91d863b186548e8b1d8432a46038e8a180a06cc0bb004e03626e6c6471b99359e3108d669a97014c6a54cf7806633da685c0b51a150e0602a838080df013c037406d809e01b20d7c031035d06de01881b6836700c40d941b1806206c20dac0310369077e02981de99d3014c674432f80660cba070c02f01c1039e01780e681d300bc074406b809e01aa034c04f00d1039601780e481c700bc0714cd580a23352084c0510211041e0288106821b0144086433180660cc2199c03306650cb6019832c9a4b0b5c6924cc980623322704c2271b59381e2ed865c9c0b03c40b54e038a4a0072361c7430d8533763318cdc9c031234310863c9bff02f40178db701c137f63318cde9a3b140468e4dfb829e13f40c04df98a02060a19ac033066937de0a784ea9beb176410046cf8e3a1b3a34ec7570d3937ce0a580949b1306340cf4d11805a02c4688403f805a00fa344c0a71b1101de34480769b4300b46d04d93816e1d1e1de80948d1b1a3402f40438066010a01dc02f00751bd627e844c821f014408746eb8dce19ba342c0770d0a1d6437a468780a6085404a468380ee364c06d400380ee1a0c34387570e8e19bc375803900060c626f8c3bd09d537be00f805e9bdb02041224deb8d1a016a6f4c02501d6036a6f3c07d011e090a6f2c3fd01a1378e1188a488d6b1a0c03b46818d021ad26f0c28b10fd377e0128021069200e26eec07d011e09126c0c02f029636026edc0bd1bad376604983e29baf00bc0ac843101c51bc636886f08d1b1a3403b4dd58d0a01da6e9c0b304893746012809900b600e46e7c6730cf9373625783ef09a6129a6e5c4d3160d35c60188d709b9308641524dc78382371635c87509b870a0c11882b28d971d7c3654dc184460a92340c71d0d0136fe05481f9047d36f602780a903f201a236bc74d0dad36ee3188db98caa1d2c3af875c8d731d0c35c4db780fa022401d46338c1a0fac23984b10c6519b633687069ae3085c6b847158ebe1c526dac35707bd36ce11b82ae9b63059c27a410f817e043a3a6c74f0e991a2e34580768e031d7c3804daf8aee339a6c8c0a71b2136b61df80949b570f2c2734da980fa020c034404386b2010a6d3c02d016200ea6d2c6af0ce71d1c3394da3805e36026d0c0a500751b263b486c89afb0244154467b8eb219ea394c52d0c0635f43944d9f8d661af63ac86bc9b3b05ec162468d8d061d5c33c46698de201dc334868c9b371a1c03b4d9980ee0c6c3438d978e8e1baa6cac05507720252349c7470d25364e34987470d0d3646027812900d11a3e3ab868e9aef01dc6bb866e8d431ce43504d8f869a0c326c6c6e70d55036609e80d89b17088c1314d89825205fa34fc7590d3d1b9e3ab86e69b0f1aac0b54d85814605a403b8d770d55042e028810a9b0701f411f4d81817a03826bfc68f0eae19ba6bec7690e89199e33386b49af70d9c0204d7980a2030c0874d778eae1a0a6bac07f055135ce01882231ae306340d74041805a01026b7c031044606340d847418bde19ae33587408547014408742a18546023c1504d6d81220a926b5c3031ad3132420b4d67890e19020cac1950c1535362668d4c9acb168431e463388021c1c319866d8cda1d4a6b1c4bb02c213ca6b0c0fb0239357e31186409abb188c33086409ab7349c00e4d59831e067a369c2b104a21b4c363c7690d8d355e04984e89aab056c1534d538c1a18ca6a8c0d704a11a9e35387038e9e1c0a389c7130ed21a8a34cc66d0d31353e3b487128e171da43854d4d82ee018c09844298c3a118406b84289a97087c0ef4d498c5e0f96278874d0e9e1c8a1edc3db01020f926a3c53f0cb6105a6a2c0190615350e0c7827a815f00b4057803a86e300b41b88040889f0b5c2274d418cbe191269fc65f0b5d34f603e808109cd34ee69186429a730f1c0ac8d378882138a69ac08101220602056c033065e1894196403d805a02b401e4d338dda1a5639c86949a6300cc1e08d2f865e155e2a685570c1534b6043808d003934ae30785331a531954396874f0ec1349e0c8860a9a4b00cc1e0832c9a4718842704d2181820fea68fc6050c12112a68ec3bd1a37053c2714d198cc2191268bc61f0c8534560568d13805a00ea0c3c0bd01a1060e0c3807d030534461b7803e9a1f12543224d0d8bbe1972685c5011a130ef41f14d078b5e16a430f860a86d300b41b4803e9a0b086c2f5444f80aa0f041c04449889e181c2244d038a1a141c32e4d0189fe13e432e4cff8896112431284e499f301541688cf889cb0eec019834d059e0cba270c4e50122138267ec14f0a020ef42734cfb805a02c41b1803c99f30e441dc838099ef0eec1ac832c99eb0fdc1fc8cf099e71954157875d0ebe1b52678c19b003933be30c84790c6533b6266865c99d7195438987690eb533a60c981de99cf1834318852d19cb1d2c395c75f0e55338e0f58ce18caa1b0c3a1876299bf177c66ec4c50cb9336e303815102a6098266cc3d107b2025266bc60d0c2e119c3194cd5818e0422669c6090c0e15b42b38225035d334630686190c65333e5168283131533361f983f50039332e2e682350be133260c9821d036d331e257864709a60fbc2524cc58b9612e41c54cc3846a17340f54cc1834a0702317c60d0c5d) (ReplayFast.packedGroup 6 0x2fde0c0816117ed3cde24784168fdb013c02887ec9e6b1c743454f338b2220da756c6190c2a1f0a73cce790e893a2e1198db98fe23ab43a847f38c1a36e43f8c5970c611fb6263817b02611ebe25b860d08d61d8c3a287071d151dce30687730f661ff46dc8cee8edf09fc324860d0ede1ebc3f88cef0e9a1fcc3a284b7019e1fb23f9c05500a617443f94f3188da3cbe1f584009aa318746a84f2d87d2116c2004f2b8022034270bc65b02612cd6324805300a209c459a8e168e831d043b04f298ec21c4429547e38fc61f3a793c2011e4b021403c82449e4738cc2e047f39c421fca3f1c28b0fc53c860fd82429b9f015402985d11e411cd600f80391b9e1cd2790ce210f7d1b4e13e861904920a2c3694f1f8cda100278ec6210c813c6e008808301c13c6633587609d1f3a3c3a24ea79d4e0ffa78bc72b0df217e42964f158eaa18c2789c21d032606c2788c0b3042e090a787c2171e153c3638a872109e53c2e0c681b09caf0b3c72b4f09809a0ebc35a4f07837e3112782c14d01293c0e0a780949e030f241994eff87760f7a77ec21503e63bee0c781de9df300647698ccd01a13bde2c7858914e13bd62e48ec29de715f42c1857714d533962c4853319ca18c2778c28305613bbe190801c9dc700bc7714eed850608d46794eeb8bde3ba6335875098d731ac18c4ee78b8a175c1c04ee589021b4433b4ee380661122770c4a306ed3b7e0f1868c81fb04f405d80fc9dbb086411f4edb8e4a1d8a76cc053043e025276bc5d70b7d3b561d38eaa8d07009c3414ed38a423b46313860a80cb08f42ef806504013b3e1da854306353b360a880c301d13ac61e08eb09d970a24123c1c904e90906123807f04813b2614982749d8f08641544ec59b260b1247fc8ff050a27b2761c5130a593b061f4845508011ca628987289d7f198432e4ebd898639da75dc4c3082d3ae620b86090a7d3ade10f82a69d6b0f2c2f54eb381560f82758c2d7065d3abe3b08ead8cd617c2755c0ab00d93aa6168830a9d4f1c1c3b14ea58cbe1972751c4af09e53a86380872b0a5617f41ff4e9f8c52114274ec62904c13a6e0ea827a9d3314642de4e978cc605ec1604e958d521d8a749c3071a8d3a4638387531aa53a3e38184009d1b087c15247238e421c8c3808e8b8e9a10042fb8d52871b172c1c64e8985c614aa743c51d0a36007273dc4bb1cf539d623584008daf12c473a41798dae0ac20b9c17902e60252742c23503dd3a0e0ea85be9d0336e43174e7f83aa09d273ec04d008e0e3273dc049008e0a140b1811e8e2f373438b8e798e9a354a73bc6630cb939d61f584aa9a9b13346a68095009e04c21a7c2cf069e0cb23a3c14f016a1d1a367c51f0b790a4610382ad0d161b3c1484c6f813a0e1c011805e8d1b02741c380230d1931b6010833d063631ae3758038979b2f34637834718d52f3619e834118d92f1e5e68549178d39ce2ef83a89ce308641214e2980b638a40b54e6f82a20382736c0bf0292048c0834e1f859e110470f4e218baa3882735c2431cd3024c1ef436d86da00fa733c15b09d1399605b82429c07149c7014e6389961972730c3d3007d364616d82d90c1507f66c8812903fa04bc68181831cbf0aec32e4e5d87760cba72dc355066539661f584a49caf0d441974e55822605a2729c02f02ae0252728c0391c9f373c02e4e4d8a020612725c15901c139262eb85c29b0f1a3c6c34e478a3214fa722c4af0e89390e10d823e9c83086c1214df3805e37ca71fc0b7048938de15a80b31c6d38f604983dc9c77132432e4e3984f60a9271bc219048938d614b80949b2708640ad8d929c6717ac718c51f0b8538be24283f11ad538b616483189c13055c0178e089c57038c00c832c9c5319ec3564e278ebe0c3a712c4bd0ca9388e1e58e0e84b309643054e218a32170a70fc3c7065938761dd832c9c370eec1ee4e1980fe01f415243a583fe1972097c0ab025e0e940354e178d921d6a70ac2cf0615384e693819e9c231ad46c34e0f844e17aa0b6c6ab02d9383616783349c1710f43a74def859e0cba6f4c3bb066937460ab8da29a631b7432a4d2f8b921be2661c5d70cb91da605583a300d91d9e167830e8ecb02d40c0475f85aa0b4c305475d844e0a9a3acc75701c5036607580d88eaf18a412f468d808e1a323a7c0331a5d1d0e16b8d308e77011c6e84739826e37a239ac0471bdd00e601280388953191c25444a58c8e1292297c60f0a5d14c6307853081fb012407e405f808e017a0e5c04b039503fe02480fe863700ac18d405b808e016a1bcc04d06f10c660158318863b00ac18e41a78052069a06dc02701b50dde026837680bb011c02e44038c22100a202c611080910063088400839b012c0e646318c1a18c2255c6470955129e32384a684e31924138426f8c9209ba31ac60d0c690ffe30883fe8e5b0a0c66145338c1e14ca295c60f0a5514b6307852c8d6f1d3c35b47278e9e1cb237cc75f0eb91bce3af86f88d7f1d7c35f46a58ebe1a9235ac7570d691b7e3ab86f28dbb1b7c36e46cd8dbe1b32362c6df0d891aee36f86ba8d371b7c34d47258e4e1c92383c7270e0d1bee39386fa8d531c9c354472f8e861cd2388c7430e5d180e3b486028da31b4438846e58da21b9238ec71d0e751c6e39c871a8e1f1ce438746b18e721ac2371c7590dc5)) (q (ReplayFast.packedGroup 6 0xcdc046807b006600bc1f184f919262f9420e87dc89f313447718337005e0cf41a08be7191210943be8d031eda1dd2213c42719560d2c6574427868e0d2465b4415867a0d0c1a08cb2801f0cdc2b7842718a213fc19e8341082a003c27c8cb0882b31442b78427082a0cdc046807b0cba2f362eb83de89ff109c01984ff19251df6046807b0ef913fe62883470ade109c27f84f9082a0cdc046808b00f600cc1ef8c2718922f346868242989300cc01881b91891309e03d8337011a0f7c2b7842718a213fc27c841517e70e8432e44ff882a0cdc046807b006632d41a38cad184e2fca20ac08b0066198c20a8c4b09fe31c2625c66301160d0427f8c72882b00c420a8341037213fc6264415806600c40dc84ff1895003e0078415098a0c2a628c56f084e381c2808c510f05381e0168b7a984f003c1cf841506152fce32e877d87420f7a213c56f005a109c27d8b7a8ee312c479744278ade381c1a4833d0ee2120c2488453006600bc27d850b17e6309c07587810eea185c31787490e16109c1f787768ee30cf419b808d00f600cc01784fb0a16140c2848bf3184e03ac3b8865d05d20f7c2ed877c9c0f15bc27d83370a06142470384131915381e645800f061e381c1854f778a1233b2301c62f0c061d227bac0ed083e1dd27b9c6090c0a11327a8cced01a115be19b8f508ad715bc302856a9ee30d0464b4f6f97c603ac60b4f6d97ce03ac60d4f6b883213a21bbc2cd06ed3da606b8f67834a2f62179c02100720bcc37186709ec717442994cbf819e060265dc6230ff532e611b82b298db0b246364c739c7e31ca638ce3f18e11f7607787748ef71dec65c802f006611240188c9f192a2fa4621841f0fba187c311880f901e06943da47dd993e00cc64a802f17d2107c224808b0c82198440987dd1c7e08dc6324cb9811a02242734c5198a200bc0168c5396f203b45ac4c51805a2d823e0c0eb18391dee7a887830112023424684e906d600bc6288f5f1ec61f043bd880e98a302340458033006215042f58cb918a2312c2a18c52997332fc65c8545197532fe2a38549197d3d9664a8549194d3d8e01980310c3e3d8628f856c9ebf00c4017862304c51c7e38f84289ebb00cc017802d17ca2dd47adc0eb18313d66018802f04c53d5e28b856c9eab00cc0168b751ea706e4630471f8e161c7a7a8c08d00f60f8a7a7c2c906720c627a6c4cb082d3d2e696832e9e930f241974f47812202040c24f458bce147c2b34f4385a20e027a0c209013a366a79ec3f71e730b7c3054f318416069a756c12502153aa6052803e9c6312247718cd8821f043c09847138e26047a6f4c6150c5d373e1f88d4d8c52182a5e8cde906e52cd62498d6a9093053476c484380da04c23c8c5170f212076754853e902318a422348018bbe019c10047c585f600723e1c5d1050608c40f847bf80aa014c71847379002212439b87c310221efc77a81e710021f14424873710221efc2e4881d0cc21cac39e808501060aa415f82290bdd20460ce81e68faf323c5bf833d19311cde0f3819d0f8a198439b86210f0e1dfe2d487fa8e6f3c6c39b877f010a1f5c041805300a2204406b8bdd17a209b41548be090672d9461d833d18791cde0f38801034a186c02a804f00a617642e182010b82144411485e10a961cdc35d81c08f8b079c3e287c9833a169a3e2c801010a004c0d787c90f8a20cc41c47c98f923ab440081e7108618c43a5872b00aa014c71085d90b8620bc28885c90a59210e4008085002606bc0f3805500a620cc71088430b921efa421c81d00aa013c0298e210bb21efc10082290bde3bd441dc7270e7d207602a80530bc220723e4c801010a004c0d7883b0f9220ce0d28c44903b17642e04801909220042c088409003200430f88490b2e213a400c57303ce1fec40088430b22067441848018b2e15cc3fd81e70b1a067441947fd8c3e1fee330863e8f9f2f7c619824d18b91ef662d8bc303c6319a0f3c1e70fad1ee625f8f2c8f6713143d7c66319851e462cf853e83cf1e440f3884e8f531844747479980aa014c2e08087010a01540298e328f231984042808300f20aa412182be8f0f123478e477b81ae2fa23b9c085002606ba3b6c08700f20f8a3b5c24305891b362458f1c83cf1f3c78d87a90ed61db43b987990ef6079c75e881c83cf1834042804f00a6004c02884b501f6092413f864917fa2e5c5e881e70caa1b34137824d035e2fea3bdc7a90ed63c6c3b68799049209fc3068649009e01442e38657105212d407d8655166a2e5c5e886cd03c609bc5ff8289049a0b047888bfa8ee71dac795876d819e1db23b7c70707fd1db63f687fd0ef61ef430c863310391dae3d487870eda1dbc13f860d0c92015402980cf0f221dac2578cef0e961be42e88e210f251dbe3cc876f096e12bc3fd476f89da09fc324876f0ee611ac3d7477380aa014c3b985d11c4220023d7c15d1e721e2e39284f48edf13b413f8649010e0214041800900a235343b785d30f5e1dca3b6c27f0c1a19246e7878b019e1ecc25b87630e0e1db425b87b897ef12dc27a47b99e621ee23c3c7870f7203ec08884ed010601e40288bf70ed91e1e25d8f3d0c1a1ea413f86490ba21be43a58cef0f0d3cfe2f585c49e7b01540298e21106d3cee02a80531c413ce613f860d0c921d4c3b18cd11b9d) (ReplayFast.packedGroup 6 0x11644584f1f9e3e18ba80fd01f0129330639986bb198142161de84e28e3701dc38d84daa107168468b508195ea12c4561507f896e12bc55c507d84323992786c2e9150d331e25784611e1a331a83dc48d0c8541e60678ab8a0ef2bf46e68aeca0eb3adc839c07d01220f8a838c6c50e6541be11a8ccb20cf419c157506d907617c22a5c1a50a9541ae18f82e0a0d30a0c6794fdf879a3f7a1fdc01b07f5094606b86c704a141363af830ca0970bac6588fd39fa614ca529c44b089a0f1c273488fa096294c230888e94bb413452e845b1129419e33586d88e2f185c38b506581220f72123c2310caa33cc3628289048e07aa831c3f719e141862cb82371f191c7e38f84f0a0bf02d40c2905d81220f8282dc23712c141661fb832105c1415e78f8634a0ab08cc2f7505387ee182a828c597209f08cc7c6504d88ae11c4458504b88ba11dc45050498c7e19143108498a08f0fbc2698428a08b0b8c6584eb784f63adc13b5043846a17ba820c18d0ad940fe32b82c4a07b145c55b4a8b8c4a2a2a7fcc225035d2ade1938ff895170c9c2b64a7f82ce0aca53eca8b14f90b961728cb087cb0f946a94a7d94fe12e42578a7c94ff29fc2598ab6a077145c768503988d611bc23988949d0317347405037958611d452d5035958611e44565033846607aa7e1cd8119fd2b0611882ae94cb0f0c2744a5f94ca297c7e1903294cb2b0481a8a6495832aac560846314a940d622c846f14b92996532845715bd13e662084f916f140ce559845d14b140c630c861513c139e63068e78a05f195c29f502d8152090a815c05100a609e2814c47908be11d44485027a04e119c23d8a5ca04f225423188b0a04b061409850238126020412150218b3a190a80fc1770585407628e85171e95406e1f88487082d40661e4832c9fa3176c7e84af387e22bca80bc3ef09493f5e26989ce95e7121c7eb493f8c4e148c3054935926a2bcc25a893e926b12bc25d8934a02b18243039014921f2434257890ea02b06ac2b84e818c1a3a02809c2d106194046312860aa01f0a7413a4927a01e249c25c893ea01f130425d8a9495272a4c25c84bb12492a4e54984c1127140368068a9709822502806c4b9097624a2805cab909662a1a804c5d10df11dbe3b787309fe73fcc3175007896212f4548500585d63a82545c4b1097a12dc5454f3d8c523cf2801c6210c15400625e87609b5f144c30a8dae9fff189c1314ea78c223a9a79cc2dd1e713ff622c846b15b93fee1498276960b0f9c2004a1f943e13044854ae3960a11545714ff98c4a159a7fbc149029a09e27fac29f04e934a6694852c9f233e442244ff38e961c546634ff187720f8a7f7c61f0ae13fb60b1815f11893fae31285709fd3032c00e4887910e24427f3c091054d3f9600787e89f4f185c7d34fe3843e054c1524fcb8b923f2a73ac46b1cea18d27f0c0f902613f7e1ea80949fbb0fdc00e4fdb820204c273ac74b0e0239d27ecc0b502613f5e31084469fab10147e9c7070e6133ae67586d69fa30c143c84fcf82a2030c0844fcd816a0f8a7e5c5891f931be47e3c74b0c69048674a81209f8b188424684469f5711b47d54fc388be11d45294fc1803a3efe1fc860a9f7b353c36b4fbb811e06127dcc5710ad21684196417982f233427dbc5c90ca93ed611b8eae9f6708541224fb18e9618ba443c161110d0476353811c9f5f0dac1aa856a9f5b0d5c2b885a694bf11a4235845514bd3eae234845511213ea622f88a09f4f117c73c4f41898e043a714c09b1c51036604f80d89c0f0ecc7034e05808e3d026b0c09f1c09109e1408d60882b10542134ef78aee3bda73ec5cb1cf91cee00f873a9a77350469d4f3789863cda7d2c1551ee93e8e0aa81089f43052c0714ef58aea3bd2760c4b71d8139be0618e6e9a1f197c6874cef8c1a33ba74cc5d51d313e7e0aa80c68d9b197c3664f9d82aa3352674c21d19d13e6e2fe84aa869f0f1c217834e9f3309cc1614f97831a06ba7cac4910c813e4e30386409f2320446c04f8f890a105a635c57b0ba23b0a002c2170369000e0018001000a31aa0d9c18d03653b9e77385be9f1b17c477486349f17056c2734f3183163cc247fc8ff04fa0a044854f8992620a045014f878c52189c198457f8b1615fc2ca8b129f0b189c28b856694e7165c2c08a7294db16642cb8a6c9de715d42c5858914e529a65368ef314d13e0e1b78ea89ac312d46b04f818a4600727bfc2cf1c393df613d82a89ef7154c7a44d878a76067c2d781f70c76140c32e839f07b5031e06382a281b304f40758d8701b13de60a586889eeb0f0c2734f6d8bae14941be85bc9e5f055c1534edb88b611842338ac09c0f0124015841b028219a47a74cb78b9e14aa659c5cf19cd32c625883eb07fd32be2e485ec995b3b6c27a4cab89f613a2341c13701461a0a639c5db19d905160a2842501b531c611a82830565314633d805a989b142c0c04bcd870e01722b7c033006218942b6400f801e2f342b785038a12140c32e4bcd866e023403d8bcc98971d4431a4c49806600bc304860508a1309e26988168fbb1f745ba834719091f761a0833916e513fe26384fe8efb185c6a944ff8986034227cc1b918c5003e00784d11dc60cdc046807b006600bc01684f916ea2d645bc833916e60f8c3be8d031eea2d8227cc4d11dc6))) (q (q (ReplayFast.packedGroup 6 0x2af655e8479114d46de2358473118d46d6235847311912b3e5648ad30aea2b3a562c57d0b122b128d9cac70aee2b328d8c4731165433686688cca35f11c47f583270b5d46b62ec91ab8a3e16fa8d4c1d503ba067a8d3c4c922cd152e30d854aa34b31145f5824d1901468e05f8fa2a3430a2c8cfc64904fa33ca8cec25f04c6055c86e8dcf01c53a867508fb0a33717842f65199833a09028cbc4c90612105a8cad0cf0039464e8368532a26706948995191804a028410280769a93185c2698d48a2cb132c8b24f8f8c321fc2573c3f11f1d236657388d908b62b3a8c7c60704bd449e30d81a5224d0cce1dd8332a31b02d4287518b8c2212fc37c4b13962616142c8859716212c4e58e8b170b022c4a58ec57b0b1a2c728c4c593162d2ebe0dc8bae98a7314c07880eb17cd461e00f805aa30b02ec06d40ff817603fa898c13701d644c28c1c20f0d69460620f847ca2ff0d347bf517d859a0eb418d517b803e00e24b9c5cd0b9625ca074c07d01220f7a062c0c501d1224620f889084df092413751798d0e09d28bbc15901cd45d600c830c927730f41268c7886db02c41b648598bb2432210ec93b10b2059c4894193832608740d750f5818643d2580cb01158a11ac589517387820b5c19a5171a2e228fc4468161123145c68b8894102be23328b8c16702c621728b7c21b1bda34128b6c3b709e145262ea9148a2d70edc2f25169804e00a4129511b817a039283dc15701cd3a8e2698ea2932b197c88d498d8c4241ea4c4c3c30701218e4c4886708d6218a435c98d132a11b4435498988f211cc4c451678bae3afa8b2cccd082d458e1fc844c8ac7158c1b9516185021be2759c3971d65457e1408caca2bb00bc13b80c30039456e2a48545192d1d1e3a383bb088d45662ef8240a2af0494084515587663d3a8a9c3ad059a0c628a8c34d1c3d39461a383871ca1453e277813b1ac145360618fa2a2970ae432e51498a3216fa8a3cc41049a31f28a2c51f1d05199e33381a6a287324c2128be6a2832f842128c78a27f12e437c47c197d21f045bd513d8c52205a89dcc830a9231e289cc3750b7944de25c84f0a26b12bc25d878ea26709241275131813e05a46d28038a25f00c4017912d8c0a098a895cb650a922dd2894c3e91e3d449e124828b049d44963138f589d0717647415123860e1e4288dc6212235431603390c49cfb12e473e4fa1817a3e8277cc01b1df1361e1b08d86852304e414850098c1e402278bc60f1e2d448611e823b0129447e2598744a23b3514068511b891618f2353c4b507d610043538426a2333b2414981f3058533a62df8ce90ae1445e87c8242a04b01440279024970b013c02a83a8970710545c18b8517114456226832f089532d606e8262970f32f465a8343170d0dde1d784a306ed38e602880530106021471c902aa227181413051118ac2182a887c3b907b94436313856c9f4f12e47d3510b9d1a05340a981309f7701fc7dd50e3a1c6292a884c01d020609da829c62920a5441e091910584ee053475b51018262032488051038c8e19245024fbf8c4a3efa880c051003943fe028805304f5409603c8083204943be02a90ee847f01e4042823ea1fb02cc0c250fb8ad611c469250f9842a086c2df50f7842a077a832c07d20c943d60a880e2a1e708c40e34d83811e360a878c27d12bd3b7670c8edc9c7b01fc71e50ef85a20072876c3b9070121ee235887aa1d70b741c050e984c6097c0ab80e2a1cf3534831d0cf20c52b061418ac0a1cb088c0d8432f878e0cba871ca130516279a7e4c60d1f911d663ac825ca1c312842244b8586762e1286fc27f050627ca840c0c919e140a62e981f0a04f40a4813507fa0fe420286ec263018a182a86dc0c90039436621b842d0c15435e1de83dca1ab08940d850d38bee0ffa868c4b909e931966218b7b03723192613c82b184e2092867c6291f7d40e65be8c670372311281bd0cf207240da867ca7b15ae11a45874fab98fa318c1568c1a911f3eac44750cd9186432e26988ba800700ac001412d825a1972138c27d04e143262638ea4a18f030430550bfa17e30cc0de8b6ca18b133473950c39096161441e4f4182e602540308f40a183185c30a8ae8a17f06ec0df8b64a17b172c3f94e35852a38d285dc5d92173131c73b50b780c208f4100500ba00e402a85ac46711512bae56988dd08b62baa4bac97508de11cc430497592ea11ec43150b3931e11cc43648a1914211bc4c3c4731135228652d847b1159118e231898708de11ec450498788c6296c239889088c711642318a5a90cb261c22c847310c9261e4c3846710c529661ca865c88e318942b4445794b2115c238845b14c1296655988ab08ca296222bc89908ae22e2858c44d1c96111a857c61715d942b630c89e4a157181c20b50a980fe01f415350a7859e0cc22bcc57916392b661f583e915b1429606b8be694630fac1f48a309f97183c7e55071a0e207c2851c72b0e7a332a6b2c61f0cbe12546b250a187ae0f3c04a4add918a119c56e509f88be11e4459509d88be2ab27d3c60d1f4d426e312860b1f0314847c05099927e007284bc4671199425623988cca1270c34848c01b033d312e625852ca11f035c5ea471788be1c5a846c3f70a424042845c3f71da5422636f867898971c44625508788d612dc82b48b188e6) (ReplayFast.packedGroup 6 0x17348195269a31a0f7a07dcafd01f625328ebd1d716e1499e6108bed01d62dfa932c75901c133861438059098233840f84aab8c4243ac3054a5d956a11cc45d4a558b8616f4451c2210bd5223e4478a5d14aa228c2328aaa9f873f0c28752638a2e4042930c44d017a42c292fc0d704a54976130826304460652763c219048601f4763525b981a2f640758b64a4b3064c13a827b0446054c15352578542317292ac4911a81494e11b8c66a4a30fcc1fa8cf0a49f175c676524d8cc21e1a334c02b0cd1492e22f877ca49329ec533845f14c1491e05b82c4a48b162c2c48a7aa4870dac1ed4eef826e05aa5dcc661058120465dc881101ba3bba4aec28705022572920cd91065948fe00b80d0a47b03247c051618c9245828e2c3b309de106c18c91c508f948ee1458a1ca4730d1c8a78da5240d3b861d78ee0a46f1d142fc852a9fbb03047ee52358776112284cc5d91d7d3a567699098884f0a0474a8426a46702fc0844a69817e0524084478b814e01aa198cd910661160e3c587528aff45c40c18c1a8af329a42bf85790b1e160c58845798afe2c5c294857f0af12e9e00d81df04423db2334cba7076a19a2918c017033d41c6838852ca45f165c3f882371b8d44a622c9128a45b0bac65b50678bf2339a6e2ce9d01ba00720e1d067038507162c885d1046214b462587330dba1aec6e180f1038d070e30b8adb0c32274430a8afb0386422c31681c50a3e46ba0e2c61515f6147c30c89d10c2a2bec0d588290c2e2b6c41291948387185457d861715b6184c91681a1118607142b9859f14c611ec01b86350ea21ae40e141c58a2e230c2b3819d064e264c531859b08f600dc57e82330c6a37140e2522d8c2a2bec28b861715b6184c2b8832910522094678861515f6145c30c89d10c2e433c56d5067a0ce2bd2915cc8118b609b460451b7864e3d5a833d0670b2e2bf2833cafd0bc218644e8861715b6185457d851f1b9e2ae486788c308e618d43a8866b20ce17bc11b8233146e264c33185d90cba131c06850678b9a17244c9819d15f13ea601b8b7c9e23419c2f74edb857e0b04788825e9d1f12fc7474ab39db62acc239847915552af68db8abc9e0701541e18f02998f134c6634ab39db62b7c76d846d156522c62698aec915722c446588ab08aa22e2532c15514c922c67d488b111453ea62358fa8a453181c13050d5a1aa16fa594c08f03612c9e28f85190b4904865938b290241489e2ef83dea42700c49095225885e0f1c7334f6f816e3422629cc531edd488e1f89196a44317848a450fb8b5e43ea90fc283201148762ec81d50b85486e32c86570752455e05580689e0b181412f4ef7844e3c12779c0bf22ad29a65348ef71de629da90cc5eb078a170a90bc37b242b175c3675213831a47e2908c38306f1483e1ef920f07c6177c73b5203842a480a0cac19503610d461678350a41f0f7c26283e2a41b04ec7844dad816e36b22b2c55d0aca182a888c55b2221482e1ab8e1ca02b405449f5209876a152418d4dad843636b2903c09f01e200e2902c5df0a05480e0f982429957056c655520187920cd28ffc1af002e03928fec2cb06f147ee09c82070d6932ae1df8caa99ef364467b51f98ebe00728fbc15901c547d603f80810bd547ce0fc87688deb1bd4228435186a23dea8f8c5d10b9e26128f7c47308f22aea8f6ca45141e0a2c4f051eb93ba290c1458a0aa3d310cc215860aa3cf25c44aa828b12bd378643c8de111193dbe60d8b6101de2f52767ccd113b921ae431886a977318a42254baf9ede2dca5d3c2c91d9d1cd604c873496af001c18c4b4f84f6054c13a4b4d96ae2e9c5a781bb16992e9e0de81bf174d2d5e5dc8baf16ad479685f9038a3c716dc7be51e1939228041458a2e9467280c4e7828b1465477e50e828504fa23ea08cc1190f852396141828511c9207640e8312a3bb0fc48084f4b869a14fa799c6c303dd38061f48459080126562ed84c906122e12417c30715cd1dce00987731e76067a3b9c773033a3cca3f1c04f00a637d23b9c84f0ee6021c00a8011002615cc3f18f4b066a12347008659132a0fc420b8307105d26560088573132a1dcc04380150fc60cd40098f4b1c023cac3308a528fc726542b9861f23ba1f8c31f8a538cb240923f1d1dd010e00543b987e3065a187c4ca8083002215cc795848707e2294c070861f054a098421a8d16a3bb15cc3fe47e38ee60d548ee47ab8fc61eaa8eec61f0ae6190a4cac773010e00542b9884f132a0cb46b28334a3b717643df51d98bbe33b2776c5cd1dd90e3e02c838ea3af30540758be084a3187412842a5810a020c15251d587de129a8e9c65f0c7d0c162ed876d060a2e127b0d0ff0e6d1dce79d8772854b43fc15247738ee620ba79fc087010a01540298f3e9063044c0b54773909e15cc41887729073104c18747738c3e1dcc7b048318c3e021403c804f00a6004c2b98cbb0c7e195c1228201033d20be417857b0b0220c2417c82f0b1a20e28e8c5db0a7d28d649b84bb15e9243e48784bb096a28d27cccf9904010ae615c8276a39f0f141c051cd850e12ec37c51cb815e0b128e4c3c51c1d471e1bd85bc99cb172467251c58dce1c3280fd121203d470e2f08e828dd71bac8a951c182f6143a8dfc1d51d9146f61b991bb81560e8c03551b982b6143a468c57d11a1)) (q (ReplayFast.packedGroup 6 0x169a004c0090f950fb60bc86630a0e0b1206ac031005a00348f28539033d0026018802f005a0024244878309ee035440a80d717b22d640de83ec81ab123c2448453066e00c4017802d19a2035426d80d717b206f45ac44f782f2198c045807b09fa13dc369c2c51e42197226dc45319a2123c2448337005e035406b83ed86d62faa06ac7530d321d2c38084ed006600bc3fc86d301aa0fb45f2824d0e31035606a8be9027603ca1f6c4ed02f200bc016800b07da136c3e0471982f23d7449d82b51ea91b4e0198031005e2f6461e8c4301aa0fb61d983ec80131e0c42581790cc600cc017802d0016314c369817b01a2130c32e80091026165c7c7874b0ea21cac3358719060e14e41b947199026171c0198031005a203438c82e31e6e0dcc303860923363eb238ccf630bb21e8a004c08b011200242808e308da700bc0168c5301ae140436944db82f60342201c0cf09350fb63b884db0e32365c716831907da100a3dac647223d1eb66bf91848f1b173c750426f84fa09ba369c033005e2f945f3841b17d105e60bc87828563451c5f3417982f22014017802d0562314c0bc88450f1a126c36984531fca0f4c3da92cf1aa618cc3a587010f591ed636982b11eba00bc018802d24b6023412e8f59224a184c707863324ce152441047ad90161fbc25e8e008f4300cc018802f25023a7a3c6c02d05621f7c7f2802f18a612244158167096e114c369872309e91b4e422884a85632114425878d0562092c044807b02fe048c0ae87df01160a9c13b86d301ae205a3c6c08900f606143c68fe48563022403d81851fca0ac43c6c4891c9a3b8a158c08900f606140ae81791fca21143ef8031005e1e3412e8f59224a0a2430982b108e6119c3fc42b19aa61d2c3aa87010dba0ac477886510ca61e843198e0110151e8640187a11b5e06743ff478da59e1ed43d888711aa61d2c3808e01097a0f4c3d646d38da61f4a0bcc08900f605e4067817e82f33f9442287df011a0224017802d18a63d74242848f019e20ac0b38bd502f2205421284e90f8105e6017882b02ce2f540168c5308a63d74018925b011a05e496c825d1eb20a243098d531cce1d543e086dd084a0ac4142878ca5b34b3c6a987530e4a1ed43c484251ac505e606b824d0f1a0a140bc48459ebe211249dc033006200bc49d52d78c3e19025f7c00b21920342422c08b00f609143ef8089006200bc15388450f9608dc3e7493b92762fba96ac4950ef54b4e25a9160a5a3144c2ba852aa59f185c30c87b4a59b09fc14088f2a31334142df4eb981260aa231ec5a3060e124c31e86570cb23ae2749c6050c0e124c7494317862e318253bd0c7081a356a536ca5f194129ae53b859114da166c5354a77a59a462453b52cd8b1a29b2965ce4723512e6e023804d17350f0e1e190eaa593336c91952538b2e494a963cde3134d1a3609b868c9ee73dcc55952c5846208dc4d2528d8c1e184456451958c2e4a32829c62d11552ace829919491572acc4554d9980560ed46cc4a5987262962961c3ef1451314620d8be4985f0b747694c2998a21ba2607cc2f1852152460752c19c7e024c959529d8a324a7452a52bf881a348295ed21d078a3a0a95dc6491425072e0c5820b0395456e2ec852703a616fa85ac1d51be93e162d1898c9b77116485a49cd8c1a36ea4e3c59f1f09270e20e918491932324482487789a62982197c32f1a3d16962bc85a5194121ce654915b188921c643889c310ee116443949c388b611cc4e6487190e2270c23389c6a5732b5c2368b0ea56f198c15f4d339a66461295ac04b040a366a959c0b707c54ac614185d1046241c2957d2af153a174c4ce52af8ba2173c4c152ada48215c2353c16108da1a9a955c60f0b924582954d0f91c7d4a9e2358770a54b18542c28630a54733e42de52a18b96172454f432f865e3dca94fca491f1e26f294ec5e90d9d3d2e1ab8f4aa5334a64357529b889e43ac226471b8092128c1d7871aa5331a4c8c248c9919224626c5c6291b163a7294bccfd25254a561f88ebaa31b46340bf850e9caf153472b529387e233fc75d5291964608dc525528f8136017a137c28b04dd232614588f8841f083c1068c3090b72324445816310b5247e4838167123d4a3630c89cea51718744f352898c2e2b6a418c1351061410e2e69042a00b173c8024ef7816a3bda91cc0212471464602591909c9b053c7264f0783723c1a8e0c66323814a1e27681c2a2f707d46ac4e43816e390a8aac09922f53ace1dc8eb2a0df106c8aa478b82521e2a534c12314d1391e2ea8e469af305446bc4ef9802a3be27d6cfad0b5d361e0c78d86a0a30a0c837504b8ba641427dcc61f1f710a46051829088c7173c825445788c6115a1c6c4b90719407628d901ca50b0d3470d4831813620c28c2c13d2309461e0f19186a507054c76c42b7856e1972940c60704c549fe11181b49b1f0b3c6c74ea189720bac2358ea0a2671884243863c8c37186c8994ea386b63dea6e6c2251f2d04566e681151d4549f630b846b24f712dc1f252798b421ff293bc3bd00fa13a293ac5cb0bd949ce05e80e29d8b198c7628e969dd73bac3185005897a4012747c6111d1d49c6193862507e2111a8e0c4c723810b9623782e4a4df0a1c2e687449def0efc77b526d88ce42927e1cfc31d7549ae06b8b8ca067) (ReplayFast.packedGroup 6 0x39a61dd92409c9b056c04a4cef8b2233ba6adc6491ab538d6068923f17b703745ed4ce18ba63382718c0cd0039380e23384591149099613b90f504c937160d5910c9b2b02f41314d51a1ba43a26a4c29b012933be2cb8b1899d30a148c54a4d909640424c3c0bf01a124761be921a9237293448d891c8f5f0584868472f8fbe09d22a5cd95124629bc53c85c9137e18646778d4909e6152c4e684ad0976130453387af14a1152e6ca892319ea0a1c4bc8dc519ea29bc4df8a7919de33a46ca8923050e25e44c3854b14ea226c3a486c70b92186467385110bfe47746a88a608a971d4439787eb0a2603342a58de98bc21dba6e2c2891cfd261e67789869b5b033c52d4d95819e26fc30c8a5b14c618cc44d4d499b2a26fc2798a6f14f2248c6778a1d0b920a146a484fc9b3b3a6c081876e9b2b33bc06789869b2705346ba81809ac70fc42618d629aff120c94a4d6389063f0a6adc27f2011350603384cd026133d653d8a6b137e186467a8d4109e629bc53c89230b9227346a4c4b514c533b63328cec9a83350467ac0cf19e935064fa8281124533d65358cf491cb05ec3f688e5238133d653d898799ea261c52d4cf594c6296c6748cf18e961c043b84cef94de491453c4ce98c6218644df4cd98bce17a404a49e997e226d45f8923b13d1308e2f38f4507821b3a5f8c9f5051626fa5c0cbf1170203ac611412180b20482660ccc118d5334e02c926a99a312ec4e647138e2612aa526c4b509822932666c40b197f033465f491b8966246a65fc8490c1532de03f8e689893052c0734c278b5e303e5358ca097df09046334a778c124ab2004c00914ed2f6e0048f72956700245594bd58012356a5b4c00924a12c160048ef69277002494148e580123b1244ac0091e0521c60048dc4909700247ee484980123e02422c009213520f6004923c90230024408482b80123a52412c0091b29208e00491f8904300246d648178012407a40ac0091d0d204e0048fc0901f00248bc480d80124592405c00922411d1e0048746900b00248844803801243ba3ffc00920c51fe600491008fdf002484047e98012439a3efc0091c691f4e0048fe88f97002485047c780123d023e2c0091fbd1ede00487c48f630024424468780121a1a3d4c0091df11e8e0048ed882e700240b947a18012364a3c7c00919e11e360048cf4812b002404a47898012336200ec00900391e0e0048ccc8f030024669477b82c632e23bbc28502be0aca3bad0f504c11dbe1478e828e4f2394483828712c11c8e75385f71cf11c6625e82eb0f1a17d42fb876f196d1b4e8028fb089ef11cc27b45838a3e33a22b7c4cd22cd13fe39385fd0a5913f630c89cc87f7005c1fd44f7a00a3f1a279c64714c5136e0ee82748997189424f4429851e182a1f6c16311290a3e0048e0282f308dc78840898392488203dc149024605fa018c2fd1ad100be139810a805b002486d400f8012176485a81d50b822d3c6d6400b9dd249d2004c00f0fd200247af802d0012002c017849525aa05e400486610f0e309a017c179001219843c392790062203c620402d9fca00bc0168782805f00247af87ca805b035c004817924f220f4018802f1ecd002e005845300121dec2688ee31056022403d802f005a1e0c629846d08c2060406787f88017114c0bc80090cc2002c6a086410c0e1814147817b01a23aec29d83611a0d0a3e0bc80090cc20a3c32d84c317dd0d9616482f081ab0fa43d4408d8bb63372045cc931882152465140338b9e1ed2006c6631b3900267f28783011a0354004882b0066492c3a9872508be106400683650116126c3db802f2149022e256882b0996022c3c74365a4961d4c39287490e16117c26983ef1ac610a493e878909961ec2046c0d5083200cc006800910560234044802f0f021f1c23080d71046138c2698bf50822126a06ac84b00660034004882b0f06205c3e5861919de1d2c38080d509a23b8c2428805254e209206ac479095a0f92045c16109e900ce7ac913d109600bc018912f25023534892800d001220ac22f808900f620f48618de90e961c047608805099610440c084da801b00cc004882b011201ec006857301162b9c279408b801a00cc0048365011201ec65f80d4801b00cc004808d00f60fb4017803102f200b48f28033001a022c0cf81fb1cbe0024046808915ce13a461387c10f05022e0048033105e0674415808b011201ec018802d048647942b984f3819e06041b584db805e00b462987810eea1ddc89a845f1a910fb618183e0851f05e4045807b0da500ce00580d10f062014004884b051e0fb441584b708f205743e580330e4613ca019c4d10f4200cc017849b2286205a1f6c009105612dc4258479051e05742c18cd0851f00241f680d50936114c415803300621e0c1478c4910961f2c40284f709b617847f5883d034a0dac0198031005e00b45b48bdb01d6303a27bc5730ade430a26dccd10ea21cbc3a584b70e0200cc01784db0a9620f43128b0508a1136e2fe8400880717642df428f801220ac1f680d508a6134442587cb0c3249ec40241a38492068c147824e81ab00bc01680d487db0024017802d1eb218a420180d598a61e0a004c00902f2198c018802d01aa0fb432e85dd03f6136c8f243ed801613fa06ac1790cc6022c03d824301aa0fb432e44dba24a)))) (q (q (q (ReplayFast.packedGroup 6 0x38ea3b5c093010234d43b548b191622c32941d20f048549f60688627218d492e9258c88a4f7035c4f0527191c249ae5878161129d49469598fcd058922c64588afc9afb024c6be455d8aba098a925cb79067a324a75cceb907c5333687f8ccc9d1f34d47e644ff8b921844143926f09fe3a3a763c2c51d8e0b02515c5390cb928a62a790e4921724bc25a8ab8903f242c25a8a288f271e4c25a881e9107220c23c8473145544a630b9128a48b272425f88f8a47b0a1447c4497892e31028b2c6310e961d3439591649ff3014c793c04f1e4d14ae39587010a5617f42024d858b9649d486891370be245b4104813b1b09243625f890c95e3167c7fc4a31851636ca49ccaf1096a24e2486c4b11219289e5188a269eaf09ec5a7923296d33d5c3c74897932a2da48cb48859152225a441c88308d6221291dc473145d48de6ac827492cf05844b3522182be221a90dc03700822db2858c23318cd0ca619484a1216147ee2cf819b1ff105b646c816c9f5316bc0208fa8a3f3033c25051ef9ae6064c13a51e3837231727f6c77115f1255e13e828312ad27ae4b1827f13d53f7e31283f109063f7a51cc041127b0cf45be491580c20252474c285050623a2443c91502ce24f242bc8571fda221c51c474781261d1a728c0991ca10cbe28b832e8a9718b42a54d9da1fe367274ac6051d291c662358718a397120c94951b78c2e4a2a8c3c099230d419e2f99066a07b167c81e50638b3e418a8dac153005d46c62e492d09d27168c749517985a64afa7abc51b1ead2e6e0248b9aa2cf1834946480f8fbe203a8b2c60f246d109e3248426a0e31744838515d844e478a3a3c0870e8d39460118e508fff18243ff50678c96419a46cc0a323f5119e23388d8a28f40ac8ae49119e762da242bc91110ae059c49c49eda2362faa4acc95912ca09fc4f64959850609f44ac514392ca0a1c4854909a28624241438962a2870a0c14288e6a137426c48c828712e123f647e89eb0502242289fc27d140129de3038a7691fb0a1413e88fca27b25141428a42a26b0b84303856ca25f03ac866512591563282890c75f0621447e7d88f36a21b0fc40668844a213270426088f8a20324642608a24915311bc23d88a8a1e32b2c25f8944a13f241425a8a04946b28d425784b5128124ce25784bb1265289e9618a269f630be47184a099a2a472a4adc5971f6124062c88a0891db23b4480828712b523b613f828111d927be84f8901050a27ba84fc27d0502244256ed09f15b93fe68318ff9207943be1f9878ea1cf41f474b50ab8b0a2a8284ec625064e49827fec0e720f6052c1604a8d890a49c22fdca8d098217ea6ddcaa70982253245bcdbb156211cc45b49cb8c2e18644e54fc797c203bc5b84faf82a61d722b4c56b1f5e15a48bf90aa9e8309d45a782a69df309dc13a810103b6025255dcc531e8122ce2bb88b295033f1c77c48a7a13a229a4b5cffd157524ae565847311a9244e568847311b5229e540892a8cdb229c336891091df25ac4778283122525ae142828712d527164e9846b138922968f788a4a1bf0a1c4af50dd8032034286dc625064e121486ac3f124c1430e4e084bd139142be512828b13f1429654f84bd159526ae4ea846b1391254e86f90f112e125464a9828304fa25424a9c9ab04fe254a850d0a1125e12f449450a1897e13045434a1f943e12fc25e8908a13b12fc25e8924a1370a1414188f4a08348c40684781a0821e0284bc29704e914c62fe8530a1030bac51250638c4a46da510ca210982244280fc1631b8540462ef8e3a81f703ec50850058a2e2f427f4cc9306862de27f2caf909a62b927efce8706524982546c93309662492336c28712d117ee25a8a8c87ff18646a9866d0e4617ec1ff4fdd897e12dc4a04fc784fa0a0c4ad4fc3817a47da7b3c0bd22253d5e17f91d09d23431c0684bd18612474256cc51b07e6351a55fd1b5157e11e4454482f99de15cc7ab8ad9105e3a445388307091e3cdc1f98bd11ebb0f646894e9199de2b643b98b69207520be2618cef105e0fc481d8a7095b33dcc67785d50b2e33bc7e0857303363d547ae85170a7e3f441718ad5215e2b647b38e9119620ffc25e8a8e9f83165c2cd8a789ecf11642398f669f6316144d04fad8b2e1614584846b15993e068e8851d8c0a182492e80bd01c6023c0ab851c9eaf3d5c7b9c5970b0a2c7a539c07f01260f82538c59b0c5a29cc2c28a709ecf165c45b4f5f8a2e3b127abccef0baa3d7c28b86270ae63d2c7ab81ab218e3d527afc5170c4e1dcc2b983db23a20bfc863878e9ebb14648674f599e2643527aac7730ae61edc40a853e8a3b14740d88f049e8b19245004f41a19a327a463c21d02be058c4634f218f1e146c3f44f1189a62c2a197c51b065d380e0718260955f380c8d88aac914f0a0c14288ec88cf3c445578467114d3c46239845911693c0e6d383729df325a413f89ee918b12ec27a48a5918a11ac45247d385f21f4a77bc5cf227d2a062608a80941f268c13f8a0e9de33e8412e4ee9890a0fc457384e51f213b8e6c4825e9db349cc1314e9f8a463a7a762c7831da12aee84e8aba9d4f055c9394ea1853a0a7c04a4e9f8a4238c23bac77504ed3a56304855d08a10476142815f02393a1e186929494bb297422c8467115922ee7438ae108f222ea743c45f212d) (ReplayFast.packedGroup 6 0xf6c71a81b3019a16b417083f120e60384720841319fe3dbc8f24e418b5a13248f28dbd2566408c1dc8e729c6b0b848ee876d1d3d157674881870ab9364e2508e349a8f360487045718c4a21242b84d19a0464aca666c50f016e0ef41ef4b8788264472593c05920e12b7e143805920512aee31280d110963a4405e854d08a1244628f8a4c9197066c28b8a4c8ed73ac47a48e988ecb3d0c52a45478a3e477228ecd0b246a0f7a17fc019061d0b8602082e105fe033c24c8e97001a086428e81f92059147617082ff0a3a033c24c800d099a3a5c10c87ed02f604c40a987ca8a3b0b8428e82ff07b6003426386610cba07ec956451d85c2147417fc2e105fe198468c8d5f0c82239488d80cf111e151c29c8ebf0256348c55d454785fe40642d48d1885ff0b843b58765099a23942a382ff060a1fba2a3c2e10ed6033c47288cb061e005400c82d30a8e20ac2d2454795be1dac17080cf061e0b3c47288cb164e151c839891095bf1dac1708765019e2394465911b061e0b3c5938c530246328456f8cf50572493a56fc4e1170e2b7c2ca88b0922342148668b868ecb1dac17087650a7a2442593c76b0a7616ba488d0b907b51dae3b5891105c223940648b6895b300645b4491185c2239417083db099a1dac2ed865d05c20f6c266830520e61fbc48885ac94db04a41d4476b85c2033c3b586630b5e29ac53649118cb2195c1be8f6d0752018c66c487787760f8a3b5c2e1249e1daa40ecd891db11dae17083db02f647041de924707bd1d9606783128a3b033c24e42e180820b8220acf71194110467fd8293081f43d412e42e18eca1044170840f1706462484992311ab2175c1478e64881f1d9456c82e185c21d942088e47081e29ac3b584150f66198c96c8e6b23c910567239091093e232c28e8b890a3e21dc20a8d5910391dae2ec8ebd204e232c650440f85c21d9492a8d4685c310443b282e10a7616bc2d490190ed6103c84c42e18eca10448ce8b83199a16bc59385ad122217540cd8bb91c620b841be8ebd07b53336208919d0eca469c3b585a90baa3afc26183da8ed7198496c851f0c3e40642ce8ccd092242443b58fb91d8e364c15f80b31c8146763b285d9033a3af42d78d47a34e0f6a208c7650822351c8ce8f3b23114676849819f1ab2175c2938e6599f2170a6a3c76515b317640cb8ebd1cc910463b284111a8e391c8ce8d891db249243d98663255a2b62924c49f0a3946763b285d9032e3af4813851d0a3e476c7624d478b5e16b4488903a8823357431184110816182c69390990a32067a5c1d0ff03cd2b663318ebb0c0e0fcc30484c3019a354476d818d053634b42759269011a067a28ecb830336147456c92488a3b14746a386070f0646740428f0aa4933d8471848cb91964922925c5af1b1247928c4c19b222f0c047184cbda59e0af25c1cd190af221dc4658b8290ef492443b84e11979409e24f84111d7d406633092d69ccb0f6c17e876d1c61232e81388ca9ae3261c13d4d4b8c0e0b8264cc4e1222d226662080ef17b11f763ee924a903b349480c85c48a8f152c44c45438a8615142a38c988a8730f42a18c468ecb010440e87651a96115c24e92d523de034405f827b09f202dc9014d4b8cc2412406887b3017e4474965827a981f48642df4bb99a4a154c74c4765903a1d9496a91ef08ae127495f84f88ecb20745dc85390a6a06742ce8c0f03b6034405f8277052e1d9473292e2981f09d48a4829524312ee62d785a90a3e187c748481d9ae2303c5dc819d033614642ea8d4b256e207288bc877193d352e0599116844308840ef481d9c8e175428c881c981f35c45dc819d033614642ea8e47181e0af46a5881d9c420e4440e4c0f8baa146487c8e64977346246b88bb908ae303a94acd451a0a48642928d2ca31335c45dc849c9a8b16fc2e08055051d2ee668c87fb0ffa32ec3028bb9093203443d985051a8a42647239230977319845dc92e31d8e35f477e85d9231135c696892950b5e14e40ce819b164e16b46b892dd0b7e4ade0ef8d4b256e4b3a96ec5511d214a569688d710cc20afc0a692951aba190430386050c3e35f41548d071c1e087c29c85bea52b19849688d71057e4b7429c9294a5bb12642829099208135c60598efd05764b742d785a90c3e061c6b88640a5bb067496e4d7185760ad405984990c721414130865d213235c42ea8e410b52147c7f78d250b894b767209148a5a34b7497185ad164e4b426ecc07f1bb14b8e33082c4a5bb4afc33092dd1aba190430386051d8e067468352dd830e198424c863925c64b7476352e38bb2140a887d0dd061d1d96681876487270e4c88752e19a4e182c5ea851b033d4b6e29d92da96d7082c1088b6aa5bf318462f833d16d92fa663f8be9049a310a6bacd7505794b761318261247e067c2ce90e4a5b7424418752d99ae235cc15f4b8386662e0a96ac9871ff54b3e03f92cea5a349f416282bd0cc635d66be90731aea0f8a967c08f03014b0e10c80e905512da61ed876d16d13b66313825f0536189c76c52bf8b5e06747328e6b0126023495952ad9cd6142c162487794c621dc5335295893214148a5416f813e05ba949c3bd0a1d3dc67b88b7c8f03182430387809cd702dc7354adf9646162c58d48cb919611dc22e88b89197232c2328adea51b0c241ed528b8742)) (q (ReplayFast.packedGroup 6 0x9162ec8cfe810b01e404282450fc5158e2aa8562a23b3d7402051139e761e3a6cfca731c7d072e6cf81caa21f33547e7844aa0fb4b1452392c520f9439e1bd809483db08cc0f650e18b9a27c243dc47910f5427e2358f1ea13311ac82549c59f9227144e6487d88e621f2849caa10b9e2c4283ec23312dd41de0e483751c4141c60b087530e4a43423a0c60d0e812ee62cf8bb895c708ec3c44ac995c62b22826c337001940b62e78a8293ef173c2e489f6a053065c71849f184663baa4c1c5731c8d24e67f889830b962692499c9331271245e1e990ec9207240c48b828113e1409e0ea8f56839f073c3e250039e720ea2213c4b5084d28e664b8a391919240e142827d12053fc62e985cd15493f9e863801c9fcb007442580bd08953f561be82f720b13f1e19283e09d131444744440f881e09da7dcc49b2249239e2e888e69f5748ec4464f71811e1d62475c16711d52bae2fa891c9217242c25f8aea9edf129480b8aad87d62ab24e2c6150c322712437d0ff1c62175c43748eb82be23aa4b6c96d0b9a1744520496d92da17244b446038c1a11cc1f586029db327cc1408918956f147c55b49278c8e2bfa090c927024139ae735896f1cd63b627a4c2eb1faa48b25ebc89f115a1c644664b5b8c621d2c5ad89cc96c739bc75b815704ed2d6e80480ef8b92269a076c0ef01e203b45ad40ef96c603bc5eb4aeb896224da45bc8b715d53c3e209910e8517232425a8a37213e0a2c4e8499d95de238406b89e68eff1dfc4d285c9133916c629385b09de339cc28591d691e317242e888f09a533fc41d445b1851e16c40298d44982f2d846948c169a9704dc7084ccd8c662b4258bc0931fcd2a761fb90028563314c1584567a0ee2c32290c5211a96159a486ca9d121a2c5a5d3c525174e31ca2dbca07147e0a2c4ea45b1851e16dc2d88085199927ae290913492af255c4f54a2994522c2a76dcad50b9a263a76cc28511e50c7e16b831f14a924362e485cf1549207e486881e9d7313f44ee4ad3a3662b4a74ac5890e313a1e2eb8e49044216f2474c8e9228539ce7e38c7c9cd70a1c141891691bb15d446e4e658c92284254ec5cb0b922a72720c783223d34a619e8c188997187c26543ed87da220248ec60f1a5121be17e891d1c750ac67d582b110dd372e7378dd104ed222646388889b27372c57c480b901622c26bacefd2529354e0ef8c0e9a8f03c460f4d2d9de20af268ccf3f156533362928d451a5a17aa639c37d1c91309e24282f906420dca090c12113512bde95c88e0958f2b1c3b88af697e744dc54f4121929e49c4554828702412b660808aba8577196415d813095372df460f80eb17d5266e3248a0a92ff266c2e685cb0b9225fa4cdcad91336174c54d4ad98b9e17444c04abb852e09da405c80b145215d47f24a2995f6134c574480b961615d4583477f8b9a174458b46f5a062354a194cb0f15fe134c57741e788960d6c228417da06218c2006c04102fa00340f342e1885a098a0f3c3290dea079c170817d0652065c197852515650ca60be81e701920b84194876d1e410ca619484dd8026067a194c1e705c218a40be80cf01924b846c4860904c643646ae9037184d079e0be81e7001b003485c81fb21ce00320f3c1e7033a079c0be84dd0cc20ca237ac079010e483a26ec17d019e3902197c19700590ca68ec83da83cf079c0be83290cc231cc1ed4329970605f40f387ef15b22e0c0be81e70fde0b843c680cf0b5a0064312832883cf34645c1817d05c2032406781e7051e390431092e30c16048c6a1884a83cf05f40678d1905c20cbc0f38d751f9a342c1dd8d46865f34640be85af0cc24b8c15f817102ee3ae20f3c6210ff505f60f3866305c205f419782c509ba18a466f819d0efe03440c383f90dea157492e477fa09a35fa26ec1e70cc60cbc15f82e102fa18a426e8263031a1dfc872851723ba3a423bfc17d05c218a40f384dd0a3b362413144dd85c218a40c383f11afe373c6938537033d0cbe170817d0c52079c331832f056a05d426e8edb1afe337c0ce904c865f05f40f3866305c20b0414d832f09bb18a40688e91030e00441318f0f0a2e3a5482084dd10150cbe2618d7f17e60cba0bec1e70cc60b84366817d033a4b642d791e503ce05f43318cdf03e607ec75e8d0303ce198c16080d1017e09ec961417d83ce1dfc33182c51b0205f41708a29011a4ab428e477fa0fa079c33182e1058236043bf8a29a082120c94b495d890635fc1678e868eff0234735432f8906130c66641e785c2079c33086211ace1fec197923f1d22061c8898a2904c50cbe0f3877f05c20cbc7b0878d0c421fec29a860a8eff079c170832f0c421dfa197c2e103ce18843fd86611ace48fc3b68abb1ede3a3c97141e783ce0cbc0cb82e10c5225743b6884b1b26061c92e4d938c5215746c94cff8f7e24424aec1e705c2373c066895c865f0b840f383db0c5233fc8208187065e3a4267fc3f1019a349c9708995033d25763b6828e91974b344ae890283cf079c1ed88cb1d620eec272925107c6195c32c80ab0751232e3b682e119fe232c720c5af1c8138d629d85aa865f128419741e783ce38d40d985ad1cca067468c91e49ccb33fc0f38e350b5a390653584a1206e32820f3c079010e43fc90781e69c6b0b8467f923f0c4a212c250926099ff) (ReplayFast.packedGroup 6 0x2af2301c26f0e961cac5c1800d01f6180c3ca8ad90d16201438e479584de1d2c4028ad5161a1e5450848058ba2413a301cb8301f600344d3886d132e25544c785c90c062b646d789a30d17147c1ea868a8c07257c30185fd210d180e12486490c32180c4c94795896e356a38ec9a718d62c7a18fc323063d1bee3c1842884df18d4318861904dd1a2e66c868a8d973e0c1d4468b8bae3b5c2de81db21cd194e2eb84e71b56471a325d07f1ab5159e85b87de89b721ec43e89fa89af1d4c39287510cd61d2c3798e7d1b090e1626d880485cf21fc4fc84f714010a2e4e084f7139109be4ea89ab08ea117c4df8e2f139d08b62e8891c81f714a46778529256e08b426b860f22060b9c1c286190c621d2c3aa86cb0dba03ec2e4828b0df103ee50880fb04dd0e1611684d722060b9c30789e511f227442e48237096a3aba173c22d137a1864173428b851636ca173ca49123228dc2e484b50fe508e60ea8f40845b14a4677822d001a08e42fb8619232a38bc92289c907a626ac82b42398c621d4c39287490e161d2c11c8385045a1324006830305ce177c5c280cd1c5e22ec38a860f051e28d403291030ace3f2c2e48f8924e2192c95581151409192e47c885d208e24da1c2c2e7204e0b9c11c83850ca2194c318874b0c9a183c92e860f0c621d2c938864b22c22814500863310fd192e3a4870b0ea219ac47c8905125e217449b82490c06411c28989311292466c8ad8244870b18c43a5823905ce0e14325902722050e1638085c915aa2afc3b88afc85cf08e417385f50be618644aa89d511f24a742e884bb12390b9e11c82e7070a437c1168f5703ba21ba1c2c385146a2baa173c62d047218c43a587010d164ae432890df253a1d2438585291eae064c17382871282253442e893719ce36bc4f890470a2225242f091af12611a2e11c838520ce192e4e68fdd125e334456143858c96193c5ad42e790d61dc44c94239801a0f4c116406583aa39fc95e80650fbd08b62c882390ca236bc2948385045a24a455182810a3e227211cc52905ce4a8c11c43858b2214a411683850a5225fc1738238845b33bc11644d9844e351226bce931db10e2e52282851291094651f8285128108e68068aea845b0b9c37d838b0b9e40345758daf045a0a0411c8e7f0512094426b8511252d135e2e78cb31896186423c887884a3173c6d789d5119a2c2c58686190a8e3e3c6598ae10e9217fc1284239940e26cc508887f1f1e11e4838422d9282253447c879512921e5c42e8f8f0c32151c23c8db907ca1d44498822d0472135c26c866b0d1649d438e916a8717173c1c585110bea18c43a587510e5619ac29982eb1152470c56a46fb8b9e0b9c80692c315d50e2e2e78cb3189618644d542e78b220e2c37d808505ce17640cb90670c5a28944e08929154e4a8c30c8285046e1fcc9178daf19ce3bac85081a1154614442f08e4121f61b3a37dc38b05ce24244bf8aeb125212d4548438b801a0b9c1c581970df61fdc72046fb8df60e2c1739067138224a48508619139a339c1408511113b4a5c4fc46fb87160b9c2e490ad151e434c541863311390e2e173800d12fe48c46d7838b091e2704551889f1fbe2a24072926c871725fc1739067138224a455390a1130a186414387f2870b24a4143898485cf16441c28dbb0bb202140cb85cf1f0239042a582e70a661cc4388872b0df61d4439e86310c3240c485691090a3e0e2a7c0c5cf21422bac7c082eb0a661c443a88631253e186491e4f81925e0a145174dbb870a173c84d8aeb1b7644248808619046e3e021c2ccef0b9e44d430c86310e961cac299838515d64afc86992c39ab23d5c86f52bf8b9e44d430c86310e961cac299838515d60bac6598511257222a494bc1d51d364a5c5a78019021124b6496828113f94ae64978287131d0e1633184ad07120e1432e85d900de42448768bbea26b173c8848aeb253a434c89a52b7a3523d5a94ec8f9050e25528e1d1c324e94596118899e9d1335fc7448dce880b0bac2024f818b9e36e2794c51f1da13ba62e782eb18e53a4e142827d120931ce30691650bea17cc794471b8baa4a72389c52518e500c61f980308c7b3a4c31e456986123e02238c4710ad119a625a87128283050438d433b867619a2546ca8d1dd1231e15588c6a53b024c94e52b387e23e42956c23319c14a8e2e785c9154d4a5e90e92bd070149c64a09161140d497657e894d25a62842454c8a924a318644e44e838bb207547418b4f19b2303a869c5d91d792bae8338aea8da712f417590d30da549268e084df2339491e4cb89850e32263a91dc2eb05ce296a91ac2eb0a65483e0ee8f56a367267c54f904b1631425684a8984a273037492e438ba4ea0e2c2f09138a34f0efc9514d6d812635b28cec7ed0f11159e07d8566a313182492e50bd8c52103a0d4c1a9181d42562e985cb134d331657e8cb115a9295e3a8866b0e961bcc662927506ea295a74cc46b2129295e2f08e98915342845008a87125e2b5432482812179221644288a908e6295a8a1c2330be144d64e484f710f14496497847310b9437e89290df12092bae57589cc9fbf436c7ef512584fe0a0447a4f43880228020efd1491d32077c0498f42a23f03240cb802d104630bc8624c35837a30d2793c053204a196c793505d80fa41727ecc0611fb1))) (q (q (ReplayFast.packedGroup 6 0x310407880b71866082401280ab1752011c04b807d188613bc1db813b1c220444089910f17f540066d1925a9fe7042413b475b8c1e17243ad4cc184663302765d1a91ef9380e93c800c9113056484248878c46380c482485b910e216a10ec21d1111372e2e68eed1d96338a5a0cb41233d36765048dcb23ca0ad454d4239847239fc1138d9c9a53188c0068fe724f234a44824fe7a49a00327efc39120251efe3df8cd89fbb31fc63c841b18f93f6629d83128aab15541128f0a8903106c19c906f0dda1c3c2404e4d85960e1c770908900b9323e1de8e4c918b0584462478d902a474218ece2d063a323c2a48c3a82ef05dc04a44119d92077487f878d1a4a10448d44293852642f4329478d8a3e189c8df90ff05263b8c305878d0ee9104628c87e908213f5630f90209f2b173482a4dab8c3e36aa7c4c6270a2e16746d5903b0cae45e429f4f838b2e43827c0c6b70d81290628f862722b61f8c7f34969a2ca290411989689eff18c430a8a749ed320bc53d4af796e230e40de8c809477192c57b48c795122a8c7b489c0843b087446381611475221e4438161244228f27bbc43501c904160828aba96bb2dec2518b5c9eb320bc5754d939b262b927a3c45f1fe51c6e710871b1df5110e28c8fd10bb60f3452a43898c2240020f8c60f0ba61cac35f86f91ec60e240f8443f839240ca21dc43b0886349a21cc43f0872349a780ceab03fe34025abc51f0b7e2a768d48efc945b1884321498b8aa63c02445c09100fa023c71f836b2505027604e92b483533c4c0d48f588767431c54e878e828b1a3c373842507662d5c0a248699116217c11b823110d125964c58237046625924c5c98b046228b25c0c07b2209222e1198231111503b60768b809e6b08cc11b89709e3307ec1204f0d962e42a41ef4e3b9c760f6a782c5031def090471f80b71ded37b60498dec9e0729bc91d8a509ba743f40478dd296df06ec5b74ef78126489a775c65f19bd3b6679c83809d8b09d410c8f40962316642c385931621285e7a38fcc923f247c0b0815f142d3abe04a8df3029a48a25ddcbbd16a20cf45dd402b804a00ac5ba4e99876e0ed464a4e93877e17aa561c5d51585221630388849caf30f41d98c4299a3066c66887e89c071e1c2d4863e9b7710f421687c522423c0a6d9c82f20f936ae2ce863e9b2b089c8a44d8b924225dc1188ce09153188c0cd88a897ef058c5fb4d858c46241406689189aa318148c44d2989263572692cf1321ca09d2668c6090a3632ca0ccc199003932d62d18cba996718a489c801c984703745c18d8b03612f5e3308d66970718a465a4b5b8c46474a497c623125d2ca62ea90b895e707246714ac38a32303a55ec5cd1e32415255ad0451c8d2a3e3238af890e3189c4384a7d84ba3e8416049fb8c1e3bda402c623100a24be32f8f94900b021c0418623100a121c6b383f109ce190c32c860b15e6395c80d4805802624bc311880493e319244af4905920a065c45449758c4618fc32c86570a3e308c3058e91218e0cbc88f82dd07c2487403e82a31fb124be3118661197600343c385a1115124164848904923343a46b78f0b04c2023c0714909819236248744905a47e22a645490e51177365487448a984c2097c5949272913b34a41ed4259885a09621bfc017219e3b1424c42f986fe0be483548858c1235421d4cd251efe0ea243ecaa905d62b5a43dd23b1e191ca6307872890e33ffc05e90e890bb336476b411595f604544a442fd832e0bf4718480d80a6013c10048058022020c1528e028fef189c068818701823ffc2a7860a8fc7176461786ce8fa718a40cb90dd030e21c43cacd6f04c51c2e152854f1e091b4e8d685c30bce43aa17ec4c90e260bf41be81f50751194e149825e8c071f4c40644d58a5214bc29985130b92424a173c2450bae03ec266862d0a520b9c26a8067010a0f4c1eb85af007e340c09880bf051e4aa4400819323c9135626a85e5819e03ea26ac24504821354173862d0a520f4c2d789750b2242c444244d585ce13541e9862d0a5216bc2c88ca089ab0b9c2eb8f7701f50e16081827a85cf09142eb80fb0c5a33b2145c37d003909be2eb84cd170a43141be832e848b164407d8385217603ec067864b0c0609bc1c2819701f64a8c625851105160b9c6ce8e7f257a0914707428b84de4a8c62585f50bfe18d43a486c7070a1d2c5eb828b22d236bc30187530e4a1d443358701032e13543698aa30fee244226aca7d15862a1c56a8807157249d4868916d226e068c26a85e502ca3cd2301c26f0c6a1d2c3a4870b0e022f5c14586030da62a5c54490471521180e5618ab5208e2ae21c2c0fb0a52180c3298b8321222b640068385052a1e22329c17b0cc63b1a301c0fb0c06033c325460381f6033c137852912fe18d43a58701248e180c369904f154d180e543904b15a909be07d862d099a09bc03380cf0f66330c3ca86531156180a3cac05105761f8a39dc36b23c9180e3d980cf0c051c761be82f70a4a4162329c00d01920a3c7ea832e8c973a6481a46038bbe13340068337093632841b786031cbe20040c984f88c07019c0f0811122362de45e08c530e7509be00683d301f6033c316860310d61c7431680fb1156114c137874b001a147c1938fbf0c96136c56c80e10ca6112238ec62d10d609bc3a5872b18d6) (ReplayFast.packedGroup 6 0x2740c383fd082630ec419802102ae30e45fd8049027602f404f802504ee02ac6de8de71dfa2ea40f0820f022637aa055c2c90042012409d809f004a00d459d8c33040e23646cd86e11b2e42fc1b282f506320c6c2e784190842108c0728729049609ac148409d82ae023c0418e57188604ec05e809f004a033c055809d01ca126c311825e8157044461c8bfb0092057427684c71d2e04c46df8c33055a05b204ec0bd085a10dc2144079812e00d40ae80f11882376c72b8c430276496c05e809f004a40040718629083210b486c809d1752013c40a804f187a349c8bd8e1303f2208c6188c33187620cc03c92b4813b02f407190d9085a18a45fd8c43013e057400f8113013a015c5fd80cf015604c400a80550ee6133461f8c451c9a14d41888c3a8157349c5ea882305be30ec7268c3e813b00d40c38413090a20cc4914097806a05740788c411bb6395c92d809f02a23bcc5d4809702223f3a04bd0f5085a39bc05e8035003e10643148051187a349c79088231c2630ec41981e1185238b203ccd971c5901de00f8025008e1a8433f80770456016a02fc35b05ae0cb42158742805f025c05b80ab016a02c46198ba9181a2d94023801f004a030c62383c3005e00e419b843106a23c1c27c805f187a20cc70f853b1b0e19ec6188fdf040a30fc1d68dd480bf030c62380b7186602c45b280ab17520f0c0178f07003e025c01c835109f20cdc03c898b0aa63dec21985ad0b520b6c1d9402f8186311c0588b65016a30340558ba9016e30cc04b80790cde19c433986df0cf600bc19b843106a231041a78c4300be027461d8349188a154c7bd8eb1058e30fc1c383af06f1027627282cf22fe157c2ac842b0871017e19b8b65004a007c61e88331cae0d0c209809d188a30c47ec853b070635640f0805e869f2d941a88c41003e13ec1a78c3d10660d0c62292430706017c0f081e30a763564618434f86a2310419b834f085e30ec4c5834918890d461a3834b068230ec6228351187910c609d81370862310c5ec8c41068e0d0461d9151187900be338867b0186311c0588b6501562ea405a8c0d016e30cc03e802f0876461c0b4443b8222044c9198bfa845f3e8c5fd41698b7230c2017c0b1016e30fc0178c3d02d20d5c8f24169987e00bc0b48c3c805f00bc620866f0dce030c62380b116ca00940558ba9008e02d460680b718660eb48a9917d11b2106c2a08c391c46310a0b4cc3f0ce219ec0618c4701622d940558ba9016e30cc783835118761a0c53c402f8186311c05a8c0d086210ec0b48c3f005e1f2a0b4c0b7016a303405880c3188e10c421d835505ae3dec8f2402f816a30340618c470862025c05b8c3301562ea40588b65078610ec1aa86750d6219bc012807d241a081c1028c39186208bc0b48111022600bc5fd422f816e30cc1178a78886304ec09c8137188630e45ec8431195510ee61e86750d6219bc34783c30186311c0588b65004a02d460680ab175202dc619809700fa10ec1d68e57187e13ec2b8841908622f648c28a659f4a2fea2b8c4fb1956299461c8bfb055a395221dc66f0dce19cc02388d9013a30e4618843b083232ac621814524e62f6221dd1530b7230fa1e1c0b116ca02d460680f11882496c03e9273085a02f480080c3188e020403c87591056383a061c0b116ca02ac5d4801f016a025c06183c3188215c46218c6f106610ec01c8ddb9bb6496a21dcc6f187a0ed42b88c43016e30cc10480b116ca00940558ba9008e02d460680970cde10ec35a813517f531be1e18c410ae21f2e62184fb085e49da341c23318dd15c605a8c0d027602ac5d4804701622d941db80b7186608241e18c41018600947028673037e31141b5807d0bc2365c2b888331c2201e43e58bd91c56106421584330d06349c05c8d91003938ae905833305b2155a3e5c08100fa1f2a708c0b1016a020403e925b0f9710d4715457196ca455492d9273083210d418e8c3c8787030c61d80b7186608240588b65004a02ac5d4801f008e02d46068097068e481c33783c318860edc09d86b48787025c05b80b101562ea405a8c0d018630ec5b2801f068e481c338867b0ce603c40128c33010210ec5fd8113026a39448c3805d00b6381461f8c31070607841da83c3187a16ec2da8d5905ae3d2c3a7853e887719c433d866f016e30cc10480b116ca00940558ba9008e02d460680970876236435a8c39026e2f648a68d790222461c1398c30887701f403f8079076a0ec461e8c3f089e1f2c69e4439a18e2f52061c0b7186608240588b65004a02ac5d4801f008e02d46068097087230f41da857118820d04903866f0d6a04ec09a813718862fec5ec80c300f2392c87a86290876208a2b8c439187a0ed405b8c33041202c45b2802501562ea4023809706be15c47088dd50cf6387e00f8f070a7620e484881e100be0e0c2098fd89c2302d4606813b188613ec93b4571887217841af80b116ca02dc61980791e0e14ec41c80190ae216a221cc0b71866082405880ab1752011c05a8c0d010201e41a682cf22fe02b420c8439069e10d42158c4317b2496c1db868301722f5221cd17f069a020416780ad016e30cc10480b116ca02ac5d48047016a303462080f11c22387c5ec84390762408667c8c3e8873106416780790d0602e421c801c9c2302c45b280b5181a)) (q (ReplayFast.packedGroup 6 0x1c4474207841e001c103888f1881083e0038499040f09ac6bd83db04d610641078207187a001c03c8b6507460e441d08ba9187e04fc1a18c45094218ec7a8426b8832081c61e8c4104d62d941498290858f061c5ec429380f20e8c1c88ba9030230fa148c207187a0d040038079005e0c2c1688c3f0302454c5d486ed0f1601ac3588c0d0222453c86b8c4284d700bc01f42139b1a454a107c207000e030405e820f042631042268621206d084e107800705fe12843108537218d083e00380bd17b2081c61e820f09323102107c02f083e29841a0807a840f001c3b38207040a083c28b8fbf218e187c52f8496841f0b3c3b542059e5608143b34207800e0b3c1858767099a0c140038767059e1fba102c2cf0f1d05fe20c841d065a0f1c621415b8836107c6218fc317b102ae05588d111a502ae2bb88dc813b00bc689400780f200bc00380ab1876056c61f82cb013a386c86b817f06da20cc44d417f988630f41fe807918820ce420d91c514c24acc606409d8156056c61f809d066e30ec16583fd00f21064573812f1752008c1c382f10dc21b94373867722a6455461e835916c9056e00380f1805e02ea04ec07909c20272071d1f7188502ae003802f015602ee1dc83e0815702ac1b18b65066e001c0179285187a104c62083fd187e02ec62183bd07c102ee1668079083647140c08c0d0f162ea2055c00707b501ee01f8b64800f01ec05580bb187a4a2c1dd8031099200bc61d8d690c0e18241f886411cd233dc19a920b16ca3f4462284710ee6001c69c8e091886463c07140078c0e19041f88bd9250203c40038c0c81e3347462180e386520b9c6c940bb815600c4620838307fa01e40788c0d02fe30ec6b4833905920fc48e280e318860f34271813302b605540ac825d17f62f6405d841f01b61a4434b86e30da20bbc173847e82ff03c460680ab18820ff403c83a307222ea461f82cd02fe33ec5b283410302471420c80b483030d0409f417f872230fc0788c0d015631041fe802f17b205fc19f8c4506820da45b2417f883e0b3403c91c522a6310c37683bd09ce1a540aa816da30a2fea078c0ab00f64a2c078413f8dd64552078cc4100f230ec6b483f11a3a29a47d08c4317f62f6420e8d3320dd02ae1c183fd00f20db42098b651876008405580f1187a20cc1b286e50cee041e8aa8039175202840fe8c3281e30d541dd8fcc815730ec1b68b65005e02ac60640e39c3a30f419c8a61083e106c5ec80b59112310a03dc65707060ff4017807b181a02d462080e319f60c0c1c88b65187e03c443b8c3c81e301e40178341059a47146848c4281c73104264807918762e146b486070c120fc4060888501ca2f64071800716ca0dbc1ac878d188a190c61e856d083e22d445988b8800f0cdc620838307fa0084903866f0ce21a3c37182f1000e1ce420e84e11885038e6208079008239a461e87dd112102d61fe802f06da104c5b28c3b0157027c05580b5018721dc41940b5813e02ac0108079007219bc338868f0dc60d941788c3d058e001c1dd832d083210d439c8bd88157008403c833706aa00e461e86710dc60d9203dc07b1c5e01e468e809da19a310a03dc4c900f201ec2098391188230fc6858c4314d22fec25188bd112611d422e88c1115e2f5c50b407b8cae3f341dc8a6d1a6901e60178079181a02d45b280c3188222640a58fa11b0218a4071807b030a357481b83f10e8e3f3203dc02f00f2303405a8b65018622640a58c41017a360403d8bfb01c63e8431480ab1752007c04c85010a1a310c04e811102f6340c07887591c6e0a946198f21160a389c6238c3b041239347038c3f187a296422740f18a0e14342808d7f07e20e843a3926880f701ec0918293020d038e03c8c0d016a2d9406188991b0202f40a5802f027e0f4407180f100a2048c750810681e303c46198079181a02d45b280c31132052c09f83d1005e038c3d18c31040a140462184ed1f4210646c080ab175202640128bfb028230fc79e8916827f01e460680b516ca030c44c814b1b0202f43ac8079181a02d45b280c3005e22640a5818102462fec0958111030a3e846c0862901562ea400f80990532452c4128c3f19fa310c5468e4d18760e8429e912081e301e46068e3701c701e460680b516ca030c44c80bd02964992061c0ab175202d45b28099004a011c03c8c0d005e142c06181811bf604cc0a6814b188630e45ec80e3066e0d541af8c3d1cae30ec21282c90632365c6cd8207041e480c61940e380f230342858e8f018701e4606850b01562ea405a8b65003e0264017811101860f8c1ed83ab07760ee41c18c3d187e017416686790dbe0de2061c35f18760d5461e82c906d6311419b8079181a142c05a8b651e0e30cc061812317f5030e3b98c3d01562ea405a8b650132011c03c8c0d1ba638dc0b88c39104204fc62385430426366205ac0790163345460640ab80f230340948079181a00bc6d08b650162060428588990f160f4c05540b19b422d9401291bb187601e460681330292053c0a68bfb188630e402481fd0f1630cc1c183970142081c61f82cb075e1a1477040ab801a3de204ec00d02fd01e60178079012f344c5b2407982ba00d4078925b188202f403c84351eee038c43880911cb501e601a815d01e231046ed8c4324b630f472b809700f2) (ReplayFast.packedGroup 6 0x377c02e8833188a0e0c1dd8db4804f0444017802717b200fc0388bfb08a6008c00184ed00f20d1c0788e5122aa0e0c61f867507721ac44188c0d0a0236047d0862921d6113c223403f804e2f6405e82e30222000c2768079005e05440918c0d007e30f419c80b5070e30fc412803b16ca48e48aa8c430cde19d468086e70d620a8c0b581db0b6601d4807831d0832039a05ac02300f200bc078807180762d9201fc123181a009c5ec80230222000c2768079007e0e0c02e867f0d6205ac09d8139188630e42208ea6807f048c60680230222000c276807900e2017433c867f0dbe1ac40b58075089e47f461f4027804e106420f841d187a310c1e380230222000c2768079016a0e0c01f40b5878e000c011811109da01e4038803f80ba19fc3588eef1bee3032013c00308a623940118111007e1bb433f802700ba30f41c18071870e113c61f403f8222000c27680790d2a1ac48c28eef17f6048c606402785920ce401184ed00f241bc18c9153188601d41da8c3f0a02311c6068e2903c2390c61981e302d1000e03c802f007e0cdc0018c3b004e02d408880bb07060e5c5d4802301e22d941b683590076310461e8bd9083e01c402e867d0cf21a4c0a2918514ca310a038c03f00f20cdc05a811101760e0c01383971752000c61d802301e22d941ac8c3d06da3104017803b17b2107c038809b1e9e303437681230d2a05b2078d1550132393a05dc0f1004d02d6013802f016a0e5c03540b5805e025c5d480270772000c61d803f005e02d42b98357187a0b241f0803f066e01e48aa86710cf602640018c3b0046001c83f8b3916760e0c39a805d05e6078414385290ba2356461881e303821adc3a240b5975202d400b803f066e01e40018027077200bc1f083830e6a0784723819e816b001c0684027800e009c05e80d1000630ec017802700762d940108c3f007e0cdc03c8111016a2ea48aa8099070e393a05ac027016a310405e8dd7188630fc01f8355187a0eb41b58c45005e00ec5b28003187601e40948125181a2fec04f84a318da160445f40b5800630ec017802700762d94010803f066e02d405d8ba9027e481c0c28129181904fe05d8ba9005e009c01d8b65000630ec61f82cb0cde19d436f86b1027e05640a58151188630345fd914f1dc204441c1806a827f001c0138187016a00bc013803b0006114c01f8373077602ec5d48b65187604440948c0d247234dc62140bb805e001c013803b00062d9461d8c3f00f239440888186816b00bc013803b16ca30fc01f833700f20d5c61e80bb175204fc20c841b016902ee61f803f06ae30f41d68003187600bc013803b16ca0084012804d066e013c05d8111025204946068bfb013e481c91c81350cde310c35a83bd02b2080c04a40bb800e061c013cc3f000630ec01f833700f22f64013836b06ae0dbc6208c3d16ca107c010813f22a62ea437686f10d2a19dc8c2920717f630340a48ef2804f2f6461f802701763102013c03f066e01e41b6835516ca30f4013813f22a62ea437691e50d2a056c6de4027807e0d5461e83ad06da2d94622804d000630ec19b8419084a310c1de82070222009c68d8c0c804f0ef40108c3d0ee6009c03c802f013e04dc8988ddf18da19bc2a1869d0d6a32ac1018c39012a0a340aa80fd17f5081e1de803f06aa30f41d6800318760db41658337005e061433786df24220f8205dcbd90176106420e8c4308a6001c69d88aa81772f6461f8003187600fc19b807901760d6461e91530dd21bb433d8695230a2fec1038111024604946068ba90046026c5e6420780f200fc19b8359187a454c3768695230a2fec003898681772f6461f803f066e001c03c8b6501760614337868f230a261c5fd418596ca01e48aa91e51b7a2ea205dc0031876008401f833700f204447288ba9025204946068bfb0f5a481a001c03f066e01e41af8363069a31045b28c3d00062f6420f80bb187e04fc8a98ba90dda46ec34a815b824a05b205dcb65187a31045ec841f052603c2001c02f00060e4405d4003805e001c01f8361188a1dcc0ad8c0d069a30f41b18b6506be310419b8079187e000c0a88207022204940c28ba9188604fc1de8f6a840f054403c91bb175204fc20c841b210a310a001c007017a03440178007007e0d84622877302b630345fd8135069a30f461f83ad06c62d9404f835f18820cdc03c8111030a310c1de8159012a080c7b58002830b106c109914e82b702f40a58d811f42061431487591e421d7c5ea82991b75041e20c815a818702745b2403f8186001c1078291181a126420c8207187600bc01f8b65004221dc61e81070cde1b9c7168d0b1cad041e03c8106818700bc01f80c2852300bc01f80c300f20a4400683ed10a50a46107802f06da2d9404f82cd17f60a44177866f0dbe34241ed83e31d66310c1dd8c3f187a0e0c1bb42ef840e30ec107836d16ca008403c80c300710a461038c3b041e0db45b28021022201e414842cd840e30ec107836d16ca00840888079024a0a465d4829100ba19f433980c322a90a460178383070e419471e8825187d030e103802f018509ae2d78a6b1889083e6208007206e083c0178d08841f18b4017820f1e3a195c32c866100f610646218c41040e30ec03c802f00420d1c1358c0d113a41cc344426b89de3b94903420f9882))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36140428d190fa61494016406ba2562dfa034c1b30005017e0f98ec48087195c81f8e71058100fe69e8448807b004400b8bda80772d9c5b78b88807311b46f0402fa40e36946b04025804a0d1c04f8d7700e1008e1cf83dd09860c4a001c03f187a00f401c802300060eec017803b098635fc20b860707e633dc920920b066e061201dc03b00be2f62017c03f187a0eec01d8bd9017a00bc021832d015a10f40348c450ee62f52034c03b17b200fc61e8e0b0659010e01f8c3d007a00e4011800305b23aec86e402f807e30f4017802300060f4c0358ba906ae31143b986750d6200ec5ec803909da01e40218c0d10623f3c5fd40438776052c7d08df31b021404283850d231a111414c825e807700fc61e80391882008c00184ed00f200bc0218019018202fc5fd803b013a01a40c2866f0cea1a3c3589185138605fc62183d30a0201ac6068831175101a61dd83570e9d00ee0608019007e30f401e8c3b0072310419b83450075010e01e8c3b007231040178043066e0d1c03d404380862fec03a80c3181a00f461d80391882008c00184ed00f200bc03886750d6220c45d4804f00d201ac0688031205101d600180750a02310a03ac04317f600e46208079005e270c34a8675012e008c0018079005e45545d4850d00d2337c035404394d201d462180391882107401f8c3d007a30ec011800309da01e40178c0d00862d9403886750e1e379423e4075807a00e401180031f3a3aec06840718042481a01fc03d187600e46208023000613b403c8339007e0ff42618417018201c45ec841f23021c343478145230a08bc6214071800600fc261803d0072105c0608d7f07fa30ec1648c41067201e47d08c0d238a038a01fc023058e00fc0018039188200f461d8339083e01c41e98a6080e300e4069803f005e008c0388ba900d2177c18a80031a021122038c03f0072310401e8c3b06720c54011800309da01e41e9805f17b2107c530844909be14049198c0d00e22fea01fc02f004601ac5d483150072310400184ed00f2017c5ec841f007e395c2808c0d00e2468c5fd4071a53220c202fc023030d00fe017802300d62ea401c8c41007a30ec19c8079083e38b437686f10d2a19dc8c2915517f62d9405f8d111c8e4adc086403d807231040118079007a30f48dd8ba9007e30fc67d8b65020e060201fc03d187a00e46208cfb16ca0d0401c8cfb16ca0b441c88055004646ec5d4803d187a310403c91550cde19d434786b10e1e00fc1fe83110f1e02f405f8bd917f6107c8c2403f80723104011800309da01e48c0847d17b2106420d80bd1f42310c7d18bfb1062303201ec03d0072008c001917f069a1b34102840d007e465c135403f869a0eec01783de807b008c01e91bb175100f6167834d017a2f6405f8bfb027a030405c80391882000c276807902fe036c34986950d5e19d44188c0d007a2d948aa834b007731141dd874e8073008c001803b007e01d401c8c3b08260b3c1028767061613142ed83a91cba145c7df403980e200bc0018d1316ca00fc5d4801f013200ec27680790a1613ec1dd8c0d188604ec01c8c3f00be2fec051816f0556008c919815318720ab46c18c328147026400f805f17f601441c3813b004a01e401786af0d5a1aac339867b1e12377c94782030456311404a888b1865017e0898e4c8073000c27d8c4300760eec03a8071005e344c5b282d7001a028c62383b700720d2402f8c448073000c27d8c430a16303409d807500e200bc6898b65007e2ea400f8099008e009403c803910c2220433782310d6a30cc101824281473a8c72191e480eb0d5401d4071805e000c01d83bb06aa489c281403f805e000c0118069240a01aa01dc03b007e30ec01191bb1752104c00184fb1886142c6068079170e261c1c88bfb187e044c2518854807f00bc6898b65007630f403c833d113500ee61e802f0006344c5b28079092a142c1af84fb06d6303461d8e57188a027c6368e470155009e0ce82428047009c61d8023175204a4606812517f604d4001811109da01e4017803b16ca008404f816b0d5e19cc01c8337068e20cc62083bb07be0e9c281403b805e010c001802f187a39840138c3b06da31040118ba9025230340928bfb026a0444001802f00da07e427680791866028c0b586af1b2e41bc7808c42804f008c5d48129181a04945fd81350222000c01783a300ea009c67d8b64804f13b403c809f02d61ac43b483a323e607d47808c331862395c8c84023807e2fec01d8c0d004e2d940118c3b000601c4620841306be140c1d0853d062501c60288099022213b403c802f00e201d461e834122aa19c433a867b0d6205ac8a78139188630e41de893b0f4230c48c38c3280eb0d3477f4071803e02641c183a100ba340433f8c430d62453a01fc03b00ae000c2638fe08077009c5b2802318760444001812317f600ec5ec8fa10832026401284ed00f214042858cf91886310461f81810282128c61e82030ef20eec0b9403b80f204f4280850b188631044e186910d3e03fc2519020804f008c67d8c3a8047008c04c809b01622d92011c003004e310401d8bd906da008c171811109da01e40178b650a16303401f8eee8077009c620802305c6000c08884ed00f200bc05e8dd7188600ec5b2850b181a04ec0b5803f8d5e1ab4339867b22aa) (ReplayFast.packedGroup 6 0x473c2e1436787e235342ec80cd04250d4e1a9836722c50f0e1fc856517050ef63b9804f00a6014491587bd0f350ede86c8e9c869f059c1a743b58a2615ec11643b38a3e3efc06843afa36e2bba1d6cc4922ee143a096c1ff02590ea691685fd05dd00a60149182874314ec71341399bce04e218cc3bf1145035606a86612032191478e8d5d074200347b081b30b460c641d488e501860e8c77a87310e0e05fc4e788f910f21ee44e443a9a03235740d980d5075202e44ea43a98cc2191400685a3203235740d980d50746198432090191aba0e8406a86071e3a3bd4398817f0e4a1c1c0d9800d139e3b044e48d6b019e446c43c88c711f211843d743198cc21904322800d0b460e8406a85730c0a35746ac83a913ba255477a872b06321cf42f082931dae27021d4d0191aba06cc05c80d4874702e44ee43a19aba406406a817f13c9045615f81f304e9035680c80d515a21984322800d0b4619046ae90191ec20e8447281150ae6181c75d83a301862cd4171806f07520eb44eb8943119e26646698a98875b135439986c5154625244d1823315bd0ea64ef8aa1128e235c66989a08747198478e8d5d22350e8680c8b0b0cc2045480c8f1d1aba278488d88db01ae11845f341158cc2406478e8ae881ab198480c8f1d15d2198480c86450ae600342d180d502290e7e1758fd305dd045658f8b15161617244728949097e045439887071e5a236a08ac53305d61ecc55140d588aa12dc76087050dfe1c043888d4f0e422c7c58a85c90a6614b417585f9154603542b78114872f49fc00282be871f033c83f4387928224c4269893687072b4c5628ace8623130c262831086f32cf4679437794f208cc82d409d842202721b7c0bf024603421b4c7a920510d96701919886b322a46c24351850a34c43bb434990b608cc1a4434f84fa32e21a4c34910a2217c0b18866869323ac4b388e2868b118438f41198506174435f81191e2d0cb63078d2e863f173c25e831d85d614aa18dc82f0c610a4611b8290863315d4635883b1f290c560068305996a34a217cccd10a2e1fa217ad0ff0e5d0bce30b8f4685e30fcc17c42ef897a1012170c589195d0a36260828c84d70a0c13542d184960b9a166c4b11cb10b2e2918dc4857b179c90b42b1857a0ac2163c4bf09fd0ab619b8a38852f40142b442938b96450a148c5cb0be10a362e9838e84d71734742422f8a4a0c7a115c4bd1e91084e28f85b0841f43fc77c4207892a003206cc25f04c2063406c9146840b067453742038c46357c48481e39b120b8470941df8cbe075e4978b5b0fee221a09fc6230cbe357c2458774827b18c43a587510d7e19ac39680892085030617d87908143024c1c040798a16285a03bc04103ae003403b807924b2028406880c1040a078c0eb92630405028603c807703be063c02090ff1c621e0c050908d1d3e182c09e819d10de01bc88b85d5033a184c0eb800d25962ee410384f314f204fc393891b12e61fca103c7dd0a06132a09ec00d24b2075c10240a1801a01e492c804103ae078a03cc07703be063c87f8079030e083c71840798082075c03c8fff03c501e603b81df031e01040eb90ff1a4a150431387a904c238c48da87f70aba3a4428b855b14d645ec7138ca918ce2df45e18beb191a325c51c8c090412028402382c9027a366203bc1df031e01040eb90ff04ce044406780c9005a081c107807914d204a413b82131a4a095c8458c2f1b22115c24e8c9b1926301c5e08c6316f22f9c1d6813d01fa026403b421383ae43fc006912d1ffe2acc2d68457093a318c2d28ca1033a36ca107c18f0082075c06c820f2116078a107cea7081d0366692825504b6422c3ba40798496063c02090ff041e3494313908b1046098422b849d00f209cc6038c1b16f22f9c27680d8841f44b45598202840f077c0c790ff005a033c020800d24b2075c0f1908d0407115c24e84f883c716b48f241df8082075c0068275169e09ec7ab8ef314d202fc06781df03c6080c92c8f41044e4524102c5af23c9080e0eb90ff1e42492a0f1c457093a49cc6318c5310d1077e6fa81d7801a09040f98ec5030b37b46ee80b71c7e1a1c8074181a21a1e0c0c6888482ff06cc05c416f8c46389a0b6c307130505a6183816882d708840ef41698b3e391a0adc4110489054625c84d682772ef4648802b1832325462b8c61190a0ebc09d8ede828b181c1fa8918828331f463c834116e104fe2798a4f12ee248450d805904622cb46c54139852e0b0a09ad1e316e1044e8b88c2c821b075c80741078a8621ca018c031003903fe31286210b5503c65258b0f02c6253a071c3270c4a11443048a4c81b733648a240d3890e28b2061c1971c8102ee17189828173069400140b58c46190a058c2891cfe47aa055c5c9015602c4051874b0e023fb2058c5c9125502ae2e48aca814733bc31a409da412152433386ee812f3ecc762407b898a3a9203cc04114be41fc03d8a6100f229ea03dcb7919121f741a483331c3a0b642ab8ca080f31df43a587011c02296a03acb7f037231a2038c623033a01c403c8905093201d43214079833a188c713804100f2065c559807b107a060c2ae8a5b22e2305a03dc197109606743118e270fa632cc79c90c507b501c603880790b4225d203ccf271e5501d63fb8f27223e0f6a038c197033a)) (q (ReplayFast.packedGroup 6 0x1cc311861f005e20fa0aac15502b3011c16f804b165609c441687e10faa209c13e84af0246067441a875b108d05560a782df008e16e40ac86210c46187c41f9173005f33240aa802e83630b7c0248047172d05662dc804522b63b647b6802c82ab206441684d3104d053e16f8d23036201f40488155029e05645cd8d410262138494d848d072506c613882df1eea348c5cd82a31f3e005c30584e7008e013404983cb078e147c0d8883e84e30b7c13883950092011c025807d012204045c98d410f6209da1cac2df0092011c025839503aa2e4a1cac2df008e012c1ca827317650e561ca807f0126083a1cac2df04e201143e28395099a0e441fc90b4872b011400741b1978e06c45d542df80ce09c64238049009a20b441387f51cfa033c37b8fbd100d084e41381238d92353c024804d009612ac3ea87e10c0209c2075c213243901ce6bc844f0c42114476c8091018d000642c8000805f2eb45e78549179100060fa80730002033c864865f0a7a493c1894001819e43242e3807300820004017812501d60b7c120812285bf011c2ea886912ca25a401b82e916a5048e026804700962edc2da8bb081d7011c02584f30fb21e743f387e5050608c47998388805f43240248047009600bc755800180e60104864865f009201348ac8001091603ac091839d1809048e263850b026103ae091812521ea29640268047174a2d545db8b8f01d621a2000d15909da04440268047074e0b7c0918395179600045e2834716a90b7e0248047173a2e645a58b95068e0dda039c3d30cbe12542638f5d066e432427681111d5601cc091850f252600040aa898905be2aac6f840738092011c025802f972616d45cd4001800201cc026804717962e940178b548717081c06a4259a57a17640ea856683eb07d4426420181721eea0fac6611c060c541cb883f01721f320c2c4e114523292008c011003240a4918410d876e09643ca40a381462c84311841121fe0e2c08681971a4a098c12f80bd003a208c79c8405110e195c32c841b0cbe07d413d8125030a08020fad0c503ea09cc82f81308837028c590838b021a101431181971a4a061c131440586ce3612086c38b01462c840cf8d591a863fd4919819f032204346ac80cf110e195c607438b81462c8431190ff03360be469288ba81470e2c46d8afb0146033c66640a38716028c4d1840508361d5436e8ac1051209dc08188db21fe17d486081c51e422c5220dc82f0c6a033c489438b905e43fc1c5841b0c622c5417c90c088371d5436e80a3080a25244d182310eee236a1c5c411014623bc41789491346174457584b515f5028e051894908220e2c20288db02be106c3aa86dd19722c7a20dc8db105e335c31a8ae906ce244a051c19d019e2bec568891319e2028a202c41114890ffe2ed8cec87eb07542ec8e7f1d363ebc2e0431d87ea0fcc1f6801c861b09f451842d585aa0c342f2831d13aa272474a89e4863b41fc2e7824501f6070c294861919de18c43a583ff04fa0c74202898e87ff14a41228cef01f6186483f85cf03860ffc4e6898f04723d121ffd07f0b9e0bac6398589157e0ffa202c23914010c3607d80cf05aa091451f8a2f0b221c6216ac24505ce289407d80cf05ce070c4c282e725460b5483f80fb05ce091411c8591220613f44e042d5848a0b9c07d827d047227e20e1c30d080a0b9c16a81c30ba207842948daf1292189c20d909b146a3d6220dc00d019a362471790e8880b17440f0830d01f640344178aeb2136104486f430d819e0b52180c2271dcd0b56186824503c214a46c48d591d920b542e881e1060236bc4388a0e85ab41fc2e881e10a520b544178629061a3624329830104fe136c31a8c4b0e9617f43808f42861b0b540f08301213618b416a83010506220c332882f146e28bc231924f14490c06417830085ab091416a82e7061a0a0c51f8245144a162438c8a2e861b1624180d07f0ba22baa16ac24520fe17440f0859105ce2bac1418ccf147a1c6451141c3822203ec41782870ba207842948aeb096a12ec16a800d1b120c040e18ce6860341fc25680fb1b5e20bc2fa86310e961cac29982e315ce21c458542d5850e174407d882f15d612ec25a82d5038618c216ac74b0eaa1b7448781198232370a0e9c78321ba34820a0c299197903c614c8d488063120c6bf80310bba488c180851901e23efc8d3876481e33cec0cc403181d235fc1c880e90bbe3404074848306ce472c05e85df04263c6c2e181d3006103a6067803f06ce03a46c080f10826103c6fc844881e303a40678d7f030503a6067803f06ce03c42099175061a103c80982d5080a3c34074814119e903a60748ff282830a848718140880b03ec90e8a6f054247ac0a0c041028103c620280cf06ce35fc078440f859e0c32202c03f080a30644ae83da880b00fc1ed80cf007e0d9c2418d7f183645d4074810900822d841a08eb719e90fe605b83db0bbe22721b9c183183e03c607880fb10ad00fe01f834d090a065c01f836707e242749308fb10c0a3cfa01fc48506ce35fc57390db0cb619641b9880d0f0e06748148321007e169c613403f9a2637fc01f437386ce436c6bf84851c5e02bc1fc80d5047a1f241b943f99afe38bc6cf43739f8e0dca1f6c01b0bb2149c0e983de87c335fc1ed428b80aa0a2a1efc5bf07bb) (ReplayFast.packedGroup 6 0xcdc4618037001a067451b90f31325056e19b800d02aa230c01b8af9209a28dc57e8045157208dc03d833700822de45b68491258105560ce815480f7230c23d847708ca2bfc57a86cd15b5011657e804515fe1724461847320c101160228afd0b9216340ad864d0bf2175c03d8af51186059c65c86d50e5614b20adc04507fa20a42eb815b126e432483f816904fa0a0c502899303aa1c4c19741698bae432457a8afd046e0cb436a8a7f1185056e57e82370b920a148c586d50eee230a0aac1211325011657e8a91200e1724022411b8b9a058c8e6811a824328dc0f0824115fa048457a85cd050608c4461816714fe1b5459f8b3d18221be41c78182824308c40908d0f18ce1664531412191861b340908afb1aca486c531412195b615040908d850c46168c198831714c5048656d88c313a2035c05c812117bd050e125814315fe380c09b81a515f5050e125824515f206744c9815502862bec2c28afd02b308cc6e38f8e82870554125824515f2066c30c800d1fa22bc456d8143140a47bc00141558496091457c819d132600340d081a515f63f448318a9115b6055457a845f20962bf20aac00d0c32092c1228af9034a2bec7e881a120c62b6c0cd88291c822ae48058afd07d211642cb8f1e828706744c98a910ba6066c414864904fe3e9c57a8e4120161fcc57e41379c0601a2090c0e7011e47fa004c2d700aa0d341c88121081e4074004412d825a06e40df8c4e825b30d463a412187220c2a08acb3f06f1029e21e8564805333fc43840058cc2029c162823d1a26035410380010ffa32ec3fd86210c0a00a40538661058a08f411d8ffd000a000c06a81bd240607ec0fc8b6116a22d6490c8b6b026e026c5bf811506aa0d7c5ba833b16e5029e65d87fd0cc234541cb80a723c9045671d9048814f19843fd80d5005234540fd8e5f0a0a348c65d86210ffa0e5c0ce80d50a0a000c40581bd16f500a606a81550052029c08a8121029a3132090c0290cc205540fe82be822b00a4330812d02a900a600086610ffa32ec0ac8397000604545be81550ff618847fe8beb01aa07845e1801f0132479411d82b5190204840a1800d1a1e056c088817100b6205c33c83ab0051056e69a85eb06aa041a0acc36d01a9055633082c5047a344c3fe8cbb0cc20b1400280030ff618847fe81151536069443c411582aa08f433087fd19760e5c3fd86211ffa236c54d82b5234a480c08a8e6d245626ba0aac6610ffa32ec1cb91e4829f07dc6ac4121a0561cda08fc7ed02f6198c0068ad907b20f443ef880f0585001e79d80cd21de0c1c79b80cf033a033400384d1065238bc242806f12721e3c1908f910241001e0668815060e3cdc0038e2f090a373c3c7832120b241741dc8da309ce1122003c8150f1e05a41838f3709c2182c590862b0baa0bc40d4822f14aa001c64a8549194e17ac8e48f7082371b5463840738c223892026c27f1579012614383b4808f12c46e540458b1a0bac295873d05210006023800100921d2c026831b0c2a20fc28f8617008a1fa440c404782360004024874b00e6013418d85f5105e011c958883482371e9c00080490e96013418d8617105e18d440c8367023d0136423800100921d2c7c787cc809711cc43f40498092012c3d34049809201340679026809301343ea86a500e609f43c280730092011c067879702be046a091c5d706f60efc2de404d900e1c54024804d0dae209a025c6bf00e6011c0258283046207a208fc80708e61e12039c847000201cc3f8800100e6185c30a883f023e20bc31a84530fc2000431688190a8e0ecc4728a3a823f00043e68f8f108d01ce0398846818f3b247fd8d59153a45ec0fb8a691f3101ce3f080c70002091403940c78fc21d2c39580730b92031c000882f008a01240268047032e3b0c296883f0a22189c30580d9180a2efc09292c881b3189c8638c2f0039031e29480010092011c025815b1ab22ecc5fe8ead024a36a2039c74b0d7e20d40ce87a70b9a011c02581ec800307d43f0800100e61e9a000c001050a0124023804b0462031c06c81ef0c9e047c35486db1b85031e063800081b31b0c36c8dc2800300043cb4073800207d4024804d008e209c3cb87e1050a01cc40383eb01b101ce4268073105a197c000879703ea1f841428827009201340238d6710320fbc06cc669018f057c3c2407380021e5c0fa8073050a1f82039c4bb109a07d4024804d008e209c3f08e7b02c61a8c3348d4f04260f9c1f583ef0952201c40c84d10c420d9c2438b63089500be3078fb6800321340fa800100e6011c025802f0c46036414f80c704f63bcc5d940c78c460364024804d04e6031c602402f80e600bc0808b6324b21f848838ef3008e012c416878502ce2e845cf8b8b04e62e8c12687cc805f01cc5b192590fc200bc0228049009a011c13b910504f63adc58b8f8b21520774064802d1b6e048c3c2814f17f22e44145806c829f187c41f81670401048e0228049009a10a479c83f717a62d7c5fc912f1815031e31180450092011c0648b971e721e3c8bd4073805e011c02589530fc21e9c03986d50d7e09ac4234073905a08c453f8784805f0b7c0268047005e09c4423819d1662033c3f087d5104e20d483f827d02461d6a017c14f04e20b7c023815501220f141e081590362031c1bd85bb0c16))) (q (q (ReplayFast.packedGroup 6 0x188c00a8da700ae43fc69281ef0a9e2acc305878300e23bac09f81df11363a9c86481f704f60dbc7818bae80e3188c03886410046015c87f8197002a34942a7860b0f062acc24c40718046015c87f81970c460054692854f0c161e0c0088ab314c206740068d3f0c7601c464c845514cd015e01180150aaa067400680570cae3fe452085a880af008c0cb8623002a015c041808f00fa0244785854f0c161e0c7578cdb013a07fc70b87f6813b008c02b8083032e00540478f0b0a9e03642aa85bc80af188c00680571b82098202bc6230c82008c00a8255017a49cc3668367076e10b4068854f032a476471e40238046004402b8015001a092c04e82671ab2067c6c48189000616a41bb854118aa3cc410586b30d7a073204ec011001a043404e82311439027602b86230a3a015c0089091246200340858e191ada1374311801504aa055c72980031d1a089c62a818b022e02747059240813b31a41258c61202a027441182c918bd045e2d48014821b00444bc410b80ae188c77140d397fe31541368c5c80af00443f582f9002a1674454402b8192246200ac02b00223da400a402b802229e400a858d14de1dcc17c8f89115100560088a79001a00ac316801500ae067453780770b9236bc8ef8f5901a6494c3ed8907143212fc1b48a1481a7015c6de8ddd03e62f0c0858dc9181248ac08b88fa8137003450e40158022003450e802b0c5a00540088a79001a08dc6338057019201dc7928ded1bba37243ac82170f8d00ae015809b002229ea04dc011001a188c3218b5b019e18fc02b84990192294c0cb884b085100ae04d80110056248204dc011022229ec015cb5b005501e62e4860f046e0d4202bc24106ee319a015c011001a226c0c1891f183d00568fc8ca1019e40da008c011002a003402087dd005601e460b402b8022005402087dd00562eec027812f00ae026c8ab80cf09320be40f1409b8082004400a87dd00562eec04d812f00ae06740338dd903ad026e09783db00af142428183a51da900ae0f6816f0022010400a800d0fba07b42818ef725be043402b815d098e04c4028850909f613b406480cf0222026c015814f01a643d424e862316b6080c6c290e903c2065c41e80d90aaa1f5c1048e99027607d45b98b590d1a2dda0fac001067a00dc6a58be281a7004400a80410d9a034a0f6c10d019e004400a80410fba126431481ed03c60f6c3b690c51e720cba0f1c62903c507b63b682f8821b0034086917083af00340868011002a010442b8593055a38fc96f800d069216a43b683690fed0436086816f8082004400a87dd0baa140a086c015002201043ee850903ae034e2d78a6b014f323449e8c968023003405380110a2e189c81d875f033a103474887ef0a7643fc152823f0779004605386270022003406980bd1c4e1034305870b1055034e05380d3002a189c0208a6b03d9034e313816f1a2e20142048cbe814f029c2d4810d02de034c6c2410d814e16a40208b1100220054086825b03db1d7c64b8b7d107207d2086c077014e16a40208011001a04340ab8dc923c9043600880bd014e16a45888041002a325c5be87590682037c0f685a4814f010400a853b002207e40538c9716fa0d0465081ed0a6e18a408641f996b602f45b441ef8ebe38c47134023801a0902008c00d0046189c7ff826103560a9490981ef00220bfc1d085371faa2d6c1bf41ef8356189c02080152426004417f83a105f2115c24e8fe9194100467af8010804700540f782611d3a09743118f131c6a3c2c03f8093044a008c8a48d8883df07bc0fc85ac83df07bc0fcc6230f2907d61a08ca083df01dc6b782630c52010400a800d1c3235b40118edd23c907b6209849c804701040ce92270af2008c32e8c9716fa0d046508509093d029e41785871641005605382db05b2006400a801b156620ac19941e9949a145c0cf40a783d23e1c72e8e1d014e003415283c3035600720f4cf871cba3874053800d054a0f0c7ff843d17a9029e74e80a704bd06c66648f7c82d30dbc6ac827a82b70fdc1908fc482ab290c8408a2e82872c5c7334097854242a404b412186fa110a07bca9d04e902d632f84911f263aea046c07f01021f1a03dc1a502b101160468aff00f6298c07b8305146e04842d08155016a2be424980448243023457f80f7055604844c9819d15f21014022c045157103de07b89d1028628dc0468aff00f6298c2d0861f02aa2be40228ab90926190a07bc9d102fe2bea046c08d00f6298c41480f70c32185494489d115f6056c4c981c315f240f483187ff2221056e07b861913a220bc94485f7011a2bd403d8a63007e2ae483f8e7481ef023457a882901ee2be40e1859105aa264c318874b0e562bf42e48ef519ce2bec28885fd0c4e182c0cb8783157241fc84f40f795fa06744c985970b9a3a2a046c0f7011a2bf42cb8a37046e4a1c57c85c91b7103de0468a3715fa165c943819d027a264a046c08d02862742046c0f715f201ec53188290336390455c8afd0b2e023417c900b22522b6a07bcafd0b2e4a1c41485c9048a0c6c6738daf0e96144457d872b0e02189c3d9860b152206041d48ab880f7056c19b800d146e2bfc2cd807b0c6a1d4c34c88c3006e05a449b815f01ed05a60b48af9066e003451b804520f105a60ad8aff0b3601ec31a87510d72) (ReplayFast.packedGroup 6 0x100212bc5ad156a011212ac771008909360068217005e08bc517846f0c5e1d44335874b0e021afc0ce800d0c5a00bc12689631446022403b8956849b0b94022423f846208dc4c0423da06207a48ca423b952e407c4c2422f8c5a00bc104858f0b5e0b9c1178313191a21ec017422f8bca0822112c5c92059085e30c89bc842711d42ca85cd046a3e32105c0b113b90826316802f11aa29ac7d44207882a3fa419f834b16e90766311863e832b17546e68194814314642ea83df1df6028438d416b87be05ac0ec8efa80e319ec03842058a321754710914907be03048e4827484073a8477c42018fbe083a0ffc53305c609ba0fec1711fb507e6174802e83ef12b4686900c83eb0bac29882ee83e70664249904083df17643cc8368830b169c0c241e1834a04da0e6c5c70f32073428f828f017a35420e6c4110b8e073414c8799033a34a40cb8ab303c2431c066862704ae303c58985a71dfa3ee43318a0923c907862e381cd032e07848728411053206746948c0f0b4e07b677e8da723c907862e38799032e1ea400e41cd88221e640cb81cd03c22acc0d4825d1a5a02f411d8d7483c33d9c14741df9dfa34b20e6c51f0c4e33fc0e9860a8397239c49240b1849603ec5218cef0c32092c07d86310eaa1b743a8866b039644f415780b1133e332c58c41cb849603ec11b8b1882cb059427a41c5800e00420ccd083002106560c991aa831325ac5644163914a070c431411b92fe1be204dc8e1005e0044020803721c60a845b8402f8236248c0068a1d0312072c53c809b14de00bc32f81990cba12b444d84f300f1046e01781992192062204dc02f02160622017c011001a28740b1809b14de183c01789bf055629e411b85c9023646840ca4163871e00ba08dc09b14de29e411b860f005e0aac279897904820a0c0e280cf20fe372a04dc02f055613cc067819d14f241fc52d897906ee18441418eed1b962fc2017ca670556072c0c484f31246058c0178a6f033a0d9453c897906ee046c0c18b36805f058c04d84bb09e629e465c86dd005d072e0e58a7481370a1404d41cb8a8200440bf89be833329e40e581890332077c2ce81d70399077e0c481990c3e195c31f4199801a287411b8011137e072c92c8a75034a06642ec85d5048216a461b41d7a1fe3a7c41e814f1ae107360e5800d0bb200448d48f412122024c2f48ee6839729e400681cb046e28720e5c1cb0bba003400889e914de183c2ef85c7013629444fa919f097a36b448d41cb801a0ddc12081c5802227a492b41998b0229e2030c0611cfe3a8474d92bd0317040c1474189831606240068011143a0a0c13e8979032b08e44fa418b831229ec00680110e4e03ec102418994f60624008854a81133e540449032831329ec0068011033a06244b089b50c3229e47c18f8f0bc21d2c8a486bf087d062653d8a790b2e06740088979137e186409e405580a6015472441818c5a2c041c1857d08d62c0a0bec2cd202e2ac20b7cd1106c6391a0abc647096a1be209fc75f200504ee041808709d104b6012817c822f072c798410d8c8e3912085c65f1b5500ee096803a81c7008c008403da12a174c01e40c7804a1d2c30686f90c8e0112012c82f0c6a009452e80250636185430b8ae90a3e206c30981810c15012e0cb8782804b0c6c30a8025009621041f88613019a10a2025c02507e23ca201ec5cd154d00960858011063620bc31a802501c6012c2fb85f507a611cc495822b113d009619380c7004a20bc31a84530bba00f40608ff90331038e4178809064e031c31a8453007a21240cb8a4c818f009418d85f5105e18d4063810b008a402c2588a2f131e22844568fd1038a24aa063c82f0c6a031c2398116818f042c063810d01c62b5208bc10b018e043446f80e38b9a038a086c025105e18d406382831f55042e18d8615105e244c31a40e3804a0c6c2f985f5105e18d40088015064e1d042f089c7045a24aa063c82f216618d2012c04b105e0c6c30a863512262284012845311ca008c82040258636185441786351226476c417863511420f4c417863511420c6c30a891301c6167c495866308a6402c9518aeb018e44640128281224a470426f8663233a2b8c14c82c2818f20bc805863511420c6c30a89130b3e24ac9518aeb0cc605ec063802505024492071c82f0636185431a891311422adc2f4832705961e2426f80df01c5034e583809d8386265a025c82f0c9618d2012c04b14010006000802480e300046ea4057853234b2011c0230b3e145c16586271e76391c86387b68047167c1a68e46802b3cd4963401180ae005400881a1004615cc00680710b56067453d8f7f0ea21ae41bb81c080e3004400a8057031a1fac03886270a9e182c3c18d2100ae004400a857300e229840d08023001a02741bb81c114f61aec30b8f14813b005402b85550fc501c600887eb00ae01c40c680c9004600545598f210a9e16aa038c62900ae008c00a8071033a0d9c2d5854f1d2101c602b801100e202740c681e91add0276008807100ae3a7406e8f211b1101c6006805100a643fc15287d10fb61e7c11f823101a5015e00680570c52097c1528b830046005479085ae80af008c00a88710b59008e00a800d0c46008c0ce819700ae098c12f80bd054a0074038908d0b5101c631188bb00af008c0cb8011033a)) (q (ReplayFast.packedGroup 6 0x1d544fd87250dba25c44c280ed20fe1be404f85c719da23c2058c13d0b22269c00a85c9004203b48598f8c813f13b4316823b01da263c4358bf6813b009437a40218042027406780250ea219ac3a58591013e28bc18f8a24813f164404f8aa7063e2b5204fc09f1996261204fc0a3011a0c7c7a2898f002a07c204ec591019e023404e874b0c6a18c485985f50be6027c116409d813a02343068241013e1be400a8b3e813f028c04290c2813b17440774021813a03ec046813d004203b404f91f1004a1d2c30681570089027e09e802101da14a404f85cf0395027e306808d01f600943a68021027a03b411f8928804304f407d810d0042238c06983d3143d008608685290162023447a80fb004a1d5436e87510d721d2c35f872b105e17447b18ac118d6370c11890f30f86419c29681f103d60704010809f00ba14541068681034d043607d80250eaa1b743a5882f021a046407d8125097e263a092c0a313e204f4012874b011a14a430686f907a625fa086ca2f097e25c4069c0250e96028c6ad89f28147028c16a81c301a641fc32780250e9a0234306804505a20432069c0a30a52034c05181c310da028c16a80250ea61c940e1897108f236c2051c59101460abc16d812521fe0f5c1e78202824b0abc16c80a305b6193c012874b0e563a2402284b10966049216dc0cf05ce430c30c82da81470b640228647011a028c2c485c9065a3f2c63989cd0e960b8c30c80251afe21e423989c881470abc2c880cf014642b416d40a3855e14a406780450c8e023401280a30e96487c4d342d98b22023416f80250e96011432382d9065a40244d342d985b20b7c022813d096212cc1e9812592f6049454140a392da028c51742df85b2465416dc52905ce25fc04680450c8e402c4e642d9819e0aba16bc97f018d0b46076813c855f14a4127d20f033d08fe3da804482ab0f4c09e4125804a1d44335882f199628ba086c10d0f6a25f2051c4b1018d02364a9909b02aa02343288529033e06346ac8daf1a86028c092887103c6090400a8c6318aa2ed40f290b282ab14a40aa91a92122067c0c88f4104ea024c1804155810a2542046c0cf213502162c8852904961864168824501f618c43a587550e561b7404280cf12fe14cc046824f05d6255c0aa823f055d093e4ac8965055e28ba046c24b23c20bac85740858c321644125824501f618c43a5872b05a2033c04291e105ae42ba042c5290c5a164430c82d10496091416a80fb0c621d2c39587490d8e021416d82a1049e32042d3808d05b204d216dc5ff049227dc296408d9b6e023468942d98bb237745ab808d0f7d0b5e2e792348597172430c82cb046e36e2166c4f710fd0b2e2cb890085930bec162cf3b0fdd08f607686030036149c11e4181a0fe39e40c089cc8587122447242b5849605fc59042a381da01da131c2830efe091a075c10301d507f61318010839f213c00682a3099a019c0fe81cf052a1f120e7c4cd00ce07f40e78274854737f415142ad87a601da0ffc19d16362c8c94885c90b1a41b40ff42a3808a2c3c4a7800d01da2b5c0ce88e10d4e4adc5094297881a0c3a148c00d06de4412135cc8b190e128c601413d802204f20a2cda71ce503c60c1885712d2304a076ce2f01e2051431e849301aa033c14883d306062cd41f9911b01da09ac0a78f5681db01140768297070e364c45884d322e2183c2e4842714050a5e1508183052e37844648a3302c21184615429783060a5a076c2a1030616dc0768297a2e23092076d0cd1b4e03b2148ce2f07a61382145c61d24bd051607883d305220b540678e2f232a051456e893305160f945834145828a26540ce819b174e38c2148c3d3019e051402280f11c5e24d4470800706522c3c577846115de0fbc27883450e42278c4ed88f7255626c2145c32905aa364a138c1db05e9051606785d7028909ae2648b85241e38c20a2c4c906062e1490792b7024238c2078c0cf028a09ac71780f103e63612078c3d301e219942648cc2828b3f4418184c91c5e0a5c1b58145082d03c613583cd07aa0c0c71780cd01e226543c6836b112d03c60cf8d89002603c43ac8de71a5909ae18184c90bbe2e1417e4263833a124c0cc840484b7199480842579b123ffa126c6091565029e017853f014e146c28b8e5c82d7175428c816a847b063c1ef4207a4a218c209ec22f1f82081c11e800d0c5a00bc2d6825b027a09340ce8970849b085c31887510cd61d2c35f819d019e084e84d8088827b00bc117800d1f82081c11e862d0b5a096c29d824d027a084c30c91951afe2752126c02f045e00347e0823d0c5a16b412d819b049a0674120823704ae1aec3aa8f8f12a9096e0cd824d033a090485686310ea21ae400a82578a76071c01a92de847b3f04117819d001a08f4524800d0482269c1188c66847b08bc0068fc1033a09049298241216225c2103c23d045e18b412b820704b616b2103c5d5005e391c0208e150a06081a12dc22f04ae066c2ea802f0a76093468885030fb9095e11e83da849b175467f8bb8847b18b4117819d1e76096c006824d033608f4318874b0e02095c47480770c621d5436e91e1002a0aba12bc02f08de0952126c22f1e760674006862d005e085c517846f0c5e1d2c380824d04ae096e3f78077174d095e0068a2f0336095c0f48a27103e) (ReplayFast.packedGroup 6 0x290c18689dc82df147c0c981af0bd2100a0b5c03b0042012c8f5851f0c5a03c48d74105809600ec01082090c5a04148ec83d30cc90416010820a81e317840108b191416290c67792a104fa05e2029c02113b9012e025803b00a603c4082815780422b74092c0212365041601d804b00a604140468ea704ad041601d8021009603c402980250ea21ae44178969020a07040d090ff027a189c1328119853a0a7c3c44105804225fc012874b0c1a266c54086f9020a033c8524105804219b42fd82d681e304f41e9813d01da41fc2eb804b00a6147c313860b07ce00943a5871500760084316804507f613846c984a5094e0dd407c8e871ff6090467680f0813f267c7ca8b188097027c0aa85d9020a1b3c2f3851f0c4e182c36981d1016e027c8ed803b22f6012c26387c702e6336c098404b8a3e189c30591db0096034408bc6270a3e431a089c0ab1631041661790ec816f182c95e90eb2439027e02980250076008404f80b712d6038e3a987250042364c5f98b06816f476c28f86270096182a04fc05323b6027a029c51f00a6015405b8197156502de28f91dd008a00ec0108a8f00a602dc2eb882f007600845838acb133e12c466e8a4312562c6414180ab1f9102de02280250e961c0401d8021254e2b2a029c51f23ba00ec01080b701c6014c5658a9f133e426458c40538076014a071c51f01c502de28f80b701c7476c1f68ab2816f147c8ee80210076429409e897f018e02dc20882c311d902de01d851f23ba008409e90a512fe031c3368a811c7202dc1ec8202816f0c9c05b80910f1102de28f85e9035a3faa01dc5d50c5a04f47e891230f22044c01d82c90cca133c32e403b83363cec2ea813d01822444089862d1fa2147c1ef8791033a05ac0718195003a167c8918105093622ac05b816f0075044e09e8fd10baa147c06083df0f2206740b581db1e76066c00e80e3022604143c440b7a04602dc3434113832a3cec2ea80c10b3e066c120801d23ca02fc6db8eb6821b09fc50840fb934649bc4a440ef802e308a075c94d15da2b543dc88de81a7263c05dc63310d9010e0bd83d9008502c6061813c814711ac31a80858ea61c94462405380422c1a019c02111a900a67e480bb0e45008601080a3005200cc30483f30bb2014a019c0290bca00cc2e780290a5218b441780250e961cac042813d019e14b476185330a220b8c79b8ed1030608742d38c1e810b00cc2e7882f004a1d2c39580291d860084294862d019e02c2019c029019e02142e48589006609146d78021005214a431680b186ce434c0f78184806702142c485c9014602c407d80250e961cac2968511005200842ec803307e6014e1ef83ed00a61e0a019c0210bb202142e48589014602c407d80250e961cac29982e301a623f457584ad0052105c32e862d00661992069c0a3005214a4316802101d2021454480210bb200a405185290c2e034c3cc80eb045e03ec1fa848f063a3d341f680cb100503ae01085d900521e640ea80a3201e3fd474d80eb00c20c7408183ed216a20ac94a40eb8052335467282e31e6e04f2069c0210bb21724014862d05aa199474d8e6303ee03e402280c70e2e0942058c0cf005102160518aa68067123c09e40298b2200cc0518aa7005203ec0108245047200cc0518029048a02c404289b6816300cc01480fb0042091405189c10c3218c43aa86dd04720c344fc4033805203ec0108245047200a412280b1006612f42c88ee904fa085c318831f0e9500ce058859100520914517827d0c1a00cc10340b18052091429480b1145e26b416589fe816316441664029805200943a587010e5620bc1d480a30052227c012874b0e0211cc12a402981462a1c05180b10052008411280250e961c54395882f0bb23a6c07c80eb201601141ba8f9b0a5900a605880a3044a00943a5872b105e0084294862d01a600a42d380ef21763ee40cb852d0a223462014c021027a14a4316862701de42ec89081970bb21e644888029065e126c6d385630fc503be89f8a2e81a7009430680338e9a00ca058c0250e9a1834058803380660112058c0a30162089441780250e961cac29685111d8649f449640b1905e028c11280250e961cac2968511252e0082051c13d01da008417380250e961cac41785df0a5218b43cc80a30b4e02c406980ef032e043408c81d103aa044c171811706f60e641cd8d0d0cca055c09281730ff1055e23391b1116d04968818045027a03b417380250e961c0465888ff12163f2c66241178042177c17380250e961cac41785bd0a2214ba089c5290b4e045c86283d301da060c455849b022504662ef85c1022f0f4c3328a58821b14a42d380ef01da45bc90091f51a2604344008df5237a0f4c24d410d83a23a4a077cf6d06321c4a069c0ed1bfa3ee2058c021032e00842ef879905ce04f438e80a3049a32ca051c02105ce177c3cc81971222027e313851f0c16065c88f81d2804302c40518021048a00943a5872b105e092c294862d1b12067c6ac8ef50006064408b8c5b0b4e189c12b8ee30536027c2f091af24e502c64d380a3838600841228529027a02340cf829b0532004c3c4409f804a1d4433582e0811b198c15f8d89246209746f39264804302340e18155011a070c2768020811b028c046862d0c1a04f44f880b109da0b54012874b0ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x9400585d50a3206a400980a1003600646a98035165229ca01ac08f013e1d62019c0cf00250096009813d004a3cec0cd8033024200b2019c03500660f6409e4035804a004c09e819d1e7600cc26385d500da08140ed87891a063f6a019c13d004a18b40098f3b0a3200cc927812307aa08043324033802600940ce8f3b008a00cc2ea813d08a608f401a846b0a323cec005862d10d62c2c8298b0d04661fa402589aa806b18b40098025033a3cec00580450066175409e8453047a3eb409687510cd621ac56a8293150d00ce0058013004a067404e874b0e02191c3b880cf20fe2b444c78ad50b0a08cc02586151d020a0c4e48411145d0096009800b0c5a009401d8b130b4e04b43a886b900c208a46f39231038e038401a8033019e05a454d40618076004c87f909100c20774016406180c200ec012923123de00cc87f800b0c5a169c5898275052a0a3c60786571b390186010800b0c5a2c4c2d3803b12d2319a01dc1d50bb2004c3cc803b216e3a6c02a818b1d0500ee012823900250096009841121fe0094005862d0b4e1044417802112d22fba012c1d500c2403c71f90b4802b03b42d68bd08027004c79d819b027a0194720819d004a028c042800b0076175428c87e903520234417801510ca3e32012c0a3001600ec00985d50a3206740cd8f3b0fd206a4032808d004a1d44335874b0d7e20bc10940a3802600ec28c819b1e761fa4032813d1c8200943a5870101d5027e0478e8d1b29023620886631aa60a6453e4065801600ec00985d50a32066c0ce80650822354c87c814080cb004c0ce8065007600943a6860d0482021484d8015201a2cfc3a24085802601940ce803c802700ec01287550dba004c042808d004244f2046c02116322514521877b160d0216009800b0c5a169c010803b004a1d2c417860d010a023404f824112d219b45a186f8813f00ec04f90ff027a046473f408d813e43fc032808d12fd027e04280130042019401d80250e9618344f7899b0df2171c4bf8799011b02c40108112810b004c005862d0b4e019401d882f0042229c3c98a21016245945f740138042019401d80250e9a04f43068411133602142e385d911da067c3a280131526023414d82990f1102160328799010a48c48488d59051e0f7a042c03b0822008403280250e96073404f8ebd114e021204fc021004a1d2c5498085804218344a29161141501960108065033a002c09e80ed15962c5446a86150c660112032c13d01da175c01d80250e9a20bc00580210c5a021466e8241002a027c87885a71686019204fc5d7010a337484d8799027a03b401d80250ea219ac3a587010d7e20bc00585190fd2011448580c721823b6c05d808901d502162eb8799027a03b401d80250e961c543a6882f0c1a41fc022864700ca146422187e906ea021404f926f116205f204fc99705e62642042c94105e624c2032c0210c1a2c644cf926f12890156049827080a708c44dc404b8b0a06946e392a48077002c7b9803b0336067479d800b206204f4306804b02aa390401e90a1008a191c032812d139a1d3402a81a501a60a1c029406590f218cc4e4405581f62c7a025c03b00160674025894911ea23e40d2805382b22532025c03b033a002c0258955025a0a1c3a587510d7e19ac04489e4809700ec005819d009621b446d81a502b2237a025c03b033a18b40258a3b00a6069402a899702b22c3202ac00b20620214317405380162b440518b0a8097002c0d9819d027a03b409687510cd602e458f89a305262a8a01dc00b00422c54005817f00a5002e01d802100960824032800b00aa25fc28f862d01c603c424491dd013e2a3c8528d890ae63ae48d785e924922a046ac8f4081e300ec010804b00ca002c02a80e3019e2abc767874b0e0203c44e5897f023e25a456385971b7103c601d800b00aa0084104806512fe266c0678b19155e165c0788fc91502010e02190b881e3033c01d805500424292071c03b004201542fd80550076012c005897f01e233bc07140f18076002c12740e38042266c4768eb880cb00ec010804b0412019486d88a50076002c02a8124813f0c9c28f8ab715161e04888406580aa002c01d815680ab002c01d80210096082431680ed00aa027c0c48ecf0e961d4438a866b01c648542f0806481c741fc1ba80451b263dba04fc03b00420f4c10440558076008410483d3001600ec010820901da058c02a85d70016189401d80210096082419385830bc23b3c3a8866b00cb33bc04f40558076008410480650a3e0154345406580760084025820901da175c0328cdd0a3e015455d909701f207744528ecf0e961c54488804520fe364c25391d515590196032803b009646a47a040658a3e015403f808f03b62172005c04b0a3e476c00591450bd2038c0ea80651e81038e00591450bd2075428f91db009639fc7a08259252d002e01d802100960824078800b01da37f407189dd160e2b2c7c7874b0e024a9c02240e38076008458c400b8076008402582090a3e18b41f6816f01c646bc2f08a8b0ae62c644ee8a9f00163e3a071c0450076008402580f11336272c58c8a0b153e2b9467787f1254212cc75c8281128a42ec071845f160d03c6082803b0042012c1f6816f02d647ac07880211396176428f85bd089e15ac2b986310eaa1b740108b191416) (ReplayFast.packedGroup 6 0x10440318157004a012c2c6816904660494006816b21b6044a035c06b0a1d011e08f80470bae010c02284b30c8e018c0ab860f002605640324047812a010c02580632172019411a8283008a191c0ab860f0546011c0194095808a12cc02580632172019411a82830c8e055c3078dca810312c4675407d803a07741ee8d4480d74a4c27540638026008200ccffb002604fc6a180450f32018c04083b900fa04c442182bd036e09dc05280190c0a048a00cc13d1ba2212c15e812501220254305801922ba02a403581070d960d4c75440a9864a3972052c79909c2074404a80cb093622ac64f4095851e048a03ec2b90cb9018e09f879901b604c4759806280d7499c001806b0a923d6c5f2406380c62b642734063827e1e6406d81311ff6350c022809500fa018c05480a504ee02f442580c503a21f0409e40bd9a8601143cc8171017a04f43e083db03a233fc0928e0f14aa05f493386050006079c2a28a9a82e310a41478a550b7a15442b091e4812b1e6409f8ad9012904fe0ed827a81b705c40bb404f809e2452009c0db217638e474d8101020639fc00985d9027e0a741478c0f0c4e0ab405b413f9c721d743b740db9d3604fc0d7810103aa147c2ec80db257a170c85b838105ba3b4c11c41af833a055c0d780430b9e0494051804b1626071439e872b1de907160ea83851bd217b20d7c1d50bb2133492788010cca0adc73f413fa1fe177c266806723b20324067832f027e06bc1e683d5041e071404a87a3043220020e2c101169e1ec46a041af802200349609259038e1994310863701ca223c0208a17056105d60d280248273198c0ba8138813b00842e6804a811307145358517024900260448307035e15cc004408982ae163453580890ee6065c7d8408981da02741b182e30ed201c40eb80cf0111075e2b9828d00b21bf43628adf045236245a641af809606bc2c68156839f010c0148059004100262098008838f42a458b83e2835f0c1c94640ad815a277c2c689d6815b16042bd89d8801333ec0e9877324aa04f40048b79039e324c1dd82cf22fe37bc05683f103ae314c05e8844801333ec0e9877324aa04f40d781c716ea0eec167917f1bde02b41f881d718a6110405e8fe5001224fc0228b771cde2d720ebc3f10a0214346b1893f1fc9074e92a813d19f62df42098ca1005e351c64b85010a1a45fc0088d6283a300d4269803a811b12bc259808c805f0d0401741cf868600ba0e5c347005d071e19f802e806f00dc01741c58b0e00ba0e1c593005d06c619c802e835f0d2c01741a788ca00ba0d1c45d005d0656234802e8317162c0174189849a20420c2c1f3002106062e781f482fb088c0d8417b8b9e0e7a0bcc51703ad036e8ed80da82e70b4c14b405580fe01520b7c3bb1cb5001e31e800682db1634163416b8b92464a0b4c5811981059600880aa813705a40b5816501da003404d416b854605920b4c0290982010a0b2c029097e00ca03cc0790279058e3bb813c8017002c15a41598016098a0abc00b1635055600581ce82a3002c0ff4147801649aa0a0c00b0389026e005809a800f002c003413d80162382096c00b075d04960058b208237002c240411980162c72089c00b10f9043e0058926821b002c4814105801639aa07dc00b1fe103c6005890c81d7002c3bf40e380162672070c00b1195034e00592ba818f002c83e40bb80164a42058c00b255d02ae00590e28147002c42740a18016291a04fc00b150902760058aa4811b002c54a40898016252a042c00b11e501ee00589ba80e3002c4d2406d801625ba032c00b1495012e0058b228087002c554403d8016284a01dc00b15dd00d60058b0e8067002c56b40298016253a012c00b13cd008600589a8802709cc7f1400b804a0674010802900662b2c23584ed20fe002c58a92a50e961c0441b801301923b04200828f15ca0f9c6a681b3074500a600980cf0042004c0128b072176290c58c80ab12564182012c025004200a458c4025807a00940108029133600d4005903100261fc43a587490d8e17340678b1513ba282c893827f148606043d9803a807b00a4010899e805300940098f3b0096004c0678043007a00a401a898f004a002c13f89ad13fe01ec4fe4043807a002c014812d0ea219ac012804304fe019414989f880cb00940864043934e004c0218b2920fe18b40058029025a1d4c39287490d8e1d44335874b0de6009438d8375055600d48188111130a265c4d1895f12aa1e944358a57226e0e340a892750c36068c1768165028e016c2f18070807b004c0218b2920fe002c014812d0ea219ac3a586bf006a0094032808913e200f44e240658052002c01a9031007a009473289cc8053004c0218b29004a002c2c2859714e2256c855816d1f5a28345668b090ba612e4324827f0051010e03280130086131c00585190baa00940cd8d5300fe023c0368d03021d019679d8013004a012e5d387ee8087004c31683ff006a004c0059031004a04f406782c920fe260c881803d12a6273201dc0210c1a429408d40358066004c005862d006a169c09e804b008620bc010862d0075012e01a804b006600940108a81214a0b5a025c035001618b42d380330026175c266813d009601861e98cec809720bc010862d1cee00ee4528fb903c6328201ac025006a2e9c1628012806b)) (q (ReplayFast.packedGroup 6 0x33407281570c1e038c021802100962c9495640258052002c00680ed00420164021401b8136002c004803b0052051c01a803d08c2457a00bc00b0012198c006848f09860eb405180e30186002c0678029001a03b4021806f004201645c6400b8036012c024800d00da00840198233001616042c6812502ae3f44021813d002e00948fd812d0076038c796845b0e0a1bfc38486c30d8e1a6c07a81bd15be094c014824900f1005e011800c801700cc3088049004201b4025800b027a00c401d8f950e7a1c043dc8029002e018a018c00b00661844024802100da012c20c803100ba0132005c01b001a016c005859f00ae47ec07189ec8017016c2f08057004a0124010804b024a06948a481c9001600f413f823303823e04819400b8016006a02dc057004a0124010804b02ae016c0b4812480b70124010805b002e00a414381570bc2012c119851f00ce3b5c03080430bf22c9a033c0490042005c0148287006200ec019804b039240cc360813d0e061ee202dc049006618440258021046601b402d80d3007a09fc28f8af300c3055c2f0806d00b63b5c0898d2a80af00cc30880490042006c02d80570bc2019c0ab8d59033e3b240c880d3007a09fc76b80610085019e2f0801b001a0124011819b0822175428c9149035234646a9821f03bd015e00d800d0092015c81180670046066c2088d0521ee4522033c0490096006c0198611004201b46ac8ec900c7034c0264057803600cc308804b00920084119806d18d2319c59f855500ae3564764804d809a00f202bc01b0092028c006802303360be4208822100ae2b0a028c08f1aad012601980490086012c0ce81570b1a01440bd4061897a1d843a287110e060ea2028c3eb0089012602486110065012600d8155007a0124014809b001a016c1e9803522c21c8409e8a3b118901262ef801b001a47640338049065e0bdc137404980a20aec406403fa37201aa00dc04b0066006c01480650036026c02d828500c2004c01f8241018e0454144827701f2006c04d803b009204f2030c05b01a633a436a823702c5006e025806100ca016c019804300c6008411a801b097a184400b80d3007a3bb403983890ec61b1438887070e5a09b40c0815701020112031c065002600f4069827d097a18440388fb480c3018c00885d700c1018e0318079802e00f2031c06300c901c62c6819d02ad018e038807900f6018c04f407b8966011203cc267054202ac02d8b450176467a038c267054202ac02d806d02a2031c1208b4080db00cc031c4b1008901760698031007500fe009803e80b7012c2e48157033a0272023c06f008d007e63e8c5900c6007c6298c1b21ea301c1368a0702ce27ca00fcb7916922d1c0ae818321fa04440a4814b180e2f9c13680fd0252281c3508bc10cfe007c04c805d00b612e42e981e51959018e0318c531fee43f2031d0f504f101567888ae88027004c8134049823a1ee2018c017006200fc005c4110016009201fc0490c22043c04e803e80930024019403f818e026c08286f90daa00a40b18064806300c428b8fbf00f617540ee8cfe806303ac004916702ae43fc28f8fbf008a191c01f807b0392076c0188049004200cc0258029147605b2024c1390f1100c604d8105018e00c4024808500f201b2024c09b020a338a01fc0450c8e03ac004916701360044535800d24b2041406391af0ec2178433585ef006301c412380a0801300fc031800902ae070c0248031001200fc1f880551afe01f40e9405580c6002401f805507e20034067837300fb03fc70940318012018c074803104b500566d191d6801300fc00485db0612488c00a807d06da029a03ec009002a0c2401f91d100c6022200ac53500122654031819d033607a400a400980c600fc041800900f9020e01f83e080fb14ec0e983da8093003401fc48500aa0fc484e8063007e03b4092800702ae169c58980cf00de01f404d8021009200a203ec1cf166501ee5a7810904f5018e24380550c42435403180ed00f6363c80d865906ae44ca031c07d090e015431090d507e2020c16780631bdd020e80d86591acd01f624380550c42435419583f1019a21140418f1b08961b34273407b8c7a1884243805507e2033486a901d0c15018e0488da32229015602a80630c7a0042031c14100ab18a41b383f11c25011e02c8241018e2cbc6704017802e175402340199a26479200bc04700f642e400b84cd0032040c02a812122250156006807a802f01ec006804b002e01540214017808e1e6400b80c91ea90156023805500fa1cfc35b806304661e6400b81c1011a0256060802c811b05d4092407d8526018a03dc06300fa0a0c02a807b008e066c3cc802d00ee0304005407d80ca018c0258235008a033c01984b10c22191c6e5405580fa09dc1448ffb008a033c01984b10c22191c02a806280fb0114067803309621844323804700c601f4008841100ca0a0c123812101f5020625886110c8e020483b8ce280fb040c3cc878f008d01560258eed00c9011e0098047008a191c02a80c7012a023403181570ba2183c6ac8275051241a4032401b8506019200bc0170036149c03e409580aa011c332924e80ab033c02380551156104456c80e70936011427081d101c62fd2046c08d008901560238095099a175c00c87990202003402a87c4812b) (ReplayFast.packedGroup 6 0x124c91f836b033e001c00280128043001c009800d01aa0dac00380130042198414482bf043608543fd86050b89008600380130cc20a2416082bf0166090c00380130cc20a2415f82c103f604ac75f401f800e004c3308289057e0b040598026802f0c540034013800e0a2400780130c46004412f8261002e007c0cc81ab0b4206b4249848d03b243d432b8659030e3e849398a53005a04c40488c2f22f63c8a00fc00700260a24311826104be001c00b8011001e36140048787091a037406f865901a2063478590250126139c0c44017800e004431180231f0a18f401581868027369c00380171bc2007c1448013006e06742d1863d04820ef48f281b30c3e36ac28b8657031a02547484013803e067400b824123ce004c5b6401f8042033c00f80171bc200dc020800f0b6e23240c1816116c1008600780170b6e007c0108a33034601046f08499006e2de2010c017003e0084003801723d6007c00491e103f2003c2db81950082070c5be8b7916e618ec1898f0f23b24b6a010c0371bc1007e00b800f0b6e008400f8a330012478401c8007002e16848f68069034a1eac0d9848d001e0094120916f01160c84197857e804b001c00b85a123da06cc246802909f1007e0108025000e10642d081b3002e01a400785b71bc211848f682890052007c8b784f9092647847608709136626f44f286dd069d007e00f84f900ea0d6c2a48f532255007e0078efd06d6007a014c0070b420dc41ae8d1323ea022a012c007002e00842d0817f23d900860038017131a28cc00785b70512008401280cf1bc2446c8f0845b1d821bfc38486c70d3600a401789bd02ce307c4d9836f245500be00b802f23d500a606b8bdd17d603cc07a8167037a27cc134828a804b001c00b898d001e16dc4648031006600940144033802e28cc8f5800f0b1a378488d818310b6423a018c017119247ac00785b7004a00a4017c58d13c900a60078183183d00960b08de08043005c0c981ec802f001c144827704ea43fc00580bf0326063c00e802116c6124c0688127004a03dc0a7865d0c6e18ec6c888231e7227ac00b80ad06da40e200bc01723490096003800b21fe1edc2d18e468043001c1448275031e09dc05f800b21fe00843db85a3102a40bc3224021851246a413a4017800606ec3e7400f800e003c14480251a1e168c00b827704ea43fc05f818f1c8200740a790c921b9005e00380251a1e15cc0108d650366168c007801723da47ac00181a50052479c4de89e5214631aa014c0070042005c00780251aca47b40d98003034a1eac68785a323d6144c3668a330cbe15cc66f80c323c20fa411589c0804b001c007801700421b3432f800b008228cc6f081a7006e2de424891e1004a47ac0e181f916fa2dcc96d8cdf1fb10096003800f0042005c0058de1006e01040ce810b0482479c0d991ed16da02e41198052801f003c00bc38b000d003e00380210d9a197c00b82a1054a42a400584951a1e19042d1860717020f4c1b08ebb004a131c097904121ba43b40074025800e197c01f4017800e0084366865f002e02bc0128f05000e190430f8b7118fa00bc0e58c79214e31da012c0070042005c366865f09da12546b28d0f0b4637746f68f251e32090407380c3219219740a28c7d21ba0c4419a84eb18ee31e408d8c7e8043001c32f8d5f092a004200bc0070d9a00840ce80252236005c0a24021800e008432f8cdf223a001c09a800300d23e5c6b28cb6804b21a462e4021833e06340018da70269005e24a80411de1004e1198de28017003400580130481002e0208011001a002c92c91e480270034008805e8017001c005863921fe003400880130042005c3058e9f02f2261c28190748043001c009859d001618e431d800d0022496487f80cf107a182c012865d029e3d0413a8093044e29dc8f48fee8027001c005863b21fe004c0678021004a28ac2d44025824e131c6a1884b09310086003800b0c72182c29a85a88027002c00985a8802f18242058e908027001c31c863b0a7214d432e860b080e3a42005c00d00222d8c010800b000e05cc87f85a91a0e187c74f83a08017001c0108013001a004492c8003008243fc0058c5309f2005c0dc8b7303622dd41dd8869032e16a430f854d149a4902010c041001a004492c819d0a7609040058c5310d213e400bcb6d0396317a009c00d0022025c07b400b800e00340088291019e02d40c14007802606740058013000e050400b80c7048201dc01992568027002c0678021004a00c40098029002e043407881570c1e026c06986550dba04f400b815f01760aca018c01700c900860128021002e055c3078029008e010a012c0250062008400b800b01da055c032804b03164142018c025001603b40188033802e0592018c289246d00960128157001603b40e14025804a002c07685ae804b005c009800b01da004405582a11901006e0288894802f002c004800d01da001c0ab80170822033c069801b103a02c409285130232038404d891c8037002c00b841101a6033c006800702ae183c09e81cd21a6006a00bc0171ec200c4012800b001218ac0cb86fa80630334005401780160034076851f004a00c494b8031002e003409e800b01da001c0ab860f01e2034c00d4031819e002a012c00b019e00a4005800d01da01bc0128009000e))) (q (q (ReplayFast.packedGroup 5 0x42f58b1707960f247ee4001800e00a406a8021002a15040da80030026003c00f9173004e050c1e384e91a36320c63e8c7b1c1a04cc60a82110a8a0ec463b800119020d745b84027800e15040108029003e45cc06a80150026009c7668f2f180231ec63f84a30089009e0108029003e00542a081b50006004c0178545004e31f45f0841d18fd009e0038015036a000c108917301aa003c58b82a71c1a04cc0a9814d008a09ac0128c9f194a327460e835d076200045ae4025804e0092017cbed194e1074651401f800e035400a8541036a000c009800f22763cbc0a1801e805300542a081b5006200a40174031804200542a08013006217ac04883cb0792039c8a08c7e8063001c24980150a8206d42f591f501222c5c6be8d13006200cc2d18eca8043150401580208067001c04380bf06de261c14792e304b2408a018c007000a090c8f2402d8a823a4a015c0151d25008600a8541036a004c007802124ee04ec015802d191e320a016c0030a8a00b4017c36b020d00b6009800f244a0d6c640402b800e00542a081b50006004c00780d50286320c89d854506ae3202010c0150a8206d4001800f004200a4570802b005a15140178357194900be2778357194100b665184ef194d00ae00380d5002a004c0168c8300563082016c00701aa00542a081b5000615141ab80150026320460f802b829a0a9a014c54102dd008600a8541036a000c009800f020e3d94570913b06d6001c00180d5011613bc153814d18321524610401f8006022c7b2841d18a1005600a80448017003400582a0803732040d081bb15ee02bc62e4015800e023c007801b0052008400f8e031f76005486588cc803f008400d801f001e05fc02a40218052006c01080070026003c7f38fbb182a223446688df09de08dc63e8c5d091a4b02014c00700fe003c00f801b1ae6000c01482a11a26002c10c81a523ca168402a802111b500a60038fe71c06009e0d280548037023c049800f09ce006a00fc01f10f200860038fe7001e3eec047807f002a0a840058d13091a2d8c62940158026369c00a401f811e024c00784e7004a006e0098c7f1ae6086403f8d1318c9004e003800f0512004c3308fe71c060b0415f815d0166005c00f837522e6006c0228021004a009c10d81371eca00a2013c007001e004c7f38e030cc20a24160815d002e007c1ba82bf0166006c0228021005200948b98027026d00a65748875198e274a013cf65078a17aa012cfd713a90086003800f00263f9c330828905820afc059801f0036011400b8ffd1c060e5c5f481e100a9007e0038013001a035433082890582003c01092cf003e) (ReplayFast.packedGroup 4 0x188c007800b01a22124909801d223e03641918521077e38cc82e804f016e442a005c1170001002600380050002188c45d4005800e0004008898d0b4203bc001878701a2005c0078a530cae0a3c55981a9031e1d5c26c8c0e8007001c00080110012033c0fe863d030a3612000c007001a002c00a8f970002380c2d090a9012e0062000c007002a0034005801b003e198400082a9029a3b1c1b580048003001c00f866114120034005801b091a41ec00080151f2e000c00780211c6e011427080250f82236a010c0070cc2282424992e323ca0dbc2d191a904f5007e00d80151f2e003400590a9012e344c39d401b800e0054006800101aa3cbc85482a71a26053462988da801b006c00680010026236c00f911b17c1007e0068001003649ec574401b802a00340da80030016001c4c68fe7002638fc6888134801b001c00580130b4200547cb801b0005002e00680151c7e002c0208015002604d47cb8002800300040058041001a00542a081b50006004c0168c830a8a32042d491990269000600380150a8206d4001801300023f9c4c680211aaa3ad400f4021800e00042468fe70c4200540ad80211e5e0a9415382a11a3e054c6a188128043001c2a080010056263400a81b50006004c00fc357227500060038541002a004c010802901aa)) (q (ReplayFast.packedGroup 1 0x369c0028001002e004431180130b42000c1308c8116e249cc0df8ddd18b9000e0038001002216840ec8657002e00240c68023033e3fe432c81ad0006) (ReplayFast.packedGroup 0 0xe00140008359000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28077 : (runProg 6 (evenMask 217) (s28077,get4 s28077 0) p28077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h90 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28077 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1126 u94 94),(R (R Z5550 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u10 10),(R (R Z7353 u28 28) u92 92),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),(R Z4826 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1510 62),Z5711,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2267,(R (R Z7739 u28 28) u92 92),Z2267,Z2267⟩,Z3378⟩,⟨⟨Z628,Z4973,Z628,Z628⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,(R u104 Z2489 104),Z3708⟩,⟨⟨(R Z806 u76 76),(R Z5265 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1919 u109 109),Z6852,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u20 Z2673 20),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4630 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),Z5602,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R (R Z7452 u28 28) u92 92),Z2200,Z2200⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z340 7),(R Z4859 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1601 u127 127),(R Z5744 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2294 u76 76),(R (R Z7764 u28 28) u92 92),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3446⟩,⟨⟨(R Z678 u10 10),Z5000,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1793,(R (R Z5868 u63 63) u127 127),Z1793,Z1793⟩,(R u121 Z2547 121),Z3759⟩,⟨⟨Z917,(R Z5304 u120 120),Z917,Z917⟩,⟨(R u104 Z1962 104),Z6934,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2700,Z4214⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z4708 u63 63) u127 127),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5640 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2233,(R (R Z7593 u28 28) u92 92),Z2233,Z2233⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4881 u76 76) u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5772,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,(R u62 Z2368 62),Z3530⟩,⟨⟨(R u7 Z720 7),(R (R Z5041 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z6497,Z1827,Z1827⟩,Z2613,Z3829⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R Z5463 u63 63) u127 127),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u71 Z2016 71),(R (R Z6997 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u117 Z2769 117) u125 125),Z4350⟩⟩,⟨⟨⟨Z287,(R Z4772 u76 76),Z287,Z287⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5679 u63 63) u127 127),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2249,(R (R Z7690 u28 28) u92 92),Z2249,Z2249⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1706,(R (R Z5801 u63 63) u127 127),Z1706,Z1706⟩,(R (R Z2448 u109 109) u127 127),Z3632⟩,⟨⟨Z771,Z5235,Z771,Z771⟩,⟨(R u104 Z1856 104),(R (R Z6783 u28 28) u92 92),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2657,Z3876⟩,⟨⟨Z1076,(R (R Z5502 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z7248 u28 28) u92 92),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,Z2825,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4588 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1139 7),(R Z5574 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R (R Z7360 u28 28) u92 92),Z2164,Z2164⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z327 71),(R Z4833 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,(R (R Z5724 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2273,(R (R Z7744 u28 28) u92 92),Z2273,Z2273⟩,Z3386⟩,⟨⟨(R Z647 u109 109),Z4980,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1755,(R Z5844 u120 120),Z1755,Z1755⟩,(R u104 Z2497 104),Z3715⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨Z1942,Z6879,Z1942,Z1942⟩,Z2677,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z5609 u109 109),Z1182,Z1182⟩,⟨Z2212,Z7472,Z2212,Z2212⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4865 u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1605 u127 127),(R (R Z5752 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2319,(R (R Z7768 u28 28) u92 92),Z2319,Z2319⟩,Z3456⟩,⟨⟨(R u74 Z689 74),(R (R Z5011 u63 63) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1805,Z6043,Z1805,Z1805⟩,Z2560,Z3775⟩,⟨⟨Z954,(R (R Z5312 u63 63) u127 127),Z954,Z954⟩,⟨Z1975,(R (R Z6961 u28 28) u92 92),Z1975,Z1975⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5651 u63 63) u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z7605,Z2237,Z2237⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4886 u76 76) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2391 126),Z3589⟩,⟨⟨(R u71 Z733 71),(R (R Z5050 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1834,(R (R Z6555 u28 28) u92 92),Z1834,Z1834⟩,Z2632,Z3858⟩,⟨⟨Z1023,(R (R Z5472 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z7019,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z2783 62),Z4364⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4781 u76 76) u120 120),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1458,Z5693,Z1458,Z1458⟩,⟨Z2253,(R (R Z7696 u28 28) u92 92),Z2253,Z2253⟩,Z3328⟩,⟨⟨Z545,Z4927,Z545,Z545⟩,⟨Z1726,(R (R Z5810 u63 63) u127 127),Z1726,Z1726⟩,(R Z2452 u127 127),Z3644⟩,⟨⟨Z779,Z5241,Z779,Z779⟩,⟨Z1860,Z6816,Z1860,Z1860⟩,Z2661,Z3881⟩,⟨⟨(R Z1097 u18 18),Z5509,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u57 Z2086 57),(R (R Z7254 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u117 Z2864 117),(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4604,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2175 74),(R (R Z7434 u28 28) u92 92),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z331 71),(R Z4840 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1574,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1574,Z1574⟩,⟨Z2280,(R (R Z7748 u28 28) u92 92),Z2280,Z2280⟩,Z3424⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R Z1763 u66 66),(R Z5854 u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2507,Z3732⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5284 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u104 Z1951 104),Z6917,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u20 Z2681 20),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4684 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1193 20),(R Z5617 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2222,(R (R Z7568 u28 28) u92 92),Z2222,Z2222⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4869 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5758 u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z7812,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨(R Z702 u94 94),(R (R Z5028 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1815,Z6079,Z1815,Z1815⟩,(R Z2585 u18 18),Z3782⟩,⟨⟨(R Z966 u84 84),Z5429,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6971,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2746 117),Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5662 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,Z7630,Z2241,Z2241⟩,(R u62 Z3192 62)⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R Z4891 u76 76) u120 120),(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2401,Z3613⟩,⟨⟨(R u71 Z742 71),Z5208,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1847,(R (R Z6721 u28 28) u92 92),Z1847,Z1847⟩,Z2644,Z3862⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z2061 104),(R (R Z7178 u28 28) u92 92),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u62 Z2790 62),Z4376⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4803 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1472,(R Z5699 u120 120),Z1472,Z1472⟩,⟨Z2257,Z7715,Z2257,Z2257⟩,Z3352⟩,⟨⟨Z564,(R Z4934 u120 120),Z564,Z564⟩,⟨Z1734,(R Z5817 u109 109),Z1734,Z1734⟩,(R (R Z2475 u40 40) u64 64),Z3651⟩,⟨⟨Z787,(R (R Z5246 u63 63) u127 127),Z787,Z787⟩,⟨Z1864,(R (R Z6839 u28 28) u92 92),Z1864,Z1864⟩,Z2665,(R Z4010 u76 76)⟩,⟨⟨(R Z1102 u18 18),Z5519,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2112 121),Z7261,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2904 u40 40) u64 64),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4619 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z5593,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R (R Z7446 u28 28) u92 92),Z2189,Z2189⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),(R Z4847 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1584,Z5738,Z1584,Z1584⟩,⟨(R Z2290 u76 76),(R (R Z7753 u28 28) u92 92),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3437⟩,⟨⟨Z667,(R (R Z4990 u63 63) u127 127),Z667,Z667⟩,⟨Z1787,(R (R (R Z5861 u63 63) u120 120) u127 127),Z1787,Z1787⟩,(R u121 (R u117 Z2538 117) 121),Z3753⟩,⟨⟨(R u82 Z897 82),Z5298,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1955,Z6924,Z1955,Z1955⟩,(R u20 Z2685 20),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4700 u120 120),Z163,Z163⟩,⟨(R u20 Z1201 20),Z5632,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2226,(R (R Z7588 u28 28) u92 92),Z2226,Z2226⟩,Z3105⟩,⟨⟨Z387,(R Z4874 u76 76),Z387,Z387⟩,⟨Z1642,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1642,Z1642⟩,⟨(R u62 Z2362 62),Z7830,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3512⟩,⟨⟨(R u7 Z713 7),Z5036,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R (R Z6409 u28 28) u92 92),Z1820,Z1820⟩,(R u82 Z2599 82),Z3823⟩,⟨⟨(R u20 Z976 20),(R Z5440 u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6990,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u117 Z2761 117),(R Z4340 u109 109)⟩⟩,⟨⟨⟨Z267,(R Z4746 u76 76),Z267,Z267⟩,⟨Z1386,Z5670,Z1386,Z1386⟩,⟨Z2245,(R (R Z7648 u28 28) u92 92),Z2245,Z2245⟩,(R u126 Z3202 126)⟩,⟨⟨Z514,(R Z4896 u76 76),Z514,Z514⟩,⟨(R u65 Z1700 65),(R (R Z5793 u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2408,Z3617⟩,⟨⟨(R u71 Z749 71),Z5225,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1851 104),(R (R Z6754 u28 28) u92 92),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2651,Z3868⟩,⟨⟨(R u117 Z1062 117),(R Z5496 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2074 104),(R (R Z7217 u28 28) u92 92),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u126 (R u117 Z2807 117) 126),Z4423⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5706 u63 63) u120 120) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2261,(R (R Z7734 u28 28) u92 92),Z2261,Z2261⟩,Z3372⟩,⟨⟨Z599,(R (R Z4965 u63 63) u127 127),Z599,Z599⟩,⟨Z1740,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1740,Z1740⟩,(R u104 Z2482 104),Z3672⟩,⟨⟨Z799,(R (R Z5257 u63 63) u127 127),Z799,Z799⟩,⟨(R Z1894 u53 53),(R (R Z6844 u28 28) u92 92),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2669,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u82 Z1114 82),(R (R Z5541 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2125 121),Z7301,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2942 57),Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R (R Z5558 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z2160 u10 10),(R (R Z7354 u28 28) u92 92),(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z324 71),(R Z4828 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1515 62),(R Z5714 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2269,(R (R Z7740 u28 28) u92 92),Z2269,Z2269⟩,Z3382⟩,⟨⟨Z631,Z4977,Z631,Z631⟩,⟨Z1749,(R Z5840 u120 120),Z1749,Z1749⟩,(R u104 Z2491 104),Z3710⟩,⟨⟨(R Z807 u76 76),Z5266,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1924,Z6859,Z1924,Z1924⟩,Z2674,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4642 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z5605 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2206,Z7457,Z2206,Z2206⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z342 7),(R Z4861 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1602 u127 127),(R (R Z5746 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2310,(R (R Z7765 u28 28) u92 92),Z2310,Z2310⟩,Z3451⟩,⟨⟨(R u74 Z679 74),(R (R Z5001 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1794,(R (R (R Z5872 u63 63) u120 120) u127 127),Z1794,Z1794⟩,(R u121 Z2548 121),Z3760⟩,⟨⟨(R u20 Z922 20),(R (R Z5306 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z1963 104),Z6937,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2706,Z4218⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4724 u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5642 u63 63) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2234,(R (R Z7594 u28 28) u92 92),Z2234,Z2234⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1656 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u126 Z2386 126),Z3531⟩,⟨⟨(R u7 Z722 7),Z5042,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,Z6527,Z1828,Z1828⟩,Z2619,Z3830⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5464,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z6999 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u117 Z2770 117) u125 125),Z4352⟩⟩,⟨⟨⟨Z288,(R Z4774 u76 76),Z288,Z288⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2250,(R (R Z7693 u28 28) u92 92),Z2250,Z2250⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z541 u76 76),Z4924,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,(R Z2449 u109 109),Z3633⟩,⟨⟨Z774,Z5236,Z774,Z774⟩,⟨(R u104 Z1857 104),Z6784,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2658,Z3877⟩,⟨⟨Z1079,(R Z5506 u120 120),Z1079,Z1079⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z7249 u28 28) u92 92),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,Z2831,(R (R Z4468 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4590 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2166 74),Z7385,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),(R (R Z4835 u76 76) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1554,(R Z5725 u109 109),Z1554,Z1554⟩,⟨Z2274,(R (R Z7745 u28 28) u92 92),Z2274,Z2274⟩,Z3388⟩,⟨⟨(R Z649 u109 109),Z4981,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1760 u66 66),(R (R Z5846 u63 63) u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u104 Z2498 104),Z3716⟩,⟨⟨(R u1 Z823 1),(R Z5274 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1945 u40 40),Z6902,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2678,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1183 20),Z5610,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2217,Z7483,Z2217,Z2217⟩,(R Z3069 u127 127)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4866 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1606,Z5754,Z1606,Z1606⟩,⟨Z2320,Z7799,Z2320,Z2320⟩,Z3469⟩,⟨⟨(R u74 Z691 74),Z5015,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1808,Z6055,Z1808,Z1808⟩,Z2581,Z3776⟩,⟨⟨Z958,Z5418,Z958,Z958⟩,⟨Z1977,Z6965,Z1977,Z1977⟩,(R Z2716 u84 84),Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R (R Z5652 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2238,Z7615,Z2238,Z2238⟩,(R u62 Z3181 62)⟩,⟨⟨(R u74 Z473 74),(R Z4887 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u1 Z1666 1),(R (R Z5778 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2393 126),Z3591⟩,⟨⟨(R u71 Z736 71),(R Z5054 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1838,Z6715,Z1838,Z1838⟩,Z2635,Z3859⟩,⟨⟨(R Z1046 u53 53),Z5475,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2023 71),Z7023,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z2786 62),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4782 u76 76),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1459,(R Z5695 u120 120),Z1459,Z1459⟩,⟨Z2254,Z7705,Z2254,Z2254⟩,Z3335⟩,⟨⟨Z551,Z4930,Z551,Z551⟩,⟨Z1729,(R Z5814 u120 120),Z1729,Z1729⟩,(R (R Z2453 u109 109) u127 127),Z3645⟩,⟨⟨Z780,Z5242,Z780,Z780⟩,⟨(R u104 Z1861 104),Z6828,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2662,(R Z3976 u76 76)⟩,⟨⟨(R Z1098 u18 18),Z5510,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2089 57),(R (R Z7255 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4512 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4610 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2177 74),Z7441,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3018⟩,⟨⟨(R u71 Z332 71),(R (R Z4841 u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1580,Z5732,Z1580,Z1580⟩,⟨Z2282,(R (R Z7750 u28 28) u92 92),Z2282,Z2282⟩,Z3425⟩,⟨⟨Z654,Z4986,Z654,Z654⟩,⟨(R Z1764 u66 66),Z5855,(R Z1764 u66 66),(R Z1764 u66 66)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1952 104),Z6920,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u20 Z2682 20),Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4688,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1195 20),(R (R Z5624 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2223,(R (R Z7578 u28 28) u92 92),Z2223,Z2223⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4870 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5759,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z7813,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3500⟩,⟨⟨Z705,(R Z5030 u109 109),Z705,Z705⟩,⟨Z1816,Z6095,Z1816,Z1816⟩,(R Z2586 u18 18),Z3783⟩,⟨⟨(R Z967 u84 84),(R (R Z5430 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z6972 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2748 117),Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1365 u28 28),Z5663,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,Z7631,Z2242,Z2242⟩,(R u62 Z3193 62)⟩,⟨⟨Z493,(R Z4892 u76 76),Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5786 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2402,Z3614⟩,⟨⟨(R u71 Z745 71),Z5209,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1848,Z6723,Z1848,Z1848⟩,Z2645,Z3863⟩,⟨⟨(R u117 Z1056 117),Z5489,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2067 104),Z7182,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u62 Z2792 62),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4804 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1487,Z5700,Z1487,Z1487⟩,⟨Z2258,Z7727,Z2258,Z2258⟩,Z3353⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4935,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1735,(R Z5821 u109 109),Z1735,Z1735⟩,(R Z2477 u64 64),Z3661⟩,⟨⟨Z788,Z5247,Z788,Z788⟩,⟨Z1868,(R (R Z6840 u28 28) u92 92),Z1868,Z1868⟩,Z2666,(R Z4012 u76 76)⟩,⟨⟨(R u82 Z1103 82),(R (R Z5520 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2117 121),Z7275,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2938 57),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4620 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),Z5596,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R (R Z7449 u28 28) u92 92),Z2194,Z2194⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1585,(R Z5740 u120 120),Z1585,Z1585⟩,⟨(R Z2291 u76 76),(R (R Z7755 u28 28) u92 92),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3439⟩,⟨⟨(R Z673 u10 10),Z4991,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1788,(R (R Z5862 u63 63) u127 127),Z1788,Z1788⟩,(R u121 Z2541 121),Z3754⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5300 u120 120),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1957,Z6926,Z1957,Z1957⟩,(R u20 Z2686 20),Z4200⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4704,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1210,Z5633,Z1210,Z1210⟩,⟨Z2228,(R (R Z7589 u28 28) u92 92),Z2228,Z2228⟩,Z3114⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1652,Z5768,Z1652,Z1652⟩,⟨(R u62 Z2364 62),Z7831,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3515⟩,⟨⟨(R u7 Z714 7),Z5037,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R (R Z6411 u28 28) u92 92),Z1821,Z1821⟩,(R u82 Z2602 82),Z3824⟩,⟨⟨(R u20 Z977 20),Z5441,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z6993 u28 28) u92 92),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u117 Z2764 117),Z4343⟩⟩,⟨⟨⟨Z268,(R (R Z4748 u76 76) u120 120),Z268,Z268⟩,⟨Z1387,(R (R Z5671 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2246,(R (R Z7650 u28 28) u92 92),Z2246,Z2246⟩,(R u126 Z3207 126)⟩,⟨⟨Z515,(R (R (R Z4897 u63 63) u76 76) u127 127),Z515,Z515⟩,⟨(R u65 Z1701 65),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2423,Z3618⟩,⟨⟨(R u71 Z751 71),Z5229,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1852,Z6755,Z1852,Z1852⟩,Z2652,Z3873⟩,⟨⟨(R u117 Z1064 117),Z5497,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u104 Z2077 104) u120 120),Z7225,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,(R u126 Z2815 126),Z4424⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4816 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5707 u63 63) u127 127),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2262,(R (R Z7735 u28 28) u92 92),Z2262,Z2262⟩,Z3373⟩,⟨⟨Z609,Z4967,Z609,Z609⟩,⟨Z1741,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1741,Z1741⟩,(R u104 Z2485 104),Z3677⟩,⟨⟨Z800,Z5258,Z800,Z800⟩,⟨(R u117 Z1900 117),(R (R Z6845 u28 28) u92 92),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u20 Z2670 20),(R Z4024 u76 76)⟩,⟨⟨(R u82 Z1115 82),Z5544,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2131 u109 109),(R (R Z7322 u28 28) u92 92),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z2943 57),(R Z4560 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4586 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u10 10),(R (R Z7356 u28 28) u92 92),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),(R Z4831 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1516 62),Z5715,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2270,(R (R Z7741 u28 28) u92 92),Z2270,Z2270⟩,Z3384⟩,⟨⟨Z637,(R (R Z4978 u63 63) u127 127),Z637,Z637⟩,⟨Z1750,Z5841,Z1750,Z1750⟩,Z2493,Z3712⟩,⟨⟨(R Z809 u76 76),(R (R Z5267 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1929,Z6865,Z1929,Z1929⟩,(R u20 Z2675 20),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z7458,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),(R Z4862 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u127 127),(R Z5750 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2316,(R (R Z7766 u28 28) u92 92),Z2316,Z2316⟩,Z3452⟩,⟨⟨(R u74 Z683 74),Z5006,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1796,Z6035,Z1796,Z1796⟩,(R u121 (R u117 Z2550 117) 121),Z3762⟩,⟨⟨(R u20 Z926 20),(R Z5310 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1965 104),Z6940,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R Z2713 u120 120),(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4726 u63 63) u120 120) u127 127),Z194,Z194⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5646 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2235,(R (R Z7595 u28 28) u92 92),Z2235,Z2235⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨(R u65 Z428 65),(R Z4883 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1658 u92 92) u94 94),Z5774,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,(R u126 Z2388 126),Z3534⟩,⟨⟨(R u7 Z723 7),(R (R Z5046 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1832,(R (R Z6533 u28 28) u92 92),Z1832,Z1832⟩,Z2620,Z3833⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5468,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u71 Z2019 71),Z7010,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u117 Z2771 117) u125 125),(R Z4360 u120 120)⟩⟩,⟨⟨⟨Z289,(R Z4775 u76 76),Z289,Z289⟩,⟨(R Z1393 u89 89),Z5691,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2251,(R (R Z7694 u28 28) u92 92),Z2251,Z2251⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z543 u76 76),Z4925,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1723,(R (R Z5806 u63 63) u127 127),Z1723,Z1723⟩,(R (R Z2450 u109 109) u127 127),Z3641⟩,⟨⟨Z776,Z5237,Z776,Z776⟩,⟨Z1858,(R (R Z6808 u28 28) u92 92),Z1858,Z1858⟩,Z2659,Z3878⟩,⟨⟨Z1084,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1084,Z1084⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z7250 u28 28) u92 92),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R (R Z2851 u53 53) u63 63),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1143 7),(R Z5578 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u74 Z2171 74),(R (R Z7413 u28 28) u92 92),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1555,(R Z5726 u109 109),Z1555,Z1555⟩,⟨Z2276,(R (R Z7746 u28 28) u92 92),Z2276,Z2276⟩,Z3390⟩,⟨⟨(R Z650 u109 109),(R Z4983 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1761 u66 66),(R (R (R Z5851 u63 63) u120 120) u127 127),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u104 Z2500 104),Z3725⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5275,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1948 u40 40),(R (R Z6907 u28 28) u92 92),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u20 Z2679 20),Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4671 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1189 20),(R Z5614 u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2219,Z7484,Z2219,Z2219⟩,Z3071⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1614,Z5755,Z1614,Z1614⟩,⟨Z2348,Z7800,Z2348,Z2348⟩,Z3470⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨Z1813,Z6057,Z1813,Z1813⟩,(R Z2582 u18 18),Z3778⟩,⟨⟨Z961,Z5421,Z961,Z961⟩,⟨(R u7 Z1990 7),Z6968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2717 u84 84) u120 120),Z4326⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R Z5655 u109 109),Z1358,Z1358⟩,⟨Z2239,Z7627,Z2239,Z2239⟩,(R u62 Z3183 62)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u1 Z1672 1),(R Z5780 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2394 126),Z3596⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1845 104),Z6718,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2642,Z3860⟩,⟨⟨(R Z1049 u53 53),Z5479,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2057 104),Z7026,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u62 Z2787 62),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1461,Z5696,Z1461,Z1461⟩,⟨Z2255,Z7708,Z2255,Z2255⟩,Z3337⟩,⟨⟨Z553,Z4931,Z553,Z553⟩,⟨Z1730,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1730,Z1730⟩,Z2454,Z3647⟩,⟨⟨Z782,(R Z5244 u120 120),Z782,Z782⟩,⟨(R u104 Z1862 104),(R (R Z6829 u28 28) u92 92),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2663,(R Z3992 u76 76)⟩,⟨⟨(R Z1099 u18 18),Z5511,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2091 57),(R (R Z7256 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z2899 u40 40) u64 64),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z5588,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u74 Z2180 74),(R (R Z7444 u28 28) u92 92),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z333 71),(R Z4842 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1581,Z5736,Z1581,Z1581⟩,⟨Z2285,(R (R Z7751 u28 28) u92 92),Z2285,Z2285⟩,Z3427⟩,⟨⟨Z655,(R Z4988 u120 120),Z655,Z655⟩,⟨Z1765,(R (R Z5856 u63 63) u127 127),Z1765,Z1765⟩,(R u57 Z2516 57),Z3735⟩,⟨⟨(R u65 Z853 65),Z5296,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1953 104),Z6921,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2683,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4691 u63 63) u127 127),Z141,Z141⟩,⟨Z1197,(R Z5625 u109 109),Z1197,Z1197⟩,⟨Z2224,Z7584,Z2224,Z2224⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4871 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1640,(R (R Z5760 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u62 Z2358 62),Z7827,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R Z5034 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,Z6245,Z1817,Z1817⟩,(R u82 Z2590 82),Z3789⟩,⟨⟨(R Z968 u84 84),Z5431,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z6982 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2755 117),Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4743 u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,⟨Z2243,(R (R Z7633 u28 28) u92 92),Z2243,Z2243⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z499,(R (R (R Z4893 u63 63) u76 76) u127 127),Z499,Z499⟩,⟨(R u65 Z1695 65),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2405,Z3615⟩,⟨⟨(R u71 Z746 71),(R (R Z5221 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1849 104),Z6725,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2646,Z3864⟩,⟨⟨(R u117 Z1058 117),(R (R Z5493 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2069 104),(R (R Z7192 u28 28) u92 92),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4808 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z5701 u63 63) u127 127),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2259,Z7728,Z2259,Z2259⟩,Z3355⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4936 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1736,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1736,Z1736⟩,(R (R Z2480 u40 40) u64 64),Z3663⟩,⟨⟨Z794,Z5248,Z794,Z794⟩,⟨Z1871,(R (R Z6841 u28 28) u92 92),Z1871,Z1871⟩,Z2667,(R Z4014 u76 76)⟩,⟨⟨(R u82 Z1108 82),(R (R Z5531 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2119 121),Z7287,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2939 57),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4624 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u71 Z1167 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R (R Z7450 u28 28) u92 92),Z2196,Z2196⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4856 u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1590,Z5741,Z1590,Z1590⟩,⟨(R Z2292 u76 76),(R (R Z7756 u28 28) u92 92),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3441⟩,⟨⟨(R Z675 u10 10),(R Z4994 u109 109),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1790,(R Z5866 u120 120),Z1790,Z1790⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5301,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1960,Z6928,Z1960,Z1960⟩,Z2694,Z4207⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4706 u63 63) u127 127),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1222,(R Z5635 u120 120),Z1222,Z1222⟩,⟨Z2230,(R (R Z7590 u28 28) u92 92),Z2230,Z2230⟩,(R Z3118 u122 122)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4876 u76 76) u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5769,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u62 Z2365 62),Z7849,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5039 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z6493 u28 28) u92 92),Z1822,Z1822⟩,(R u82 Z2605 82),Z3827⟩,⟨⟨(R u20 Z980 20),(R (R Z5442 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z6994 u28 28) u92 92),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R u117 Z2766 117) u125 125),Z4344⟩⟩,⟨⟨⟨Z269,(R (R (R Z4750 u63 63) u76 76) u127 127),Z269,Z269⟩,⟨(R (R Z1388 u89 89) u92 92),Z5673,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2247,(R (R Z7688 u28 28) u92 92),Z2247,Z2247⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z535,(R (R Z4901 u76 76) u120 120),Z535,Z535⟩,⟨(R u65 Z1703 65),Z5796,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2432,Z3619⟩,⟨⟨Z758,Z5233,Z758,Z758⟩,⟨Z1854,(R (R Z6769 u28 28) u92 92),Z1854,Z1854⟩,Z2655,Z3874⟩,⟨⟨(R u117 Z1067 117),(R (R Z5498 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2078 104),(R (R Z7228 u28 28) u92 92),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u126 Z2816 126),Z4434⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4819 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1504 62),(R Z5709 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2264,(R (R Z7737 u28 28) u92 92),Z2264,Z2264⟩,Z3375⟩,⟨⟨Z620,Z4968,Z620,Z620⟩,⟨Z1743,(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),Z1743,Z1743⟩,Z2487,Z3679⟩,⟨⟨Z804,Z5261,Z804,Z804⟩,⟨(R u117 Z1903 117),(R (R Z6846 u28 28) u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2671,(R Z4026 u76 76)⟩,⟨⟨Z1118,Z5546,Z1118,Z1118⟩,⟨Z2136,(R (R Z7333 u28 28) u92 92),Z2136,Z2136⟩,(R u57 Z2945 57),Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4587 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2163,(R (R Z7358 u28 28) u92 92),Z2163,Z2163⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),(R Z4832 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1520 62),(R (R Z5716 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2271,(R (R Z7742 u28 28) u92 92),Z2271,Z2271⟩,Z3385⟩,⟨⟨Z646,Z4979,Z646,Z646⟩,⟨Z1752,(R (R Z5842 u63 63) u127 127),Z1752,Z1752⟩,(R u104 Z2495 104),Z3713⟩,⟨⟨(R Z810 u76 76),Z5268,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1931,Z6878,Z1931,Z1931⟩,(R u20 Z2676 20),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z5608,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z7471,Z2210,Z2210⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5751 u63 63) u120 120) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2318,(R (R Z7767 u28 28) u92 92),Z2318,Z2318⟩,Z3454⟩,⟨⟨(R u74 Z685 74),Z5010,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1799,Z6041,Z1799,Z1799⟩,(R u121 (R u117 Z2551 117) 121),Z3763⟩,⟨⟨Z943,(R (R (R Z5311 u63 63) u120 120) u127 127),Z943,Z943⟩,⟨(R u104 Z1966 104),Z6960,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4727 u63 63) u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5650 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2236,(R (R Z7596 u28 28) u92 92),Z2236,Z2236⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z431 65),(R Z4884 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z5776 u120 120),Z1659,Z1659⟩,(R u126 Z2390 126),Z3572⟩,⟨⟨(R u7 Z725 7),(R Z5048 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R (R Z6553 u28 28) u92 92),Z1833,Z1833⟩,Z2623,Z3854⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5471,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u71 Z2021 71),Z7016,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2772,Z4362⟩⟩,⟨⟨⟨Z293,(R Z4777 u76 76),Z293,Z293⟩,⟨Z1447,(R (R Z5692 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2252,(R (R Z7695 u28 28) u92 92),Z2252,Z2252⟩,Z3326⟩,⟨⟨(R Z544 u76 76),Z4926,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1724,Z5809,Z1724,Z1724⟩,(R (R Z2451 u109 109) u127 127),Z3642⟩,⟨⟨Z777,Z5240,Z777,Z777⟩,⟨Z1859,Z6814,Z1859,Z1859⟩,Z2660,Z3879⟩,⟨⟨Z1086,(R (R Z5508 u63 63) u127 127),Z1086,Z1086⟩,⟨Z2083,(R (R Z7253 u28 28) u92 92),Z2083,Z2083⟩,(R u117 Z2863 117),Z4475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,Z7421,Z2173,Z2173⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z330 71),(R Z4839 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1564,(R (R Z5729 u109 109) u120 120),Z1564,Z1564⟩,⟨Z2279,(R (R Z7747 u28 28) u92 92),Z2279,Z2279⟩,Z3422⟩,⟨⟨(R Z651 u109 109),Z4984,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1762 u66 66),(R (R Z5852 u63 63) u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2503,Z3729⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5276 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1950 u40 40),Z6911,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2680,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4676,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1191,(R (R Z5616 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2220,Z7488,Z2220,Z2220⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4868 u76 76) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5756,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z7801,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3471⟩,⟨⟨(R u74 Z696 74),(R (R Z5020 u63 63) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1814,Z6059,Z1814,Z1814⟩,(R Z2584 u18 18),Z3780⟩,⟨⟨(R Z964 u84 84),Z5426,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6969,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2718 u84 84) u120 120),Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z5661,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,Z7628,Z2240,Z2240⟩,(R u62 Z3191 62)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4889 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2396 u109 109),Z3611⟩,⟨⟨(R u71 Z740 71),(R (R Z5056 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1846,Z6720,Z1846,Z1846⟩,Z2643,Z3861⟩,⟨⟨Z1051,(R (R Z5480 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u104 Z2058 104),Z7035,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u62 Z2789 62),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4800 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1470,(R (R Z5697 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2256,Z7714,Z2256,Z2256⟩,Z3351⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨Z1733,(R (R Z5816 u63 63) u127 127),Z1733,Z1733⟩,Z2461,Z3649⟩,⟨⟨Z783,Z5245,Z783,Z783⟩,⟨(R u104 Z1863 104),Z6835,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2664,(R Z4008 u76 76)⟩,⟨⟨Z1100,Z5515,Z1100,Z1100⟩,⟨(R u57 Z2095 57),Z7258,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2900 u64 64),(R Z4522 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4618 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),Z5591,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u122 122),(R (R Z7445 u28 28) u92 92),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨Z334,(R (R Z4846 u76 76) u120 120),Z334,Z334⟩,⟨Z1582,(R (R Z5737 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2289,(R (R Z7752 u28 28) u92 92),Z2289,Z2289⟩,Z3430⟩,⟨⟨Z661,Z4989,Z661,Z661⟩,⟨Z1773,(R Z5860 u120 120),Z1773,Z1773⟩,(R u121 Z2535 121),Z3737⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5297 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u104 Z1954 104),(R (R Z6922 u28 28) u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u20 Z2684 20),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4692 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1200 20),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2225,Z7586,Z2225,Z2225⟩,Z3103⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4873 u76 76) u120 120),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1641,(R Z5761 u109 109),Z1641,Z1641⟩,⟨(R u62 Z2360 62),Z7828,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3510⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z6305,Z1818,Z1818⟩,(R u82 Z2596 82),Z3792⟩,⟨⟨Z969,Z5432,Z969,Z969⟩,⟨(R u7 Z1997 7),Z6986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u117 Z2758 117),(R Z4338 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4745 u76 76),Z247,Z247⟩,⟨Z1385,(R Z5669 u120 120),Z1385,Z1385⟩,⟨Z2244,(R (R Z7645 u28 28) u92 92),Z2244,Z2244⟩,(R u126 Z3201 126)⟩,⟨⟨Z503,(R (R Z4895 u76 76) u120 120),Z503,Z503⟩,⟨(R u65 Z1698 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2406,Z3616⟩,⟨⟨(R u71 Z748 71),Z5224,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1850 104),Z6729,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2647,Z3866⟩,⟨⟨Z1060,Z5494,Z1060,Z1060⟩,⟨(R u104 Z2071 104),Z7193,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4811 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5705 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2260,(R (R Z7733 u28 28) u92 92),Z2260,Z2260⟩,Z3359⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4964,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1739,(R (R Z5825 u109 109) u120 120),Z1739,Z1739⟩,Z2481,Z3671⟩,⟨⟨Z798,Z5256,Z798,Z798⟩,⟨Z1893,(R (R Z6842 u28 28) u92 92),Z1893,Z1893⟩,Z2668,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u82 Z1109 82),(R Z5539 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2123 121),(R (R Z7297 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2940 57),(R (R Z4552 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4628 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1169 71),Z5598,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R (R Z7451 u28 28) u92 92),Z2198,Z2198⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1591,(R (R Z5742 u63 63) u127 127),Z1591,Z1591⟩,⟨(R Z2293 u76 76),(R (R Z7763 u28 28) u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3443⟩,⟨⟨Z676,Z4995,Z676,Z676⟩,⟨Z1792,(R (R (R Z5867 u63 63) u120 120) u127 127),Z1792,Z1792⟩,(R u121 (R u117 Z2544 117) 121),Z3758⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R Z5302 u63 63) u127 127),(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,⟨(R u104 Z1961 104),Z6933,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2695,Z4208⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4707 u63 63) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1229 u84 84),(R (R Z5637 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2232,(R (R Z7591 u28 28) u92 92),Z2232,Z2232⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z5771 u120 120),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u62 Z2367 62),Z7852,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3528⟩,⟨⟨(R u7 Z719 7),Z5040,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,(R (R Z6495 u28 28) u92 92),Z1826,Z1826⟩,(R Z2607 u122 122),Z3828⟩,⟨⟨(R u20 Z989 20),(R (R Z5453 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6995 u28 28) u92 92),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R u117 Z2767 117) u125 125),Z4348⟩⟩,⟨⟨⟨Z270,(R Z4771 u76 76),Z270,Z270⟩,⟨(R (R Z1389 u89 89) u92 92),Z5678,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2248,(R (R Z7689 u28 28) u92 92),Z2248,Z2248⟩,(R u126 Z3302 126)⟩,⟨⟨Z538,(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),Z538,Z538⟩,⟨(R u65 Z1704 65),Z5800,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2434,Z3620⟩,⟨⟨Z770,(R (R Z5234 u63 63) u127 127),Z770,Z770⟩,⟨(R u104 Z1855 104),Z6773,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2656,Z3875⟩,⟨⟨Z1070,(R Z5500 u120 120),Z1070,Z1070⟩,⟨(R (R u104 Z2079 104) u120 120),(R (R Z7238 u28 28) u92 92),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,(R u126 Z2818 126),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1509 62),Z5710,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2266,(R (R Z7738 u28 28) u92 92),Z2266,Z2266⟩,Z3376⟩,⟨⟨Z621,Z4969,Z621,Z621⟩,⟨Z1744,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1744,Z1744⟩,(R u104 Z2488 104),Z3707⟩,⟨⟨(R Z805 u76 76),Z5262,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u117 Z1909 117),(R (R Z6847 u28 28) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2672,(R Z4032 u76 76)⟩,⟨⟨(R u82 Z1121 82),(R Z5548 u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2157,(R (R Z7343 u28 28) u92 92),Z2157,Z2157⟩,(R u57 Z2946 57),Z4566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28077 ok28077)
