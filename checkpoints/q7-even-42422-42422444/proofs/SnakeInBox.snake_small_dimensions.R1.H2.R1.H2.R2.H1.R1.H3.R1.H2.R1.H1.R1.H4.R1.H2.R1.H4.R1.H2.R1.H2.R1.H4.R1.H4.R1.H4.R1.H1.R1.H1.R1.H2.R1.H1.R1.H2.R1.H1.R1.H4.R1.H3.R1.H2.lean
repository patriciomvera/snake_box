import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27844 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929035) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 999873890375467016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960171) (lf 8560181054193896308774) (lf 16040960171) (lf 16040960171))) (node (node (lf 1138699) (lf 917515) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333678096) (lf 7084387488397454164012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123159329751244) (lf 7305604284502109274124) (lf 123159329751244) (lf 123159329751244)) (lf 2040055)) (node (node (lf 14161240211) (lf 123154362925152) (lf 14161240211) (lf 14161240211)) (node (lf 483359) (lf 8486421110491804434490) (lf 483359) (lf 483359)) (node (lf 1810525) (lf 7674737328758622568468) (lf 1810525) (lf 1810525)) (lf 3326231)) (node (node (lf 121506840682645) (lf 7822194192156302082076) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027628456416746422278) (lf 9150593986731289870426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 6272640667264605274138) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 1138823) (lf 119855827861528) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 116561118134336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 882806691161735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1044942878038360132) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 900819990360948790) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 909828289194442764) (lf 46734814781461) (lf 46734814781461)) (lf 892989)) (node (node (lf 30238650343447) (lf 12482723864) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 828750302432985110) (lf 15101305037) (lf 15101305037)) (lf 3244321)) (node (node (lf 6375596055) (lf 8412553052910864777244) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 5682227753418909384712) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 828753601639006240) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 119860458373196) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8560199052099731406856) (lf 7449731143) (lf 7449731143)) (lf 16040911023)) (node (node (lf 1302663) (lf 918839882200645643) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 8043618185729653817398) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827015) (lf 693635708891643924) (lf 1827015) (lf 1827015)) (lf 3195139)) (node (node (lf 50031738724379) (lf 94565516541976) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 9150593972437638709312) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 7305676347593705472022) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 35736342700049) (lf 8412634117704157593628) (lf 35736342700049) (lf 35736342700049)) (node (lf 128107132035271) (lf 7231790284410349322248) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143297191) (lf 7674728328156437577760) (lf 131407143297191) (lf 131407143297191)) (lf 3375473))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8191020978444014092300) (lf 53331750395977) (lf 53331750395977)) (lf 2023651)) (node (node (lf 5436219409) (lf 1008918476045942860) (lf 5436219409) (lf 5436219409)) (node (lf 12550815898) (lf 8265060179407863906358) (lf 12550815898) (lf 12550815898)) (node (lf 15101239497) (lf 792714901499183124) (lf 15101239497) (lf 15101239497)) (lf 3244301)) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1026930673720262728) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 7674737329858134196246) (lf 15101206689) (lf 15101206689)) (lf 3195205)) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8559964864919107715080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 1044931877552914468) (lf 62129454227529) (lf 62129454227529)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 9060614155) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 105565599039546) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301387) (lf 7305658325498614562824) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 8560172049193664806954) (lf 16040878251) (lf 16040878251))) (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 105564995961004) (lf 7379562415175108132908) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 828750301761896460) (lf 6107603027) (lf 6107603027)) (lf 2023607)) (node (node (lf 10182728842672787832836) (lf 1117018061242564708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575921) (lf 8412670162993851039802) (lf 4362575921) (lf 4362575921)) (node (lf 6241869853) (lf 8191264177221939052564) (lf 6241869853) (lf 6241869853)) (lf 3195163)) (node (node (lf 990879889489084556) (lf 774704905331245084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 1117018059967430756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 7305703371390492999706) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391829))) (node (node (node (lf 1204363) (lf 126452897726488) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 126456722931776) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 1044936277747367944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 936859785516154954) (lf 1941709) (lf 1941709))) (node (node (lf 918828891447050372) (lf 954863185621057590) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1458324) (lf 8043735273822407524396) (lf 1458324) (lf 1458324)) (node (lf 102762974726246480931749908) (lf 7674737324360576057356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2105565)) (node (node (lf 10256632915856606773254) (lf 14227767320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644359235) (lf 7822338327135587500096) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 8191075027137100775446) (lf 14832738461) (lf 14832738461)) (lf 3227941)) (node (node (lf 14966595743) (lf 7527136358968959959068) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 828739306377019400) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798918) (lf 8560036935707285307424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 96768634470540) (lf 13691125836) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (lf 62129856716849)) (node (node (lf 1695903) (lf 1008911876090232843) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 8043645207327418089526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 7674539170375017906196) (lf 1630359) (lf 1630359)) (lf 3326211)) (node (node (lf 102815008792731) (lf 1035930175722176536) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 8265060189303468556360) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 7674638250666331865110) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337)) (node (node (lf 87045020344130017658339344) (lf 8412670146501176623132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128106595147913) (lf 8191020976244990836744) (lf 128106595147913) (lf 128106595147913)) (node (lf 8781695141208057757862) (lf 8191246169420499304480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 6124994649384040972300) (lf 53331750363153) (lf 53331750363153)) (lf 1859763)) (node (node (lf 3422724115) (lf 981901276059746388) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 8412670160794827784246) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905995) (lf 7305658332095684329492) (lf 52232909905995) (lf 52232909905995)) (lf 3211535)) (node (node (lf 51129505521691) (lf 116558702215196) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111747289221) (lf 1117002666804641864) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 8191264178321450680342) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 6644097059) (lf 123156845821996) (lf 6644097059) (lf 6644097059)) (node (lf 13893214411) (lf 720650709586149384) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 936857579513495588) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506557)))) (node (node (node (node (lf 548883) (lf 196619) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 119859250413626) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 7305676339897124077576) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857723248810) (lf 8560172052492199690288) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1663115) (lf 918828891043889196) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 8265006130714777223212) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 1044912086343516172) (lf 14698586323) (lf 14698586323)) (lf 206716307161204)) (node (node (lf 10537312403) (lf 10469212184) (lf 10537312403) (lf 10537312403)) (node (lf 141300197695665) (lf 981886980865081402) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 5903651740395191353366) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 2214846491) (lf 7379517370382741323804) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 666609718516678668) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062977070778040516) (lf 7674728324857902694426) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359067))) (node (node (node (lf 1597587) (lf 10470121500) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8191237149027105013768) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 7674737355146901635140) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 1116992772206690358) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 981879284283686956) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 5903633724897170210836) (lf 117112149942421) (lf 117112149942421)) (lf 909407)) (node (node (lf 13745439023113) (lf 15435874328) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 918839884616663104) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 891795194289356822) (lf 6510338139) (lf 6510338139)) (lf 3211559)) (node (node (lf 999887088878043286) (lf 8412580074508629049372) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729796874249) (lf 8559919828922833928200) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643271) (lf 8560081971703559094304) (lf 128108608643271) (lf 128108608643271)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (node (lf 129754184654988) (lf 125358553464916) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (lf 62129454063665)) (node (node (lf 2214731789) (lf 954873081225707592) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 8043681236124437119030) (lf 16711622839) (lf 16711622839)) (node (lf 14966907031) (lf 6272613642368306118676) (lf 14966907031) (lf 14966907031)) (lf 3178761)) (node (node (lf 120409073885339) (lf 1008918473160097816) (lf 120409073885339) (lf 120409073885339)) (node (lf 112713432342723) (lf 8043735289215570313288) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321425) (lf 936849887629803542) (lf 15101321425) (lf 15101321425)) (lf 3309887)) (node (node (lf 106113677910173) (lf 9150566931048665137180) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490495625) (lf 675614713312362504) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 8191291205416773091360) (lf 1908841) (lf 1908841)) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 15301927012) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 15435956326) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 7453160222693544607756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958565)) (node (node (lf 10134659219) (lf 116557293158484) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 1008906379606097974) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955624935450) (lf 7674638249566820237332) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326223)) (node (node (lf 85837127663781805736280076) (lf 126454307012636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7822338331541218279556) (lf 8486511192379956658252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876195) (lf 8560289131788860375062) (lf 1876195) (lf 1876195)) (lf 3457353)) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 7231844327605877866504) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425608) (lf 7305703377987562766374) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 105557411430411) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 12483166266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 7674638242969750470664) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 891820490707484740) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 837769590141796363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 8043681230626878980140) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 7674638245168773726220) (lf 1728659) (lf 1728659)) (lf 17249018041)) (node (node (lf 14295408773) (lf 85769423388696) (lf 14295408773) (lf 14295408773)) (node (lf 140750441873584) (lf 1026922977138868282) (lf 140750441873584) (lf 140750441873584)) (node (lf 14832853205) (lf 7305604289999667413014) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 2080595991) (lf 7084387479601361141788) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 936856482484977732) (lf 15503843527) (lf 15503843527)) (node (lf 129757943210180) (lf 891800691847495712) (lf 129757943210180) (lf 129757943210180)) (lf 3539291))) (node (node (node (lf 872488965) (lf 918820095219302428) (lf 872488965) (lf 872488965)) (node (lf 33538393350181) (lf 126457259802696) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214727) (lf 8191246156226359771144) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 8560226106682844512324) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723245044590002182) (lf 1026922976333217803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 9150611975841031946284) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 7305586274501646270484) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248821441)) (node (node (lf 1261021641035644936) (lf 981879282806915096) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 15101321435) (lf 7231871356900223533078) (lf 15101321435) (lf 15101321435)) (lf 3326247)) (node (node (lf 53328528793625) (lf 8265042150715703230492) (lf 53328528793625) (lf 53328528793625)) (node (lf 13490512069) (lf 666607514057605128) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 909828290536620064) (lf 128108608413863) (lf 128108608413863)) (lf 3162479))) (node (node (node (lf 882786900221427845) (lf 13422878792) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 401455) (lf 123159932829786) (lf 401455) (lf 401455)) (node (lf 8781650092566125297862) (lf 7231790286609372577804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947)) (node (node (lf 3288473609) (lf 954875280248963148) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 900819988549009462) (lf 1531963) (lf 1531963)) (node (lf 2040021) (lf 7305631310497920057364) (lf 2040021) (lf 2040021)) (lf 3293449)) (node (node (lf 8043492070650799079562) (lf 1117015860944044056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 954873079682203720) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 7674728322658879438870) (lf 123710025113761) (lf 123710025113761)) (lf 3506497)) (node (node (lf 1008911880453079196) (lf 1026906484464451612) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107132035209) (lf 7231799291609604079624) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 8781695102167609573408) (lf 66528037642343) (lf 66528037642343)) (lf 3506553))) (node (node (node (lf 109960357789828) (lf 15435874315) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446957) (lf 7379517379178834346028) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 693631310845132812) (lf 123709085573325) (lf 123709085573325)) (lf 8121147495)) (node (node (lf 10403111059) (lf 119855828041818) (lf 10403111059) (lf 10403111059)) (node (lf 532535) (lf 8043645209526441345082) (lf 532535) (lf 532535)) (node (lf 999920078253867162) (lf 7674728321559367811092) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211543)) (node (node (lf 88521223397517) (lf 6862963500321660567580) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 8486511196778003169364) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 7305631313796454940698) (lf 15504007363) (lf 15504007363)) (lf 3293515)) (node (node (lf 10773348923200854310916) (lf 112162400469046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 8191075019440519381000) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 8191237165519779430438) (lf 136355080093896) (lf 136355080093896)) (lf 9059893259))))) (node (node (node (node (node (lf 155653) (lf 119855827861515) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947084) (lf 1044909887320260616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906660555) (lf 8560226090190170095654) (lf 15906660555) (lf 15906660555))) (node (node (lf 106507) (lf 1138800) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 7527109346167288709164) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329751240) (lf 720652908609404940) (lf 123159329751240) (lf 123159329751240)) (lf 16712130743)) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450607) (lf 918836586081779770) (lf 450607) (lf 450607)) (node (lf 6510321755) (lf 8191246162823429537812) (lf 6510321755) (lf 6510321755)) (lf 3424537)) (node (node (lf 121506840682637) (lf 8043555121041219354652) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 1026940569324912730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 7305658335394219212826) (lf 57731139018789) (lf 57731139018789)) (lf 3244369))) (node (node (node (lf 1204359) (lf 123154362794008) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 119859653066816) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 891813890416492552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 936857586492899398) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 918834384642424839) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606357) (lf 8265060173910305767468) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509879364) (lf 936849886958714892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 761917)) (node (node (lf 84022336846697872777953286) (lf 12885426200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 7231844335302459260950) (lf 15101304989) (lf 15101304989)) (lf 3277089)) (node (node (lf 778271) (lf 8486340029205837201436) (lf 778271) (lf 778271)) (node (lf 40136939708425) (lf 5903588682303826657288) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 7231871362397781671968) (lf 56631493189671) (lf 56631493189671)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 123158993305676) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 8191291192222633558024) (lf 7449862223) (lf 7449862223)) (lf 131407076245678)) (node (node (lf 1433735) (lf 954868679756480523) (lf 1433735) (lf 1433735)) (node (lf 828762948696850582) (lf 7379562420672666271798) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023647) (lf 6125012668180596998164) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 100063074762776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1026926275673751616) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 8781415873493153955862) (lf 53332689952801) (lf 53332689952801)) (lf 3391789)) (node (node (lf 53328528744465) (lf 918820093407363100) (lf 53328528744465) (lf 53328528744465)) (node (lf 114912455614601) (lf 7305577260705321746440) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805189808295) (lf 8191237162221244547104) (lf 135805189808295) (lf 135805189808295)) (lf 3408241))) (node (node (node (lf 581639) (lf 14228217940) (lf 581639) (lf 581639)) (node (lf 385063) (lf 125359358771296) (lf 385063) (lf 385063)) (node (lf 62127843418185) (lf 8559955859918876213260) (lf 62127843418185) (lf 62127843418185)) (lf 2023635)) (node (node (lf 1204243) (lf 1026932874287022156) (lf 1204243) (lf 1204243)) (node (lf 12550750362) (lf 8486421108292781178934) (lf 12550750362) (lf 12550750362)) (node (lf 16711950549) (lf 891794094777729044) (lf 16711950549) (lf 16711950549)) (lf 3260685)) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 9150611991234194735176) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821409) (lf 8191246163922941165590) (lf 17248821409) (lf 17248821409)) (lf 3227973)) (node (node (lf 2885984291) (lf 112161729380396) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 5903651732698609958920) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 891820483057057828) (lf 66527500738633) (lf 66527500738633)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 136348502523915) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 109963645616186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 7674593206973476683784) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040681643) (lf 1044936280431722544) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 12886352046) (lf 7527136367765052981292) (lf 12886352046) (lf 12886352046)) (node (lf 5704933443) (lf 7305631306099873546252) (lf 5704933443) (lf 5704933443)) (lf 2039929)) (node (node (lf 83418980732527781374738436) (lf 126452897808486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477601) (lf 8486457139288823463994) (lf 4362477601) (lf 4362477601)) (node (lf 6510321749) (lf 8191291198819703324692) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 113812943986883) (lf 1117019159479058534) (lf 113812943986883) (lf 113812943986883)) (node (lf 107598678076773038304034852) (lf 891813891624452122) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424597))) (node (node (node (lf 1335435) (lf 9060614168) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 12885819456) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1071957875511640072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 999913478834339920) (lf 1941677) (lf 1941677))) (node (node (lf 918828892453707914) (lf 981884783385329718) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1507476) (lf 8265096202707324796972) (lf 1507476) (lf 1507476)) (node (lf 12544308438262509764628) (lf 8560181039900245147660) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1941725)) (node (node (lf 12282159251) (lf 14630469656) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 8043699256020504772672) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 8560009908611962896406) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260709)) (node (node (lf 10671579287) (lf 7822284264148849655836) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874309) (lf 7305541231908302716936) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 828759099197227040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (node (lf 129754184655018) (lf 136353133035596) (lf 129754184655018) (lf 129754184655018)) (node (lf 16040730831) (lf 5682263784414951669772) (lf 16040730831) (lf 16040730831)) (lf 62129722695761)) (node (node (lf 1695919) (lf 105560632983563) (lf 1695919) (lf 1695919)) (node (lf 1107986675685179542) (lf 864791191529979958) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2023575) (lf 8191048004439824875540) (lf 2023575) (lf 2023575)) (lf 3350935)) (node (node (lf 120407194837147) (lf 102262098051096) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021381) (lf 8412634141893413404744) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401323032608) (lf 8560081966206000955414) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309873)) (node (node (lf 87046200935750735069642768) (lf 8486457122796149047324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399365) (lf 8559955857719852957704) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 8560181050895361425440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 6272568601973985820684) (lf 62127843385361) (lf 62127843385361)) (lf 1728691)) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 954863184077553718) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 7674593213570546450452) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 8265096220299510841420) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 8191291199919214952470) (lf 6778806339) (lf 6778806339)) (lf 3260743)) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 6125039683181291503624) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 999907975236206628) (lf 136904835916005) (lf 136904835916005)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 1138712) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 8560054936911655288840) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723052202) (lf 7674737344151785357360) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1155085) (lf 1008900883591462956) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 8412580083304722071596) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 7305658327697637818380) (lf 14295916739) (lf 14295916739)) (lf 16712130793)) (node (node (lf 14295408787) (lf 774704900767711256) (lf 14295408787) (lf 14295408787)) (node (lf 141300197695649) (lf 9150566947541339553850) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820701) (lf 6125012669280108625942) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 15503794375) (lf 936830094205911060) (lf 15503794375) (lf 15503794375)) (node (lf 129757943210210) (lf 7453376403172240179226) (lf 129757943210210) (lf 129757943210210)) (lf 3391835))) (node (node (node (lf 1597603) (lf 819740897712504843) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 119860189937736) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8560172030501967134728) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 8191246189211708604484) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 864793387331960843) (lf 647179) (lf 647179)) (node (lf 3691307031) (lf 1008900882047959084) (lf 3691307031) (lf 3691307031)) (node (lf 14832804037) (lf 6493929535256949604372) (lf 14832804037) (lf 14832804037)) (lf 210014640652382)) (node (node (lf 18143619768329) (lf 917528) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 8265096213702441074752) (lf 13624729795) (lf 13624729795)) (node (lf 6510338079) (lf 936831191234150422) (lf 6510338079) (lf 6510338079)) (lf 3227943)) (node (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 12101532530700077023300) (lf 5534689829625983565832) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108608643239) (lf 8781442900588476366880) (lf 128108608643239) (lf 128108608643239)) (lf 3408231))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 6272559594774731063308) (lf 14966972615) (lf 14966972615)) (lf 13577312605488510992464)) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 8265042165009354391606) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568218308758) (lf 6493974571253223391252) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211529)) (node (node (lf 120409073901723) (lf 112157702848536) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111478853827) (lf 8265096218100487585864) (lf 117111478853827) (lf 117111478853827)) (node (lf 17248821471) (lf 999900282413105174) (lf 17248821471) (lf 17248821471)) (lf 3350935)) (node (node (lf 123708011454621) (lf 8412724189696705167388) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595131529) (lf 6124994647185017716744) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243941) (lf 8560226086891635212320) (lf 62129454243941) (lf 62129454243941)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 15301640203) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 7674521151578461880332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 958549)) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 1026920778115612726) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 891813891221798932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195157)) (node (node (lf 85837127663780156267462668) (lf 10469900316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 9150593979034708475980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 720660605190799386) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 7305631303900850290696) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093924) (lf 891813892429758502) (lf 136355080093924) (lf 136355080093924)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 109960223064088) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 8191147077034557440008) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 909834889216999492) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 864791193073483830) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 8265042159511796252716) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 8560081960708442816524) (lf 14698569923) (lf 14698569923)) (lf 16712016057)) (node (node (lf 954848892909928580) (lf 1116978477548142616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441873568) (lf 7527172407557188288576) (lf 140750441873568) (lf 140750441873568)) (node (lf 14832853197) (lf 7453178242589612261398) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 253979) (lf 7527109337371195686940) (lf 253979) (lf 253979)) (node (lf 8486430125394151096454) (lf 1044949470611832912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 936836688792289312) (lf 1892455) (lf 1892455)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 1008892087498440732) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 13422690376) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8560181037701221892104) (lf 6375989323) (lf 6375989323)) (node (lf 7449927727) (lf 8560289157077627813956) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302667) (lf 102262098051083) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 1116987273641852972) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 7674521155976508391444) (lf 1827027) (lf 1827027)) (lf 141303889002688)) (node (node (lf 1261025489527685128) (lf 1008900880973791256) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8338874188302428700867) (lf 981890279399964736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 7305658333195195957270) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 35736342732825) (lf 900805694897848348) (lf 35736342732825) (lf 35736342732825)) (node (lf 128106595147973) (lf 6124985639985762959368) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526567) (lf 936849888300892192) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 1105927) (lf 13422362635) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 5435957257) (lf 954875280517398604) (lf 5435957257) (lf 5435957257)) (node (lf 4094124059) (lf 9150485880549023481910) (lf 4094124059) (lf 4094124059)) (node (lf 1843401) (lf 7674566191972782178324) (lf 1843401) (lf 1843401)) (lf 3326217)) (node (node (lf 8043618172539944263818) (lf 125351842578456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182403) (lf 981894677446475848) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305041) (lf 8191237156723686408214) (lf 15101305041) (lf 15101305041)) (lf 3522881)) (node (node (lf 123158188531870) (lf 100067101294636) (lf 123158188531870) (lf 123158188531870)) (node (lf 15638012041) (lf 7305586267904576503816) (lf 15638012041) (lf 15638012041)) (node (lf 62129454243913) (lf 891803990382395428) (lf 62129454243913) (lf 62129454243913)) (lf 3539321))) (node (node (node (lf 109960357789828) (lf 15436177510) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672337) (lf 8264961094718503436332) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 6125012663782550487052) (lf 123709085556937) (lf 123709085556937)) (lf 8121147447)) (node (node (lf 12013723795) (lf 1117012563415990362) (lf 12013723795) (lf 12013723795)) (node (lf 532527) (lf 8412580091001303466042) (lf 532527) (lf 532527)) (node (lf 999920078253801626) (lf 8191237155624174780436) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227927)) (node (node (lf 86322065875085) (lf 7084324429206577840156) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1026937270790029396) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 7674566195271317061658) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 1315106069256880132) (lf 116560447045686) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921869) (lf 8560009900915381501960) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080077512) (lf 8560172046994641551398) (lf 136355080077512) (lf 136355080077512)) (lf 85770966892555))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 12214730806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 828753600028393480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906660523) (lf 8560081977201117233194) (lf 15906660523) (lf 15906660523))) (node (node (lf 221195) (lf 16643981319) (lf 221195) (lf 221195)) (node (lf 105564995961004) (lf 7822257251347178405932) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 6125039685380314759180) (lf 123159329734856) (lf 123159329734856)) (lf 2023655)) (node (node (lf 1220629) (lf 1035953267681312868) (lf 1220629) (lf 1220629)) (node (lf 11732417493144888000542) (lf 8043735281518988918842) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 6241869909) (lf 8560181044298291658772) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 720662262378037388) (lf 8264916049926136627228) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736542807803314182) (lf 1035953266137808996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162274341) (lf 6494019610548032061466) (lf 59930162274341) (lf 59930162274341)) (lf 3342673))) (node (node (node (lf 1335431) (lf 123151744958475) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 123158187999296) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 936849886690279432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 999907981276201030) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907278172292) (lf 918834384642424843) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1507506) (lf 8412634126500250615852) (lf 1507506) (lf 1507506)) (node (lf 12544308438262509879316) (lf 7305793435686459179020) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711431637323710524)) (node (node (lf 10256524826167014998022) (lf 13422362648) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 900825486107148352) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 7305631311597431685142) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 10805829787) (lf 837755300114546716) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 6124949611188743929864) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 125358016593996) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 8560226073697495678984) (lf 14027448523) (lf 14027448523)) (lf 62129856913489)) (node (node (lf 1695879) (lf 981890277923356683) (lf 1695879) (lf 1695879)) (node (lf 1107986675685277862) (lf 7527136373262611120182) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826967) (lf 6272586620770541846548) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 85232590831888008332066826) (lf 981886979388424216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 7822338331533634011208) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348688) (lf 7231916392896497319958) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801)) (node (node (lf 53330676293657) (lf 9150503880653881835548) (lf 53330676293657) (lf 53330676293657)) (node (lf 15638012103) (lf 7453151213295266594824) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 8560172043696106668064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457393))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 8781316788803793485836) (lf 62128917192781) (lf 62128917192781)) (lf 2023603)) (node (node (lf 1543675923) (lf 1026932874555457612) (lf 1543675923) (lf 1543675923)) (node (lf 102816283967642) (lf 918834387058524214) (lf 102816283967642) (lf 102816283967642)) (node (lf 136354475966664) (lf 936830091722522644) (lf 136354475966664) (lf 136354475966664)) (lf 3293453)) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 1035937872975020104) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 8560181045397803286550) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162439)) (node (node (lf 2886000675) (lf 116559775957036) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 7305604282303086018568) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642313) (lf 936856480001851428) (lf 66528037642313) (lf 66528037642313)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 85770966892568) (lf 548875) (lf 548875)) (node (lf 100617059360931) (lf 112162668904506) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 8191102041038283653128) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 7305793455477668479024) (lf 15235375275) (lf 15235375275))) (node (node (lf 1269899) (lf 819749693805658123) (lf 1269899) (lf 1269899)) (node (lf 12886352044) (lf 7822284272944942678060) (lf 12886352044) (lf 12886352044)) (node (lf 5704933395) (lf 7453205258689818394636) (lf 5704933395) (lf 5704933395)) (lf 1693419988264583272)) (node (node (lf 10182981044251920580612) (lf 1117019160485757030) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187618913386528) (lf 954865383100809274) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321741) (lf 8560226080294565445652) (lf 6510321741) (lf 6510321741)) (lf 3277083)) (node (node (lf 990879889489035404) (lf 6863008536317934354460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490512067) (lf 666607519493423112) (lf 13490512067) (lf 13490512067)) (node (lf 130307766132963) (lf 936849887898239002) (lf 130307766132963) (lf 130307766132963)) (lf 3473749))) (node (node (node (lf 1597579) (lf 136348502523928) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 136352327729216) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 7305793433487435923464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 1044949475108126800) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 981884780365135883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 8560226075896518934540) (lf 14295916741) (lf 14295916741)) (lf 17181802716)) (node (node (lf 819742003734659206) (lf 15033171992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8781370837496880168982) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 14966579355) (lf 8043645193033766928412) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 7453115184498247565320) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118569510) (lf 7231916398394055458848) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 12482723851) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 119860995244116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 5903624713299868942348) (lf 13893198023) (lf 13893198023)) (lf 62129722695729)) (node (node (lf 927837191354269830) (lf 918844284206678088) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1107986125593821334) (lf 7527172402059630149686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967005383) (lf 720657306655916052) (lf 14967005383) (lf 14967005383)) (lf 3482023)) (node (node (lf 102814874558611) (lf 1026926274868150296) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 8486421118188385828936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 882806692101259286) (lf 15101321437) (lf 15101321437)) (lf 3244351)) (node (node (lf 87046201075363972919820304) (lf 954848890426392604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107132035269) (lf 8781316786604770230280) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 7674755349754201849888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 15033171979) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040468655) (lf 15301738596) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 7231799293808627335180) (lf 62128917192721) (lf 62128917192721)) (lf 135255098540210)) (node (node (lf 3422740499) (lf 1026937272333533268) (lf 3422740499) (lf 3422740499)) (node (lf 4094124061) (lf 981884781841825846) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 8191102047635353419796) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260687)) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 8412670172889455689804) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024067) (lf 8560226081394077073430) (lf 6913024067) (lf 6913024067)) (lf 3293511)) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 6493974564656153624584) (lf 13758980291) (lf 13758980291)) (node (lf 128108608659657) (lf 999913472794427428) (lf 128108608659657) (lf 128108608659657)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 125356808634426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 7231916385199915925512) (lf 121510062301381) (lf 121510062301381)) (node (lf 129757540335786) (lf 8560181059691454447664) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 42334217805837) (lf 94565516541959) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 864785693971841068) (lf 1466531) (lf 1466531)) (node (lf 1794259) (lf 8560054939110678544396) (lf 1794259) (lf 1794259)) (lf 16712130745)) (node (node (lf 10537312389) (lf 918820090991050776) (lf 10537312389) (lf 10537312389)) (node (lf 141300197630113) (lf 8412724206189379584058) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241755165) (lf 6272586621870053474326) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 270367) (lf 8486322014807327686684) (lf 270367) (lf 270367)) (node (lf 13893165251) (lf 936836691275677728) (lf 13893165251) (lf 13893165251)) (node (lf 127558718603460) (lf 747685501624156192) (lf 127558718603460) (lf 127558718603460)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 837755296490422283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 123158724870216) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8781532959386884407304) (lf 6376005711) (lf 6376005711)) (node (lf 7584211047) (lf 8560181070686570725444) (lf 7584211047) (lf 7584211047))) (node (node (lf 647199) (lf 918836583665713163) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 9150593961442522431532) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 828744804740546580) (lf 14295802005) (lf 14295802005)) (lf 17249018081)) (node (node (lf 18143619751945) (lf 16643981336) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 954868681635692608) (lf 14161600707) (lf 14161600707)) (node (lf 6376087631) (lf 6494001593950499291158) (lf 6376087631) (lf 6376087631)) (lf 3260711)) (node (node (lf 35736342749213) (lf 7527172387765978988572) (lf 35736342749213) (lf 35736342749213)) (node (lf 12101532530700077006856) (lf 5682263782215928414216) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407277777095) (lf 882806692772347936) (lf 131407277777095) (lf 131407277777095)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 14227996756) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (lf 13577312605488510992432)) (node (node (lf 5435957261) (lf 1026930675263766600) (lf 5435957261) (lf 5435957261)) (node (lf 16711688377) (lf 8412616117599299239990) (lf 16711688377) (lf 16711688377)) (node (lf 1843413) (lf 828750302298767380) (lf 1843413) (lf 1843413)) (lf 3227913)) (node (node (lf 120409073868947) (lf 1026943867054456856) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571876035) (lf 8412670170690432434248) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321377) (lf 7305793441184017317910) (lf 15101321377) (lf 15101321377)) (lf 3440961)) (node (node (lf 105563922088092) (lf 1008892085954936860) (lf 105563922088092) (lf 105563922088092)) (node (lf 15638077641) (lf 6493929528659879837704) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 8781587015776552484896) (lf 66527500755045) (lf 66527500755045)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 15301959780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 16643981424) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 8559964867118130970636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023543)) (node (node (lf 12013707411) (lf 1008926169741606923) (lf 12013707411) (lf 12013707411)) (node (lf 4362559543) (lf 7527136375461634375738) (lf 4362559543) (lf 4362559543)) (node (lf 122610245001371) (lf 936849887495585812) (lf 122610245001371) (lf 122610245001371)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670170696942895236) (lf 1026932872743518284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 6125039693076896153626) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 1017911383730471075) (lf 105565330604086) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8043708269824413548682) (lf 7453205256490795139080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108541542600) (lf 7305793449980110340134) (lf 128108541542600) (lf 128108541542600)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 112159246352408) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 109964048269376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 8560081958509419560968) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 936856486981271620) (lf 7584194637) (lf 7584194637))) (node (node (lf 95118293049477) (lf 864791188308672523) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 8412616112101741101100) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 882806691430170636) (lf 14698569875) (lf 14698569875)) (lf 1153058410315186360)) (node (node (lf 1237015) (lf 11543085080) (lf 1237015) (lf 1237015)) (node (lf 140750441808032) (lf 7822320312737077985344) (lf 140750441808032) (lf 140750441808032)) (node (lf 14832853149) (lf 7674539171474529533974) (lf 14832853149) (lf 14832853149)) (lf 3178785)) (node (node (lf 6375596059) (lf 7822257242551085383708) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 5460866824533992112136) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 1044923081459793952) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 1035913685262712860) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 136352864600136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 8781541966586139164680) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 8191291226307494019142) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 900825487650652224) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 8191029990041315360788) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 1261025489527668744) (lf 1026915279751708696) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 7674593214670058078230) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 53328528777241) (lf 7822338307344378200092) (lf 53328528777241) (lf 53328528777241)) (node (lf 110514274869385) (lf 6493920521460625080328) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 999900283084193824) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 7453151215494289850380) (lf 53331750412361) (lf 53331750412361)) (lf 811091)) (node (node (lf 3288604689) (lf 981896878281670732) (lf 3288604689) (lf 3288604689)) (node (lf 3959775259) (lf 7822338321638029361206) (lf 3959775259) (lf 3959775259)) (node (lf 2040033) (lf 8191075026037589147668) (lf 2040033) (lf 2040033)) (lf 3178765)) (node (node (lf 8043618171440365453450) (lf 94568469331996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840344261) (lf 1008916275210747976) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304993) (lf 8560172038198548529174) (lf 15101304993) (lf 15101304993)) (lf 3547567)) (node (node (lf 123158188531868) (lf 102266124582956) (lf 123158188531868) (lf 123158188531868)) (node (lf 8560226109437932765320) (lf 7674521149379438624776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 1044928579017981988) (lf 66527500755017) (lf 66527500755017)) (lf 3187075))) (node (node (node (lf 13422895238) (lf 917511) (lf 13422895238) (lf 13422895238)) (node (lf 11215908654132681342992) (lf 819749697698054188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322191048) (lf 6272586616372495335436) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974951)) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 532511) (lf 7822338323837052616762) (lf 532511) (lf 532511)) (node (lf 990912328639266970) (lf 8560172037099036901396) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277079)) (node (node (lf 121506572230805) (lf 7379472334386467536924) (lf 121506572230805) (lf 121506572230805)) (node (lf 56629748359235) (lf 9150611997831264501844) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859779) (lf 765696601867190298) (lf 1859779) (lf 1859779)) (lf 3391821)) (node (node (lf 10773348923200854310916) (lf 119858981978166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 8781370829800298774536) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960227) (lf 7453376409769309945894) (lf 16040960227) (lf 16040960227)) (lf 1105931))))) (node (node (node (node (node (lf 548869) (lf 126452897726475) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 136351656640566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 7231871349203642138632) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906463915) (lf 7305793452179133595690) (lf 15906463915) (lf 15906463915))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 11879694508) (lf 8043618180232095678508) (lf 11879694508) (lf 11879694508)) (node (lf 1728595) (lf 6272613637970259607564) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 1117018060974129252) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 8265096210403906191418) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 7674755343157132083220) (lf 6241869901) (lf 6241869901)) (lf 3162395)) (node (node (lf 990879889489084564) (lf 8412490002516081475612) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106405347334) (lf 9150621013826612281444) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280644) (lf 828759098794573850) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375445))) (node (node (node (lf 1597575) (lf 125353386082328) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 125357211287616) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 999900281473581064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 1044943977549987910) (lf 1941733) (lf 1941733))) (node (node (lf 918820095354028164) (lf 918834388870463542) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12349489300) (lf 918828889500385324) (lf 12349489300) (lf 12349489300)) (node (lf 12544308434414017740820) (lf 7674728317161321299980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2105581)) (node (node (lf 10256632915856673923078) (lf 13690830872) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5570617411) (lf 9150485886046581620800) (lf 5570617411) (lf 5570617411)) (node (lf 14832803997) (lf 7674566193072293806102) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 10805829783) (lf 7379562406379015110684) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 6493884492663606050824) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 7674593220167616217120) (lf 65427854647335) (lf 65427854647335)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 126457528238156) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 8781587002582412951560) (lf 14027448519) (lf 14027448519)) (lf 62129856913457)) (node (node (lf 1433759) (lf 1008911878707740736) (lf 1433759) (lf 1433759)) (node (lf 1107986675685277846) (lf 7822284278442500816950) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023623) (lf 7305604288900155785236) (lf 2023623) (lf 2023623)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 1026922976333217816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 8043699260418551283784) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348640) (lf 7305703369191469744150) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211569)) (node (node (lf 53330676293649) (lf 8265096193911231774748) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512009) (lf 7674512142180183867400) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266394278) (lf 7674737335355692335136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3482023))) (node (node (node (lf 1237127) (lf 14630871130) (lf 1237127) (lf 1237127)) (node (lf 909359) (lf 15033303136) (lf 909359) (lf 909359)) (node (lf 62128917192777) (lf 5682272791614206427148) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 1812111379) (lf 112159246647372) (lf 1812111379) (lf 1812111379)) (node (lf 102816283967642) (lf 8265096208204882935862) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 999880487445233684) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 33537319477275) (lf 112160655638556) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377247941) (lf 9150620998433449492552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7674755344256643710998) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 3422871587) (lf 119858310889516) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 7674539163777948139528) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807751488355205487820872) (lf 1044942872669356068) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 1105944) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 116560715481146) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 8560036922513145774088) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857723248842) (lf 7674728336952530599984) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1400971) (lf 837764092583575563) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 8043645201829859950636) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 7674566187574735667212) (lf 1745107) (lf 1745107)) (lf 1693419988264583272)) (node (node (lf 10182981046450943836164) (lf 136348502524016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288670369) (lf 8412697184591615311930) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321693) (lf 8560289130689348747284) (lf 6510321693) (lf 6510321693)) (lf 3293467)) (node (node (lf 1302559) (lf 7084369465202851627036) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 936823497136144392) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132933) (lf 7305793443383040573466) (lf 130307766132933) (lf 130307766132933)) (lf 3490133))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 112163608428616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1071971072872398928) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 3691405351) (lf 8265123224305089069100) (lf 3691405351) (lf 3691405351)) (node (lf 14295916693) (lf 5682272796012252938260) (lf 14295916693) (lf 14295916693)) (lf 974943)) (node (node (lf 18143619768341) (lf 15301640216) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 747680004066017302) (lf 53332690034767) (lf 53332690034767)) (lf 3162407)) (node (node (lf 14966579351) (lf 8265006121918684200988) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 7674476113383164837896) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 7674638256163890004000) (lf 131407277777123) (lf 131407277777123)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 12483387450) (lf 10000343173) (lf 10000343173)) (node (lf 129753983303820) (lf 123159530176596) (lf 129753983303820) (lf 129753983303820)) (node (lf 14966972619) (lf 666609713080860684) (lf 14966972619) (lf 14966972619)) (lf 62129722499121)) (node (node (lf 1140957193) (lf 918844284475113544) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 7822320307239519846454) (lf 12953526455) (lf 12953526455)) (node (lf 16577716423) (lf 6125039689778361270292) (lf 16577716423) (lf 16577716423)) (lf 3514795)) (node (node (lf 120407060603027) (lf 1116998268757737496) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 918844282663174216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 891813891356016662) (lf 123710025212113) (lf 123710025212113)) (lf 3277119)) (node (node (lf 87046201075363972919787536) (lf 981870488190664732) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638012101) (lf 5903633718300100444168) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 8560199065293870940192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 15033524320) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 7305586270103599759372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 991349)) (node (node (lf 5570224147) (lf 1035944471588290644) (lf 5570224147) (lf 5570224147)) (node (lf 4362575917) (lf 8412724203990356328502) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625000986) (lf 7453277320681902964756) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 125354795368476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167502018) (lf 8412724216084984234060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 8781587010278994346006) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 15235080355) (lf 11543642156) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 828750301493461000) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899593) (lf 1044949469739221028) (lf 136904835899593) (lf 136904835899593)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 102263641554968) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 126456320278586) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 7305703361494888349704) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857051963562) (lf 8560226095687728234544) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 80999653353768227677749252) (lf 837769595309211702) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 7231916387398939181068) (lf 1728707) (lf 1728707)) (lf 17249018089)) (node (node (lf 14295474325) (lf 1026906483658555416) (lf 14295474325) (lf 14295474325)) (node (lf 106115221553312) (lf 1008908578629353530) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305051) (lf 7231817313704694988822) (lf 15101305051) (lf 15101305051)) (lf 3473693)) (node (node (lf 6375612447) (lf 819740901605031964) (lf 6375612447) (lf 6375612447)) (node (lf 15503777987) (lf 1044931878425788464) (lf 15503777987) (lf 15503777987)) (node (lf 129757741859012) (lf 882793492458536992) (lf 129757741859012) (lf 129757741859012)) (lf 3473755))) (node (node (node (lf 1089541) (lf 864776894657298443) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 125357748158536) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 7674737322161552801800) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 8191291225207982391364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 981886979388424203) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 1026915280557473836) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 7231799298206673846292) (lf 121510330671253) (lf 121510330671253)) (lf 17249018049)) (node (node (lf 1261025489527685140) (lf 864785690750451736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235342531) (lf 8265123235300205346880) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 828753600967917590) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309863)) (node (node (lf 35736342749209) (lf 7822320292945868685340) (lf 35736342749209) (lf 35736342749209)) (node (lf 114912455614661) (lf 5903624711100845686792) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777063) (lf 891813892027105312) (lf 131407277777063) (lf 131407277777063)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 13422362631) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (lf 13577312604388730732592)) (node (node (lf 2214731785) (lf 1035937874518523976) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 8486403093894271664182) (lf 136352328261814) (lf 136352328261814)) (node (lf 1745097) (lf 7231844334202947633172) (lf 1745097) (lf 1745097)) (lf 3260681)) (node (node (lf 6862900449933387776138) (lf 123152819290136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 8486457146985404858440) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490641) (lf 7453367393773962166294) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 123156108132508) (lf 9150593952646429409308) (lf 123156108132508) (lf 123156108132508)) (node (lf 14027399305) (lf 828744803935240200) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 8560289137286418513952) (lf 57731273498697) (lf 57731273498697)) (lf 3473785))) (node (node (node (lf 9195012228) (lf 15436144742) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446959) (lf 7084369473998944649260) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858317001) (lf 8781325796003048243212) (lf 114912858317001) (lf 114912858317001)) (lf 991351)) (node (node (lf 14161191059) (lf 1035947770123173978) (lf 14161191059) (lf 14161191059)) (node (lf 532539) (lf 7822284280641524072506) (lf 532539) (lf 532539)) (node (lf 999920078253867210) (lf 7305793440084505690132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162391)) (node (node (lf 88521223397525) (lf 6715389547731715719196) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 6272613645666841002010) (lf 1892579) (lf 1892579)) (lf 3244363)) (node (node (lf 1315075282931302404) (lf 109963377180726) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1679437) (lf 7674566185375712411656) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 7674728331454972461094) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 116557292929048) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 112163071557696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 8781442887394336833544) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 999906881764573252) (lf 7584194605) (lf 7584194605))) (node (node (lf 112710479093893) (lf 900819990092513334) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 900814490990870572) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 891813890684928012) (lf 1744981) (lf 1744981)) (lf 893021)) (node (node (lf 30238247673875) (lf 12214255640) (lf 30238247673875) (lf 30238247673875)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 6125039690877872898070) (lf 15101305045) (lf 15101305045)) (lf 3211553)) (node (node (lf 253975) (lf 8043618171436002656284) (lf 253975) (lf 253975)) (node (lf 44535120453701) (lf 5534653800828964536328) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 6494001599448057430048) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 85770967580700) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 116561923440716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 7674755336560062316552) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 8560226107782356140102) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 918839886160166976) (lf 1695883) (lf 1695883)) (node (lf 135802102669463) (lf 7822257256844736544822) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728663) (lf 8559964871516177481748) (lf 1728663) (lf 1728663)) (lf 3187075)) (node (node (lf 1269787) (lf 1035922479140667416) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 1008911877164236864) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926708908190) (lf 8191102048734865047574) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331)) (node (node (lf 53330676293661) (lf 8265060165114212745244) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399367) (lf 828743704423596040) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941351) (lf 7305793446681575456800) (lf 135805726941351) (lf 135805726941351)) (lf 3342703))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 385067) (lf 14630649946) (lf 385067) (lf 385067)) (node (lf 62127843434569) (lf 7674512144379207122956) (lf 62127843434569) (lf 62127843434569)) (lf 13651122103079349665842)) (node (node (lf 5436088337) (lf 1008918475777507404) (lf 5436088337) (lf 5436088337)) (node (lf 12550815914) (lf 8043699250522946633782) (lf 12550815914) (lf 12550815914)) (node (lf 2040009) (lf 8560009907512451268628) (lf 2040009) (lf 2040009)) (lf 3195149)) (node (node (lf 8043618172539877081226) (lf 100066027552796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 112713432342661) (lf 8486529204579442917448) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821457) (lf 7453376400973216923670) (lf 17248821457) (lf 17248821457)) (lf 3178821)) (node (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8191029983444245594120) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 882802288551657508) (lf 66528037642341) (lf 66528037642341)) (lf 3219847))) (node (node (node (lf 13422895236) (lf 1106032) (lf 13422895236) (lf 13422895236)) (node (lf 11216124826914795126800) (lf 9150404810258172526636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912791199944) (lf 6493947545257412608012) (lf 114912791199944) (lf 114912791199944)) (lf 16712130791)) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 483383) (lf 8043699252721969889338) (lf 483383) (lf 483383)) (node (lf 999919527894007962) (lf 7453376399873705295892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293463)) (node (node (lf 88521223348365) (lf 7527046286976412385308) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151028807) (lf 1117009263874408532) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 792718200034066458) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 936823494652755976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960203) (lf 7674737338654227218470) (lf 16040960203) (lf 16040960203)) (lf 100064618266635))))))
set_option maxRecDepth 524288 in
private def p27844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd2056c08b015902a604580a89c9f01a4727421180d2084210cc069043108560348214842701a4109421780d2085a117c08f045d39560478e54873701ac1cd412d80ce04b203ec06500f9029e04580a6814b022c05240ab811602aa0acc08d02b1055e046815682bb02340ae407980a201e2720c0691c811cee39d821e9edf18b435641c9839201c2078c1a700ce03c27b6c57d00693dae20c847e9dcf03647734f658116029c05281d71eca0752728c6b91ca13da603381a702593d9e12c80dd061609f27b2c6b91ca51bee042819b05ba03ac030826303ca0acc37d4f638aba3d862b186ac9ebf06a42aa81d68df7088439f87cd0df604a227fc49509fd3c5629f8eb1892a13f2564c62b04991d463cf87508e67098c030819b1e2a3ac439987cd0e992b0656082f715913aee0cf8eba8ef71d4c3bd47078fba1c1a7aec0e5025e048a7adc08d035a3d5a373c2cd05ad02e605c86490dce1f743a282808ddb1bb405c43c9809a39ca03dc3c900f53d6622380cc9eaf11240664077804a007403b472f8e5e026a4c6c98d05f2266203fc05100fd3d56136828a8deb1eec37a4f5393be0bdc4ee4f51810e3baa7a7c7650da13d3602e80890d963cc27a5c3f708fd3d2619283e49e8f0c3c0ed4ecb9d9602e27a2c25d1d613d0e3b387758fbe1dd27a0c08f04d20332766c05d01721b9c3ee86d100ea0014759476981723b3409246eb81721b9c37587dd0f9a1b443b48381000e01d279fc06904d6033279bc19b010a3cda79ec0cb050d3cee3f886b29e730acc75d4f3781d63cd61598eea9e67036421c8f1e9e6310c402e8325074e0e0a797c0d9087e168478f4f2b9e5602e2796c78108e13cae37586d500e93ca606483bf1e4f158424146f18de202e2792c4b509c93c8e02e813302493c8606382869e3f0ea4361c05d0d853c7636583869e370d642cb4f0382663c0a78cc6e701713ace75982048e6f045c25c46e58dca1cda78bc2f713e53c4602e8f109e2b0b741824f138daa1d22788c03d00e13c3e09980d704ae3aea786c30b05013c2e2a184749db30c1c1454ebb80ba3b643cf87370406003c0028eba9db3017436c86ff1db13b2e76582088e9f1eec3a74f09818e0a2a75ec01501723af436047418f3e1d023b1c7cd0ec51dbe3a9876e8e5f1cbc05c46e98dd202e2733c0b908de399c37347558eaa0c320e4ceed03913c1e36a86e0843b0b7410e4f05810e087277cc66f1df13c0e02e80d7032607240918ecf0e411b963cf86e49e0309ac14547558fa61d52363c6c70f093bfe13582108d1f1a3c35287d10fc61f8277ec39309a51a4633786908d9f1b3c3c74efb9d1e151a77cc6770d1d1e4e3f187928fa71f543e946ef8dde02e2743c66f0cee1a4634884890a0a1f4425287898fc61e2239dc73b1d0e09f277bc1d3063916262ea85889deb112c0664ef388ae14fa39ec21f01723af439e4ef18fba1cea777c7cd0e653bb639086d58f9a1b52773c0611dcd3bae02f80b91d9a04a2774c56103b53b5639e8ed504fd013e0278e6c9dcf00ec03846df8fbe1b7a756cead04fd3b963ef873c9d973b2c3994edd80c23b72763c19102ca02e404c872f8dce1f7436e46cb8ede1b1e05c86cb0de11afe39787370d7e1b1c368876d1d8d3b8e37580b88d8702e437386eb0d7e1b0c36887691d8f3b1c03a4ee18f9a1da276fc7370f3e1db276ec1e504093b6e19283889db301c400181229daf025c13e86df1dab1f7c3a34ed3812211140664ed19d9a02e2764cec901713b3e3e686fa9d9b1bec765c7cd0dd53b263768e7f02451d2e363874a9d8f001c1c14ea9811605fc75446f78fba1bda762c05f007a035c0998ec380e23aae05c8eab0da11c363dd870c9d6f3adc3974ec18332048a75fc7dd0e5d1c263ef87088ecb1f743b24ebd8fbe1ba20adc08d02b503c6078812c8dfb1bf43dd87349d77048c0388eb98dee3ade3ee86d08213042438f86f38fbe1bca75ac6c70e6d3ace39b80b90d8e1bba758c1e504053abe13e8ead81721d14755c7dd0dcd3aa602980a48feb1fd43e2c6550d9b1b343e2415f811a057a753c1ed03de19b2367c6cf0fb13a9628781bd0a8d3a8e33c85dd0d193a860a0816e9d3f0a441534e9d8a8a3a6e3c487e30f453a6633786909d2f146c35647cb8f96197a38ac7150f171f543c547918f221fbc38847058d9e1c1274ac7ef0f213a4e292862d06ce108a3f6c6290a360fbc21147c18d66194c3f687ef0f813a462a28e8f8fa61f543d24e8d803600c41b84e8b89a2133408145578666155a744c72f1d0f1f743a24e858192075a741c06b0d0a0e6a740c76b1cff1eec37e4e7d85260a9273dc0bf018a00d273cc69b09c939de22b80cc9ceb14842144e7380ca01da03cc06507a201e23cdc7dd0f3539c6290842c9cdf18c43564e6d80ca01ea1e9c06507a601ea735c30f051539a63b28e678fba1e02732c26d0c85155e048844d07e9153e2ab854f0d59398e22484829cb702441968e5a9cc3111c03583b706560e6a72fc1a90ab2112429f4e5d80ca111c1e1839a9cb7101c22283f49cb319ac1524e578a521ab272ac1eb045d1626337868f0b121f443d5c7e30f55394e3188e518a421ab2727c5c11c81393628184ee9c971f3c724c7ef0fd9391e3378e458cf61a42721c61f04f2195a720c1eb04de0862346c66f0d19) (q (ReplayFast.packedGroup 6 0x420e29084110d5942060d480cca0ff09a4143507d888e11fa5b2c5e30bbe2d9280fc5d90bba17545b048e3892a407a466c8d5119a0d1c47148d586920d0c46a507b87f60fe462c50798caa41de36687d69fb73f6c1c050758c2e18a41fa507388660e9c7f5cfeb070d41c62e08218a0df1b8c04c506d8f4e1f92835c55720d318a4308506781ca03ac625476980be1da2832c57920c71a1c336506184aa078c119821ea0bf11042ce8382a0bb032c109801d1cd9416e3248280a08711348215059997a130465c4ed183263b4409350578a1615143d187a50f121f4c25584a50742196c346505589aa136c1b85053848e02a2828c29905bd413e29480a30319399622b8e64a09b3924359504b933a0bc457b47f78f4e1fda824c6b70d59411e24a84f8a08b03cc0ab504386660e6a1bcd03f09550dbe1b7801f06f141063348596a07f1e3c3f2503d8d6a1ab281dc5310a06151a81cc3ef1f9540de3c487ab0b0e19742515035892212e2819c293055140c61b384b8a05f1df43d1502d86ce165a815c293205308a417250278bbe1a32812c6b903a60c6a811c51b07de13da810c51d203f054427c501d8aea00d2278c53109e1406e3c787d91d31406633b8e98a02f1e8c3d28789202b1f4c252865b1d31404e0e2854a8807119430e8402a02315d42b98034a00b143c802500f822e0aa211fc279047d40361148610a01708a416f50098452401e14982dea00b021404182f1200706fc0b850018f2a3ffe3e98e989ffb1ae43564ffb80c21db47708eb51dc6002c1024ff9811210f43d44ff78a52033404581889feb146c27e4ff380aa029a7f8c6df0ecd326606d80cf01b232627f7c32507523fb61c18feb9e9e01d260fc25904ce307a7f4c05f0f9a3a0409447cb8082017c0688fe90f961bdc36e4fe982da025a7f3c25906160c127f2c03f01b20ebc03a4fe38aee183a7f0c25906161bbc3a883049fbf148c0c64fdd807e0e8c1c18fdb9e9e01ca7ecc5170a42056400d80a6809b01340534fd781f23da229dc53b092a13da7eac1ab01f2055a7e9c63108553f46322859d0c790f4e02883d29f9f06ac09641c9861606540e44fcd833e0acc0914fcb892a145c29c84f69f9303cc0d2817702ad3f1e06a804507fe026a7c6c6271f19056e0ab815b020213da76ac23303c63b527e2c287019611fa7e1c55f0d593f061eb807c8e7f0acc110873f1f7f3b3c0944fbd807a01d27b6c57f1ed93eee29386ac866b0cdc19a866c9f731dbc1c04eb79d6e08127dbcf2f06e13ed6223839a9f670c443564fb183c23c4475b82029f173e2c1034faf85220a921ddc3bb07353eb617f82209f5718a430a4fa98c52395a7d3c5710b213e96136828683b315640ec4fa38a4a1ab27d0c2dd04be1c1c7788f9f001e08827cfc2dd0336050a7cec29905c93e6e08d80f505493e663218f978aee18527cac32107013e4e315824e8ea71d4c39c471f8396026436f871e9f233cbc1ba4f8f8c8e18f27c6c5710c293e2e76f83869f1315dc2e5410b8de6042a776ceed03953e1e00d8e729f0b0ffc04c4f838d360b5a7c0c44708f93dfe34d85fa9efb166c2fc4f7b80660dca796c7a91e59042608481ca9ef308c40544f778daa01d27bac5a11ee70c841c14f658c56092a7aec45501993b5612a8ed5043d3d6630d87b89e9b18a43564f498c5a395a79bc32b06e93cce3a0821e8e77021c11981e30e753cbe198832f0cd93c8e0ce87a89d8301c475c8ec09d8f095c069804304763b1a78cc7351e1f39fc0944f0d9dde080a785c69b0bf10b2e029817f1ec90b1634482c485870b0c33282ca9db7082476bcedf07053b2e07581288e77095439d4ec781063b5a397c0830e5d3ace0308eb29d8b018476547ef81a23b1a3f5c0891e651fa612b8f2e8fcf10e47a646bf80c61afa3f1c1931d890876043821c8fc310d478547df84b23c323eec0891e911f561318f368f9b10ec76d47cb83263d7203dc06b00f51f1e0358f588f7f064c79147bd83263c3a03ac05d00e901c602e807080e701740394143810a050a101c0610405026e041809a843f021c10f4145810a05120a3c085028d0e1603183848707018c1c140978106025a1f1c08907c50e0603183808713018c1c4438780c60e1a103c061040d082e030820a840b0184102420980c20822094c05f0251049602f8124824f017c093412380be048a1f0c08907c102660418098894f19cc25344ab8ce612aa254c6730951129633984a48443021c11043e581120f92251c6730945162e338858a8b0f19c42c347bb8faa1f2a381c7d50e051ee63f187e08efb1f8c3be47438fc61d0a389c7e30e251ca63e687288f531f7478c46bd8fba1af23b9c7dd0f711d763ee87728eb71d743ad471b8eba1c6a3d3c7a90f4d1e3e3d4878e8e331ea438c47b58f8e1ed23bfc7c70efd1dc63e387708f5b1f1c3d6465f8fde197a3d8c7ef0f611d4e3a987be8f431d4c3d047858ea61e123cfc79f0f791ede3cf87b68e5b1e7c396479d8f761e72391c7bb0e451b063ef86c08ec31f7c3b047278fbe1c9a352c7eb0d491f963f486a48fc31f8435247c98fce1a92364c7e50d49197e3e4865e802b1b2400a46c58d8a0052360c6c100291af635e80148393035c02e81c89ee30b740cd825f06093d160308f449d8303ac02f8ec09dff01a477f43f58122) (ReplayFast.packedGroup 6 0x1945e1839f178132d60338065196921c626c90f31d7a137c013801711a2441c1ba869b10b201944308871068e308275ec8d121e6441c34d8027002e137c1ba910b10b1047e090811f1d79442e0359109874e0eb470c51079fba21aa882d1011cad440e36887650701440601380170b1e0dd287cc68305a6361287ac62f0d5943ce34082d51b094386411906f88ce20aa7eec5ef10b2119c43f4f198d060b448714d8d86423f726b8cf1304fd234e099880e91a3203c26f88d111a532d665a8d71177e2f5e0338065025e2f5a6b8c067196a01945f74cb59ae204cc09a8cb49ae333540988d209aa33c64105483d9cae20f246acbdd025e2f1a468c0c5018214fc26c84c311aa35c434d869921ba0b5446888d78a363d32468c06b00d2009c00b83711aa236346e98dc71b82369c87a85a111a2235c86f88cc9b1b01ac033813321e6206a6a8c06b00ca2fdc6228c37185e0e8440d48d5818a030429f84e709b201ac0338027002e076c0eb86b702c2147435690dd05aa438467a817f02ee189c1ba90f91c4635446518d8d1c3a00e406780eb03320e8c0a288d10e1a235483750f980ca3092870c06700ca30940988d509a5304cc6de48d389be34a44694d71818a120c8704d2989be203c03280c50d3643e46948483188534a616a806b1a5204cc6eb8dc907522162694c06b00ce35c46b18d290752206a87fc1310266337287cc0c121f143f6033806505662f7a87dc86b038a214287cc2d503b5234e86e8e2a917b0be445e48af8a3a05440c3489b915e071444d481b91a6206c0e288bca1ef04cc09a8cbaa1eb37041d78dd2a1e735841d48d6ca1e3149c2948370a1df437c41350ed81860a2a875c51d0d5943a614c82cca1cf01ac03380651a9e308c0998db6a1cb18bc82082a4a1c701a403382910591438603380651aa230940998dbaa1bf01ac034856f0b9543760628482a1b70f6c03e50d98dae1dac1d38381000e01ca86bc60b0c1a17127f3c1951fcd435612b8eb2a1a71afc10250d18cce19ac0fa50cf85320b82866c26504093dde2378f770f051d8e3b18776a19739ec1cd50c988aa0e6a863cda5074e369a862c26f04860a1a861c41321830cb41fa50bf863e0c841fa8413185d42f675382109d9706647654339892e0ce433650bb84ba082a85cc19f02510f9e28d83e70a7505060a0863ca16f06247ef80f302bd42d6034821300560332859c7d10f56161a3c8c79102e142c633c868ca15f123c856c6890cd9429e31090a6a157148c2b250a7868a178c2c3509585e6425284bc3ef085534562b78d14a12b189404a87c90efe1012813c29702260aa280ac5030a6213b27fbc35506ca00d2056c05501593e5e048808f1f2d3e6608282aa9d6f09d432a4e458bea361635b869c9aff35fc4274d819d6e01d26bfc2ff109135f629086b91e9934562f6859099a3118c3294cc5998a31cc1fc8c6c998b0fec1fe8d58995f19ac1534c7fa0da151a63ec78f0945319e2948428959302fc05e8091011e1a9c7cc48dd8c86185a46dc7b910df1f4477c48318122023c7c64021a12e0b544458021109e210c4248867110602f40158211061e229c657867b0cde236c30c863110620bb443790a71a2223743dc88750fa2409a46ec5150a12237246dc08b011e093a453c08b011e18bc127486f91b60b7463348678116023c56440218042213a431c08b011a149c08b818a9073022c046886282831e7c37740bb999a0594627402185aa222c84b80211072229c418886f0282219c05d85190a2e429c0eb88da914f02f41188287114d319e045808d18cd23ae7ff86c8914f0b74475486f817a00ac108808f011a34546c082b3109120e616a888b004221bc11880bd050e3ac4048808f017e02f445388390c523e6241cc83902822372437cc7d10de23ae4758d7e98fb02f4118808b011e023463e8d7d04760a1c6c248eb8116023411b823318fd236e0478cc511b605940b58cd091b73314045808f18a6058c64348a790ce20c4045808f011a050404a8d7f18fe08cc63e486f84624252010c08b011a0084431c52303a60622010c0bd05d602fc05d80210116023446d88a70a523fdc0c58313020a045c356861910c621bc470c50b11c1236e175866f0c4a236c472c6c90fa64062470c66f0fca1b243c7901491b7022c04685010a2214340c5811711d5229e175866f0116023445388e11c8a1f4c47286c90a02142c0c5811711b52396048808f0c462392854c48909493446048808d0a323442853c0290032046a6bfc08b011e023463c8d7d046a35fa688c49109f932be045808f011a0924127830f0d560622633d0a7056632bc688816d18cd16be2d7866ca14f022c0468d75198605b463d50a58f921b3432947c58f8a1f226bbc7c90f5a161a662c08b011e023463e8d7702da33127f7c4391fdd428e05f80bd0122023c7cccf990c2523967c688e4a14319a4154509f8bbe220a84ec78f0fb2391a84dc53109dd3ac6048808d1d61426636784a4a12f00a405d812ca12b02f4143503fa07e128a347c66f0d1d424e13781eb0425048e75c8122a123015405441f394a228fc1a28a3083e307c40f9866ca11f021c12a86ee8d7b01840f086bc87770cac1dd4285861e0a12846c43d064a16941c4508b81d61da2844c08908761ea2843c26303463b8a842c1e103ed))) (q (q (ReplayFast.packedGroup 6 0x30ec0628483120230dc23188df0c5a169a5dfc5e512010a3e1478b8d816621aa147c28f00d601945e18d0300ce32e42aa832991a63362147c39d018a0a3c1d383a906523434687855109050ca6059886b073a0a3c1d183a7065116be062847e865301a4033805b004e005c26a83291a1633b465e8cfb0ac2157c82a910119ba43fc2038ce701ae3c443fc8fcb1a1200f40f086d311a20c9466580eb0d810ca626a8067004e005c29c8551197633e488083710aaa154c67288d119b6332406b90f701d63c4415aceb90f7d0a3e14784dd10350a3e0328bc9016601941ce84bb09860a3c26a854d0aa2154c6bc428f80ca2efc1ce890319e62f1c8888433074a0ad41948f7d100a0a3c47f43298182019406f80e1176e3d1c5de42b580ce01940cf8bb2851f01940f480691776019c5d98b8d00b60ac415a8bcd051e16ba0f4c06500d2098c5dd41e783d2079c32f42b59dc63b841c4801106520c9c77582b51d450ac62d282651dc63b841c4801106520c9c77582b505623a8e346865f0f9d35e65e38bc12222440435645cd8d9e1a32059c0650a8211a42e680b3178e33ce1ce90dc816715042e68469073a031403580650166120c61b4ca9874230ba059c4690b9a02cc1ce80c500ca120c5ff4703905a3a647518ef90cea20a42e885e321dd02ce2e68469016615243d28703027a203a059c5cd073a031424180b297cf15bc2c949058bba178c48247fb8046005c72b811a81df16943218c46816701942348c43073a206c7928c2f0642012c1d08c4501de02cc60c811f0b4f17ec2fc856f0b2d047e06185fb0c5e0a1a059c06700ca2f740c98069181607845c780dd016603b2077c065010602143fc8baf17ce06f40bd87fa81db095c02d86e90dde43543608eb50b4e168c07680ef0406197c08f87cf0d1a20b2059c06900ca302c12b806717ba0314060805b01660dfc21c8205187e1cc436080eb107e2f9a2e6c469073a206c0338cf30b9a3c946bc8ca907463f7486e88d31ab13f7640d8f251fb9329e06080691b8237dc67a81d7061e329a7eec0c50186030403484831b8237dc7358cf503ae329e0bf8e0f060e05847638ca69953031406180c100d601a47ee84831bfe371c7358cf503ae05fc709830702c23b1c6544fdd818a01ac033848311a635826bcc39d08d235e41d180c500d6120c6f44d798b9a0e7440d8f2508d203142418de48d97098c79c45cd88d20e7406286cb0b9a0ea442fc4831a191736234839d018a01ac42f45c98b9a19842e446cb88d20e74062806b0d96217e2418d008d9711a41ce881b0746437467c86cb10be17ea67ac0c103b5217e2e8881b06ce221c42f8ef90a1a3a42365c81b0d9533ce234839d018a33cc2418cf499e711a41ce881b00d6139425a8c8ba1ba320671183a31c391b2e443905710c111a61ce881b00d601943658469184644246408f2519e53206365806500d611a461180671a9e04c48374809901235e40b58c8a901305b40b18c8088d320241d686cb08ba11842348467073a206c035806720de3f748828f251aaa442e0998dbea20b0304035806900ce009c00b81d703b605dc0c0831320b21ab431483731aaa37d487dc7d51b1d4166356862d11cd3f768378809075a0ec4365839d10360304035806720b2422c0eb81db062643ec0988d651aaa13942568fdca1f71b2c404906f00ce416484580c103b60c4c0eb83b1073a206c0358bc11a06341425d84e51fbb3f7429390e78b1e1ab282cc13502664162845c06b00ce3494818c13119b13f760608027002e075c0ed8527062612e4768c6ad0c520dca5f1c72703f52ed62478525206123c633b86b2918f0fbc307483f89ea14fa404c06b0d9601940348c0900ce2f6c22e8469018220245f981d7033e0acc13187d517ca05e40bb8bab1786020c0728eea90130e7440d806b0d960194272806717b6119c870812f037a2f0c08b883e8e6f18c4051842c8d971174234846710360e941d3839f121e3be43e887cf0fb21e2472487a70e6e23c428584ab0946151c32d848b0d9604bc41546cb901201a4033806500b62f4c359819504c6169436583888e6f231c23383a508c2239c1ce90e1091e206c4878ef90fb21e9c752883f0a4a1cdc1b385fa918f206c23383a508c2239c1cf83a7073a03040328c29221a30cc7928bcb118e12cc870812f220e076c1898f4c918f0e744634ba18332422a468c0c10046395c0ac48c79036139245ec5190d59226e02d82b304c61ffc768487190762edc5ce8165176920ee41d8ba302d62f8a41dc16d02c62e8240dc0c100ca2344438889b0d36206c41d88bd03b6231c1d3839f184212d465a90e0918f1a6c87390e0917b0e740358065004e005c4638c23117a4422463c39d00ca009c00b83a7073e308445ecfdd06e920ee34d8065073a1a5c0608027002e231c0ed8823196a439c1d3839f17de30840dd84b506e2441441d481b9e32137c060887103b6226c34d806900ce206c44f8da10566348244dc87111a2203c26f8f19113622f406081db221643ec883511180d60194888489b8182076c44f889b2216441a888cbcb074a2f0a887c50b0a8d3fb600980051fd94436035806700ca2f841d28bdaa21701ac03383b1074e35940998dcaa20f01ac0328bfb074a2fca75ec3ad1aa92f060358bc1074e0eb467b4bc180d6) (ReplayFast.packedGroup 6 0x2e548638c8f1b5e068420980ed064a37320ffc3a7087e01ac034806700b6020c01c80cf01321b74371872303fe349c8638daf1b3610660d08bde83ff01a4033805b032e072c3d481331a7a095c6a441e981660ca41ce81e903fe148420c86c7075237b468646c787ee10fc034806500b62f1c5dd8bcb080e16845e287cd064a1d9c3ba83e2883302cc1948ce703d207fc21f833d00ca174434d86c7178e32e41da84190ac21dc45ce8bb70fae034477c890f179a2ee2363cce70d3602cc19481e903fe1b1c0d08521087e0e74034885f11ee2ecc20c841319d62e4c6788d0701120c940764bb380d2016c62f8c5118aa101c2b08c5d189a02240998c4291ef0e741fb85210d8e068434d885f11ee101c2b080cf007206841ce806900b617e42cd8bb3101e04cc6678bdf19992ece02d8cd319de338409987cd1e9e3c4247bc8f719e1217e08f8cc68d8f14841ce80671bda32ea0ffc1e901660ca421f8ce7073a01a403386c70752217c34d90dd197633ac5c981a11766317c20f84130842341c1928cc719e20224076c25701b20ea402d8c431dc601b477080ed0712003c0ff8eea97670e7486e869b07ee23dc678811f1766331e7d990ec976712cc73c48f7819e00e40348ceb00b62f7c672485f818a217a363c065018a120c5e341e981660ca421f8ce7073a01941d383a5179623dc1b381e90a8239e20f4c06519722ee41b381e900ce2ecc0d083f7073a016c663847301aa037c5ce8bb7083e39e42b1905888e71b1c2394cc788d62f3265cc08301122e742098bc4979b01940348bbb03c207a40338bb303423acc06280c300ca166c31a8643179923de19483a719ce0e940328bcb0d36240a194cce7073a02cc060806b00ca009c00b8e3d11ee34045e183b11a0a0ca42a0854308ce118466c81db1cf20c4c25990591da10ca6035806517860ec46828ea30d36019c65c81a1086a036c0348ce9073a016c1948e331dc61ca42fd858119c600f40f081fa865301ac0328bc300ce32e419484e700d601945e18ea300ce32e40d0843501b6016c66386f10f4214da67fc1e10405331e0358017010602240428c5b19fe331c0bc8413014d3a8e034806b04c633a2719c0c500d6020c0448c5b218633fa47bcce7073a009c00b84b506e238cc81c8ce7096a005c013839d06ea23b4059852d06e201ac14786991dba164c2e8833d00ce3a8c47c88fb11d219dc34687d10fae1e243da84a7090e1974269868511ee16a631a85a88d9f1b3c77c4edd80d6019c333866109a53a8e1ce8ce7004e005c25a8371051e1a6444384b50cee1a4443045cd903e20b441588210a0a12ac33b85e50b9938f61ce8cf30ab637b271dc6ad0d321392719cf250d320a3a6f6cb8d1f8537a62b090dc9af3009c00b8371051e158c34b84e499cf02cc296806b00ce0a94665c66b0cca134a621c0d904ae1ea43b486d1000601c260dc1e51d65303612e8edc971b03145c64c018a420dc23a3c7270e8d2f7e12b81e104761cbc04d837f0dc23bbc1024b8d882e11fa059cb8d073a02cc2ad87fb8abe16360628f4d08fd0a3e25a8dec816702cc5c6828f073a01a4033806500b6009c00b8ccb0b1a310c6068bdf073e10cc61884b506e223b43fd8c010d72158c0f090fd17f2064c06f90ed1836095c10187351dde39fc7718009025116361478b8d0166332c673839d0a9a154c2c6839f00ca009c00b8de91af230826f6c8ed0ff537a603286ad11da30cc6e8c69b1b93189c2fd48ed896a37aa2c6cccb016601941478b8d184a339c2c68c4491b30544867458d8d36154c2a6839d0d5a0a8c26184bb0b19233646688d9068a23b2673c39d00ca009c00b83a5074230bc62184b506e237ac2a987fa999702cc5c6828f073a01ac0328027002e30dc61c855319960eac6bc8c2c99970194059806b187212ec059806500d630ec5c68c39051e0e746654cdd8a0a42a2665c06500d6308c34d85530a9a130c35682a30b1b19b42c685fa81672e3414780b3199613541d183ad073a0314035806719ba15442b0855b0abe358c6e48133103e1ab41a3847f0c5a209a66ec06b00ce008c00b8e3d1ac2155408d8dc702c2035c099819319ce37a2665c28f171a02cc66e85510aaa154c6e8854d1996135406b839d00d6019c0118017023605843568deb1c3e0e9c6aa8ded1bc5387e06b80671ab237946f6c19319cd37ae013801706ea18b41b84dd1873a01ac01380171af233b2685cdbb074e36da676cdbf074e370266ec39d00d6009c00b8ced1a160e9c66e8d0f1af312d41ba8cfb06e1343e71b85611b8533762b1855f19b9342e0358027002e38cc6e484b506ea0dc42b18cfb8c5a1fea676cccb00d6019c011801701ae33b47198d63096a064c08d816119ce37aa676cccb073a0e9c1d48ced0ab6157c26a80c519f638ec70f869b0d5a342623f8d038c5a17ea67dc027002e0dd47b7837099db035c0338023002e38dc6b584b50326046c6f6816119cf3bb47884ccb873a01ac03380270046005c66584b506ea0dc408d862d1cae158c2af855319ba04cc6b183a71ad533766e883a71b91332e035806719960e9c7198d550aaa442a665cccb1c6e35642aa81331b81332e2a885611ab604cc6e14cc981ba03b265ec39d0bf12f26346904d0f9d2efe34490e892070e742fd48df80d60194481839d177e)) (q (ReplayFast.packedGroup 6 0x30c060806500b620ac44d8bf703420b2c5d78e6b1832034c3b783890b3603ba069c08304ae034c378458d83fe03b4036806b00ca308c6108bef073e158461241ff8dce03b403680b3073a01ac032819703fe308c610843f073e0c84612855b0b1a1fec20e8ba88ff7016c04180d104c61bc22c6c06500d6308c21f80c501861dbc1c4859b0b4a190c61541ff81da01b4059839d00d6019446681ff185a163461d88d3036614b43fd806500d62eac6168565186e1a9c35c83ff085a43b447388bf04a2305c13c889091a71a6c0d9852d083a159435385a6883b157c20e86ac8b1b019403583ab186e157c1ce858c883b031420e847e8b5f01ac03486850b9507fe03680ed016614b40d988cd03fe1a9c2b28629073a16ba466c023002e156c28f8523023620aa0ffc06d01da0194356855f0e6e07fc44dc06700ca2f641cf8bdc8e6f0e9465441ff816614b476e806d01da1ab42af84d50b2e1a64032889b073e1cdc5c781fe91370e7403285a718651cde1ce88cc83ff02cc2968edd00da03b437386ad0abe20ac011801709aa165c08d86b90d3210fc0cb80c50186019473881ff08461cdc0bd8289208e226c61790bf17fe30640f0804b1991226e1ce839f0bf630ca415c06517822f1a363c6a70d561b1c2b2448d873a019c0328bd9073e0e845ee848d17c11b9e076806d073a01ac034806518123014603839f0742302c607848d8ab6157c34d86c70d5903b637380ed091a1fbe2af855b0d59123667980ed8dce12341d783ad01da01b41ce806b1c461fbc71f47bd85661ef2405c13310073bb403847ef8d36169a3e6c68509a51b9e373848d075a01b41ce80c500d63204314847e8dcf12341d783ad01da0e7403580670dce359471f8de911a6372a373c39d1ba11b1e0628d088b9b08ec04d448d81da01b4059839d00d6019c70c8cf71aaa06842e68e3101b610d41d88e350d361b1c2468dbf0aba158c35687cd00d601a46fa811f1c1a095c3738f7d04091f3603580691bea07846f146e780d601a46fa825700b63bbc75a8ee3211e020c7038ca5048a3aa2246c06b1c6210d40338d5502661232363c06b1c6210d406d80671aaa1b1c67685430266208a363c06b00d237d40338d550182075c0bb90fa8b9b0e74062848300d601b407680671aaa15844698dbe851f179441541e98ade1642076c06d00d6019c1d183a7051e17340768c810d8e3532076c5cd07520e9c1d1806d03d233e40768e3883d317342af81e90a420ea41d1806d0dce1ab41d1806d075217342b0828f0266371434d81e9073a340a373c39d00ce357434d8d030d591b8e12b87ee8b9b0a3c1d383a300da0e7403386e30dce173409990dd1ab1173686e85cc8dc70e740358c8a851f07a41d483a7074602cc036839d018a01ac371828f1902120c21f848c8dcf437467c428f81660e7403683a3074e0ea40f486e3087e0314246848319f201b41d183a7075203141ce80b3087e07a4371848d090638e429686e7051d12360d0854109ba1354416881f1df21f443c484a7091a12243cdc1250a6e1e8438046e79dba01ac03480670d0a134c2e584af0d361b9c367882c8dc714b406280671a9a356465b8d5d0d3620b42418ef90abe1f443c486e309aa1b9e40f82a31dba1a1425384870cd91b8e2f884d519f51b1e09985611b6907a61d383a300da0e740f480c508fe33e20f4c0b30a5a07a41d383a3087e01b41ce806b00d2019c2d78e1d1ab237dc34d80ed09ca12bc2698689065217366538de48653035c099889a851f1a6c65e40ed874e0e8c03680671ab201a46fb8023002e150426a811b02c237940f080ed1b8204cc70f40ed81660e9c1d1806d00ce35640d08e1d0d3601a46fb8b99087e030c0bb817f1cd6364464c8e0f010a03b41be90d483d30ea41d383a300da0e74062847f1c7101b6059852d00d6019c1ce8027002e01b41b884ad09a6199409cc4b5055101b61ce8ce703d212d400b802706ea23b4059852d1dba164c34d8f2506520cf41478d7903fe01b481c846b0b9a04e4363446b80ce01940cb81a1179d04e609c81e9096a339c0118017004e0e741ba88ed016614b476e85930d363c9414781ff00da1ae408d85291bda35e4151832900d2019c23586e3018a030c03286430f361694373479b988e037c5fe46e380d2019460580df17d51b1e35c843f00b61b1c7718ee11d9e3bbc37185f88dcf243474388ee8dc701a403380650b360e2416b801100260ab4094820b17a51b1e35c82a321da0314061806900ce019460f864308d71a14373413981660ca421f81e9073a23b425a801719ce009c1ba852d1dba164c34d8f250ba20a3c35c90ed03fe01b481c8541067a0314061806b00ce019402d88f911d223ec77c87d10fae1f643c487710e0a129c1da8139090e11ac0d084d30a6e1a143ce8643183e1bb20ffc80b100219dc3489039100501b619483a719ce07a401184b5002e009c1ce837511da02cc2968edd0b261a6c792828f0d7243b408d85291bda15040b08581087e0cf4034806700b607fc06b81970d8e01b40998d3d1a9234cc12b81e11dc61ca40fd46c7832e17340e584e70e3a1e6c29b41ff81660ca41fb81e9096a008c00b8ce7023605841ce802706ea23b42968edd0b261a6c79285411af214a46f6828f0d7243b40ff83a7087e01ac03480671a4e) (ReplayFast.packedGroup 6 0x9422e806d00ce01ac6a7813101ca0e740848de91c46036c0378555048901be012845d00da019c0358d4f026203941ce81091bd2388c06d806f048b38940d0843500ce01ac6a780691be6016c161826305661ffc764406f80d600941ce81091bd2388c296846910d500961ce87fb00da1174084871f00d6019c6f4880f026201bc6b08d471a6209146378143004a05e40738d18848b019c0358069026234ec01d805b010608ec12281611ebe42146b18729086a421a122c23b10561b843949084804b019c03580691a76095c1ce8de91ac2016c00b814302f2009468c870f0e1a02140cd874b0dda117c218827f1abe08c420980a88287030400b81d503ae029c2ae84211ff90096033806b00d234ec12b80c50186016c012816102f23464042819b1f3e05140a18d4109ce0b64861822f1abe08c412284311d5e0c1c23548bf88420dca415c23b012d200e29380b28ff7117403681090ff6200c405c131101d20261568f82900f09e4177830c900701ac0338ebd1ac11fee1ce8de88fc71f8c1d683af1c7d1f8e71883b11c691c7e0618e6a88d73d8c67a41b5833e1b2a084c06d08ba0424082908b101d042623581b50212065422e806d026a01ac03480670e3e37fc6b08e13056b0ad4773471f88ba01b409a80d7007611cc4014109836a117406b806d007601ac03387e308e604246a78193101504263f1847308ba0ec41d6871f036a01b409a80d700760e743fd80e503260422239c54108e51fee0358067004e005c6aa8d650d3643c442f47e3836a11ac22e806d00d601a40338dff1ac20394876830705663c0a38fc1b508ba01b409a880c856b039415a41b588d61174036813501ae01ac03381b51ac2064c033806b1ac201a43658dfe836b01b40b6816108ba04d406b806b073a01a4033805b002e0eb41d8871f1a9e34ec6378d551aca029c052841f0d36104c118885f1abe351c131808908623b9c36886d90f521d2c0da827c8e3f008c0b080c100da11741d683b10e3e05640b6806b073a01a400b87fb1be6324c6fa8e010d36201c053885f082637c46fe80890862376c12c87e2900f009c00b851b100b12cc1b847fb88ba01b41318193026a035c79c471f82c6058409a80d700d601a4033805b002e20246c18d8b1a32363c0538193083e104c2108d93198e02242188d891dce095c755446b873a031423584828d8f3c1c773446b88d60e7420ec55b083911ae22e806d026a04147ef880d01820584011806b00da1174235880902b2145c0b68c9f073a3f0c5c68ca5075e32ac2a8869b0d8d11ae0b08017014e14841ce841c88bb01ac032806d073a019c6118bdb01ca11ac5f9812f03260494767872108ba1c7c61b855b100a03443fd48058ab61504032806b00ce2f6c0c9812f039605b43fdc41d17551c7e2a0806500d6019c5ed819301ca04bc0928ecf0e421c043d080c10046005c06f81cb02c205b40b18bab17ca029c05281591fb218c427386ad0aa630e421a853688bb0194035806717b601b4611846b17e6064c072812f024a3b3c390839d21ba30dc06f8473039605840b6845d175511ce2a1846888bb037c032806b00ce2f6c0c980e5025e049437f874b1cfe01a4604805b002e0294118845d182211cc120846708be305c40282570dd9117606f806500d6019c5ed819301ca04bc0928ecf0e421be4772806918120304011808704ba07943b48f0508ba0b640e5815702c62f92239c017014a08c4034806b00ca30241208c1704ae037413f409982da034404c446b80d601940338bdb01ca0e74239846b21ba30da235ccf500ca01ac0338bdb033e01a4604830f182e095c159846b01c21c7c77587d501062f940bc8baa8e3f117422f890088e701ac032856100ce2f6c2aa8c39034230dc21a856301ca11ac29180691812030c26a847317ca39ac60b80e10fa911ce032806b186e05840348c09073a030c02d817917561ab4041804101aa37ac6168f851cd61b7460b82570f5111ae034806b00ca30240338bdb0182008c7af81d503ae30e418785610342305c61b825701c20acc21a87d51dd62f943ff8bbf02ad0ac601380170a3e3002069c16d0e3d01b61ce80c501a6120c03641ff8b42095c06e8ffb0712003400990d483871394076c5250167123c25c406d81da01b403580650166308c610839f184902ce03680ed0b1a20ac06980b30a5a0e74035806900ce019402d869b03fe139423584af0dce134c34287fb038630f46168c09186e110c13280df0a86201447f88df0c6a23f41a28472838701b4076882b0b1a1a6c1ce80b30a5a01ac03380d309ca12bc26986850ff607fc373846b0ba201a4032843f1136070c1cf8543180e30d42d288fe838701a4032805b18162e3c62385a511fe20a4486880703860ac23fdc0c50186190a373c06b00ca18065f88bf7073e2fca2c6c06b00ca0b2c6168c37075630ea165c73718660e7c62241ff81da01b441580c101a6075c1ce81171cf1034e076806d0166030c060806b00ce019402d85410dce07fc2c688cd01a630b45f98bdb178615847b081a1186e0b2c21a8bab0106011406a83ff1cd6305c12b84730e5e192411a8c3d0c023042069c8cd073a01940698bf10ac23d8439b84dd1b9230ca069c06501a615841d08bfb0d36157c466839d01df1ab429686c681a70c841cf843f018a)))) (q (q (ReplayFast.packedGroup 6 0x540a1812f030a1b9c2ae85630d5a00940368143025e00542c6845f03ce0e746e4412582f2029a077cbf917e20e84077812483cf0e74032869b0596116c6f4812507422fc20c2c105073a0314060818509ca123c25c85270a4a075c23e86e68287005422f802500da0e740a181e7030a13920f3c105018201940118017091e12e429385250a32075c4068159014e20ea0c2c39d00ca1a6c86e82ca8287050c26e882c82870054147806d01ca009426a881f1df21f443c48143073e10cc090854100ca208429c8c3103421e6a0a1c28f1df21f5c3b887cf00da135440f866f0ff20394012806900ca016c1da832100920d0c2508347103a209c316867702861fbc605414383ce1b1473f8fcc821b121c251401580da202c22f810d0d36174400a833d076a1dc43eb8ef9110d048628284890945042e072882309ca152424f854b021601ba086c015073a117c012806d018a01a4032810d024204c4092814309b206141be8beb17ee1684486890506ce135423e437d873a01a40328de918160ca62d08876830b04c41ce80e500ca166c0c28329171a1ffc61f8439064a01a40328c0b07121dac0cf82b31e1d06160628065030a22442418bf6865304c41ce814309661ab20a1c065004e005c1ba83711bd60ca40a1856f0b5d0ca634c84e5030b157c2b18bf6828701a40328125028616846058de917d5050e4778107107904960328c451bd22fea090c12109b2117c0908695021a005419e806b00ce207c26e88231036142c29684d3090e128c3c487a30a9504863fc810d002a0e7419e806d01ca00940138017105a19bc090837506e213940a18e990fae1f3c3b8818521be20a41be837f0bba0ed401d819f0a8201a402d81250df21c043d086c1065237a420385511b52375c6e781e709d214da194c06b00d2019c7018dd303ce155424384d2830b20b41ce812109ca37ac158810d002a1a1441485dd0fde1ab42b18dd28243043400a806b00ce12cc25684d510461c0c3ec87a70a92152c296850f0a06134c40688210d12238c40a82ff102d043600a833d00da0394082839d025e064c0908541030a13944168703093e1f5c09287710df21bcc1948bb5104e178c1da803b02190ca6090806d025e061438187d90f4e1f5c3b8882d0a820e7427284ad002a0cf401280c500d601a4033847d103a14342a2852d087e3b7426985af0d1220a42ee83b50652380a0c2c1210a8201b409781b3073a117c0358067004e005c34a8699103614b426c84d306e237ac24a88d10d5a09143ac8184824301b4097882309ba01b40978823073a064c19e80e5004a009c00b882d09aa0dd440f81250e021e840a181211d3210fc29b84118fa214142448728828719d433c90df10510486036812f105a1fe40c98015067a0394012806b00d23a643eb87cf0ee2392435986330882099c2e487691052035c2ce83b4808f1acc7258e98802b01b400a812f101d005601283a508660e9c1ce806d01ca117c0828065024200540a1910717461a6c272849f008e2ed42fd404780ca01a45f58027002e0dcc05480a70b0208c40b08be9008e07840fc872b0dea043a0a1c0c100ca009c00b8cf503ae22440a1837106e612cc356858f0c5e02a45d84143861e01a403285290d5a1084208862d174a2ec45d38bad0d3617c40708257033e0acc044859b1d8900560908025074a0e9c1ce845f00da019415880150ac6106436e8bb1028610840e9846a8dbb1a6c35684698b1e17ea20cc563073a0ac401283a5074e0194013801706e611a420c8bb088d3005c0a180a903a618bc2354419873a11a200ac027002e415403283a71746104c0348beb073a441c34d845b0bf63a4c00a4121804a01b422f804108321b7426a84b3073a009c00b880519ea224418786ad21c2224c1b983f71efe03541d283a700d2019402d8c0f183a0484601489381aa0e941d3806900ca016c2c78c0f1882307460183fb0241201625983a7073a009c00b91070d36224c1b9858f1009224e22d8e9311991b76036802508be1064259839d0dba1ffc44983670d5a1a6444888cd874e240c8834893873a1ffc36e806d004a117c20c84b3074e1364356880511230c4c67a4805873a024c032910710be2fa41288bed0476224c23088908fff009c00b84110c4e0dca36ec06d004a117c26a841888d3009c234412183c2095c2e68bdf0dc20484786441981aa010404983a7073a01a4032805b004e005c1b88deb07ee1b7420787ff119a1a6c4028beb17d2420c2a9885f17f210645f648cd873a0e9c6f5802701261b7400b8371081e1ffc88388058ac6420a3ffc39d1c751b761ce8deb004e005c1b8845b01821ffc73a852909ca075c34d91068d7b1b7419286bc8fff009c00b83711bd610a200ac39d004e005c1b883f708660394032805b17ea02241928be9008e078400a877b07c51fee836854a8e430314061869b0516047c241855b1f65072e0c980e51f9a3b3c39081cb039e05b4183828b192d11762a0819301ae030c22e8fcd1d9e39fc39086d7039e3c44183828b1bbd1d6603680e50f7e035c01d8e7f0dae01c2394c78909451c7e2a986ac8217143c08586f8830b0414032883b030a2032387c30d0a961e9c3ac4469802e439c1b9445f9f3201b222ec0c51ed509160138017083e2012084c40708fd01be0d08124804b) (q (ReplayFast.packedGroup 6 0x1a1433649c596e6271428689d696e714542878b7297272e4c286850f13812e5628a896c97272dbc28a89d2971f1e542788b8d827e0b825c3c6230f711ebe63e87ae96d70d1c2514b67891226f25b2c349206d2d8e340866c96bf056417149c78f6e1db23d8c7b10f9d16262b486790b1126fe2cc859306d640723fdc1c50ff5043619e810c937b19cc81f4955890e12924a6c94d12aa26f428689c692ab143c28a8b6a929b14442858513137d243e59485151355093613a824c920b40dc43749038c4201b2480c6850b8923fe22284828cff19fc2e748fd837e06ec4aa48fb8d0a173a40ec81d136123e624b80348eab1d5474c48f78cb21a32466c4a90f1f1e3c3d7483b8cee400446647f38bb2234441d87f291db176485848e986ba3452473c2c711c706ac07c815891bf177c32a48d3867a12a20f4c5eb03d1234633e86350d6523362449014917f1264336489b820e1a42449d01b095522467478ef890bf0d742cb483f86be10b241ec36b0b2d20ee3e98ef890570dac2164827837e1fea411c61b0d492086134828a903f1f44346481d837a253240dc1bf02dd205e06d8f76901b148c85b480b8a2a4252036c5d500d916a633e85a8900b036c86c47ff81c2416a3fcc061210d1f9e06d90728fc306847f447df88823f423d0c0db0fcd117622d845c85970bb416541938c56064a39bc3a90e6d1e6e28d90968ed300f484247598baa2d92278c50309e1087612f821c8e57037c3f0472981ba1f7a390c43d07c91b1628e86c486ff14641bf45f183da17c20f3c1ad03cd1c7e2b188908e0709b473546f5826a2f5a373c27320e11b9628e88e28dc703e47e741d9835207620c2c5b303091b761378e548d8f169423946c582a213ea360c45704e2033235ec4650a891a560e990aa86ff05441bf467584d6085a2f8c2b70429173630d85868b5f15c431385928b1b41d4308455b82661b2a2a6c65720ee3be2274c0d908e50b2633582c8895b3ae403941c9826a00ec0e444a185260b82246c2331ecd11ce7f690d288d7079485d4469a0960ba417689aa8837178420d445f8bc2176c2f28b8688bb0e9c3f1441d946e106e2f28a6e88330d241a38a2e8823174c2f085df16cd103e5b1901f16bd0f8637e8126876b0784131820286ff124427c437d835a4112165c5091d410ad62bd8034856319dc5e4428f8b6a4322122c04b0756160c1a741e7889e20fa0e5c6290afa0fb430741938452092a0c2c6610cce3a9c0a1c26b042503be393873081a701540524099864210cc7e386e11dc20e02037c6210b0d01b633c856921661a32012c5a5219900560338065002a117c012839d018201a4013801701a601b404c8bd3179e37a44488cf503ae01bc5ee8307061e05848868bd51cf212cc5e886ad1d8e163c45f8b9e8133019c1ce80c5004e005c1d383a9013211f40378d271ada0dc41b988910966439a04cc39d018a120c1ce83a3074e03bc04c806700de349c21088910d5903be06080670a5203bc0eb8d2681df019c6f484151a4502661ce80c509060e741d483a700ce03040348d3d1a4e35b46398cf503ae1a6c42f8d33060e05847638d4880db034c033801508be0094036839d00d2050c01d83a3074e0ea409a80ef07ee06140c990dd1a7a35b4639869b10be02643638d4883270fdc1ce806700d2016c35586a90a3623440c98415081234e46ae8c6d1a2e355c390808308721b8c6a2419387ee01a4033806f1a7a31cc68e840f010602640738d670d7a34ca0c2c0ef073a0614122841b00dd06161ce80c509060fdc09a80d7074e019c06280c100d2016c0378d3d0842104c6638d671a92022421c832504ae3b9c368875d0f520f840cb84e70a7e35aa077c39d026a035c1d483a70076019c0628069004e005c23e806f1a7a35b41b883730d3612cc2c0885f1a6635240f08f110da61b7c39380ef03f23de4639414380ca005403380d319e62f74239886a81df05b441540d3802a0094036839d01de050c1d1803b0ab615442af85610a82019c06286ad083a2e346918d5b18da035c09a81971e96034a0a1c0ef002a117c01287ef073a2e3424640ef80ce019400a845f004a0e7403780ef17ba443434d846900da009422f801500de03bc033806517ba443434d839d0562041435686b9023f0b5c085c291055103be1ce8025002a01bc033845f00da041401d83a7075235b40778d2721ee203a077c69b00ce01a469e82b1004e005c2b18d3303c2217c6a480d904ae1ab42c783730be20fdc210859b18e6081437285cc80df019c44d83a3074e356200ac02500d6005407783a3074e050c085811f19da155468781a100dd047e085845f004a03bc1d183a7075200540a18e390d360e740348df700da04c40c982b500de383c71b811f0a9a1c7a085c45f004a03bc1d183a7075200540a18e390d3601b4098803b073a1c0c3ec87a70eb2042a0a1c39d1bd20e740628143090505e629284b8828701b407781310ff200941d483a3002a039422f839d018601a42a085510286064c06b806f1bf20ad422e81ca80df150403680ef026200941d483a301ca10fc03784d50e02137440f87a1105a14dc2088ef8828701a402d8dc31b4637140d0843f0e42310c6d640ef802a01b422f8025073a01940a1812f03ce06140bc845b0ac2157c2a8855b01dd05e6036802508be) (ReplayFast.packedGroup 6 0xd2362c3ef0d893c2e1a185111e0f1884781c5e312093bee0d682e08843060c210862f21211d1e06c80dd01c22fda13ec0d904aa078c01e823304fa1d1c0fb4eb99d723c42776c53111e11d8e19183e30ec60d3a2ccc62d0b313b9e29384b88f83174c31a867d0f8131ee0b6816318f53b7e13182089db716841318eda8d8f110436340cf819e01d276bc19501be1bc2768c34500dd3b2633985130f7105960b28c509d8f3e243214cc3803e39b20b2ccc302ca333a75ecebb14de29d42e98a729bff37fc32b4ebb9d7629b42ec8a6a9d7717542ef8a70842f085c10982bd1d4d08be0f8822e9d733c4c13e4a9d8c3e186c54e4eaf819211fa659c01b1d5d2f560d68156977b32cc5ea8bbc8173096c05c473b98aa313c39d8c529d5f00c41b946fb9892312c62886fb18a53aae12a82809d5307ac13782109d473fec1c18ea1801a3a760098eb29d270f3c7854e91888610dc2a24e8f87de3fd2746c273042d35c606c8d7100e911c621884709cf3041c2554e718af20e5c2e54e6b822e3a7a72ac6e309a5393631490489c970fcc27b4e3d859e3a7a71dc2ed0f71236e33782ed0a2a236a71cc2cf1f5d103620684808fe31e8c3f885450c8a1aca274c25709d138de0bd81589c6b01747954843811e022c12488429c6716e41dd424587f20912718c08f04de0332717c439064a0e02715c1a102513896222840d014e007c1fa4cb3826a04cc6594e1f81b201d270cc5771be5354e33582e0838f10dc0e38f2c9a5314343dc4c279aa634a46134ddf888207846ef4e1387be183a35ec50d0d79383e31980469c0f0e8c71c4ba38a162e8a700c531190137fe83b868c9bfb04c40978bfa9bf342643464df78532402a6fac06b00d2019c3438d910cd20b326f9c62b201937c62e08cfa90370bc440d47ff84b61ffa670c0a319c132ae28e8caa8d2b1ae434a4ded8c6220f26f5c62d20591e6e314879a9bd30f0483e4d658a2e3592663c51d198d379614f82de884f06547f04425884e1aac2124de38b4a423476f82089bbf169476b8024900b1cd436b8071000a0812008c133100a0e9c73f87bf0022000c7ed4ba1810a2e825c3c671170d376e14180cc9baf141c3644dd180ae3a3408d4cbd80ae0dc238ac5d919790b2e2848489020e129438a82ca9b9f06fc28785468dbb184436e85ce9b93022c048842a9b87132c68b4dad8cc619940814cd38a3a334a5b3c50516cd2f5609a812f17a916fe2df866c83a7074c7ef4cd399a613f429d81ad01992f5e5eb850b0a222d226c9c44508f9364634385ca99f30db467c4d8f834a057a6c5c035029a2f1a6c4c4970675307e3448c1e9b0705dc2504d79852241926b2c539208d357e1ad8493097122fe34288be9ab7023404782e49a8f02446a34cc7829e331a6aac4952159353e134822e9a9b0a4c1534d47865a00d26a2c66f11b5350614890ac9a670fac2114d3185ba248260ccc191c1e0e8c7094d0b9a162fba691c4990205052e0a584f89a3b1a1c265866c9a070cac68249f59a063c5c4fa4cf199e238aa611c3a50762308a68bc689117d343e2c986690ae615d41548d09822200d2682c295052e00d267cc35b19f1132e14d8d04897f132c25f866c9a0b0a7401a4d0385f20bfc5044d01802a216267dc2730425011e33b804699f3045c6794cf78a1a33d6230854a99e7409c1548295006933c63588e2e99df045c1554ceb93fa14c44ff4ce98a5a0ac208fc11f0555319e0518c6699cb015c67283708307060c3564ce795ee0bfc5634ce585223cba671c523207903d607a80f70cd933862948fd299a7147427b4cc98d363872663c49d09f132f630e868e997718ac65cc5231ff932de34285c69957054427e4b8b8bae2e2a654c5e30bbe28ea653c5390dc9329616b82a4993f0b5418d447988f2033264cc4d3192f0e4c2724c938d0a19b415ac57905692eb65d6803499170d5c25c4c8189122e363e88793171a13ba63fc50b149931f60a882e098e7125c2bc8b728f1f1e3c0904c6d8baa2992623c2d71cf9310e1a483471691310609f8186987f045c0c6447788ee0332603c06b1eb92f966038be4987b40bc2004c3988c6100261ac27321791d5e366875691a7141424482a90b2e04144694c31819211f23fdc6730ff50e3624b838d067530be0828690985709e45114c1f892e19b23cac50b0cee3ffc3ca8bd1027e12823e2c2790f8930460e2910e981704541544c099d3a0482603c7950f160482054c0a900aa062a56ec2f915b9300613c865497ff27a413c8a2497fb1ee479d48ed977e41dc4764bf988b614b42a24bf58ade16525f6c1c506192fa67488e9897cb122472640a98152062a5efc01d00660dc25eec65b13792f662b7906297af2d142868b5297a3122484d482b8a5218b404f882a894f1b3c2534bcf8a1612aa5e6c2a105bd2f2613182b30262036475d48eb8cde23aa5e3c2e105c6023c1504bc5811a023c17142a1853e0a8401a4bc1a0f23be25dfc6350bb2194a474c62d11d12eee09f84f2977306f463f4bb3825a134a40dc50f10352ebe311806c975b1a1c2bd866c9757014c0524b8197562e0428489d69757140c28789d0975314945d447fb85de1fea5d4c09f06d210b25d3c4610a8926be4d68503135d2e9614c90ae97473bec74c4b9f80ae0dca5ccc0952005239633788e496e7))) (q (q (ReplayFast.packedGroup 6 0x312c1738c5705ba1c0c10ecc53189e3154124823313b9077e37c87011dca1dbc74081df03d6313c629821d046208cc1428c549d03084c6f8859b0b6e316c631843f07520e1a698cc4d0352318469881b11fb134c662681a5189607b40f58d3118a501c65ce80d7026601c47468c6480e32e7482c8071024700f4627407182663dfc06b818f1d0201c400481229d033fbc02e818f01ae099c76141b1818e084c2db8c631be2316c10882ad0b36063c82d8b9d075206c4630843f1f9e31241c38e81024d06c60d781a9189206c4626505b98c601e45fa8f6b125d34c61738d309fdf3fbc0998c49035e3e7a82cc441088640f462d4fef989a06a47cf4f9387aa3c9a7bfc2ad1e3f031c2f382109d833e948498f92836306c46328b9d01ae3a360c780c700ba3b041568c4f007a3a341088ea900e217040ef8c530da21b5462d825f1fea3bc421f8c61035a3dfc6254ec1973a035c0c78c4f007a01c437bc6d10dee3df2727cb9d0616096406b8c4f007a3ae41198c531c9e390462d859b0c163fbc62e41b1973a035c0d88c4b035a3e7a0d8c267031e2e7404281b118b616742208f1e836306cc08e813f0362133c0638b9d189e00f47608753855a0842299c265085e114c223844d18c2317c62e83b101b61d4c2998474a0af036c71a4cfb84d6084c73986871892012c626819518c600dc0288f6b1f8231646318c5f0756012c62680df00be01f41e38c5b08660c8467d87671dc21d847fa834f18a6435c683504d874e3fa2825cf9f18c93f663588c649cbb0f0c6618e5c8097436c6318fc100fa317c1e38c4f18b6012c7ec5045873a0ebc1cd832b18b140fe63286b1207b1304630420b833e017c1598d511dc63bac777800f04153546004800b1aa13c762cd839d0726316c0318f1ca05f094c1358c5103ca0acc10586fd1d9540b663280cb086e11042218c5f18b631841cb83930aee163429c848283c7078c12e8204a03f04cc80ec12d1891406e86d8c62a01b166c321500380ca0332800c3a70aa2317a7ffc19504b21ea27fac08704be3b8a7f0c25704ba31547a08c529faf315c15d8c4899f70e0c82f859b0b423194628878180ee33ea1e9c39f18b201441ce8e6c833b078412b843300c6038422b845118c23174044819d189a065c2a190d50f5216843c08c631fae0e7c1e98c589faf10cc23783d320f50676044843300c63f6c7f0876d1dc23ad47718203034206741568c491fae312a7f0c32521b60e0c2d08c628f6f3f6c62a80e1007a01d436887650f6e31443ff8fe08f6f3f6c62a80e1007a01d436c874b0da21d943db859b04fe3f8663284511c5e317213fcc5501c2096c324909304fe3f461198c528f6f3cc462e84511b0231922f4c03d1fd1179e0f682a883df07bc0f68f848b070a2c122c30f18ad012e1908fdb08660e042c1804b06421d9c3b0824518ba1dbc36d876d0f6e3f6c7f48b9d0bce3f842288c550ca23f442f44fe981b601d27e8c59d18ca1684628827300d23b8434e843300c603847e880cd031e096477149c7938e0e0a7f0cc570e06179e03c8c5906423f6c632800d0b3a417c3228c550eda1edc7b585e70d16315c187811e9fbb038432884749fb70e9c1cf8b9d1fb301e462c4fd1811231740438c53001a182c6324fcf8576315a6c0c3a708820e1a4e3c9c70bd10ef6192832318b631641de807e9837021c60d4ccd898a31223ffc0e104ca1f7e1d386c68c7b101c62c44d189a231220a0c6470b3e095c0a0800b0c79050612b806102811dce2cf8ccd0002002c6c04753811210c4766463d8c7a1d4c102400d8ee61ffc2ce83a504b610cc00683830eda1e7c3ef400d84b603842ce83a50866018c00683871dc20bf4771477384b61d143b987de832306446268f691f8f03e40cd8c4a832306443718c4a9f8713447cfc6b118c13e762aa84d29f3317b431785a69f130bdc5074f85898e12f433644cf899a133c753414b8a3a052a7c1c5290845341e7c18d0707fa317a7c1c3ff07f231727bfc2dd04413df609981269ae7007c1cd447187f211c2666c2651d99320e849824e8e1f0bc4287870e904f0bc44134ac999062b22660c50b0a1e25a2641cc83038a06f44b14c83944a06ec4b64ac9925a248c0df891092fb0bbc178897c8fcb0e9c1cf8c328e33123c5b9469d90621a721b3c62d06cd05be3f2871902dd0d9e29283671b911a7643a909f0d39242628b86ac90ab18c472b484f8cca19a42e248498c3620c448447e38ba20ea43f1469d8d3a222a05dc0bb198105ae6418d7302d6333234ec8490d0617441688ac90d3921264248bc5109d21267be885505ea21227bec5d121f23dda7bdc08f011a3e727bcc16b19093dde5e28d7e904f143c4134f6b989e160c62c48dd817e02f4048808f11b93d8e25a83749ec33b841c14ed78ede3b5a4dfc62d137d3ce633282a48b2318b42c84d338ade3ce25eac5150f712cde018849b1fea2f5427b49af935e143c2848b36844b05541128bcc978f0d5c2af8d3282ab00d40aa8bc69ebf08a47aec0a7049d3d3e179850f0f71237e30d88de9e973aa447d4f479e9e38ba3afc7650ebd02e607080b8996f1a1c16648fb996e23ec1c985fa9e7718ac2bb86109e733aa42e7437d9fea0df427b4f2ba06e207a78bc01d1ef53c4e77f829505493c3e31785929e1b041408f4dc39b86) (ReplayFast.packedGroup 6 0x14e6009838889d714e4628806101f2312c04281af033616fc2f38675085e115422b84510de2316c6308c5d0ef613ac3ee46758b7e03e4625853918a203f407d86750b361c043618c528e0306bc0f282dd181a1cc437bcee504411b0e3048b728ceb190c2df45e7804600a40008077019a112c62f45bf804600a40008c650b7e01dc0668c5f08923e7a2dfcc6501f2312c0cd853918a2018404281af0b7e170e7718ee11f86316c2d28e9d071116fe07d80f9088611046308e8b18b514e67e785388b7716f42e1866c8ab714cc63284410b360214342866d0b66318c1d481910d85097e0178212835f06bc14e826704be319462986091a2d06be0d782530a7300bc10845338b7616fa266c26518ca00042258fe0895b182c62943db8b3e099410287390f0a14ca1ecc437088210f462f8c5b18ba02443e34073833e04cc09186f700ee01cc1d383b118b6318c0c28f8487af10dc1338ee28573068c630819f1892066c62580f9032a31340008191061e0ae40ed82df076b14e40af42d398b60ed42ce82d2876b316c1908433073a0e0c77087830e561914169c3db18c50a3e62c8c5b064210cc0318091073a01dc000844f051e31941da8c4d05a6019479f8f4118a2314c2d281951ec23fd2169c091089e0a3c63283b5189a316c62c8001173a0b4c2d28f3f18a10b4e219807705a50ed60008555048a076a147cc5b18b20e74136828f0b063132147c001089e09b4801828f17390b4e6c6813319990a3e01f843300ee182c6298087032a097c71a407b88aa0004136900300321a7403d8c62850b0f6403e420984da3bd20c7c1a3074e01dc220806304c2021c3d486d1031d073e008844f039b3174798876f0db606ae1d381a780ee063e7de8c4e80e3098410f40118b360044628826b0cea0a2c1438c830c5e17cc1698c568023166c2d28e6518c9003e00082532005002675a846a80030024000839d001e317c03b801118b601c462880c9075a0ec462c8c63077613042cd85b5099231846328c49006e09941054001801e317c000843518c2004406fc4c118b500060008009973a004462d83c700f900060e68c4d001e317c03b807118a2037c04280010012312c0d58c49026612b47e640df801e317c03b81a700e231440c780de839b003c62f8077034e01c4628818f009606945ce8c4b010a037e1318ecc80ef036c06f8076834f166c0088c5b034e2e741e3801118b60324661839a834f166c0088c5b031e03240e681a70736410c1958c5d18b2022401f8e34839b01c40d7c26318a1069e0088c5b00e231440c783c50772318c62c855b007e319471a8167810e02242f38c52802301c462880111892098c0078c5f034e313406f8167173a0e9c21984730b4a319406480c72019059e0b3807c82d30e7c7ca4167801e317c2198011189206ac6258085031e01c46288061034e313406f82631dc63b841ce83db07a2318c7ba8c588023003c62f8167189a10cc06f8011173a01c462882630416168480d4167801e317c219807118a2012c0d28b9d1896036c3ea400f801e2e741eb800f00fa2e7201bc43f18b6110c21d8c65039e3172007c00f18c601c4628818f0192031c1318037189206ac0d781a718963184626808501ae059c0b48c551db2082438e81cc841301c46288061031e42243d48c5d088610fc6328c5b0782073e199828e82d3059c01b8c49034e313406b800f18c6063c064830b02d207360e7854107aa120a0b4c167006e31240d38c4d01ae06ac6258085035e31840388c5104c601840c7871d0e461ea4402843f0b360a1462d4167806e31240d38c4d01ae06ac6258085035e31840388c5104c6003c631845b00c2063c0648b911fde31941ea84830a82132462d843f0dda1ea43918745041231547b387290616187c0e6816902ce4292104c3d51d5e03242418fa50c621fba01bc00f18c6032401b813307aa049e7938c4c806f01c462882b3031e049c37f8eb500e2314415983b5189d003e0388c51006e003c06b8c4d034e31241048f2918b5082615985a107523b6c0098f8a801f00dc0388c51031e003c62d85a10752098c751400f80e231442668c61006e063c1048c5d01121fe4777800f0b8f1324624400f84c60acc101800f1dd508261df82088ab709943b94209866601c462885d10192410c741859b0412316401f83af00ea1b4475f8c0d18a615dc30585c6841303240844037819202c42668c610876317401b839d075e042462c4037a0b2319405884cd18c210fc62d82090da210ec62e833300ea00dc01f83bf18b2101c82a8c30899b01c4628818f0999082675f80b700e231442ad859b181a0824629870105663122380c1af18c210ec2f3c60b18b9156e058807118a2063c1428c61099b06bc0d48c490ab63132142c43b18ba07b61df90428363037406c8077989a012c5ce407180e23f3c78f407180e2436c78f81b118ca318c0f68c5b0b3a01dc14241ed9e3e06c406385e704261a1c2de8c5718ca0adc33686b1099a31820efc5b9042501c60d88c6518922e747f780711a6106c662480c703da084c10881b11be2166c2db82ad18b60a145ce8133189a315c0d281a91896419c63081df1c550a166318e7319f601f40288c55073a31647b58fc10642317c3288433138d07b600e8e7303da01c462441ed83d6314c0f68c4d034a)) (q (ReplayFast.packedGroup 6 0x67c7718ecf01c6006c3df8b9d1e3a39b210ac16704de314c04381af04d631540d880f91892067c37b41678286318407e8c4b020203fc07c8c49035e038c017821d042a3194299816704320ab40cf8eea842b08540a78c5b01f23124071802f05ce2e741d3825f0b360e1c3b58e7f04220ab485c42e781fa312c080814f18b603e4018801b004600a40178211042634742d98c6319f6003462a42dd8cda16cc63142158286318401180290002085210ec0230052000403b8215819a112462f4143843a3144017821505ba06c462a826b0286166c10942dd81c603e46248215034206bc77581671fb1085610e8c51055a03e40a7852d01fa312c080802f0f9a085210ec0f918920acc10e8c55029e316c16e8c650b4a0b9c07c8c49034206bc07181431aa23baa173c0f91892038c1348c53056613ac71542dd843a315407c8c49034206bc071826d0bce059c79a429d8b4a040a10ec1b101f231240d0814f18b606bc08185a518ca059c07c8c49035e06840718f3482073fec750838881fb03f410e8c65004600a4000826d0bce033410e8c6501f231240cc8085029e316c02f81af085e114422586f118ba317c3b783251fb60e0207ec0f9189203f4081849881fb315407e8023005200041738c5503620bd207ec1b1043a31940818c5101f231240cc814f18b606bc071800104e2314c15982dd01fa0bd40a3843f0866139c6308c5f0aa23bca10ec10318a203e4624829d18aa06c4159821c853b0a740a78c5b020631442d280f9189209a48178c52853b053c62d810318a2169407c8c49053a0acc0a1429d829e316c220810318a2169407c8c490332021402f81af0dde1bc475a876f0a710a167988c5c843b053c2ad8c5a8287053c62d80f91892038c0118029000201dc0668c5f0892111463087e118b9040e0178103043a06c40a18c54843b04fc081821d005e1b0c17a421d829e316c07c802f0882319413986750431040e07c813f1b5a00bc0818c63043a01dc0d88c5f18aa3bfc135828505160a741638b9d061e035c626421d8206318c2d985b7043a053c62d8c650ab7110417ac0f9189202140cc80e3035e3baa10ec14f18b6319422080f918920664042805f035e038c018802f055a156c62a81b104223aa437480cb18a61c2416e814709ce1632081c13f029e03e40118029000217440818273043a0b9e21780cc843b03e40a7813f0ba2040c13985e718920664042805f035e1bb473f821d1d95040e6d6884f0b8a199c081414f81f2312417384990dae16ec17382ad01f2312402f802f0b8216e477f8ea918ca318c62a8c530c8e06c40cf814f211e0bd43a58eaa8daf0b9c15680f9189200bc82c8c650dce12622e1c0f9189200a40008f3f093116ee17382ad01f2312424c802f042912661598c5087b30f1463142e781f231240d780e305ce10bc229844d088e318462e8c5f0342022403b8eea85cf006c1ec82e71cda2e72173c2e718aa170c62f803107b212641cd80f91892038c2608c61034204a473f85bb0266049a2ddc1b10b3603e462481af100a31442dd85c101fe3194625844317410b9e2e18c5f00620f641cd80230052000417387c704123d0481645c3a07a01dc01883d90736166c24c80f9189206bc07181a1086a3bac0428d511896314407f85ba87b31be473f86d7078e2e7437e8c5107b231541dc83c50b8631621ecc02f00020b9c13583d88dfb0f1c5ce86f91cfe1b5c37f8eb5073a06bc38086fd18aa02c417346fd873a06bc37e80748e03387c37ec00504051be607c8c490df2068481e46f981f23124071812885cf03e4624805f035e038c01882e704d609a46288c53033e021c7df8ee300ee317c1df839b0b3642e4275c6fd08d5053e0148001029e31542758c510df63cfa1ecc3d918ca1704109455b84d608760178752829f03e4624819f010e017c0d780e3043a312c37c8c5d0ab631441598fbf0e9a3b8c1828fe7086210ec1838c4d18be31840ec814f1cbd156e2ad86fb88a61154825455b843a312c07f81010b761be462e8087006200bc1cd8701073a10f42ad8c65055a1b9a37cc21d1896040407f8031005e11342758c510b760e6c1ce86c30ab703e462481af01c642e437c86ff1cfe3b943a886d71fce31340258b9d0442001403a44eb81f231240cf81af01c6079439f421d81f231240cf821b01c604fc275814709ce1bec04381af01f231240cf805f043604fc2ad86ed1cfe423c3cf802f043a3194380859b0b723e3c631470181f231240cf81af0def038c0178eeb0d870ab410a421d84e6170410e455b81f200bc2ad86e70ceb0a74691455b98ca110c21e8c6118ba41ac3348e8a89d703e4624819f010e017c0d7870d0dda03f4628855b09d5170e7f28c628ab709cc82c8c6489d710bc173c02300520004066421d84320ab476540fd8e163bbc0f280fb8566080a07cc4eb01fa31941388c5304da03e462582dd01f60b9c10e40fd8ab61cc427580fd18aa09ac628826918a607942e1802518b5170e07c80fb1d163e7a2adc0f9189613ac07e8c5504d2314c16e826b18a207940d786f681fb03f407d802f0b8631442ad8c5b0b7604ac10a455b8b8631440d88f87173a315c07c8c4b01f603f40d7802f0576156c10a45c38362131463084431f8e018407c8c4b010a06bc2e145398a7200922dfc4c918b5) (ReplayFast.packedGroup 6 0x1fe025807918a20a0c05b8c5f0462166c631800f173a17d42c0807f18b60e9c62781e1007a3fa40fc872d0db101fe2cd80010df601ac03f80cc816f166c6318001006e31942d28c5b088e1f1c1e0807f805a0e6a03cc59b0096318c135909300f2317c143824f0c5e0f542fa40798b36012c631909318a63b0463280f918b6003c5ce818f00223182025c00f173a1a74025859b00fe314410e8079189e00f407c8c5b0b3a0ea4632807508a21b4405b8c5c81f309ac0f7407f80961a74000859f0b42319462d826d180d012e02588770096003c5ce806918a201ac62d806701fa31242e88009000237d4131819f00f61b2c219901f18ae317c07c8c4c8097012c63285d1001e00040a0815f18a2172403f8f4118a604040438c0d1dde130482c87f918c1057e0a0869d001e2e740008f3f0732316c62780fd02bd050634e814118a208741358c4f00f2057c0f78c5a832b3a9c109415f801e2e741d4803d085e3faa0a0c04b18ca003c5ce800104ca01fc7a08c530202303475f86d10282316c220807a8283003c5ce9045001e2e7403a803f18b20cac1dc839a80ff099434e800f173a0004065842f00f201ec62d87c718be19141ed81e1189d01ee1d4847280f3003c080404b8d3a003c5ce8001041209b462f80cd08a2317422a8c5b1e621dbc36d83b1034d003e025859b001e01e462a400f80fe012c2cd807b18b6003c63290db18c61a74032800108660e94328819504e6033422881eb18ba1e0c1928f60809701ec62d90db18c6050462885a1001e319434e804b189a0194000815f032a3154104826d04be317c0668c5d08660e9422b832518c20e0c734872a832b314403d800f18ca436c631869d00ca00040ca80cd0896067462f4195a1b6318c03d8c5b0b42003c632804b189a09c46298c0d1d121ca20afc07b18b6436c631814118a2168403c8c550ca201fa03cc07b18b6003c63290db18c61a740258c4d00ca0004104826d04be317c0668c5d00ee10cc1d28457064a31841c185431dc21e0c237807920f50506007878118c901ee0078c6500f6315422a90db18c61a740258c4d00ca0004066825304e609c46288c5303ca05042cd82051dde1d242468c4e8283012c626800f18ca06541388c53010e01ec62a90db18c609cc628806104a606c472e8c5f0ca21ca43a487451dde1ea47a2843505661344630400fa1b6318c007859b0b3a316c2cf8c51078e39b482e8d72801f003c03fcfc118bd003e03e800f18b6436c631800d18aa0e943228077009631341e88c5904aa0b4c7708c610f060a3c2388c5c801f003c86d8c63088e317c3228a71089a31742238c5f21b6318c1c8807f1ed6109483d8bf51489003e86d8c630d3a00040078c5102823cfc62a4141809631340ca830b02be317c21b814082bf0f0c03e4141a1b6318c3238c5f110221f405c400f9f3e012c626819521b6318c0078c55036241640a0400fa1b6318c34e800f00ca00047a08c5302be0acc7e18c4882bf303439a874f0e621dd40af8307181a1cc477281e505ee3c14118828c82bf00240008733060a312c16c815f09ce13d462e843d077a0f9212fc45104da400a12ac433073e3dca0f5c04b189a10cc22b8c6121b60f4c2a18fdd18c5067662d8c51189e067463287ff001a406c5ce419d84ea06743db8b9c80c731942288c5d08ae3184044806300ee10bc0f58c4f18a609540d186ef0e82418210bcc550ca206c410981eb189e3b5462941ef897a085c62b41df83de077a10ec0011e7d08660998fd680e7315c15682bb056e01cc62442158aee032c22282871fc6090c30b41678ae2165a0a7c03d04b606c4363807518a21b440348ef10002096c83086c718a638c462840378896318c0008215029e315412b8c6318ae059c62681b108960f5434d84830bf215442cd85b518c2316c01b81970205085662881af84e616dc85a416788963e4a0a7cc63089609b41ea847f0286315c1458fb30c620a1a0a1c47f0a42120a080cb9d01fb035c62681b118aa01dc62f800118ae03e61878ee881c718ac12840b78eca38ba01bc43f18b60f0401b40b1989a2e7409980e3016202dc0348c5105663ec462740e381f20004071826d1ead03e6004802b003200b4048869d18ba318c21c8c5b0b6a0f0486540e3989a2e7462a87bd18a203e42a882ad189a0c2c5ce80af016a10bc000853f01c6312c7be86ff0ea23dc462986091aaa0adc62b40f986162e7409980b1016e393c6318c4f0b6e3ae47208fd081c7079c62e843918b617042678212815f09cc3de8c50801300040148023006203e4624814f18b603f46258009085e110421f8439086631946308c5d18be13d41fa8e5f03ce313423c847b04e609b46288c5500fa1ef45ce4009804600a4000814318c200240578e7718c902be004814318c203e4624810118a208740d7814f015e316a004c10118a2053c62d80f9189206bc004816718ca02be2d2820a8013032c0808c51029e316c07c8c4901c602bc0d88c550b8609b4134812918ca314c37f85a50011059e0808c5101f231240d780e304e2314c0cf82b31ea1040610c8c4d00962e7410a859b01f2312402f816704d631540d881af04de314c043819f1dc63b8407e8c4b020203fc0a78c5b070e1a141d482dc8433059c10a826f18a6021c0d7826b18aa06c407c8c4900be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff402e86ea805b003462881e5010e10cc0078b9d074e004412b81b100ba1bac219800f173a0e9c008800d18a2095c01282030e723afc3688e1f000e3ee2012c19f0281003600881b1001e2e74006826f18a6009462f806318b60e9c016406380c6009462f800d04e63194065800f173a01cc71985b918b2410c05b8c5c80e7018c006827318ca00440128c5f0c92003c5ce8c63076228ea031c00d002209bc62981b1001e2e741ce802d805a313a012c00d002200941ce827318ca06c40078b9d00c6191c63183c1079a316c62c8441064200fc881807480c7094c1398c6504de314c06581b10002018c03987450e520a0462683071dd101ce04381b1001e2e7402e80011de21d743d48fff0346066c626830118c2312c2ac853f0442079c27380130e423172031c25304e631941378c53001e2e740d88441087a110c62d8c5d18c20f041db8c6318b23f9436886d90e961ca41408c4d060e15640ec81611f42079c625402d807a01d43688ef120c10096006826f18a609cc63280110362009463186471daa313a012c00d04de09cc0128c5b0b723ed482183370c2d0096006826f04e631940658011036209d40078b9d189e1cec0a7830b02023132006c0690002003462f8ed318ba00b40128c5a805b003462f80690002111c066802d0d3a318c2dc83c11f6900960068c5f00d200440078b9d000200946308449019a1a7401b8c6500c60e740a78c4e80c711240078b9d0906400442e4025801a317c008800f173a00941ce83a9006e31940d183250872096c0d88089001e2e7402e86f10ef63fe436880090002313c788804b189a086480f404b8ac212141fb83e2804b10e4044800d18be01a400881b1001e2e74012803718ca096c0d181231c690096008800f173a000434e80cd089631942ce825b03461faa006c069002209d4000802518c61a740668217001e2e7463183b1002219440068c5b072228ea006c011001a18fc632402583be316c012859b0b6e3194025800f03562e72025c00f173a1b443b28d80804b077c62d801104ea003c5ce8001189e00f482686d90e9609fc10980632169004662a804b18c600940088c5104d616e40f7407185664072008c07118be01dc62a802500d6004400080731e8210bc229844d08aa313c6308c5d18ca0784044826503463aca039cc5700e2317c03b8c55004a01ac008804b18c6003c5ce805d0002314c043825d181a3bbc75a807900e6033421784530dde068c6304073812201cc43d407998a6021c03b800f173a01741368c6505720f5a039c5b10b6a185a038cc550002012c6318025088e01e4628807300d63d0462981e5006e3194008828d046201fc3988ee500e101fe0f18c4e80f309ac2dc90b480e7012c6318025088e0f0401b8c65000201ac7a08c5304c2050c6f483f70022079407e840b082e317462c843d06460f8c3bb87791dde1d047d6846a804b00440258c6318b60094039803718ca01e41ea847f028601fc1fb8441001e2e7407e840b082e317462c83a307c63d0c1c1407f864a0c8462e810918b101e603f804b18c601cc0128c5b001e2e7403c8c5d021231641d18c5b0096318c012807300f231740848c59064200dc0af8c6482130f34084407998b6012c039803718ca11040128011001e2e74192807901ae313408083830ece3b94145828d04d208c462981e500e1057e6ef8c4e82030e7479340798112012c039803718ca099462d8441001e2e7402e828b051a315c13482310572314c37781e51e6501ce0128c5b0022000462f807918ba01cc629808f1e823cfc62880671892003c5ce819f04c61e82039cc5b0022003c5ce8c5f00f23174798876d1d6a0404628825d08d601cc3d08141855a06446244101843601e4012804b18c600040c281af0c2d01fe7808c5080f3317c012800101223cfc6288c5b002201fc632826d019a019c62484ad00e710cc0078b9d00ee017410d8c5705720acc7fa8eef08d5009662d80cb004a0a2c21780110096003c5ce807318a2091462680d70202317c03f8c6508ae114403c8c6118ba3b8404487f880ff099403f4101801e2e741228c4d01ae10bc06580c5017e017400080371eae11142668c6518c231740cb80891dc63b84846407f801e2e7403b87de80f3003c5ce803708a20a1462f40739e7a1aac0258c63190616dc6328073042a317a039c04b0196318c0078b9d039e31840c78c531d52160c0398c4c804b004462d800f173a01e462f802508a20732012c42f18b6003c5ce801100f2317c03b83a70d7e3fb40658c65004a314403f8c5d089e31840c78c53218a0a2c07ecfb318ad01fe62d800f173a01e462f804b18c60f7c0e7845880f3012c06580c5017e000401b8f572095004603c8c510b36012c63180111eaa31942d28c5b00fe410c07e8c5f1bd23984223828d02863f4a07ec04b18c600447aa8c6500f231442d28c5b0b3601fc8218c5d001e2e7405b8c59077603e6065828a816f116c21e803f075a341c3b185810be9004603c8c510b36012c63180111f4a0a1c63282690b4a316c03f85f520863e3203fc04b07b100460258c6300fe00441e28c5a802301fc1ce804b00f2314414180b718be01dc1188c63001e2e742d284330022319407c8c530c163174627803d1e8e01d207ccc6100ee003c5ce805d010e09740f281a30e79) (q (ReplayFast.packedGroup 6 0x19ec11d440d80d2019c16b8291196d102e33583e3060b08b4172416b82d631147038e3e84e319a4332866b0b9630d4427422f8c1e1854138822e82d711741828c3a82c7187466840bb817605ac0b6816318f1101e2038ca9083a29b2203ca75083628f21b8c37506e218b45f344038ce219cc5be43eb983e370a1f2cd2b0616352a1f1c49d093600d20d5ccc5035631c41ff8d6687c329d44f8827914590f6e20f8ff284bb09d40c9421f8a1a2e520f2c1e504ba087a1ecc62b0afe089c308419f833e0acc1f080fa87af023c36043d3810a3c8a1e8c60703050f360648482878f1fb45fc9022878b067471043c385e62a120b7c2f102dd034e21480d308450f0631089e2877f175c2b48ed0877b0fbc00141f5844e15fc0fa43bb8b5e0d742fc42cb837a0b2a1dcc6710c3638ea1dbc4650cad0e662f68be6863f178c367831e84930354124439188ce209a1c3cb030c422c621c2c9990a122be21c1c98d05ee0bfc4c7424987f610c439741b58516092206bc0d703690dee31a810086f3337c6fe8d2a86e70dcc6d786471ba90dce32886451b650da6522861b149105762628fd5208d055e0ab84fc81ff03fc0ae43238c3e3002119c621046503ee13180fa863f142c5b54305874a1f92180c3eb166d0bd630d87c085cf0ec42f44169886605a216ec6311d2d0906120907e85a7149464540cf8072033a164c6851ce105fe222840c82ef05fc053414f82ee053a15cc6271f4d0a7633c871481330e7c04c428f8cde1a92142c2ef1731037606e842685031434201427f8a0a2f4213bc055065a104c1b942738cc60b22137c50d06923caa132c8911d4907660ec87a30f4a1eac3e988f7214d09862a284ed08b60f7c7c1425f8cf23a6212dc2770c6e195212ac1bf0e1d040630e810084a7083c0fa42458ace161a11dd0790d1908d624490a909de041462042338a222d92110c1071bf10876179861f0d9108660838136842f09e42ec863511a2187c3fa42158896120a105ccd307e203340a5c53d02950826338867316a9080e3128f4e83f30fbc1be849d0236015c029879a83e7185430782710c8507be02b8f6283db08b40fa41eb9b4234dc0998c0483cf3aa480341e385a23eba0b3c6270cd6059c25882a883bf189c0b341d98a1a2e9a0e7c6b7193d07360e6897b05d225e20e6c2ef05d626620d8c06b1a0506b6339837882af055c0ae81ad09ed06ae6628d56833b06740d58a44805f0074017811a835f00bc0198bdf137e0dd20d5c1f3033a0d0c51b41a7822a044415a41a580ae3e420cec41903e5064622283f4831f41342199102830b0624029818681ef03dc47c41798c5641220afc2911af22eb20acd01100f1053e07981a502b1029e02980a680ff1aac03f90410551049e682866c8013002422f81270bc617745c2412788be049c5c441438a1a118461e8cf4828318a446341278b02117c5c5412385da23aa084d0110b29040e3158229049d0406232865281fb045481940df9a0a0aa205bd0a10b2902d61a4806e81630da40bc40af85e20ba44cf40a58122113c840400d801a326c6488233192901fe1ad836d096e33ca03dc29702220aa203cc62f0b2d01de3158f3b049618cc75b40738bc6162a038c2ef170d018e31582290c29017608c903280970fbc7d5402d82320aa2012c6a90d4e029421540118c62319a007c0f31c6d00360068e05046e3782006c23b046a3772004c40f0eb210445b440038c523f8a000c02d0012314c047800318b601ac000800d019a09c481f400d80061bec62d40098012317c012800318b600440068c5104ae003c5ce81b100ba021c0f28c1b211e3b8c2cd87410daa00dc62c832b0096432463280b905ee0882025c00f173a002462f86d5006e316400183b918b500de01f83ad1fd100b6001802d18b500260018c5b005a00dc62e8089001200440068c5104ae06c401b8c5d0112003c5ce805d004a1bc43bd800318b6111c031859b1cc20e6c62c831f007e13247618c490266012c6264009804a00440068c5104ae06c400480011d8a0ab4038406380060efc62d40378006316c0f6859b001a000c62d8011004a314412b81b10416171a016c4c9098231240d08c60804b0094624842f0006316c0358011001e2e74000905918ca00b463084350876317c62e83bf1da602bc093402d8006037a012c5bf0007009405a8002804b000c012802d18be003c5ce801103620034628825700c601ec01b8c6508e60e8c62c8c631bc63174222810880c7169403940038006019c03b8439087e31740318c6080ef00b462f8011001a314412b81b102060a74039c5a1006e3192031c02d18be11240078b9d00023b4c031839d0746400431e847c80c700b462f8011001a314412b800f173a06c43638c65006e09c42d08c53181a1ce475f876f0da20e140038e1e800700b462f8011001a31440078b9d1892018c2cd807318ca00dc1d482b31dbe1cd475f8e7f0da242e40018e1e80e700440068c5104ae06c403940638022003462882570362018c632807388820a72031cc49005a317c008800d18a2095c0078b9d006e112c2d083a910f213a43f587e918ba318405885590c16314c6068ebf0da23f9462c83cb080e11f2016c37b002200346288257001e2e740d880010ffe06741d3843318ca00b4629808f04e203340338c49033e) (ReplayFast.packedGroup 6 0x21441038d01081a030443581db038a001422d83d509ae001c08280150a961e9480b87d304be23ba00ac50b10c1001e0328015004e152c28588ef0b42001a013c7a50fa60ca477c401580d601948188bf2800f37f466f4005806e214443581c50182076c06d8d01081a01ac032800517e62fc41e7832917f5001601b885110d6071406081db001607540b08015018a01ac09880050e4a1c9c3b287070da6033c0038cdb1b8e37046478e2f02f637346bd90c3033203ac0134007802a01ac7f48007007a3664009c4330701001600581311a02135c01b885110d6071406081db01b6005401f8049002600140f0818f1b35012606d886b0182076c42881c5006e340426b800b026200fc0248d011b3610cc0748d970b420f3c6ce40e99a02135c103840d002a3e2c21388ee8093036c43580c103b621440e280371a02135c0058131007e081c206803d0ed207ec3118baf0fce23bc28587fa807f081c680840d10a201ac6df83cf1b9636640f0803d0ed207ec17786230baa2384477403790a221ac0e280c103b6036c005806b00ca00fc5f98dc7006e1b4475f8d9903c203ea01fc851040e07ac680806500d60cf41ee85d11df21f643d3870510d6071406081db001607540b0803f17ee04f4072804902d21d9c3b58e7f01d230444048e2a81d31bcc087403f807e0c8442882071a020194035833d07ba174477c87db0eb61f643d3886b038a03040ed80db0016005402d84d7031e15242a581a1087e1a8c2858f95061a20043b782630e8e1bc206dc01510a20304035806900ca107443581db038a36945f580db1b4e03a46d1803f0642063a074c0c103b601a40328beb00d636941038d01002a0f3c6d48d95007a0b9c3f3818f0da617540098be281b703040ed806900ca2fac0358da5040e3404206801507aa0f2c6d48da3007e0c8406d86d30ec21a2c062848107ee0d3c2ea842f1215036e06081db00d234041e58da307aa36a40328beb03aa005406280c3019e3f946428d9f090205fc670828880eb139c1fa402789ce0512005c85100d601a403380271a76036c0e2886b001610fc2198d3f0aa234f2005c06900ce01940138bd3002a214406d81c11a020714697803d00ea1b6c3c286d30e4e1b443b281b7040e03a433c8e990fae1b340928d3d08ea11bc2ec861d04b643b471a8d35001609e40fb412580d601a40338d3b07963e5469c40db840e214407486791d321f6c3ad87d90e0a1f5c366806900ce01940138bd300d634ec0ea8161002a030402d80171a3e04dc0ed8ee90aaa00ec2a08d3d1a7e3fa406d84330da21b4c36d88170dbe1e141fb84750bb2201c30e809704b631a41e981251a2503a62068876804f103443b8d0110a2009c0e2841a804f081c42886791d321f6c3ad87d90e0a1f5c36681d502c20054060806b00ce016c00b8137027600ec0138d2503b63ba42aa85411ac2358c06d84351fd2205c36886d30db60fdc36f878508ea1764403861d012e096c63783d3024a3462013c1eb040e214433c8e990fb21c1409b813b00761f6c3ad81d502c2340400a80c100d6019c0328027002e16942d185a101d20d040ed8ee90e3e15040c18d6d07ba036c2198fe9102e1b4c36d83f70dbe1e141bb84750842201c04b8c74830703040f582070cf23a643ec8705027604dc01d85a50682076c2aa8ee91a02005403383cf030635ac6ac8d6f087e1c0c6a48e1f0da21d947ca4183818207ac10388510cf23a643ec8705027604dc01d85a50b420d040ed85410aaa1c7c77487db0eb61f5c36681d502c20054033801701b610cc7f488170da21b4c36d83f71de21d9436f878508ea201c30e809704b6060c0d581251c5e019c02d8d6907a6346a0c1c1e500ce060c63b83d11a85060e03385ff0c16060c6354341881a031406180670c8634b2074c03b020a081c74c87cf0cde07540b08d01002a0304033849f09c2076c69583d5079e349c7738fe9090e1b4c32f86f301d2043a103c8870407137c68041d59a02103400a8851018201ac03480650046005c0ea84df09ae136c08d886b105e06fc101890d105a23cc0838bb7199e33642d08cdf086e0f541e7890719b6335c1a0834b031d080e68084db10d620bc2878851037e0bc426b840d002a016c3378207087219e43aa8e990fa21f6438987a7200a373c2a5843501c209640d188eb0c9e3ab41018f2c887320a408388ee840f340426d886b105e143c42881bf05e2008c00b84d7023603040ea801500d601a4033806519622edc6678cd90872405c6e7854b087e036c21e84e90d7e3fb43aa867b040d10f633c8e990fa21f54389881a8873340426b8860881b005442c840d09be221a206c68b081a07aa21bc5ef110d10c631586ac885f177c2e9890c8853028c3188250884f42745e7426f8c4209ba20dc4db10d508d6282823483d7107c0f5427384e635020f5c1eb102a0be442841eb90a2106c0f5841f05f222a220fc06900ce0b0a0f5c41f03d6008c20d8017196a046c082885100d2019c1618e8705ee0be444b88ab08230a4c63e41eb883e019c032806903d61044428841d10d6071469084270a5a3b742178d41085110be034806704e610a615988b0884f019c0328c270986438c17c88b0883f03040ed841d89b6340220dc4d71a01106608b8caf1dcd104678c84df10a2005417c889e881f))) (q (q (ReplayFast.packedGroup 6 0x1394351841d1df21f440ea8a3700ba043c104c9e1085e2592087c293038217ec10486330c6a135408785771f0a2402104c677047609d420f41e58f723b242878b5903ca2d72061c0c317aa2d3a0eac1d51475079635c8fa283ab10741148a370c363be43eb86cd00ee107451b8ef914721f5c366863504ba237a092c3d517ad043e5ab8199169901760f2841d024a2c8c0878b250c36269c5e2866f1df21f4480481d5151235147648f4f0a0214542848b1d16422c6c58f805d200e235c314822d178e0552092c2f90249079620e8411083a0a4c807841d024a19ec17c8b1f163a30bc0f24125883a2b6456a81251586186c1048309158626441788ef91a8a1f5c28083e307ae1454366805d159a089453c83230c6618d41de4225914218c47378bc704490c264c882f115b2186c20d8ace841310741ea841d0822107456c8ad5024a186c104867715860bbc53c843d061208ea21ec6330c6a386456b44398a2e3ff221bc1ab0a1e2d4a217c2f3170d109e1758b86883b10744fb44218d76395a20fc6b91ded107617f8a0a841308246a2441b8a2635121decad7077a2b320dbc6a30fda0f1c0db8667089605020c1c52903050826567850515a106e63e987d10412030c3dc81b916a2375c5a241c183822a745b0440d8c7e1904066440b8ce235da1fec50f0d1d0fd63c884f287d7123c1a742558c9a192c12a428f8a1e06fc33782f1051e209c3ad865106190f8e4c8850f15a50f5e4c8850915a1076e0ed85150a1e2d220edc9b90a1a26d2061c0c303b62d2a02ac18d00aa414a0c5c18b07ae0fec1fc8c9c87af386c1ff8ca08317328c71483fd1c39008e011818a87ab0a4c80743d38516092a017c02f05510016002840a87a300141eb43cb800a0f8a1bbc00507d5082e002820a8213001408440df800a037a0acc00502b1029600280a4835f00140d740f7800a03da15ac00505690d3e0028c92834f00140d3407f800a01fa093c005024d057e002815e869b00147694225800a08921a0c0051a3905560028154865300148084327800a2f32190c0051bb50c5e0028d8a85cf001468742a1800a351a144c0051a0909ce0028cf884bf0014679425b800a132a103c00508ed080e00282a083ff00144df41fb800a3fda0fbc0051e8107ae0028f5a819b00140664035800a00d20f2c2d71a99076e310861b169d07564be89a705e62a220e0c6230c362a7a0dcc5050a222d1a0dbc4830fd906ae289850b1371056e0ad84fa8333177c3518349031e196432d87af0b99065e4de865b11d501be288834904de196432d87af00dd063e119881e8307028c670818b07be2eea0b7c5770db905162948e4c827718c4051824e824b2b642ef8ada821f2c942ef8b2681f7041474f40eb846621ba06dc1bb02dd031622d852d0d29030e30e862116c1030614f80b9845a0b7a035c4571e2901a6082903280cf00141f18e4b00690196336805b800a3db201bc27913c1009e40387570645008e6c7818c802f001408a8d08800b080c002400786420d32002c887024a211433d8005020a340426b88610d2221940118017023610440754005883a221c680839d101e001c002886b09ae218401b830f004e19941544027824a211472387d10f1219ec3fe806b00ce02e4013852d09a6125407d40278a1601ac034806700ca016c5f48ba3026a04bc5e98bdb004e10cc1318ed68173391c3ec87a70fa21e2433d850b00d6019c34884a510ca121c269852d05fe3a9442588af105d00de43588871a02203c26b886100d2019c65a81b30586211433d80da800f340420e886b110e00dc22d800500d601a4033806507aa02e41678845101e19ec72387d10fb21e243d384d710c2142c2a58be9032e06f4296882f0182219466e852f020a001c0978135177a2f4c0ff8bda8183125409d40b989ae00dc20e886b110e203c22d88610a160494422867b1c8e1f443ec8be90f121e9c296854b0dea12943488487028900de68084db006d00fe3168e50806f340426b8887006e001401f880f059e211472387d90f4e1f3c72487d10f1219ec3fe833d10d60c1c033806500b621842858121094612ac4328487020a041c417813b0a5a2e8c2a286b3037202e201fcd01006e0cf4435888709ae04944078861108a142c72387d10fb21e243d384ab020a1bd415385470a5a00fa01bcd0109ae21844438d0100ca01ac1ee85d1024a043c34687d90f4e21ac01b84870cba12240618125101e2194752882f08220302061c06500d60f742e88125021e1a343eb87b50fa21e241ce80c50186019c29684d30d0a1ff4422887710fe190c31a81830b560acc6b74183886a142c31a85a908da16ac3fc8ee1004d051601f80050046005c153811b10ca147481090471f920c5a087c67b108900de435850b024a174401b84951df2043c3e8852d0f121294422880f020e20bc09dd02101d5049600282cf083d043e2858ef90fa21f643c487a7094a151c08281b3018222bc4178265101d03060758844806f21ac06280c10a7e3b7401b80fb90ca21143ca80eb85fe212a05cce9101722ef2074c6211bad036e5d1852d007e0a9a067c61d0a99012608b8802807f01ac0338cca806f00140348067059e09ca013c16900260c9c25140158746371a005c5192069001e0338065025e04d45f04005901e340426d80db0016) (ReplayFast.packedGroup 6 0x31c0eb403b9e42075a01cc03b00720002229cc15073e305a0b5c45302d5167e02b82aa80430b3c5e280208757167c2d883b1075630822d8cc29075a3882227c44f0b61155625a83570aa916de02782aa8b6b18b47d145b1985238b41d38e268af319a42bc857b054f06ac15345a58bb629ca2d1c3ad1b69168602b81ef0062046a2cfce2d184a0ebc70e459da1ca139e27382aa8b330d242c145958f621a322c8c5910a2a141c4c1459192fe1424550458d8b1a1454283899e8b1b2bfc284899a8ab7156c59585091351162e4b5850512d10d0683282b50681133e596834916650d9e1b384ce8b071eac3c485870cba12a20c1ccdd024204140c1456b8c620aa42b586691e3515ae45382a901be19a46f6455b8a2a141c4d6425f8cd20a5c14a859706b20dac01a40b39abe02cc1b6825e8ab318b42d385988aab02c415345518d16311a2a4c5110955151e0de8a908a7f15bc38c4539809e047a09dc429104204ea299c41910c60d6c235452f831e249a28ccafd08ca2c1a27fc35b051113d62878d4489e719e410544ef88ce2a8a276c2e905de2a0a274ca8b05d62bd2173c8a70c5e164c33482e6887b0bc4177898085cf302c173436785e20bbc4bb41479bd60d9c0a38bb482b3409c0ac80790cd200b20ecc4e911fa207459e40b18cd602c2012c68b004900ae2f181d8803b00ac00e41ff887a07fa139c27300910c0628d8300887b15cc21e44038cde100a130c50304c107e628d81f88417142c34741af892a082a00ec01d035d05565e2815489d718ac7af437d8a360df206cc0d91d7105664538158864f2f14193433f867e15ac2c344e99362245c0e289d289cf015c7cd43c389ce0bb41e144e7933a0bac4c044d189a22a341758af689a30bbc1748a84899f263c1798a7684e7218c13944cd951a0bcc4d544cb899626a41798a8a89970bbc178897e8933126457a82ed1351126617882e913350b4e342866909320a22102c66b05460b4a077c0ef040913163368f2f096232f2256c86306a701241a9900e89330e5c2e7448d9d6212541a744818cd60b4e16980b088fb2ba42858aee81630a540d580b1051111e64b482f313c910fe21f896105e6277223bc6a3112507de0fb82de83070cf40c144758d463802238c47113420bc457d447392aa19b2238c2e905da26c2237c5211edd11360238a048837395427f42fb85f635c20a9c153083613ec3358efa8837054c27e416582ca31ec7bc8d74877b106c1de4309942a175450b41b7836e0c245b743bd877a2722073c0e7089a26c21b1c44112c60bbc4ae435386c60d4c144446d829612546638bb288d70a9415581150511117e00b82a888bb243c28985111351087e10f8a430a1e259a20dc5130a222702017c295005d0f8e20d851307c5110e2218cc1149d11664b88515148d11563188fa288a71f8c39b8c2d075630da227cc23184a0ea4711444d85e62a4a224c97305e627ba221c5130a1625b2220c2f305e2277a21fc2ed05d6257221ec3590b210a3e849828e886f03d408d441b947e14544b443e38a22259a0a3c573028d011e02383d78ba216ba147c21304d6092a142ca670a1629520bac1750a16143451f4175851e293a0a3c5750355039e17782f1130d025674c87d90f4e1f4438987d3038a19bc28782f11d4a152c3aa843501c2068c12c8ead1e5a1ba43128095050a1c240918dd702ea039c0a342258c4234a20e6c1cd044a0bb41798a80877b14545b6437f891e134a184c51116ed052e24a814a82af124428c80f382ae03cc27e428f8a161444521425d892219b212ac52d1c1d06ae08c81aa844b0bc40e641258cee140c2988be8808f1a2c75e868b008e136c20340479c721a2402385df0d1608942038a67145625cc1c98933024a135c52a4125837e143c08390171b9e14b433b810711363a6452f87d9092a1c1409284d2844b1a2c02385df080e299c51584d714aa19dc02385df126607145d1852d05ee14c450c86e514bd082614c88e7219d079650c842713dd011e345840709b6011a0d5c113006904de10e89ea824b047409b404794c61a2c75e804703561a2c203839309ae2dec0f28b43024a38f20f2c1e512b50496148869d0ba204540d38125041e36420f2c1c50cee0bdc5d18b190a5a14c43728b82808f06ac34e82911d76011c51382cf1c7a39ac08281a70cee29442858d5514b614c466e87890fe1011e17b8047142a104452d41b78a1a142c5b640478a0619dc29880470c8a2fa20d5ca6314da25bc0db82cf035506de73e81b68357289c12a81aa83b70f2c0af41d58aee1c620dbce39144e0bdc50a41ab851e289a012c4070049049607b8b72821f125c1a740c38a620dfc54c405d81e6046a012cef90fb21e9c3e881d5038228dc20e805d0cde009454f810f16b20f544dd82f3018618a40f2410f8cee063c5a786291ca22d74285868f0f2a40dc5ad833d036d009620e8ef903aa070451b810f024a06ac0ed8d450c523e8c8198119096a00944b283ef0a1228ca0edc7d10d4608220dcc3ed004906ae51b81d51df21f4402e810f0c5239440928209035610dc4db4125883a017408786291ca20f54272410f83aa070420e810f1a8a06e409281da837307540e0810f1a8a107477c81b912ca145451741b98526403c65381b8821f3be43e881d5146e1a8c104841d07aa)) (q (ReplayFast.packedGroup 6 0x46be800100420b5401f80388037104c30a40018002006c03f80010152006e011830f0002006c108836f1f66045c02a401b80460c3c00080390a4632e402c81d3030e091c12090531f8a0a1c34a80c7200e006c1da405985aa00840008023007217ec1878cb9059e044408a82a320a601641219007083a02ac16486948157148c23f84451d5e14ec40640599f8a1a5402d805880470004011807f00460004054c2d504e6139203fc6271971016625d84c30cd900e6000804905aa1392011c2cf05aa016420e8001007208441b78cb309aa121408b8021004618ac7dd8313031a061c04e82770dc6016c30a8ea901b1008e16782d500b2107420385fb000200e4108836f196613542428117067a008405482a90dc642440c680230366074418988bd01b218642f88ea9040a00341ef89e3028627a202cc00100720f541b7403980020b54024841f09c90006000803900420b546be803f9e4a075a01cc00101660c4416a8039007e16d42724039800202cc18882d50072394c3188fa309c900e602c8001007202cc188830f05aa0b3c03f903303861074290819e80ff02cc188803900b20004187802105aa0b3c5d5827d084a131c25e84c90982410c07780bb193214842b24059800202cc79e8d7d0905000600080390b5d002625a8dd0800302cc02c836f09660c44356862b059e0b5402c836f096a40cc20e80b309aa1214188830f1e2e16ec01c8275015a353c00484c9080e000403f400980b20dbc25a90331e2e02cc6a780ad059e0b5420e82a90cd2199426a84b3090a0c4418785bb196600e413a827100123cf403f800102ba04b486080c71d8e185a03fc0cf069a32b46e9816d1a190006000813518060acc11b8c1280b301fc01c82cf05aa02cc1878059080e17240b584c90aba0a0c25e84c7217a0084093816b0992157415180ab02d63e14813802d00b502ae0ce8c331b8a37ec2f380d680b302cc01c807f061e0b5416784070b9205ac26384c90aba01640558f3d073600c400f833502360a4c07f40ab80fe00e416782d5016617240b584070992157418790270156049e81980ff87d60de2055c021054604642f44059815601fc01c82cf05aa17240b58021072e03fc1548059051103fe03f8039059e0b5405985c902d6131c25e80ef05460d3a077c26b217902ee81381270232016203fc07f090a18ac3f7407f9f8a02ca01cc02105aa0a5c29f807f0b220a5c05981df0b1e3ecc1ed82d5059e02cc18782970a7e40cc010807f0552199414a83110b7613940ef858f1f66145c07f85f90b3619a42c085d104ea1694118824f0b6218cc2e5840f007202ec0b281e103fa098c07745cb90e2103e4b9896712ea257c30e840e8b6334cc2ab860e8b4b0a548198d4f1f4a19a4308453f852e0b54151853f0b220b540598311052e0a8c29f830f1ba213942fc85a70d0a3e642b786ab1f8a19b425d85648a7f14fc2fc4591807e13922b0cdd3074e372a1bcc92105fe247a09ac13506f10ace5f08bcb17622fec15987ca826b04d40998cbe8abb175c5f044478b4a29d2000c0011bfa31d2215c577021d0fae2d885e71bfa0eb45e5434f8d0a15dc7c285ca852f0b542fd410f917e043c01a41c9875a0e9c70641778bee121413e40b382ee02cc35c86271ffa157418e4177816635f40bb419f859215920bbc2d50bf6101c05986b9059e0c1c26a836f02ee0aa414b831d1ed2067c754819d0391067e1b7819d1866379c6ae8dfb19fa0784098819e82ef02cc26a836f05aa17ec20386b9059e0a8c18e81770ac215747fe834f083a3f240b58d651f0a186431586050b210d3e15186b90bb60b7c3038fca84fb05ac2e442058aee10347a58616839330cc6f38e1104fa3822059c2d5016607240a384e4839302cc01082d50392075e154820509c9072616a84e505aa3c940e486a9204e0464151802107d60b542fd86a701660b3c2e481d70846410c0b541d7859e072435490270d4e02cc1e6812d03ae120c1f384830896111c7318e2506fe198430741d791fe10aa0e4c2d509ca02cc3148fa28167008416a82cf069e0aa48198297052a139403f841d01660c4c7428f6908fe075c06cc5fb080e17fc6228e171a1a35b45e48e0281670b3c16a834f20660084272807f083a0aa43358307063a1aa425c84850bf6101c19e85ff188a2e6c6f78dd31c2e343412c81c9026a0364405892680ff01fc05945ff8bfe11842338a488bff299c2318a428b63311487b8dd2859313040b541278d0a0b2415a81268b2300344f885910b610d3e16a84e50232409c2478f2505460084167834f0bf202dc24285c902d617a602d8f848bcf371461981331ab91066431855508310846293852906dd075e2dd81d7042117766fe8be08bb70c740a784a0821328bc4f08a3d12ca14541798d44816f02dc08c81088baf35b41d68d5c85672f841598c0e892719ac24981ab0551173e0ef85fa854f167c048832d054d0d361a6895708c625420b3c16717b1173678983188b93009451e42a785120a9a1a6c46108ce254a10ac3ab0839000e24283cd042a0d3400145c783be0a847c640cf9232246c48a8463019d170e35b867f1dfe0c622e0c6110c26024402d45bf9e7236122ddceff063916e602b843686eb015c1ba44098812364a2d1c5a31b7516c621f8d4488e70414151847283af) (ReplayFast.packedGroup 6 0x2004c009039a0f8c0bcc5af0ba2098c6a2400983be05e41b0800905510de64f586251489023e0e6808b80762392006c08f0d3a022c006436f8c5a15bc2dc859686db15c42dc81de836b023c04580bd03690da6315805b011e3d72006c00d10850d3e316834f0b250d6e2bb88fa80a7014c81940cd87d203321a7c85f0bf1090e474824306b2156214ac295194903c650c8a0f142a284c0788a0c869b2de40c78b7086772b9c0c78ae083a7074c500432f89c20002191c9ef05d60b4a13ec9e5147e09f452a431b8636289a184c30913e6285433d826e8637287c512806f144109be5078a1304de2832164c2d708310a0e14182c914d90c6650189ff140219e430d820a85730c3c4a6868f02460ae44e189cd00de276218acb17134a09944a5430f962e2c0c58c806f16190b764b7896d12d201bc4b342d394e2299c2798a5485970ba41788960859318741b442b9962e0bb44ea42b58c3e186c4f542b385ae16720e9c9fb13fe27e40e98a028547199c307429d8776077a14bc6210c362b92143c1fb0bf10a0e310836884fb0bac14e4179906205e40ef426384c627bc3128a4884ef16bc0ef83610bf109c62c585090a262932136ca631486293c636818e84d706b44d7868e84d3174415c42638c3e18744f142478d0a325c236418b8c3e062a0e4cc190392114a121c62d0cd220f4144412d825a00d2120d0f711a908de1138f5c8363409c08c81b0845f0fb41a8838c82f70a4c081d033205205ec081405389d6014c081421586b606aa108c5710c4e20c423582a5065a0cbc332822e825b0f2c096420585ee156a059c0b3035500e60e2803883fb011c6a241b19a2206c20f0c5690b55075e31a83228387070c28985091551074e2ea806e839f251c5848b0f113626820e1c9810a0a260a0dcc50b162902ee5e28119035618a405d403983762612001c003007106b60d6861f0c462d0a0d6ca950c362a4a06bc0d7035a07144eb41438c42188c54540d981b2050c54b41b180b609720a1c0d9028506b64a780d71365067e59382f915b500563008ced075a00520cec349119a02d20c6c6e305c1062e17787c4831312d42d041818706142456082f905fe0e1200fc01f1576186c55c40cf819e246a09ac1350bba2f2a055c57f0155000e001861b127905e61b684fe82ef05dc17f82f915e905de55e82f7158905b630d8623131102ae02d80ab011e1702063cbef018e36d20b2c3510c520fb423d8f8282bb125c5b1415985de2d9a055c05b0c1217f405e80aa82af13b4274414385e2262a096c3f30675049e199838b03e503fe67382f705f22afa078c5df00dd03be21e84cc81b30bcc17789b281af06f40dd8b40819f25640df894e818f0e8c6db40bb86ae06e47d140b78b462fba059c3f302ad02b646e8376815715f42e08e7b0c8502a61f68faa80ff0fc429d407d8292128202cc6a9062a062201dc03b0c3e187430d8aa4807700ec55b862516e900ee3108623154d00e60018940803f187c3118b88803319943358efc8007187c311895a800301f471c80030032000481240198006000400c801f0a6618bc15584e5209206040e7401f800200e400180190d6e215424284d906de007c02c803b0b7d0166048808b0316233a01dc36f00fd007e001803909b2006435b885506de00042df846b006600c400f85f5056a0e5c2e18d8908a2073c0e88321063100e6001800119de139200cc0191eee000c000846b0ae639642998039052619b434084e48073000401c86b7063200647bb8003000211ac0198d4f003e00c42e340398006000400c853309c900660008039003216fc2724019803200042fd86b7063100e6001800119dd00660008003054a199433582ab022a3ddc67784e51b0a03bc02c85f4800738e400c80010556000c35c803921ea167425b81588073000c00082a50cca1ae415580191ca619a426e85fb080e13542dc83c48033000400186b90632000473e82a5052a353c143826d00020a9433480031cfa0aac35c831b1f923594332866b01e23e748358616800700047d7800100721adc00184d90b3a00ea001c0010072000c3408e448007000415280190072000405486b705ba18c433482930b9a02ac2cf80a1049e09441348003084a182c33f84c10002136405640b1949e14c452640ad883a02b467882ff1432119c50940ad93fa257c4ff89fb123e0b2c4f940ab8d0219a426c8437055502a635b803b80760c6201fcf97085500e671c84e50032000401c8f77007e410c2928f77054a008c0588395090618a4211403f872e15e405887188073000400c80390bf2000473e82a5204e35fc20e86650aaa05ac1e6812d1cc60dfa01cc2a5028e17ec13840199c7200fc00c80010d02361426c82ab1f36007c01c839b0bd6000473e868109b20aac08284e71b0a253403f819d146e28c45058a3b12ca186c17681ac80ff12140ce85ff199100ee01d831a8033000401f86811b0a1364273801903be17d200cc2a50cd21adc26c802f0b860c6415584d91f36014c00c82a50cd61a047d28039064205e4315852b049e14f4305841a80b33e941694055896a077a01fc4e500020aac01f82931afe00fc14a8293090a00040d580550bf20164195821480b317e408984b5016e05da02ac39704e212d42e7403f80020a9201cce85039d008e2cf81b08003)))) (q (q (ReplayFast.packedGroup 6 0x28ac17c844c83db01fc34581ed0a2a257c62382ff12c107b63108d4483af2efc1cf85a883a70d240eb41d1820a160a0c7c57f03d9056e2bd815a815315f4054417f8a0a3202091c513044103c628483f480cf085403340c58c360e1a03fc0c500fe03c42ef812302f609b2091c5df00a609b2078c07f1df21f5c36680011c7219dc0628079026e048c3198237095a05ec078827511be0c3c17f833b15d601bc57240f1818a18ac03f823702f6000425681230c660ac429681371c72038c433824b013a089c06f80f1081a074418e86a900ce05fc17f8cea81e301e407882ff03a505fe03c80f0824704dc062823707b238e43458079000205fc77f827502f612b477c87d70d9a19dc091827d11be37fc31a818f06b63be43eb86cd11be18d433b834d076e0bfc571418f8d1614641ad818f160109f633b827c82ff0f6431580e310ce092c1e4809d1d52037c02d80350c1e0cb4199817f07ba23ec2f940df8062044406f427d94aa063c524426f962214c418a4237818a014c09b8ef90fa2000471c867700f2048c26b8079129a0ae407883b905b9069e33b8b11161a269444d894a82470a5c30d82ff070d01fe0628079034e1a743158001024612b465d90190fa21e245288a6300fe296c11b8a448247000426b8079148a01e41de80c500a619dc136861d142a048c4b7426d889a094e17f8a18834f38e40d34237907604941fc8120834f01e45228079034e031411b817b1df21f643d387d70d9a2854531825302021ac435e425385fe2bca11bc05300f20a0c11b824380f228520d3c1a7039f01e452241a7800213840628cbb018a01e40d3862b00a610e40e7823791b625ba0e7c677039d069e30e8619197201e4579805305fe2c62062ce3900f21a2c0d3869d080e00ec11980c50bbe292433b823714aa0d4c22489730a2a23aa11bc5df0a220d24475847705d604140dbd0331431031603c81a70d3a1a2c2038233007619dc062835309c22e4c47582f312dd031633b8079034e03143458407046600ec26d81b711d6406417582f314a2298c50a896f052640cc23a811114b61474136423393d6177c4f741a78002135c09b80c504a605d403c8f770cee3be41bc82330fa21f6417582370f4e09bc73e9033034e090c51f8a4f14aa1af429686e50161090e3c481750485094e09b8175018a01e452889eb06f20bac1798a1504a625ba136c29301fa1232002c29301fa0544002806484a73be43e887891eee39f481981a704871a1423942379df21f4433b83e306f210bc23c818f12cd08ce4f180eb13c904de26d8000818b0dfc03c868b1d7a031433b807904da04dc01d81751df21f5c36687d10cde08dc7a7842705ba0c241198a3f14a60dec52a423385263be43e882330f2a31f4520423793c6063c4f2413780f23be43eb86cd14d629141bd8a6c818b01e401d8ef90fa21f5c3668137046e090c1198a49018a291a121ca53018a295211bca6b14da03163f980c5177d04de77c87d30fa201e401d866f00120f8c8198d45020a11e422481370b32259c10e89e2826f04dc4b74215811a024427d420d8a2228c20fdc6cd02c5059e0b3828e82c7058c61c81f38c66384a0ebc66f0f721f445ee868c835f083c1664179a0a2433c84988e30585056e14d825281a7119c092407f8296147403f81af0642088c125406387de050428d806303e6115c064815a80f70fbc0a081f30896034a03cc00d114e051c173821100f201ec1e7800082cf424c10683d280f7003403d8291028e302c453821100f20b9c139813b02ce17b43438fb682cf00340a3807b1f5e229c10880791d260b9a03dc1470d1600344538211194a0b9c03d8079052a07ec2fc82430aa209cc1eb8ef90fa21e2419e8167020a05dc2a480fe82cf1a2c08f414783be15c40a38001001a0f3c78741478ae21a2c006811f00ae18bc4538f0f02ce17b40bc8147046e08520bcc11f05663744343836e82cf0034787868b079e17e2006c00d03bd023e4f18a4703ae287a006c00d011e1a2c0b38bc5042240cc14985af0bda000465286871e5e005c10781ec82cf023c006903302222f1410882930d1607fc2d781ed050d00360ef833d011e05e414882a9001a1a1c60588310222019424381051c7209cc1eb816682f3077c00681790002189c1cc400d801a077a108c6690ae615d422f400d801a0d7419e808f04fa0a44154810504e60f5c77c87d10f12136c108400d84fa38e4146808f05220aa4088868b0bf20034047827304fa0a441548cbd0662307a13ec179011e20c400083550cee0f5c34687d10f120d9414482a9020a0d7419e82730c4e32e4108c1750956294c13e8a0e82f3023c34582d70421059e2538360811f023c0bc868702ce0d3c1b69032869f023c71c817902ce0a441eb81df17b20cf42438ef90fa21e241b084a30a26258417b896283ff424c16f4179870a077c1b28167011e0a440bc805d206505e60b3868b0ae20d3c0bc400d801a07fa1c5cec912c50e16345838280bb017417043619f1228820b3c1df011e0d84148816686c31a2c1b083838bf216ba102c2050b19023e047855103be00041e785ae811f00244fa800101170d740ef40098012023c21f808b0002135c1f1408f811e0f8c26a821e86f319dc77c868f0fa20de45c383c0801300241bf817987c610fc0bc437f89ae) (q (ReplayFast.packedGroup 6 0x1f4046805910cd01f600080c50a523d34058807d08d503161f683510afa0e32058c00102220454062805b045e11aa03ec313209d01ae6be800109ae3ddc00c8123023a01f4093806b0032012c77c83f701620a4c31180e705a6299c23a8a5e81cf188c000839d02aa2994434886d14b218d407389fe82ab188c33b8795041629742c4863502a9049e2be857f002e40ca058c62314aa294c03688ed0fe60cf422d87ed01610476091811d024e18a477c87cf1c921f4400c800102de109c28582ff13fd05be3458a1307261a140b7863305623bb42968247142104760918623024e04742c0818105d60bfc18c41818c4619dc50b8a130b1218d41058155847208ea093c9fb05fe283a091cef90fb21e9c09189e513d2000400c850b0f2a279c0aa804a8247276c17f89dc823b0c8c50c40f38332074a077c3ad0a9903361c78126818b18c42948fb3085101ae206806a81530fbc655406b8c5241a4307822b0199012e29483ef02821b140a8815300d5008601083168033006402585df0429014e17c8a2a8097012c804801913e9012e00c836300120064345804b0d763d34280805311ae19dc2c082f904d5014e00c83670361012e3458019188e014c17c8019039a012c0c081b080a7012c34580190cee16040d68c47039a0604347404ba0720022010c22d064d006600485810032177c6be8677089a25cc533850f1d321f4421782332012094a00ccef90f9e39243e88789001203bc00081f3009602a417680c5003219a42be857f0aee0a941548021020a06ac80581a714223bb466e863500a5006606280ef01520bb40048d7d000207cc0258ef90f9e39243458581043e4024137821720120bb4350868b01e6000477c87d90e0a1f5c36686770562194c296854309ae1a1458281230032047410c8944824719b424381231289087e06280ef01520bb40048d7d000207cc0258ef90f9e3924804826f14223bb4298863504ca2522062c0ef01520bb400480c503e5039e77c87d70d9a0ac43298bc10606068c29a80e11ccd03166be9009142502a6004800103e6012c77c87cf1c921f443c480e7015219a42be857f0aee25ac77682a50552008408281ab19ba273431a89ca8153039c00480ef0d4200040f9804b0c523be43e78e490fa21e4c2c080c5043e3e5c054421f8d16085e77680f38c663d2c79d40a9939e264c05482ff133d0316004862912d63bb4319860f1be60f7c06284f10c6a0b6c4d240e7801235f44b6404b87de146c75890090602085c144804b0cce03cc154404b8096039c11383ca842f02841af879a83e700040048d7d01de18a477c87cf1c921f443c987d31eee087c0f982f305da088411b8577042e15dc0008677150e0a4c49c84d70d0a2aa43368487024508de0048ef901de087c6be80011eee07cc17982210f9e39244f38eed0a62099449f8635128108860008d7d0cee2abc26b893b11362aaa0f9cef912da1a8c3e78e490fa21e4c3c487d3001225ac77685310c66072c11086690afe0aa408281ab19ba07cc5c683c2844318a410bc4d7042d087e0048d7d01de1a8c77c87d90f4e0884179821f13d108866be8ef90fb21e9c4b6821f8442087c00042179dda18cc0f6860f09120f7c1e18293171d07ce2448968815308a40548629201637cc1018633014209345e041ed9dda07cc80a40ef81de00040f684d7088507b600080ef1df21f445c38d450c36085c0f68a67046e0bfc804826e846f186c2c0816d156214c4132800283db351430d81ec842f351430d8217046e40246a2861b04a508de0048ef90fb21e9c5788221043f055410f4221892a039a10fc3ef0cce19a41be82a8842f351430d8ef90fa22e1c4f741558cce15f42bf83c706be0552102c2050a0614244c24205955e143c4c141ed95da265c578853104ca250a0d8cef90fa22e1c6a2861b14f903be6be800881cf0504811863319d103164ca82ff134502ce1a3812080a7272c1768b0a80770a7c0c74009807601fc03c80b300120a4402990af03da03140734053807601e41de8009008e01fc073805308e23512073c04701ce3512004c03b00fe01e434580ef188e00240d881ed89aa2e4a077c07f00f21a2c01d83bd01de06c603f80790076014c23888e481df311c00440c5805a409c1b440b380f20a0a01dc0b3007601fc11040b380fe07b401d80b305220aa408c9027091e1a2403290af178a0da40e640b3807607b4023807f0166014c07580ee816703ac234408f869212a201dc0c50362014c01d81ed0166011c03f8ef91a8a1f5c36689670a1229048198119204e2f1414884910682023c52441b1816601fc50f82f7141903160f6803b008e0f8c6a2403b816601fc03c80c500a600ea062c07902120bdc06241098c362cc2059c0b3043e08da059c24b046e02cc12585070a2a07b44b590330232147c8138053178a39f4148807f092206c41a082bd031e019c296895d12c625cc10b8458816707b4148807f021218ac01682a91eba06d411380b3040904260238ef90fa21eac283851505221884345896b021201b42c3856704ba1a1c22c41098c420d1427081088497092c0f64237846e07b2125c3e3046f18840fe42218996014c24c41ed83da01fc3458221188e0b2a110c07f03da258c176844100a628220f6c1ed13f201fc17c8a1e83db07b42ef807f042b) (ReplayFast.packedGroup 6 0x1eb476883450ace058a01ec7890f2605ca013d033000b07b40c9807b00f2101c2fd807b009e07b400080051476216c50e81c1006e19dc60e8bc11bfe079431c8267007a0bf482b40059cfa092c156840700f601b4000829305b203740028933004e24c2002c2931cfa092c03680dd03fe063c077807b20321f443d5800514da29c45d783bf068e292452a80bb822e02ea002c00100f640643ed875b0fae1b343e88e7d04960ab420385fb01de01b402781ed05262f1416c861f0266009c51486870aee097407a800502dd04ce4038e4304f206cc60e8133074e132470a40ef80f601b4000829305b227844f785e500f239f412582ad004e27b406ec5771aa901ee4f8800100f628b205cc22d02b501ee177800107c201b40f68a3d042a02e42fd840714de2e5c705824b00f6295c1a38e1102ea329c2d0407b94ea2f140898119022e12440af805b12ea01ec0d58a4a817300040368293017212446238bd904ed02e62b8806d052639f42d781df049617e402b8687086e02a4262406d83da000405c85fb00f201b45168a6114ae077c0c9833d042a05644f8406d9cfa02e42fd806d04960a4c2578bd8817339f4125806d0d0e013c08281ed00020a4c2bb85af032619b420380dd017206940a78c1d1c2203bc0c08e87146506061d18f851c2903be52a8a31056a03ba0a7c21f20321f443c48181029e09e40388a5f0a0a29520a7c9e719ba279205cc293178a02e42494037947600dc50e40dd9cfa16bc203806d03da064c00083e10496013c1498001126a28b406e82bb05c2095c0a78db081bb0a4c2bb8f851b2101b60f680010706101c0c9806d14e629bc53a8a2d14c227c433886350316140c2828a6909aa295a036ce7d03da092c156829303fe064c0c78383080e04140f986790d1a1f443d5810505260b640008027147629b452f83bf1d0e292452a900f0175009e33c868d0fae1b343da8635056a1fcc5df823b086a087c2b4806d03c2075c030885b01ba009a0f9c00114ba28a453889ed1d0e0ad41778d4514a61424807897083db000407c8f09052607da0dcc6350bb22f020d8cdcb1b8a0e8c5fd41ab88c60d1440541a784a601620c1c001023d04be0978bda82eb295c04e81a682d30cf4134410d891207b2008c2b50506186c52881690d3e40643e887890f2605cc0d587d10f12028c34f879b021a004412a902282e712240c1416982d205d40b986770356186c44d896e8357186c52d41758c3629420b4c61b02e605a452841738c3624ba0b4c69f02e640643e88789094a196c0b441738c3605ca0b4ce990fa21e2430d869f02d20cf42558173820e25ba0b4c4871d321f643d3861b0d3e05a408383c72072274a0b4ce990c361f643d387d10e261a7c30c86a120463a3c3f6879b078e153c09f809302e6274a0a0c6790b2a16aa022c26b21e5001e0b4804507fe001a04ec1750886027402581aa813b027417f8140813b027422181b102ea18a40f18420836305d40dc81b111d200020d8c1b1037338e40dc41b183621a2c14e41b98362016423e84430356012c17f81b8836306c40ba814508850506509850b141d00461f786310282184c333822300223a3a0dcc1b9161107ae0a8902a813b27ec28589fe80cf18ac1288f65013a019a0f4c62d0d0607a42b781f3092a19b2008c529002207ac27b40bf827602fc108426b8bde000205fc091017e20e40088ce106ba120a108c62f0422165c1ae80010275085e0de821684c3137c000425b837a143c2a54257836604ca126c24d04ae0ea41d28bf684af371c1d88bf284a70b3c73e4179859e05e20fcd00903f1087e10f8a26835f19ac33181ae845308a45af424d8ac22fea125c00105ad08ce51682f71435054e12b8cfe81cf08cc1d083af17e501ee28d862900c601ea054c51d07de02a436281530cce039a0fdc77f03f5091e316885e83db1f443e787931c9207b211cc22f13ee000450e823905ee37dc505422f800208ba11cca1d14760a344f082791b5508de111824e846736fc1d48bf0845f0be450e42259222144c494413387ca0c2c0998c1c804f28ec50e802713c104c666d8bf70262349a110c22108c2118c559422189de2a9a10fc9eb04f229b2096c3731ba637643248db0819b033409642198c5e15d42cb4217a0763a6c66e421594ea187c4f8420b867a0982104c5450fee23420f9c35906d6096a0f2c4070bf637820e9c671044905e60bc8687041106c6534850b14ad06ae0d58a4f0a0a29620d5c50318fd069e4de865d0815066631a90a48303288466e8a2282df28841b1838a80d70d4403540078ebe001a033c22700cd03ce30d851101e505561a383451651048e3148ba902460082093c62907da0d447c141238c520d5c1f68f82823b14a404f883e8163016400c868b059202c43148019024604742b18e56824702c4314812300310476345805905ae02c400c8581024e00942fd85b7023a113c1d5809f1e6d049e26d80b08247157c72b411d8c5214a473a842d1fbe0fb41ba40e78c52183c1e88faa8163016431480190d161082046c3ed006901f6111828a809702a4333804a80d718a42948dc919c20fb42354059826e01fc02c90190fa2000400c84d70bbe299c34585811d7a15dc34e8a55050a01f40f2804b0f2a297a033c51d198e019a02cc07f003214a403580a31e9a))) (q (q (ReplayFast.packedGroup 6 0xc401182ef0d76011c2c08fa90635008e0238022806301642c0800d0bbe02c401882ef063500c62ef8023813a188c6a240138a5218a47c1842d013e0192005c1610032188c17980471a8a05842878e391592289403d87db0eb6201c0064007800e044c26a81dc800f00b416b8007022600b426a808c800f001c026811309ae00b40058a370032067a005c4d709aa32240898231090a36ec0058db7013206246da400b8016013c05b400b86562e7a003c02d09ae044c26a82d703ba023466a804d1912008c6db80071b720c940208231090a36ec06a83fb01361b8477080130b6e342a003c02d0226135404681dd05ae01340118db71912135c24f800b00a200c465981911b6a001c6dd4051805a135c08984d5001602340ee82d7009a008c6db8c89091e127c02884b91b6a001c2048dba80a33c5c15090c11cb6014406482291a161072005c2d700163c5c1534023822613540ee84d704621324260805f0122155c82181d50046002a02fcf811b7234846de81a119aa039402f8c89008236ec06a824907f6026c3708ecf060604a2026c113014e00b416b84d50226135c016804d03ba3fcc04680c71a9a1072063c0b71f02031a09ec32104a1044e26b8001022504c612081308227149c26c84d501af1aec218408d819e00640ec406581220232016c10b091e3504148802d0c56044c03240cf81ae033a05ac0b50cba023a096c00d159204b2081c1dd027a00da01cc039020504f6564824c8207244c49b81bf127500e601c854712f502fe3388f5881531884288834903a20aa2035c10300d602a449a8145124602a449a81e3029d02a6054813d001902a6054810300d6204c04e811709020aa2054c4d5125201ac00681030c5235f46718923126a04f4282892b01520bdc490406b924e02fc130806a817f248c493806b017e040c409846b0afa053c099c291183d02fe49182d1029d01ae05f892f001a186c081806b0ce224d42ef8ef90fa2074c3dc892d0a2224a408b832f023d040e006810304c2248c099814f85f2247a099c00d03c6040e05f892f0c36040c112806b026624d209ec0bf125e186c03581338bbe3512081c91100d602fc49784d7006e040c2f18677001a186c1fe84d51259040e49a84d70002248c48880bf125e003430d80370ce20e44271892c80d7040c03584d7125101ae035813d026624d209ec0bf125e04de2ef800c80d702fc4978133126a19dc2978133126a02fc49780b100d6247417782eb1246094c490406b826624d405f892f0162040c409813712420ba4176892312220b3c035846a826f04cc49a80bf125e069c491813b05e22442099c4df0207000449182e912420bc4488829305de040c48e40e780d2160a05fc0e709ba24b4073813712520274339800d0b5e17442f785eb006e24c423380bf122204cc09e89270c3a066209ec0e7026e16bc2f780bf122204cc006892d006e1a4c2f585d1125219cc04e814f0c3e04f448e414f88ce0664498413385e204ca05fc00d017e039c2d781370bde00dc34b85d1013a24a42b88627029e249c1a190eb125604840fd878c829f039c2d786971e91051e6058328827b15c46f684370ad502fe30e861f124e02fc48e413789b2039a099c2611245039e03c893480a7039c0d8400d801a28ac02982f914090036006826114e9014e00681e314e900360068a2b00a6016403c8a6c80a7003471c8a2a801b1a2c0068a67060e1aec17c8a05052201ec3ec87a700a624cc0e282f7143240ec52f84951aaa43ac3018caa80a71a2c02941198c5a097a003c39f000d03ee083821681bf18ac11b408f8a22023a014c02901bd037617780dc80c718ac03140ef856e07fa06ec61f047d02ae288819c80cb15dc055400d9266003426e806480a70194499400d801a137453a400d801a014c52a813714560be450280fb1d0e297c65382f71431014e006813714560be47358a04801b0034502813700a5003607780dd09aa29541688a75001a141452f813714560bdc0548a18801b01ec3e88137145627bc038800d14d903be09b8a2b01ba27bc17784d514aa2924131851105a207f453a40dd85a229d403c82d114ea011c26a8a5514da03740758a4881bb04dc09d406594ea25cc33b806514aa144c44d80dd2032297c3e887891cf201e4536842f069227bc0fc8a4880cb29d40998a6d00320a4407781130232220c247868900c904ce0a38a7481df29b400c8e3d14560bdc0db40dd92e6041c28990190fa21f643ed87890e0a1d6c73c807914da00641a3842f069638f451581bb05e20c3417d813c812b02d41a4878e806f08bc4fb81e3000200dc623841c806f000450e809513c20bbc01b8a3d00f228dc33b8a2f0c42002402382910d1e403c10640958002287404a82f71415025601b8a3d02f6002201bc001143a00dc4b282f1012a28d451e807901de28da01bc13b143a27841778095146a28f401b80ef146e0f5c51d861f0cee21746ff8bc101ba116c3198a0b1056072c01040958a8228d451e8a1d10ae216c49281c5026625940ee82f104720b5c0238ef909ea09943ec86af0f4e02543aa864f04b504ce51e8a1d146a071480c82f70fb2282c3d3903b009628ca077c001147a16042038a3b0c36351426a8a310a0a144c519896501ba02a450540dd85ee287203dc0471df101b630e86cd0efe) (ReplayFast.packedGroup 6 0x2982036c06d1cfa00644b582f105e601b41679009151d01be0378a2305e225aa037c06d05aa39f2036c96b05da2842022c06d015e01e403782ed135a01144e8406f95f20114589406d92d6402417989e680d30be4513406589ae0052031c76f005900e612c80e10071017e244853104160482024c29f060901060358041006d003e31a85d30ad2186c156807b02821fcc0dc85890fae054c3da86cd1dde16a45df843301c2003a021c53105e901060988135049a0ec41d2812f1785003e00787f88073003c796402d801e1bc200ec00f0dd9005601b80059f5e0b4400a801d0086000401c802d0fde0014313862b08b6012200ec015005a1fbc3148faf05a200742e7802d0d0e01042bb85c5089611fa016cfaf005a0b4400e804102d600042fd85a700f218bc1f0828d0391012600682b504663d4c2a6827911da28a201ccfaf05a2060a016cfaf05a2000429c40159f5e0b4400e8041052200042728049005a0774154804f0072014c00a84850ab217ea01cc0cf00f200e200ec2910552017c00e829100ca0b04031406585220b1400e805f05220afc031cf2f03dd017e00e82910ae212fa00ecfaf05a200742fc810b1f5e007402f8291201e1a1c1688f2f034a2f6403c888b035e005a02fc0570d0e017c2d0811b0ade03d202fc687052212c41668687052216cc3364039819e00e400581d8803b0a4400e86871e5e0aa402b84b506e1007614881391f5e0104148801d0d120b3410980bd05520b4434484e50522015c07b84d30aa606942378ce48087011c223404180820cdc09940418d120a4426484bd059a01041cd80cb0329010614884c91f0a16f465b4013841e089c868400f801e004c3e880408027010c3a180130106021c00680dd1081010e804884d05ee004a020ce990cee003a015ce3900b1004e4298013001e016403c8872802738e4429400f8056214c007801300820be444640418026003c44482d105ee39f4447400f801e0be4423400f80262224007802b010a1a0c0068279051a0b441488d87058e39f47ea40138026017c44480410086018c26c8a4e80c723d401588c905e202140448083091203c40dd88248087137444440418082003c419802b05f220da009c00f0056004c41b82f91066010602180631111004e015801305da0bc480488b28027143c02f802b010a02240418013118a13c43cc871b02e206f440c40138056017c4448085011240143888e95008213c4009806385a239f202fc05f0056214a02fc05f05ee402445d405f80be019480282f70e2e1dfc38d850f05e2222400780810112020c140806900da402417c88b9113215c40f4806280db402445a40698ce2208a032d0090085017e315888910da1ad44844043801e00ac41a82f7106d003e444802b09ba003a009c2f91159003e0219033008601940a4829300be004c08a8d83001e1a04034886d038a2042034c0810112020c0438c87191a08b419c831680cb1284021405f8822010a009c0430026104446240139192010c04280890106140c14984f10a621e5c3c9877f0f46136446182e1018215145f2814d08b60cf400988c10502232a021c1e300be010c459405f85ee2132026c6350019010e17f889c8083010446282f7116d010674a8085011213c2015c261111100960e2903a80471a2c02c80250046010c00c4025809a18840058059008202c40128a7b153619ec2f1868d0fae1b34559822117fe195a012c04d0016008c020802514f200ac33b805e804b160433d805f0056009202fc52d0032017c061841c80bf143431085270bc60d14230868d0fa21f643be87a7080a33dc04981b3187d013600580b113c6016400c80230d16010e29380d68047017c02180230162010c5278041188602742c086211e060092021c04100860134654806e809b01042c0802500860c7c02f84890162006402c800b13c60be40268ade808702c451f80650bc6010a032c0410b020092021c621013a00640b0800b00560d142308ef912061f443eb87d90f561df43b887a7067e01cc2008405076633dc21d80d10086025c7f8838880bf027402080b100b2002c02f806516522a345638b1d0c5619ec2f18e990fae01b459a4065816201640328b1b0bc60554084890480cb160403785e30049017e0208059013a02c459684cf149e3c1c590405185d2283a020c05900160104310805109ae027409b8ef91a8a1f44174805f13ca402407f405f8c420d2403780e71425014626b8059144219dc04e80410c420d2402888e500d211da028c04100b2014459f85df01e5014602c806f0bbe282417f8aca808301640588019001601045968a8b09ae2ca480c81770c5607ac5958531021a19a40bf404189ae008c1ce800b008202c44f18add0162006402c90190fa21f3c3ec87931c921e9c17c8ae3114622940268adf0a623bb413f812520761fcc31d819b038d01360f58176808302c400589e30162010417c82968083010404e81371a89010601180b1003204dc31585771df201040868adc80830ba417c8abd08222b7a011c0b105f22b82005c00b06fe008a005c0230d16002c08b811e80630b5c677400b8062002c4b1800b05ee2582018c041003201ec3e887ab0046188c3458031067a002407684d7000901061ea80228063011c1228ba4804700c471c80310016008c17789630d16)) (q (ReplayFast.packedGroup 6 0x1dc75e8569012901ee1298e7d0496135c007807b09121aac1498003181640cc082817d009200fc03b8ebd0ad202ac010402789b6009a03ac63500ed00d601a822d0b821854228807480e3020403f80490526356c22f40458a623024104833d012601c2004c081178a01ec35680091aa601ec2a98044801301ec03e8009010a02240438457054501f611582e2801301ec03f80490106061c0c28203006a0b94004807d010e183426180f4810701ec041808903523c52041c07b014a354c022407f80fe020c04340939a2a01da044c08100f60222048d03300ae077a046c39d070100de2f08036808b13e4022408989f60112043c4fd008902161f8804481070fcc022408182a2011203fc49b008901f624e804480f714740224079892a0112028c10700d5012e02884d5009501460238513001d012e028804b013a135c00086bb11ad014e02980368007000c5374077800629ca039c003046501b6001821480cf000c06c401f8006007a02fc00307c10166001884880a3000c5c0404b80062712023c00312e900f6001898a8073000c534403380062212017c003155900ae0018ab48053000c54b4025800629fa011c003143500860018a4a8033000c4f84013800628b2008c003140d003e0018a568017000c5bf4009998e0112002c629023a049c010400380f2002c0048005000610440224003a0321f643d380030016291400785310d7a0032005c00f000640643e887d90f121e4c3d3800d002225bc3148013008a034c02f800a8027000c008896f000a003c2a0804a8023000c80c87d100220014007866f1e9e40244f5400b801600da008c005001a402415a40058102003c001801300f221d44b78a1514a219dc74c87d10032003400882e905d6289c4f5800500da0112008c00f0a820274008401980060bdc03f8a268027000c00982ed0485004e0068003004a003c2a0809d0026004600888e48027003c0098541013a00a430e802311d20062014cd4502d2065a009c003002601e45354013801e19e42ec83fd0c3a004c011402580f22942011c003039d004e008808b0031003e001808300f2298a005c4d714a1000e01580230016160434580070005002e0019009001e002c02c802302ed003e001900900160164345800f026e19dc34687d1069214443108f0d0b05003e005805901fd002e023801301d6002c01280231419002e71c868b002601ec3e887890f56011c01480030c56428c009807b0f9e39243eb86cd008e008c005869f0a0a011417b845d1662003c5978077005e089c47886331fc60fcc148845e805f14b4001807b0fae1b34023807700fa019a005c02305ee0b6403d87d100062cc400780bf165e126434385770522302c00540299e1a02d2009c013004628fa009c013004b37dc0014013802638e40288a2080270094001807b0fa2074c5278cbb0cde1f4c07480450522302c00c862b036a004c2cd8903067a0aa4014816700b607d4066801680270094001807b0fa2074c5278cbb0cde1f4c074804514a60a440018c0b036a00a40ed801302bd009600480238006006426b80b1018a009471c8022804b18c48518073005d008e05880030c62428c00c80c50046009401a812b0d120a4414782cc8047000c05880231c72009605080e301be0a2a011c00301620a4431890a30d0e15dc005c66d002610aa002c5030079000e01580030106002a001c9df05ee2774041800301020272001c083004601ec3ed875b0fb21e9c2c0800b00660214310861b004a021c0b681ad000622545f68ea5202610d40d180050071021e04180850c36002c5594025810a186c041800b156602142c08003010a021c022808300463dec03d87d90f4e1f443c98789004a050c2948125207614c422d81b3046a048c51040878106236401140858106008c02380331a89020e26d80188067020401984d10d16020c03d87d10522011c05481570032073431484db084100ce1b1868b023e2f140418291022a044401980350afa0dda019cbc500660082041c68b05ae39f409b80b10102055c07584d08103135c00c4071868600da037c2f3177100161ce800480db028c318814b07ce04f200cc015003101a611582de80631aec22a401980f201a43458019000200c401b80690bc63be43e8878901620064000806d147e02cc022841102ed01b63458f0b194a0a4c07f406994020004034404580da288c00084df008901b603881e3008b0114040806e808b01b4530807b0fa2011c040804514460a4400a84ad18160bdc52680a9148218a4851842102ca01140108a1081032984015806d80da2982039c4290a5210c42358311027501c617c89fc808b011453084df00020054037c9fd05f2288a022c083008a020430d806f16220bdc0384045810601140fe807304e2138400a408180f201bc5878081010701e4041407380f201cc041c01914b501ce03c806f00e62c3c040c2f71c722ce2039c07300de0bdc5084073802a011403881fd09ae0272038c61b1c722cea037c293201601b400c807b0fa21d0c0bc8015008a401c10d806f00e21a7c039823d1856297a039c20509c2070a038c06d003201ec3e88045017e2e1c558406f80da401c116801900f61f443c48179008e011451180092066041405d82711a8a01c42c284ab155101b603c8a5a808b011452d806d00de) (ReplayFast.packedGroup 5 0x6098400081e3000500064fa800309be000c007800d001600241498001002a13740c6800503ba2b2473e869900a600440208057000d004620b84150d59001e003805c801f000c00484dd001e00340058001000a040a007c00309ba1212006c003052600342be815c801b00540f38bc5206600ec00b400b8016000c25e82930d020cd45e2845f03e23792005c00300121374000868105263e1419a8577073643247da80f90015002600182930d360a92002c04f2065000e00380031c72001417f8010800b008c0049009000638e400882ff0045000e0078005008e004c0288073094204fc002804b000619cc06d806a800b004c00282f70045000e00680030c3a0082001c61900b2186c001806d003215c46f68119021e0a7200cc5710432089c00d400b83ba04b2004c005001200640058077003e094c00680750002009401380610c3e19f4149804b000e003c02380110ce63b2410e820117fa06643d987c30f16068c15784350caa09ec00e802d0f3a1dbc01487bb0b52122c0464029886a159c2b480030c4e00a408088d30a6d00a60458020804b001c005801f001a187c03b825300ea19f4000804b001e00cc02380110ce63b245fe87b30f86068c181802504f6009c0cc85ab0b5a10d42b680630119009630f802a803f00340058293178a00c4339802f0c3e007c01485710122030417c8377004900c6003800e805f017c033807700961f24366804d00571954013c5d10b5e3af2005c00b200e0a4c3138091045a00fa005c01f000e100c14986850aee19b403c800b00d6136c01380390096011c298806f00d5009e01e802f01f600aa005c01f000e100c0258015080e00040f3806700be23ec3e486330d9a1954006400789b2002c00184d7000e00dc006400786fe001c00584d709b2019400085fb00be0a341258e0a800f002c26c800709aa00c200dc01b049d002e26c84d700ca092c02a82aa801300641798046800b0024313800480130014004808b0002009a004c02719720024005800f0a0a00140068039004211940224027988e0a641708299006a307c0134035829a0a6485181470009009e0028027048e0052013c14d053200248518c0b0069002e139800581fa2f14149800b000a329405c842a801700141498bc5206639f4652811101de016c01d80ac800b002c31484a121460524149800100d2081c002400b804e094c73e824b09ae01ec038800b0042135c024800e8017000c03b802100fa293c00584650085012614985770d0a19b403c848718e6000c5e28293004e40cc22f81050092023c09f87871d2a09fc01c407d8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27844 : (runProg 6 (evenMask 217) (s27844,get4 s27844 0) p27844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h72 h76 h82 h84 h90 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27844 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3935,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R (R Z5096 u20 20) u84 84),Z935,Z935⟩,⟨Z1945,(R Z6803 u82 82),Z1945,Z1945⟩,⟨(R u117 Z2749 117),Z7616,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z194,(R (R (R Z4179 u20 20) u84 84) u120 120),Z194,Z194⟩,⟨(R Z1207 u20 20),Z5222,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6925,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z431 65),(R Z4662 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5537,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2348,Z7153,Z2348,Z2348⟩,Z3430⟩,⟨⟨Z691,Z4927,Z691,Z691⟩,⟨(R Z1787 u43 43),Z5821,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z7320,Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4018 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1049 u53 53),(R (R Z5117 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,(R Z6840 u28 28),Z1969,Z1969⟩,⟨(R u62 Z2789 62),(R Z7746 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,Z4324,Z292,Z292⟩,⟨(R u121 Z1280 121),Z5260,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z6995 u28 28),Z2145,Z2145⟩,(R u62 Z3192 62)⟩,⟨⟨Z499,(R (R (R Z4754 u20 20) u76 76) u84 84),Z499,Z499⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),(R Z7192 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩,⟨⟨(R u7 Z723 7),Z4973,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6715,Z1821,Z1821⟩,⟨Z2623,(R Z7413 u28 28),Z2623,Z2623⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4123 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5140 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6872,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z327 71),Z4427,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,Z5423,Z1387,Z1387⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7054 u82 82),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3319⟩,⟨⟨Z609,(R (R Z4781 u76 76) u120 120),Z609,Z609⟩,⟨Z1720,Z5636,Z1720,Z1720⟩,⟨Z2454,Z7231,Z2454,Z2454⟩,Z3524⟩,⟨⟨Z775,Z5006,Z775,Z775⟩,⟨Z1850,Z6740,Z1850,Z1850⟩,⟨Z2658,Z7463,Z2658,Z2658⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6898,Z2041,Z2041⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z344 7),Z4528,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5457,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u108 Z2279 108),(R Z7084 u82 82),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3375⟩,⟨⟨Z652,(R (R Z4907 u20 20) u84 84),Z652,Z652⟩,⟨Z1752,(R Z5695 u120 120),Z1752,Z1752⟩,⟨(R u108 Z2498 108),Z7273,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R (R Z5061 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z6762,Z1893,Z1893⟩,⟨Z2678,(R Z7520 u82 82),Z2678,Z2678⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3963 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R (R Z5102 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1952,Z6811,Z1952,Z1952⟩,⟨(R u117 Z2758 117),Z7665,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4183 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1232 u72 72) u120 120),Z5235,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6936 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z461 u26 26),Z4688,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u31 Z1608 31),Z5545,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u62 Z2358 62),Z7160,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩,⟨⟨(R Z702 u94 94),(R Z4934 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1791 u43 43),(R Z5860 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2582,Z7346,Z2582,Z2582⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4030 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R Z5122 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z6846 u28 28),Z1974,Z1974⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7754 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z296 u72 72),Z4330,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5269,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2161,Z7017,Z2161,Z2161⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1675 1),Z5598,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),Z7199,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3491⟩,⟨⟨(R u71 Z740 71),Z4980,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,(R Z6721 u28 28),Z1828,Z1828⟩,⟨Z2634,Z7421,Z2634,Z2634⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4132 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2888⟩,⟨⟨(R u71 Z331 71),Z4443,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z5435,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7063,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3327⟩,⟨⟨Z628,(R Z4821 u76 76),Z628,Z628⟩,⟨Z1729,Z5656,Z1729,Z1729⟩,⟨(R (R Z2479 u44 44) u64 64),Z7243,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3547⟩,⟨⟨Z779,Z5015,Z779,Z779⟩,⟨Z1854,Z6745,Z1854,Z1854⟩,⟨Z2662,Z7471,Z2662,Z2662⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4161 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,Z6904,Z2048,Z2048⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z395 1),Z4558,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u62 Z1504 62),Z5467,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2306,Z7100,Z2306,Z2306⟩,Z3384⟩,⟨⟨Z656,(R (R Z4911 u20 20) u84 84),Z656,Z656⟩,⟨Z1756,(R Z5705 u120 120),Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z7280,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u1 Z827 1),(R (R Z5066 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1900 117),(R Z6779 u82 82),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2689 u20 20),(R Z7547 u82 82),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5107 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z6822,Z1956,Z1956⟩,⟨(R (R u117 Z2767 117) u125 125),Z7710,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4210,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5240,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2115 121),(R Z6957 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1650,(R Z5563 u120 120),Z1650,Z1650⟩,⟨(R u62 Z2365 62),Z7173,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3451⟩,⟨⟨(R u7 Z707 7),Z4954,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,Z6029,Z1797,Z1797⟩,⟨(R Z2607 u122 122),Z7372,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4052 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5128 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z7798,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4362,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R Z5289 u120 120),Z1355,Z1355⟩,⟨Z2171,Z7038,Z2171,Z2171⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z548,(R (R (R Z4763 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z5605 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),(R Z7208 u82 82),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3500⟩,⟨⟨(R Z754 u95 95),Z4985,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1837,Z6729,Z1837,Z1837⟩,⟨Z2642,Z7442,Z2642,Z2642⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4138 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5151 u20 20) u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2897⟩,⟨⟨(R u7 Z336 7),Z4474,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),Z5446,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2233 107),Z7070,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3351⟩,⟨⟨Z635,(R Z4852 u76 76),Z635,Z635⟩,⟨Z1739,Z5664,Z1739,Z1739⟩,⟨(R u108 Z2485 108),(R Z7252 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3611⟩,⟨⟨Z787,Z5034,Z787,Z787⟩,⟨(R u108 Z1859 108),(R Z6750 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2666,Z7480,Z2666,Z2666⟩,Z3859⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4166 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z6911,Z2053,Z2053⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z415 65),(R Z4578 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),(R Z5491 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2319 u61 61),Z7123,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3390⟩,⟨⟨Z676,(R (R Z4916 u20 20) u84 84),Z676,Z676⟩,⟨Z1760,Z5733,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7290,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3656⟩,⟨⟨(R u65 Z854 65),(R (R Z5071 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),Z6785,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2713 u120 120),Z7581,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3999 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R (R Z5112 u20 20) u84 84) u120 120),Z969,Z969⟩,⟨Z1963,Z6834,Z1963,Z1963⟩,⟨Z2772,(R Z7741 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z269,Z4315,Z269,Z269⟩,⟨(R u121 Z1274 121),Z5250,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6987,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u90 Z486 90),(R (R Z4748 u76 76) u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5574 u120 120),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u126 Z2380 126),Z7181,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨(R u7 Z716 7),Z4966,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),Z6609,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7404 u82 82),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1087,(R (R Z5133 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u7 Z1990 7),Z6866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2833 63),Z7810,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4399,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R Z2187 u122 122),Z7046,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4776 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2428 107),Z7219,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩,⟨⟨Z765,Z4995,Z765,Z765⟩,⟨(R u108 Z1846 108),(R Z6734 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2649,(R Z7447 u28 28),Z2649,Z2649⟩,Z3818⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4142 u20 20) u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5165 u20 20) u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2024,Z6893,Z2024,Z2024⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z340 7),Z4514,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R Z5451 u120 120),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7075,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3357⟩,⟨⟨Z647,(R Z4887 u76 76),Z647,Z647⟩,⟨Z1744,(R Z5669 u120 120),Z1744,Z1744⟩,⟨Z2489,Z7267,Z2489,Z2489⟩,Z3618⟩,⟨⟨(R Z808 u72 72),(R Z5044 u120 120),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1863,Z6756,Z1863,Z1863⟩,⟨Z2671,Z7488,Z2671,Z2671⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4171 u20 20) u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1197,Z5210,Z1197,Z1197⟩,⟨Z2058,(R Z6918 u82 82),Z2058,Z2058⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z424 65),(R Z4638 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5513,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2344 u125 125),Z7147,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3424⟩,⟨⟨Z680,Z4923,Z680,Z680⟩,⟨Z1764,Z5769,Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z7300,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩,⟨⟨(R Z887 u20 20),(R (R Z5091 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z6790,Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),Z7609,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R (R Z5097 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1948,(R Z6804 u82 82),Z1948,Z1948⟩,⟨(R u117 Z2751 117),Z7625,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,Z5224,Z1210,Z1210⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z6932 u82 82),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u121 Z3048 121)⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5539 u120 120),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u62 Z2351 62),Z7155,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3434⟩,⟨⟨Z693,Z4929,Z693,Z693⟩,⟨Z1788,(R Z5825 u120 120),Z1788,Z1788⟩,⟨Z2576,Z7325,Z2576,Z2576⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4022 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R Z5119 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,(R Z6841 u28 28),Z1971,Z1971⟩,⟨(R u62 Z2790 62),(R Z7749 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,Z4325,Z293,Z293⟩,⟨(R u90 Z1317 90),Z5261,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2157 u44 44),(R Z6996 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u62 Z3193 62)⟩,⟨⟨Z514,(R (R (R Z4755 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),Z7194,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3472⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4974,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1822,Z6716,Z1822,Z1822⟩,⟨Z2629,Z7415,Z2629,Z2629⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4124 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R (R Z5141 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6875,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),Z4431,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1388 u95 95),Z5431,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7055,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3322⟩,⟨⟨Z620,(R (R Z4810 u76 76) u120 120),Z620,Z620⟩,⟨Z1723,(R Z5640 u120 120),Z1723,Z1723⟩,⟨Z2463,Z7237,Z2463,Z2463⟩,Z3528⟩,⟨⟨Z776,(R Z5009 u120 120),Z776,Z776⟩,⟨Z1851,Z6741,Z1851,Z1851⟩,⟨Z2659,Z7465,Z2659,Z2659⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4152 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5172 u20 20) u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2042,Z6899,Z2042,Z2042⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,Z4530,Z387,Z387⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5459,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u108 Z2280 108),(R Z7088 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3376⟩,⟨⟨Z653,(R (R Z4908 u20 20) u84 84),Z653,Z653⟩,⟨Z1753,Z5696,Z1753,Z1753⟩,⟨(R u108 Z2499 108),Z7275,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3635⟩,⟨⟨(R u1 Z817 1),(R (R Z5062 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u53 53),Z6764,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2680,(R Z7539 u82 82),Z2680,Z2680⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3967,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R Z5103 u20 20) u84 84),Z943,Z943⟩,⟨Z1953,Z6813,Z1953,Z1953⟩,⟨(R u117 Z2761 117),(R Z7695 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z5236,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z6939,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3071⟩,⟨⟨Z462,(R Z4698 u120 120),Z462,Z462⟩,⟨(R u31 Z1614 31),Z5546,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u62 Z2360 62),Z7164,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨(R Z703 u94 94),Z4935,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1792,(R Z5866 u120 120),Z1792,Z1792⟩,⟨Z2586,(R Z7355 u28 28),Z2586,Z2586⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R Z6847 u28 28),Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7760 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z297 u72 72),Z4338,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5270,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2162 u44 44),Z7020,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5600,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,Z7200,Z2396,Z2396⟩,Z3493⟩,⟨⟨(R u71 Z742 71),Z4981,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1830,Z6724,Z1830,Z1830⟩,⟨Z2635,(R Z7434 u28 28),Z2635,Z2635⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4134 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5146 u20 20) u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u71 Z2013 71),Z6885,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2890⟩,⟨⟨(R u71 Z332 71),(R Z4459 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1392 u95 95),(R Z5440 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7065,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3328⟩,⟨⟨Z629,(R (R Z4823 u76 76) u120 120),Z629,Z629⟩,⟨Z1732,Z5657,Z1732,Z1732⟩,⟨(R (R Z2480 u44 44) u64 64),Z7246,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3550⟩,⟨⟨Z780,Z5016,Z780,Z780⟩,⟨(R u108 Z1855 108),Z6746,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2663,Z7472,Z2663,Z2663⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,Z6905,Z2049,Z2049⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),Z4564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),(R Z5470 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,Z7102,Z2310,Z2310⟩,Z3385⟩,⟨⟨Z657,(R (R Z4913 u20 20) u84 84),Z657,Z657⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨(R u57 Z2515 57),Z7284,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3647⟩,⟨⟨(R u65 Z849 65),(R (R Z5067 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6780,Z1902,Z1902⟩,⟨Z2694,(R Z7549 u82 82),Z2694,Z2694⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5108 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z6827,Z1957,Z1957⟩,⟨(R (R u117 Z2769 117) u125 125),Z7713,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z247,Z4226,Z247,Z247⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5241,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2117 121),Z6964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u90 Z476 90),(R Z4734 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1651,Z5564,Z1651,Z1651⟩,⟨(R u62 Z2367 62),Z7175,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3452⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1799 107),Z6149,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u82 82) u122 122),Z7377,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4063,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5130 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6861,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7800,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4371,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u31 Z1358 31),(R Z5295 u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u108 Z2173 108),Z7042,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z551,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z551,Z551⟩,⟨(R u65 Z1698 65),Z5610,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2411 63),(R Z7210 u82 82),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3501⟩,⟨⟨Z758,Z4989,Z758,Z758⟩,⟨(R Z1839 u44 44),Z6731,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2643,Z7443,Z2643,Z2643⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4139 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5152 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6889,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z337 7),Z4486,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,Z5447,Z1427,Z1427⟩,⟨(R u107 Z2241 107),Z7071,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3352⟩,⟨⟨Z641,(R (R Z4856 u76 76) u120 120),Z641,Z641⟩,⟨Z1740,Z5665,Z1740,Z1740⟩,⟨(R u108 Z2486 108),(R Z7254 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3613⟩,⟨⟨Z800,Z5036,Z800,Z800⟩,⟨Z1860,Z6751,Z1860,Z1860⟩,⟨Z2667,Z7481,Z2667,Z2667⟩,Z3860⟩⟩,⟨⟨⟨Z163,(R (R Z4167 u20 20) u84 84),Z163,Z163⟩,⟨(R u71 Z1174 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,Z6912,Z2054,Z2054⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),(R Z5496 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),(R Z7130 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3413⟩,⟨⟨Z677,(R (R (R Z4918 u20 20) u84 84) u120 120),Z677,Z677⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z7293 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u65 Z856 65),(R (R Z5088 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),Z6786,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7590 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5113 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1965,Z6836,Z1965,Z1965⟩,⟨(R u62 Z2783 62),(R Z7742 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z270,Z4318,Z270,Z270⟩,⟨(R u121 Z1276 121),Z5251,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6990,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u108 Z3117 108)⟩,⟨⟨(R Z488 u76 76),(R Z4749 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5587,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u126 Z2382 126),Z7182,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4968,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1814,Z6681,Z1814,Z1814⟩,⟨Z2613,(R Z7406 u82 82),Z2613,Z2613⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6867,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2843 63),Z7815,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4411 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,(R Z5310 u120 120),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7048,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4777 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1706,(R Z5629 u120 120),Z1706,Z1706⟩,⟨(R u107 Z2438 107),Z7220,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3517⟩,⟨⟨Z770,(R Z4999 u120 120),Z770,Z770⟩,⟨Z1847,Z6735,Z1847,Z1847⟩,⟨Z2652,(R Z7448 u28 28),Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z4143 u20 20) u84 84),Z88,Z88⟩,⟨(R u7 Z1139 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z341 7),Z4516,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u31 Z1450 31),Z5452,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7077,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3359⟩,⟨⟨Z649,(R (R Z4891 u76 76) u120 120),Z649,Z649⟩,⟨Z1746,(R Z5684 u120 120),Z1746,Z1746⟩,⟨(R u108 Z2491 108),Z7269,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3619⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R Z5058 u20 20) u84 84),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R u108 Z1864 108),Z6757,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2672,(R Z7494 u82 82),Z2672,Z2672⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4172 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1198,Z5215,Z1198,Z1198⟩,⟨Z2067,Z6919,Z2067,Z2067⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z427 65),Z4642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5515,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2345 u125 125),Z7149,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3425⟩,⟨⟨Z683,Z4924,Z683,Z683⟩,⟨Z1765,(R Z5776 u120 120),Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z7302,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5092 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1928,Z6791,Z1928,Z1928⟩,⟨(R (R Z2718 u84 84) u120 120),Z7610,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1950,(R Z6808 u28 28),Z1950,Z1950⟩,⟨(R u117 Z2752 117),Z7641,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4181 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5225,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6933,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z440,Z4674,Z440,Z440⟩,⟨(R u31 Z1574 31),Z5543,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u62 Z2354 62),Z7156,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3437⟩,⟨⟨(R Z699 u94 94),Z4930,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1789 u43 43),(R Z5854 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2579,Z7332,Z2579,Z2579⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4023 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R (R Z5120 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1972,(R Z6843 u28 28),Z1972,Z1972⟩,⟨(R u62 Z2792 62),(R Z7751 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4327,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5262,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2159 u44 44),Z7009,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),(R Z5595 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z7195,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3488⟩,⟨⟨(R u71 Z733 71),(R Z4976 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z6718,Z1824,Z1824⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4130 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5142 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z6876,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2884⟩,⟨⟨(R u71 Z329 71),Z4439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1389 u95 95),Z5432,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7056,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3323⟩,⟨⟨Z621,(R Z4818 u76 76),Z621,Z621⟩,⟨Z1724,Z5653,Z1724,Z1724⟩,⟨(R (R Z2475 u44 44) u64 64),Z7240,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3545⟩,⟨⟨Z777,Z5010,Z777,Z777⟩,⟨(R u108 Z1852 108),Z6742,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2660,Z7466,Z2660,Z2660⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4158 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z6900,Z2044,Z2044⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),Z4532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5461 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7090 u82 82),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3378⟩,⟨⟨Z654,(R (R Z4909 u20 20) u84 84),Z654,Z654⟩,⟨Z1754,(R Z5699 u120 120),Z1754,Z1754⟩,⟨Z2504,Z7276,Z2504,Z2504⟩,Z3642⟩,⟨⟨(R u1 Z823 1),(R (R Z5063 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),Z6772,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2683,(R Z7541 u82 82),Z2683,Z2683⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3974 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z954,(R (R Z5104 u20 20) u84 84),Z954,Z954⟩,⟨Z1954,Z6815,Z1954,Z1954⟩,⟨(R u117 Z2764 117),Z7705,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5237,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z6940,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R Z464 u26 26),Z4702,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5548 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),Z7165,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3446⟩,⟨⟨(R Z704 u94 94),Z4952,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 Z1793 107),Z5957,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2587,(R Z7357 u28 28),Z2587,Z2587⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5125 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z6856,Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R Z7761 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,Z4339,Z298,Z298⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨(R u108 Z2164 108),Z7029,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z7201,Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u71 Z746 71),Z4983,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6725,Z1831,Z1831⟩,⟨Z2638,Z7436,Z2638,Z2638⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4135 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R (R Z5149 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z6886,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2891⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4470,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1393 u95 95),Z5443,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u107 Z2226 107),(R Z7068 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3335⟩,⟨⟨Z631,(R Z4832 u76 76),Z631,Z631⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨(R u108 Z2481 108),(R Z7249 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3609⟩,⟨⟨Z782,(R Z5018 u120 120),Z782,Z782⟩,⟨Z1856,Z6747,Z1856,Z1856⟩,⟨Z2664,Z7474,Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨Z156,(R (R Z4163 u20 20) u84 84),Z156,Z156⟩,⟨(R u71 Z1165 71),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,Z6909,Z2050,Z2050⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z401 1),Z4566,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 Z1510 62),(R Z5485 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2316 u61 61),Z7104,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3386⟩,⟨⟨Z663,(R (R Z4914 u20 20) u84 84),Z663,Z663⟩,⟨Z1758,Z5711,Z1758,Z1758⟩,⟨(R u57 Z2521 57),Z7285,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩,⟨⟨(R u65 Z851 65),(R (R Z5068 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z6782,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2695,(R Z7558 u82 82),Z2695,Z2695⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z5109 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z6831,Z1961,Z1961⟩,⟨(R (R u117 Z2770 117) u125 125),Z7716,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z267,(R Z4241 u120 120),Z267,Z267⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5244 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6980,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u90 Z483 90),(R Z4740 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1652,Z5566,Z1652,Z1652⟩,⟨(R u62 Z2368 62),Z7176,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3454⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4961,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u107 Z1802 107),Z6329,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7398 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4067,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5131 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2830 63),Z7801,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4379,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨(R u108 Z2177 108),(R Z7043 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3302 126)⟩,⟨⟨Z557,(R (R (R Z4766 u20 20) u76 76) u84 84),Z557,Z557⟩,⟨(R u65 Z1700 65),(R Z5614 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2415 63),Z7216,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3503⟩,⟨⟨Z761,Z4991,Z761,Z761⟩,⟨(R Z1844 u44 44),Z6732,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2645,(R Z7445 u28 28),Z2645,Z2645⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4140 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z338 7),Z4490,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1433 90),Z5448,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7072 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3353⟩,⟨⟨Z644,(R Z4883 u76 76),Z644,Z644⟩,⟨Z1741,Z5666,Z1741,Z1741⟩,⟨(R u108 Z2487 108),Z7265,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3616⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5039 u120 120),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u108 Z1861 108),Z6753,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2668,Z7482,Z2668,Z2668⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4168 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1182,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2055,Z6915,Z2055,Z2055⟩,Z3018⟩,⟨⟨(R u65 Z421 65),Z4623,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1554 31),Z5510,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2336,(R Z7132 u28 28),Z2336,Z2336⟩,Z3417⟩,⟨⟨Z678,(R (R Z4919 u20 20) u84 84),Z678,Z678⟩,⟨Z1762,(R Z5740 u120 120),Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z7294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R Z859 u82 82),(R (R Z5089 u20 20) u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1919,Z6787,Z1919,Z1919⟩,⟨(R (R Z2715 u84 84) u120 120),Z7605,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R Z5115 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1966,Z6837,Z1966,Z1966⟩,⟨(R u62 Z2786 62),(R Z7743 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z290,Z4319,Z290,Z290⟩,⟨(R u121 Z1277 121),Z5252,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6993 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3119 u122 122)⟩,⟨⟨Z493,(R (R (R Z4751 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨(R (R Z1656 u94 94) u95 95),Z5588,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u126 Z2384 126),Z7183,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3469⟩,⟨⟨(R u7 Z720 7),Z4969,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z6713,Z1818,Z1818⟩,⟨Z2619,(R Z7409 u82 82),Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R (R Z5136 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u7 Z1993 7),Z6868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u53 53),Z7824,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,Z5420,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7050,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3317⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4778 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R u107 Z2440 107),Z7222,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3519⟩,⟨⟨Z771,Z5002,Z771,Z771⟩,⟨Z1848,Z6737,Z1848,Z1848⟩,⟨Z2655,(R Z7450 u28 28),Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z6895,Z2035,Z2035⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z342 7),Z4524,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u31 Z1461 31),Z5454,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7079,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3372⟩,⟨⟨Z650,(R (R Z4904 u20 20) u84 84),Z650,Z650⟩,⟨Z1750,(R Z5690 u120 120),Z1750,Z1750⟩,⟨(R u108 Z2493 108),Z7270,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3620⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5059 u20 20) u84 84),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1867,Z6759,Z1867,Z1867⟩,⟨Z2674,(R Z7510 u82 82),Z2674,Z2674⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4177 u20 20) u84 84) u120 120),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R Z5219 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2078 u72 72),Z6920,(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5532,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2346 u125 125),Z7150,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3427⟩,⟨⟨Z685,Z4925,Z685,Z685⟩,⟨Z1768,Z5777,Z1768,Z1768⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7308 u82 82),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3672⟩,⟨⟨(R Z889 u26 26),(R (R Z5094 u20 20) u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1931,Z6792,Z1931,Z1931⟩,⟨(R u117 Z2746 117),Z7612,(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3955,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R (R Z5100 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1951,Z6810,Z1951,Z1951⟩,⟨(R u117 Z2755 117),Z7660,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5227,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,(R u121 Z3059 121)⟩,⟨⟨Z453,Z4686,Z453,Z453⟩,⟨Z1606,Z5544,Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z7158,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3441⟩,⟨⟨(R Z701 u94 94),Z4931,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1790 u43 43),Z5855,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2581,(R Z7343 u28 28),Z2581,Z2581⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z5121 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R Z6845 u28 28),Z1973,Z1973⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7752 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z295 u72 72),Z4328,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5265 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2160 u44 44),Z7011,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1674 1),Z5596,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2393 126),Z7197,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3489⟩,⟨⟨(R u71 Z736 71),Z4979,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z6720,Z1825,Z1825⟩,⟨Z2633,Z7418,Z2633,Z2633⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4131 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,(R (R Z5143 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6877,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2885⟩,⟨⟨(R u71 Z330 71),Z4442,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1390 u95 95),Z5433,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7061,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3326⟩,⟨⟨Z625,(R Z4820 u76 76),Z625,Z625⟩,⟨Z1726,Z5655,Z1726,Z1726⟩,⟨(R (R Z2477 u44 44) u64 64),Z7241,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3546⟩,⟨⟨Z778,Z5014,Z778,Z778⟩,⟨(R u108 Z1853 108),Z6743,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2661,Z7469,Z2661,Z2661⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2047,Z6901,Z2047,Z2047⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),(R Z4542 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5466,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2295,(R Z7092 u82 82),Z2295,Z2295⟩,Z3382⟩,⟨⟨Z655,(R (R Z4910 u20 20) u84 84),Z655,Z655⟩,⟨Z1755,Z5700,Z1755,Z1755⟩,⟨Z2507,Z7278,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u1 Z825 1),(R (R Z5065 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,Z6774,Z1899,Z1899⟩,⟨Z2687,(R Z7544 u82 82),Z2687,Z2687⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5105 u20 20) u84 84),Z958,Z958⟩,⟨Z1955,Z6816,Z1955,Z1955⟩,⟨(R (R u117 Z2766 117) u125 125),Z7707,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4199,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z5239,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6941,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z465 u26 26),(R Z4722 u120 120),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1649,Z5560,Z1649,Z1649⟩,⟨(R u62 Z2364 62),Z7170,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3447⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨Z1794,Z6009,Z1794,Z1794⟩,⟨Z2598,Z7370,Z2598,Z2598⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5127 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1977,Z6858,Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R Z7762 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u31 Z1352 31),Z5285,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u108 Z2166 108),Z7037,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨Z547,(R (R (R Z4762 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,(R Z7202 u82 82),Z2403,Z2403⟩,Z3498⟩,⟨⟨(R u71 Z749 71),Z4984,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,Z6726,Z1834,Z1834⟩,⟨Z2640,Z7439,Z2640,Z2640⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4136 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5150 u20 20) u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2018 71),(R Z6887 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2894⟩,⟨⟨(R u7 Z335 7),Z4472,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5444,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2232 107),Z7069,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3337⟩,⟨⟨Z632,(R Z4836 u76 76),Z632,Z632⟩,⟨Z1735,(R Z5660 u120 120),Z1735,Z1735⟩,⟨Z2482,(R Z7250 u28 28),Z2482,Z2482⟩,Z3610⟩,⟨⟨Z783,(R Z5033 u120 120),Z783,Z783⟩,⟨(R u108 Z1858 108),Z6749,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2665,Z7477,Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨Z159,(R (R Z4164 u20 20) u84 84),Z159,Z159⟩,⟨(R u71 Z1167 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z402 1),Z4570,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1515 62),Z5488,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2318 u61 61),Z7122,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3388⟩,⟨⟨Z675,(R (R Z4915 u20 20) u84 84),Z675,Z675⟩,⟨Z1759,Z5732,Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z7286,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),(R Z6783 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2706,(R Z7559 u82 82),Z2706,Z2706⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z5110 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,Z6832,Z1962,Z1962⟩,⟨(R (R u117 Z2771 117) u125 125),Z7725,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z268,Z4314,Z268,Z268⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5245,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6984,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u90 Z485 90),(R Z4745 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5569 u120 120),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u126 Z2377 126),Z7180,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3455⟩,⟨⟨(R u7 Z714 7),(R Z4963 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1805 107),Z6525,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7403 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,⟨Z1082,(R (R Z5132 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,Z7809,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),Z4391,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,(R Z5300 u120 120),Z1369,Z1369⟩,⟨Z2180,Z7045,Z2180,Z2180⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4771 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5625,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),(R Z7217 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3505⟩,⟨⟨Z764,Z4992,Z764,Z764⟩,⟨Z1845,Z6733,Z1845,Z1845⟩,⟨Z2646,(R Z7446 u28 28),Z2646,Z2646⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4141 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z339 7),Z4494,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5449,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7074,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3355⟩,⟨⟨Z646,(R (R Z4886 u76 76) u120 120),Z646,Z646⟩,⟨Z1743,Z5667,Z1743,Z1743⟩,⟨Z2488,Z7266,Z2488,Z2488⟩,Z3617⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z5040,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R u108 Z1862 108),(R Z6754 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2669,Z7486,Z2669,Z2669⟩,Z3862⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4170 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1191,Z5209,Z1191,Z1191⟩,⟨Z2057,Z6916,Z2057,Z2057⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z422 65),Z4630,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5511,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2342 u125 125),Z7145,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3422⟩,⟨⟨Z679,Z4922,Z679,Z679⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7295,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3665⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5090 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1924,Z6788,Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z7607,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4010 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u53 53),(R (R Z5116 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1968,Z6838,Z1968,Z1968⟩,⟨(R u62 Z2787 62),(R Z7745 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z291,Z4322,Z291,Z291⟩,⟨(R u121 Z1279 121),(R Z5255 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z6994 u28 28),Z2136,Z2136⟩,(R u62 Z3191 62)⟩,⟨⟨Z496,(R (R (R Z4753 u20 20) u76 76) u84 84),Z496,Z496⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z7189,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4971,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1819,Z6714,Z1819,Z1819⟩,⟨Z2620,Z7412,Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4110 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R (R Z5138 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u7 Z1995 7),Z6869,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),Z7825,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4426,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1377,Z5421,Z1377,Z1377⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7051,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3318⟩,⟨⟨Z599,(R Z4779 u76 76),Z599,Z599⟩,⟨Z1715,(R Z5635 u120 120),Z1715,Z1715⟩,⟨(R Z2451 u127 127),Z7224,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3521⟩,⟨⟨Z774,Z5005,Z774,Z774⟩,⟨(R u108 Z1849 108),(R Z6738 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2657,Z7461,Z2657,Z2657⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4146 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2036,Z6896,Z2036,Z2036⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z343 7),Z4526,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5456,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7080,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3373⟩,⟨⟨Z651,(R (R Z4906 u20 20) u84 84),Z651,Z651⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u108 Z2497 108),Z7272,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3632⟩,⟨⟨Z811,(R (R Z5060 u20 20) u84 84),Z811,Z811⟩,⟨Z1871,Z6761,Z1871,Z1871⟩,⟨Z2677,(R Z7514 u82 82),Z2677,Z2677⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4178 u20 20) u84 84) u120 120),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1205 u20 20),Z5220,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6921,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5534,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2347 u125 125),Z7152,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3428⟩,⟨⟨Z689,Z4926,Z689,Z689⟩,⟨Z1771,(R Z5786 u120 120),Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7309 u82 82),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨Z932,(R (R Z5095 u20 20) u84 84),Z932,Z932⟩,⟨Z1937,(R Z6801 u82 82),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z7613,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27844 ok27844)
