import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 909831583300042774) (lf 90117)) (node (lf 6375858207) (lf 1144034161448697946) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 9371909854331165917228) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612367) (lf 8486511200076538052698) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 221195) (lf 3440987) (lf 7231916398394055458848) (lf 221195)) (node (lf 100616656707747) (lf 8412553050711841521688) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575395639430) (lf 8486511179185817124916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798886) (lf 1044953869060997208) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3473791) (lf 8560262121186212380714) (lf 14027202705)) (node (lf 11611234445) (lf 8412526031313100505116) (lf 11611234445) (lf 11611234445)) (node (lf 12396716465226540220432) (lf 8412697184591615311930) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792662138960) (lf 7674512144379207122956) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214797321) (lf 1008905281906409524) (lf 2214797321) (lf 2214797321)) (node (lf 3557187605) (lf 112161460944936) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553951430) (lf 128658296356966) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826438225983) (lf 6272586620770541846548) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204359) (lf 3326257) (lf 999913472794427414) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 131949449314311) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 401441) (lf 8412535051706494795828) (lf 401441) (lf 401441)) (node (lf 1585320401457315872) (lf 9371981940512506298464) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552835717) (lf 3424613) (lf 7969876233336327274528) (lf 112711552835717)) (node (lf 2751782921) (lf 8412670144302153367576) (lf 2751782921) (lf 2751782921)) (node (lf 129206509461699) (lf 8486340043499488362550) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731273498665) (lf 7969660047360073564168) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 810733704162213916) (lf 8560199074089963962416) (lf 29139004497941)) (node (lf 11879702699) (lf 117658213859356) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1053944575440011322) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7453178237092054122508) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 918836587893719098) (lf 50031738724379) (lf 50031738724379)) (node (lf 135252682399922) (lf 9371900844932887904296) (lf 135252682399922) (lf 135252682399922)) (node (lf 123159866687700) (lf 1035940072535146572) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260675) (lf 8560036929110215540756) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 7969741122048971030554) (lf 9463472261)) (node (lf 6644097059) (lf 8264898033328603856920) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 1080992561483350122) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3244399) (lf 7453250308979743342630) (lf 1433745)) (node (lf 15637749897) (lf 981868289704280088) (lf 15637749897) (lf 15637749897)) (node (lf 1495239061920055308) (lf 954863184614424630) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080992019110461608) (lf 8560036922513145774088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108257235077) (lf 918826692289069096) (lf 7969930296323065118788) (lf 117108257235077)) (node (lf 62125695639569) (lf 981870488727535644) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972254741) (lf 125358553464916) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 6494019602851450667020) (lf 958565) (lf 958565))) (node (node (lf 8043492070650799079562) (lf 15033524320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 335897) (lf 8855473075661373751336) (lf 335897) (lf 335897)) (node (lf 122060489244826) (lf 8486529211176512684116) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293453) (lf 7969876226739257507860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3490125) (lf 8191264180520473935898) (lf 1630343)) (node (lf 11611218053) (lf 8043591147639215128600) (lf 11611218053) (lf 11611218053)) (node (lf 954875284410613892) (lf 8486457135990288580660) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603345245797105732) (lf 909818392448942118) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 5435957261) (lf 3408249) (lf 7231916403891613597738) (lf 5435957261)) (node (lf 129205167022243) (lf 1143997876692516888) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 125356808634426) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574827) (lf 8191264170624869285896) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84023517546408279848181766) (lf 1053936880133685292) (lf 8560289163674697580624) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 126458467762266) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783927) (lf 7674755338759085572108) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537361557) (lf 1053954472319729740) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 112161729380396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 981902374564741206) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 936836688792256534) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3408169) (lf 891820483057057814) (lf 155659)) (node (lf 12819095707) (lf 123154631426144) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 8486529189186280128556) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161194702) (lf 8486529214475047567450) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1269899) (lf 3211615) (lf 8191147090228696973344) (lf 1269899)) (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979623499) (lf 1026919679140855860) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608413863) (lf 6124949611188743929864) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 774702708119928856) (lf 7969849220534656024624) (lf 1812111379)) (node (lf 1417357) (lf 9371756723147742019612) (lf 1417357) (lf 1417357)) (node (lf 132505178595533) (lf 8412724206189379584058) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 666609718046916620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119307817394325) (lf 1053941278180196404) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 123156577386536) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 131957099724906) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544365527102) (lf 7969687075554907602964) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3408183) (lf 118754638495766) (lf 1335435)) (node (lf 88521223381137) (lf 6641530511643681980440) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 9371765743541136310324) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 8634112179761805312100) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046286980775231620) (lf 3359079) (lf 7969885240535582031904) (lf 7527046286980775231620)) (node (lf 7046832169) (lf 954846691940007960) (lf 7046832169) (lf 7046832169)) (node (lf 8634004080183119200394) (lf 116560447045686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642341) (lf 909801896485765128) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 981870490002604060) (lf 8191327243009885143088) (lf 46732801187861)) (node (lf 12819226795) (lf 126454307012636) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 116561923440716) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 7010483400919983849484) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 1026922978950807610) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 450613) (lf 8486466136592473571368) (lf 450613) (lf 450613)) (node (lf 123159866671256) (lf 8486466160781729382484) (lf 123159866671256) (lf 123159866671256)) (node (lf 3482023) (lf 8560054943508725055508) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7453250302382673575962) (lf 10000375941)) (node (lf 1466531) (lf 756688308335345688) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 131953475846196) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 909801899774525448) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695883) (lf 3375473) (lf 7453340380972290916390) (lf 1695883)) (node (lf 32438747504683) (lf 8855446045267516456984) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 9371927874227233570870) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 7969786148149640167432) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 1080956277062172683) (lf 8560262135479863541828) (lf 117110136283269)) (node (lf 132503030849709) (lf 8855464061865049227292) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486509076) (lf 14228062292) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523817079) (lf 7231916387398939181068) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1144006672785539112) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 8634112170965712289876) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7969903248337021779988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061023700435124228) (lf 3293521) (lf 8191327230915257237530) (lf 9740061023700435124228)) (node (lf 15369314437) (lf 8633886957998994522136) (lf 15369314437) (lf 15369314437)) (node (lf 56630151012419) (lf 8043744285419708792884) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638241477) (lf 972870986255499306) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288604689) (lf 3187075) (lf 7969786166841337839658) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 8264898035527627112476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 12483231802) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8191327221019652587528) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 819754091852234759) (lf 999917871914795096) (lf 13745439023113)) (node (lf 3959840803) (lf 8264952085320225423400) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 139652607492186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050110474928310) (lf 7969930265536739541004) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10537312397) (lf 981901276328181844) (lf 10537312397) (lf 10537312397)) (node (lf 1482925) (lf 125355869110316) (lf 1482925) (lf 1482925)) (node (lf 105785658223678075989245982) (lf 8855446079352376918102) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 792726996127137814) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 107759522054166) (lf 548883)) (node (lf 1318945) (lf 125353386246244) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 1144008871808794668) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9371954918370892693662) (lf 9371981937213971415130) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 42334217805837) (lf 3342687) (lf 7305766425083811184672) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 126454038577176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385855918090) (lf 1053941276905127988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108013067185963174) (lf 7969624018563054534664) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 12013707411) (lf 918817896196046872) (lf 7969876242132420296752) (lf 12013707411)) (node (lf 4228259887) (lf 819740902141902876) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 8634103149472806371386) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174940336) (lf 891789696731103244) (lf 16174940336) (lf 16174940336))) (node (node (lf 972865490711117960) (lf 1144013270459334708) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691307031) (lf 131952670539816) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769429) (lf 139654083887216) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243140798) (lf 7010483405318030360596) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597603) (lf 3506491) (lf 7010483408616565243930) (lf 1597603)) (node (lf 725166411895472272) (lf 8264843990133075312664) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161584323) (lf 8264979113515059462196) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062240) (lf 1053967665184194660) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 253963) (lf 3309929) (lf 7969903254934091546656) (lf 253963)) (node (lf 11879653543) (lf 8412679151501408124952) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 125356540198966) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040680) (lf 6125039683181291503624) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 86321931657363) (lf 1080949681804935196) (lf 7969876249829001691198) (lf 86321931657363)) (node (lf 3288719405) (lf 918820093944234012) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 125358016593996) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 102263910498362) (lf 120407194837147) (lf 120407194837147)) (node (lf 450585) (lf 9371927866530652176424) (lf 450585) (lf 450585)) (node (lf 12765696389844703002650) (lf 9371909876321398472788) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 7674638249566820237332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 8560081968405024210970) (lf 13221666949)) (node (lf 15235080355) (lf 7895981166252251250712) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8412634130898297126964) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 720652914447876108) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433759) (lf 3482023) (lf 7969903258232626429990) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 8855464059666025971736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 9371972910223507357750) (lf 112713499443340) (lf 112713499443340)) (node (lf 13355992207350703931434) (lf 7453340364479616499720) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7822230218758660702340) (lf 1144006673658003496) (lf 936857581526843462) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 9371999917527620468764) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551708356) (lf 125358687682646) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523800679) (lf 7969786150348663422988) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 16107266160) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957843482) (lf 810742498980167724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 8855491114249139077204) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 972858890755178516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 92919001391241) (lf 3424597) (lf 6494001599448057430048) (lf 92919001391241)) (node (lf 1026915284316078212) (lf 100065759117336) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 12027736550504384708614) (lf 9371909858729212428340) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273482311) (lf 972874284387729456) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10805715085) (lf 3416479) (lf 7674737340853250474026) (lf 10805715085)) (node (lf 164929965760554) (lf 774704905868115996) (lf 164929965760554) (lf 164929965760554)) (node (lf 13893198023) (lf 918836586618650682) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332567638062) (lf 5903624713299868942348) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 48930482233367) (lf 12080021511) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170899) (lf 9371756729744811786280) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 131956428636256) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121032793) (lf 8560262104693537964044) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214846487) (lf 117657073287254) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 918828890037256236) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 8855464093750886432854) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490077) (lf 882802288551657494) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 972888576092618774) (lf 1138821)) (node (lf 2214830097) (lf 1080992562758418538) (lf 2214830097) (lf 2214830097)) (node (lf 9371806279240076607646) (lf 7822239241346715402292) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690018337) (lf 1144034160576233562) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112709673787525) (lf 3490145) (lf 8191210140623480274976) (lf 112709673787525)) (node (lf 1384489) (lf 918817894920978456) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 102266795671606) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108012517094375590) (lf 5903624711100845686792) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 945853788618653843) (lf 83570936971271) (lf 891809490625151024) (lf 945853788618653843)) (node (lf 7449468971) (lf 8855274910680699322396) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360118928) (lf 8634112156672061128762) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958515) (lf 76973196099596) (lf 958515) (lf 958515))) (node (node (lf 972865490711117960) (lf 12214951990) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642841255) (lf 7896161319033439420456) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 981896877006602316) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 7674566195271317061658) (lf 1409359877)) (node (lf 1008894837821472912) (lf 9371648634557661675544) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235342531) (lf 112162266251316) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1053968764695822438) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3441003) (lf 936836690805915680) (lf 81605370723245044590002182)) (node (lf 128104984289447) (lf 963853891194765336) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 12214796342) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 8560009900915381501960) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136283283) (lf 774711504212951080) (lf 8191327250706466537534) (lf 117110136283283)) (node (lf 3288702993) (lf 954848890963263516) (lf 3288702993) (lf 3288702993)) (node (lf 14698569875) (lf 13691191372) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 6494001588452941152268) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 14227767307) (lf 120407194820755) (lf 120407194820755)) (node (lf 434201) (lf 8486529186987256873000) (lf 434201) (lf 434201)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7453340371076686266388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3244363) (lf 7453376403172240179226) (lf 319495)) (node (lf 12148088995) (lf 6862999526919656341528) (lf 12148088995) (lf 12148088995)) (node (lf 117111747289221) (lf 9371864822732938641460) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 118755510910998) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3473779) (lf 7969930279830390702118) (lf 1187857)) (node (lf 129204361732267) (lf 1035911485232824344) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 116560715481146) (lf 5436465223) (lf 5436465223)) (node (lf 15772237994) (lf 8191237149027105013768) (lf 15772237994) (lf 15772237994))) (node (node (lf 47830836387863) (lf 954857688331354156) (lf 8560262138778398425162) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 8412490009113151242280) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551593620) (lf 14362280022) (lf 118761551593620) (lf 118761551593620)) (node (lf 7986798647) (lf 7969849200743446724620) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305586188) (lf 1138808) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550758555) (lf 102266124582956) (lf 12550758555) (lf 12550758555)) (node (lf 69825364451415) (lf 9372026969911710318676) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 792721498568917014) (lf 3227927) (lf 3227927)))) (node (node (node (lf 756688309476966532) (lf 3408215) (lf 6494019613846566944800) (lf 756688309476966532)) (node (lf 88858040197222780681601030) (lf 7822257240352062128152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 8634058110177997701172) (lf 127008023044291) (lf 127008023044291)) (node (lf 65427989127207) (lf 936856482887630916) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456905) (lf 3539325) (lf 8560199070791429079082) (lf 11879456905)) (node (lf 11879686315) (lf 7527082315773431414812) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412365) (lf 8855392020763685584954) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 7010429357724455305228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 918833289358835764) (lf 2214797333) (lf 2214797333)) (node (lf 12550824099) (lf 8412553059507934543912) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962176198) (lf 128658162139236) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007707) (lf 792714901499068436) (lf 1007707) (lf 1007707))) (node (node (lf 4228112411) (lf 1026940571136852058) (lf 4228112411) (lf 4228112411)) (node (lf 8523341879) (lf 954857687056285740) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862815) (lf 9371981935014948159574) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 972874282441244694) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 936853181466918934) (lf 155653)) (node (lf 10805829787) (lf 1026943869671735392) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 8486484153190006341676) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612319) (lf 8634085152666482901082) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 352267) (lf 3473755) (lf 7305703374689027883040) (lf 352267)) (node (lf 127004935774371) (lf 837753101628162072) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575865442438) (lf 1008905280631341108) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608643271) (lf 118755511091288) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 972870985383084074) (lf 7674638256168252833928)) (node (lf 1450157) (lf 8486313007608072929308) (lf 1450157) (lf 1450157)) (node (lf 101553901350691461298487312) (lf 8634058113476532584506) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662138928) (lf 7969660049559096819724) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48930482233353) (lf 1026919680415924276) (lf 48930482233353) (lf 48930482233353)) (node (lf 1387172460461703188) (lf 116559507521576) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 131956831289446) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 7010456383720266088468) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335431) (lf 3424565) (lf 114356591919126) (lf 1335431)) (node (lf 88521357631641) (lf 131949449314315) (lf 88521357631641) (lf 88521357631641)) (node (lf 175926021586976) (lf 8486322028001467220020) (lf 175926021586976) (lf 175926021586976)) (node (lf 1585320401457250336) (lf 1053965466160939104) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 8191237162221244547104) (lf 6346382602072256233604)) (node (lf 7046766631) (lf 8486457120597125791768) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 8855274924974350483510) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 8559955857719852957704) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 837755301926486044) (lf 909823889134665776) (lf 46731190542357)) (node (lf 11879702695) (lf 119857237147676) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9371999934020294885434) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 7969687071156861091852) (lf 1007715) (lf 1007715))) (node (node (lf 50031738740763) (lf 954865384912748602) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252212596902) (lf 8043744278822639026216) (lf 135252212596902) (lf 135252212596902)) (node (lf 1008925627905638552) (lf 1053954471044661324) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 6494019607249497178132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 6494019610548032061466) (lf 10000343173)) (node (lf 6644129827) (lf 8412471985918548705304) (lf 6644129827) (lf 6644129827)) (node (lf 46734412128323) (lf 125356405981236) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024035) (lf 1144042956669255786) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 3285391) (lf 7453277330577507614758) (lf 1695889)) (node (lf 128104984289417) (lf 9371927857734559154200) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082885) (lf 8043744286519220420662) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542568) (lf 7453250292487068925960) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117110136316053) (lf 1026913083346157608) (lf 8560226106682844512324) (lf 117110136316053)) (node (lf 7583703057) (lf 8634085118581622439964) (lf 7583703057) (lf 7583703057)) (node (lf 12544308436063486623812) (lf 126458065109076) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 7010528436916257636364) (lf 958549) (lf 958549))) (node (node (lf 8043618172539944263818) (lf 15301640199) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 991273) (lf 1035920281325846568) (lf 991273) (lf 991273)) (node (lf 122060489179290) (lf 8855464092651374805076) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 7674737328758622568468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8560199061995336056858) (lf 1122313)) (node (lf 15369347241) (lf 8264952076524132401176) (lf 15369347241) (lf 15369347241)) (node (lf 1026932878448541828) (lf 8634031088580233429044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603345245998456900) (lf 972868787232243750) (lf 1603345245998456900) (lf 1603345245998456900))) (node (node (lf 2214731785) (lf 3424633) (lf 7305703380186586021930) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 6641584557038233780252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 126456320278586) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 8560199052099731406856) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517546408279781031942) (lf 1080958477897957420) (lf 999913473868283984) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 7822230227550390878248) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 128657491050586) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7969903243938975268876) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 112159515148364) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532085) (lf 116559775957036) (lf 1532085) (lf 1532085)) (node (lf 105784551419033653416149022) (lf 9371927891819419615318) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 972865486348091414) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 909834881834975254) (lf 286731)) (node (lf 14966579355) (lf 1144037459983581280) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 1026915281094344748) (lf 140200551833775) (lf 140200551833775)) (node (lf 8265145767599913156766) (lf 8634103167064992415834) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1400971) (lf 3244383) (lf 8560081971703559094304) (lf 1400971)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979639883) (lf 9371972909123995729972) (lf 58829979639883) (lf 58829979639883)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 810731505138958360) (lf 8191210149419573297200) (lf 1812127763)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175136976) (lf 720652908340887564) (lf 16175136976) (lf 16175136976))) (node (node (lf 119307280490633) (lf 1080962875944468532) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405335) (lf 125355600674856) (lf 3691405335) (lf 3691405335)) (node (lf 66526963769431) (lf 15704457322) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310257855) (lf 8559982885914686996500) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3359035) (lf 6125039693076896153626) (lf 1597579)) (node (lf 123705863938201) (lf 6862891440528599253016) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 102266661453876) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8855473108646722584676) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253969) (lf 3457383) (lf 8191246169420499304480) (lf 253969)) (node (lf 57727649128457) (lf 9371900836136794882072) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478226456714) (lf 117659958689846) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129454227497) (lf 972852292208476168) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46732801122309) (lf 1026906486276390940) (lf 8560262124484747264048) (lf 46732801122309)) (node (lf 12819226791) (lf 131951865233436) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 117661435084876) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 7231844329804901122060) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 1035930178205564986) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3691421737) (lf 963862687287787560) (lf 3691421737) (lf 3691421737)) (node (lf 1794139) (lf 8634040113371674230868) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 765693307895758868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3162439) (lf 7305703371390492999706) (lf 1155205)) (node (lf 1859747) (lf 9371702677753190219800) (lf 1859747) (lf 1859747)) (node (lf 55530505150469) (lf 12080578612) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 666609718516678668) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302663) (lf 3408241) (lf 8560145025396877279270) (lf 1302663)) (node (lf 58827831877675) (lf 1008889887468552216) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260804) (lf 1008906380142968886) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030076604459) (lf 8191147077034557440008) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6641530511650192507012) (lf 1080956278874701864) (lf 7674755370644922777670) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 1026906485001322524) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307530437) (lf 139652204838996) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 7305703363693911605260) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 15435874315) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 98967589650476) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 8855473099850629562452) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7969930269934786052116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 8560262112390119358490) (lf 9740061028098481635332)) (node (lf 15369347205) (lf 810731503863889944) (lf 15369347205) (lf 15369347205)) (node (lf 56630687948871) (lf 8412679166894570913844) (lf 56630687948871) (lf 56630687948871)) (node (lf 127558718603460) (lf 999892583617118250) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 5436088337) (lf 3219847) (lf 8560081977201117233194) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 8412471988117571960860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 139650460008506) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324327) (lf 8560262102494514708488) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1677910037) (lf 819754097288069172) (lf 1044953868188581976) (lf 1677910037)) (node (lf 3959840787) (lf 8633886966795087544360) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 125359358771296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528440295513) (lf 8191291194421656813580) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 720662262378037388) (lf 1008922874092453972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1482909) (lf 126455380754476) (lf 1482909) (lf 1482909)) (node (lf 123710025195735) (lf 1008923972329013334) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375389) (lf 909820588183601174) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 936857579513495574) (lf 548899)) (node (lf 6509830175) (lf 125353654681700) (lf 6509830175) (lf 6509830175)) (node (lf 1144019321196298398) (lf 6863008549512073887796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9371950412022486253726) (lf 1053962167626055770) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 7453340377673756033056) (lf 80999653353768227677749252)) (node (lf 8486285992611741450374) (lf 131951596797976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 9371999930721760002100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1044962122311188646) (lf 8559919828922833928200) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14161191059) (lf 981868290979348504) (lf 882802291370393648) (lf 14161191059)) (node (lf 7449485359) (lf 102265050841116) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 8855464078357723643962) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506722107568) (lf 909804095509020684) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 118757994471572) (lf 1144013269854748683) (lf 118757994471572) (lf 118757994471572)) (node (lf 7986405399) (lf 11275272232) (lf 7986405399) (lf 7986405399)) (node (lf 53332287332377) (lf 17046683768) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114579134) (lf 7231844334202947633172) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 8264866511433774596240) (lf 8412417942723020161048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235326147) (lf 8855274923874838855732) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 1080989262948466788) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385055) (lf 3342697) (lf 8560199065293870940192) (lf 385055)) (node (lf 11342766217) (lf 8486466127796380549144) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921925) (lf 126456051843126) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044840) (lf 6493974564656153624584) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 99516071190675) (lf 85769960259591) (lf 7674737351848366751806) (lf 99516071190675)) (node (lf 3288703017) (lf 8043735265026314502172) (lf 3288703017) (lf 3288703017)) (node (lf 14430134467) (lf 126457528238156) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7969714092754625363980) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 1144016569262653498) (lf 120407060603027) (lf 120407060603027)) (node (lf 991287) (lf 8412724196293774934056) (lf 991287) (lf 991287)) (node (lf 12765696389844702937114) (lf 981901275053113428) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 7969786154746709934100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3293511) (lf 7453340374375221149722) (lf 1613957)) (node (lf 12013887651) (lf 8264916047727113371672) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 8486421107193269551156) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 792710508083281932) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695903) (lf 3506545) (lf 8191264187117543702566) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 1026904285978066968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968211596) (lf 1053942376416755766) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207851638955) (lf 8560145008904202862600) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957683957892) (lf 810742500255236140) (lf 8191327255104513048646) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 1080949680529866780) (lf 132503030800529) (lf 132503030800529)) (node (lf 118761551708308) (lf 126458199326806) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523800663) (lf 8560081960708442816524) (lf 8523800663) (lf 8523800663))) (node (node (lf 1279039888305635348) (lf 983047) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104749883086422042) (lf 100067101294636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 1053958869091172436) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 909811792090447894) (lf 3227925) (lf 3227925)))) (node (node (node (lf 6198790635083801870468) (lf 3490133) (lf 7453232291282698944544) (lf 6198790635083801870468)) (node (lf 1026919682362589316) (lf 819738703118647320) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 12027736550504854511622) (lf 8265123228703135580212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 65428391796839) (lf 1044931878828441648) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 11879456909) (lf 3441021) (lf 891806192090267690) (lf 11879456909)) (node (lf 1351106279510458380) (lf 6715425576528734748700) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 7896161328929044070458) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332299202606) (lf 6124985642184786214924) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1677910025) (lf 12080701492) (lf 1677910025) (lf 1677910025)) (node (lf 12550856883) (lf 100066832859176) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 15033368672) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466164312) (lf 972854492708667404) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128799) (lf 1144031961552699403) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 7896161321232462676012) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862871) (lf 1026938370838528086) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522845) (lf 891809487940616214) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1044946171204288534) (lf 1204357)) (node (lf 6509830173) (lf 128651921129578) (lf 6509830173) (lf 6509830173)) (node (lf 516145) (lf 7896026217641687826484) (lf 516145) (lf 516145)) (node (lf 53332689952801) (lf 8486529217773582450784) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 3514795) (lf 8560145022098342395936) (lf 112710479126669)) (node (lf 3288670247) (lf 9371864807339775852568) (lf 3288670247) (lf 3288670247)) (node (lf 120410282221763) (lf 7822257256844736544822) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 6124985639985762959368) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 83572212826136) (lf 7674755358550294872112) (lf 1220629)) (node (lf 4228243495) (lf 837755300651417628) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 8855473085556978401338) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007735) (lf 5903651734897633214476) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 100064618807350) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8265096200508301541416) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764505) (lf 1008918474770874444) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195139) (lf 7969714097152671875092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 7969714100451206758426) (lf 4630585349)) (node (lf 1008894837687255184) (lf 6862945483724127797272) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161633475) (lf 116560312827956) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1080990362460094566) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3457387) (lf 8191327234213792120864) (lf 1187979)) (node (lf 128104447402121) (lf 9371909843336049639448) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495239061920104516) (lf 139650191573046) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132506789388457) (lf 6494001586253917896712) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516339658901) (lf 810740301231980584) (lf 8560262132181328658494) (lf 99516339658901)) (node (lf 7583703085) (lf 9371900838335818137628) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 117661971955796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 7453232280287582666764) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 14228217940) (lf 120409073901723) (lf 120409073901723)) (node (lf 991285) (lf 8855464068462118993960) (lf 991285) (lf 991285)) (node (lf 122610245001371) (lf 8855446078252865290324) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3293515) (lf 7674737332057157451802) (lf 581639)) (node (lf 15369314467) (lf 98966247473176) (lf 15369314467) (lf 15369314467)) (node (lf 125907840311429) (lf 8043735278220454035508) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264581) (lf 972862189759823898) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1140957193) (lf 3539315) (lf 8191327237512327004198) (lf 1140957193)) (node (lf 129204227498147) (lf 1053925883742339096) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 117660227125306) (lf 6376005711) (lf 6376005711)) (node (lf 129207784521898) (lf 7453376393276635529224) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84022336846697872777953286) (lf 981879286095626284) (lf 972888577569128522) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 774711502937882664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 139652339056726) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8560145011103226118156) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 17046790270) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 7822257251347178405932) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 1144030862041350228) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 882793492458504214) (lf 3277079) (lf 3277079)))) (node (node (node (lf 756688309946753158) (lf 3424599) (lf 7453250305681208459296) (lf 756688309946753158)) (node (lf 88859811084653856798556166) (lf 7896044216647034552344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 981883682867068980) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 972885279906660420) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 3359103) (lf 909820590599782442) (lf 14026940553)) (node (lf 11879686315) (lf 7822230220953321111580) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192781) (lf 954865383637680186) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 954862086377865268) (lf 1677893641) (lf 1677893641)) (node (lf 12550824083) (lf 8855274917277769089064) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568621101266) (lf 131956697071716) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1007675) (lf 909808493555531796) (lf 1007675) (lf 1007675))) (node (node (lf 6375596059) (lf 1053962168901124186) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 9371900847131911159852) (lf 8523341855) (lf 8523341855)) (node (lf 122610245099727) (lf 1053959968602800214) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 1044931877552914454) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 972881979022753814) (lf 286725)) (node (lf 12819112095) (lf 1035951068926492768) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866551) (lf 981879284820557868) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579599) (lf 1008926171352268890) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 614411) (lf 3490139) (lf 7453277327278972731424) (lf 614411)) (node (lf 100617059377319) (lf 9371783742546483036184) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9371954894725486215220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 127551201460328) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1204243) (lf 3539327) (lf 1044928579421143082) (lf 1204243)) (node (lf 11879686285) (lf 8633886960198017777692) (lf 11879686285) (lf 11879686285)) (node (lf 12396716473473078771728) (lf 981886981401952314) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792661942320) (lf 8191020978444014092300) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972893705) (lf 1035926879670681652) (lf 5972893705) (lf 5972893705)) (node (lf 12148170901) (lf 117659019165736) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348821) (lf 15436021862) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 7231817312605183361044) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3506485) (lf 999917870841004054) (lf 1597575)) (node (lf 123705863954589) (lf 139647305891960) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 8633895980591412068404) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1080987063925211232) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7526974222789667537028) (lf 3506533) (lf 882793495277371424) (lf 7526974222789667537028)) (node (lf 57727112241161) (lf 8634031073187070640152) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768067) (lf 837769594302578742) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454243881) (lf 720650709317632008) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801155093) (lf 10470121500) (lf 7969930285327948841008) (lf 46732801155093)) (node (lf 12819243183) (lf 123155772080156) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1080966173204283450) (lf 6107619411) (lf 6107619411)) (node (lf 1007699) (lf 6272613637970259607564) (lf 1007699) (lf 1007699))) (node (node (lf 50031738707987) (lf 981886982677020730) (lf 50031738707987) (lf 50031738707987)) (node (lf 135252682399910) (lf 8265105207707556298792) (lf 135252682399910) (lf 135252682399910)) (node (lf 119311374647448) (lf 1144026463994839116) (lf 119311374647448) (lf 119311374647448)) (node (lf 3318163) (lf 7305676346494193844244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3547567) (lf 7010528444612839030810) (lf 1122437)) (node (lf 1368227) (lf 8486258962213521129496) (lf 1368227) (lf 1368227)) (node (lf 55530505150531) (lf 126455917625396) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 1144046255204139120) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 3309935) (lf 7969786164642314584102) (lf 1302667)) (node (lf 1044931881915957384) (lf 8412724187497681911832) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082829) (lf 963870383869182006) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033582760) (lf 7010555456314998652936) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 117108525670533) (lf 1035920282600914984) (lf 936856482015215684) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 1008892086491807772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486623764) (lf 128657088397396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 7453250294686092181516) (lf 958517) (lf 958517))) (node (node (lf 8043618171440365453450) (lf 15301640203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 991257) (lf 1053934679835361320) (lf 991257) (lf 991257)) (node (lf 120410617757850) (lf 1026937271326900308) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 891794097462362132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 909811794506760218) (lf 79790579942186610048679940)) (node (lf 12148088965) (lf 8412526029114077249560) (lf 12148088965) (lf 12148088965)) (node (lf 1026937276495052932) (lf 954862085102796852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241507) (lf 909820591069544490) (lf 15638241507) (lf 15638241507))) (node (node (lf 3288473609) (lf 3449251) (lf 7453277332776530870314) (lf 3288473609)) (node (lf 8633859947400709554314) (lf 6862945485923151052828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 128655343566906) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 909801898902110216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253401) (lf 94567329103916) (lf 1044949470142070864) (lf 1253401)) (node (lf 3959857203) (lf 7896017203845363302440) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 131956025983066) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 8560199054298754662412) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805813397) (lf 1144026464867303500) (lf 10805813397) (lf 10805813397)) (node (lf 1532077) (lf 117659287601196) (lf 1532077) (lf 1532077)) (node (lf 105785658228184424664186910) (lf 8412724221582542372950) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3244315) (lf 999887084514967574) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 936856480001851414) (lf 548875)) (node (lf 14966841503) (lf 1053967666459263076) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833759) (lf 1053936878858616876) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 1026940569861783642) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1663115) (lf 3277151) (lf 792721502729797664) (lf 1663115)) (node (lf 127005875298467) (lf 123155503644696) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1035926878395613236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 7453115184498247565320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570256915) (lf 837753102903230488) (lf 8560145030894435418160) (lf 5570256915)) (node (lf 3288719403) (lf 7527091322972686172188) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 1008908579166224442) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175136944) (lf 792710503452557324) (lf 16175136944) (lf 16175136944))) (node (node (lf 119307817394313) (lf 98965107179572) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228309031) (lf 126455112319016) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348761) (lf 139653681234026) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114775774) (lf 6272613642368306118676) (lf 17114775774) (lf 17114775774)))) (node (node (node (lf 1335443) (lf 3391803) (lf 6272613645666841002010) (lf 1335443)) (node (lf 123705863938193) (lf 85772107743256) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 7822257255745224917044) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1035953266674679908) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385041) (lf 3178857) (lf 891800694532128800) (lf 385041)) (node (lf 7046766601) (lf 8043744270026546003992) (lf 7046766601) (lf 7046766601)) (node (lf 8634058123378647646346) (lf 119858981978166) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500738601) (lf 7453178234893030866952) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83417800140907063963435012) (lf 1035913685531148316) (lf 972874283917967408) (lf 83417800140907063963435012)) (node (lf 855780697969082534) (lf 10469965852) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916739) (lf 119860458373196) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 7305631306099873546252) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 1053944576715079738) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623157) (lf 9371909852132142661672) (lf 8120623157) (lf 8120623157)) (node (lf 52232909840411) (lf 8855401042256591503444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7231916391796985692180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 7453277323980437848090) (lf 13221601413)) (node (lf 11476983971) (lf 94568200896536) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 139650057355316) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772475619) (lf 666609718919331852) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433735) (lf 3441009) (lf 7453376409769309945894) (lf 1433735)) (node (lf 58827831894059) (lf 9371954879332323426328) (lf 58827831894059) (lf 58827831894059)) (node (lf 936861435992506508) (lf 8634103147273783115830) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355992209000575549514) (lf 8560081958509419560968) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 7822122132367603810436) (lf 92367030124551) (lf 7969930297422576746566) (lf 7822122132367603810436)) (node (lf 97318390276241) (lf 1035913684256079900) (lf 97318390276241) (lf 97318390276241)) (node (lf 117112149942421) (lf 119861129461846) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 7453277316283856453644) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 15436177510) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909034) (lf 8264952087519248678956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 1035944470581657684) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 8191327227616722354196) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098951421958) (lf 3375445) (lf 972862189290061850) (lf 9740061028098951421958)) (node (lf 15369412741) (lf 9371756720948718764056) (lf 15369412741) (lf 15369412741)) (node (lf 12027664488512300269574) (lf 8486466143189543338036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 93466340999210) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3375485) (lf 7453340383171314171946) (lf 5436219409)) (node (lf 1417261) (lf 756690507358601244) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 8412634134196832010298) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324303) (lf 666609712141336588) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 18143619768329) (lf 819754097556504628) (lf 1044957166723465310) (lf 18143619768329)) (node (lf 12282405043) (lf 8855247895680004816936) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 126458870415456) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147497) (lf 936825695689637900) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302559) (lf 116557561659476) (lf 1302559) (lf 1302559)) (node (lf 1417373) (lf 131952938975276) (lf 1417373) (lf 1417373)) (node (lf 123710025195727) (lf 9371954913417183887446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 972870983906312214) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 108859033698326) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 1053968765970890854) (lf 2214830105) (lf 2214830105)) (node (lf 1144019321196232862) (lf 100067638165556) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843297) (lf 9371999951612480929882) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 7674701306558673305632) (lf 81000833945388945089052676)) (node (lf 8486322021408760414342) (lf 10201530392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813212455107) (lf 1080962874669400116) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 666607513118081032) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013756563) (lf 1026904287253135384) (lf 7674737344151785357360) (lf 12013756563)) (node (lf 3154468903) (lf 7822257242551085383708) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670284) (lf 1026922977675739194) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974965) (lf 936825693675896844) (lf 974965) (lf 974965))) (node (node (lf 118757524668552) (lf 1144013270727770164) (lf 118757524668552) (lf 118757524668552)) (node (lf 34638307581975) (lf 139649252048936) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 954875279242330188) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243140798) (lf 7305631310497920057364) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1089541) (lf 3211583) (lf 7305631313796454940698) (lf 1089541)) (node (lf 1008894837821505688) (lf 8633778871607937433624) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13624729795) (lf 837768494790950964) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 9372026978707803340900) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647199) (lf 3359083) (lf 7969930276531855818784) (lf 647199)) (node (lf 15637749927) (lf 8634040080386325397528) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 128655075131446) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404901) (lf 7453205256490795139080) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117108257235091) (lf 85771236081692) (lf 7969903271426765963326) (lf 117108257235091)) (node (lf 26941055115281) (lf 8412670146501176623132) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 128656551526476) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8191075021639542636556) (lf 2023603) (lf 2023603))) (node (node (lf 120409073885339) (lf 13691347020) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623145) (lf 8634085125178692206632) (lf 8120623145) (lf 8120623145)) (node (lf 12765696388194831515674) (lf 9371927890719907987540) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 73735) (lf 3342663) (lf 7969849208440028119066) (lf 73735)) (node (lf 15235113123) (lf 774702706844860440) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 8855355988668131672116) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 855760902866583564) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695919) (lf 3359091) (lf 8560199068592405823526) (lf 1695919)) (node (lf 90068884532267570048622602) (lf 9371972893730832941080) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1144014369366933558) (lf 1695823) (lf 1695823)) (node (lf 15772434634) (lf 855758703373565960) (lf 15772434634) (lf 15772434634))) (node (node (lf 7822230220957885309060) (lf 837764098019508268) (lf 7969930299621600002122) (lf 7822230220957885309060)) (node (lf 797232803100295312) (lf 1144000075715772444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972894631594852500) (lf 128657222615126) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 792710507613519884) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305635340) (lf 1106040) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325099) (lf 8633895976193365557292) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701855) (lf 9371999948313946046548) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 936833390257324054) (lf 3162391) (lf 3162391)))) (node (node (node (lf 684626317392527492) (lf 3539285) (lf 7969741125347505913888) (lf 684626317392527492)) (node (lf 1026919682631024772) (lf 9371765728147973521432) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 98531217821735768159698950) (lf 8412697181293080428596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 972881981371777086) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 3473789) (lf 7674755355251759988778) (lf 14026940557)) (node (lf 164929764409356) (lf 6862999529118679597084) (lf 164929764409356) (lf 164929764409356)) (node (lf 14966972615) (lf 8265096210403906191418) (lf 14966972615) (lf 14966972615)) (node (lf 110621361574202983892762670) (lf 6272559594774731063308) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48929945346057) (lf 12080021515) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388643) (lf 819747499211669544) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 139653010145376) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 8560289126291302236172) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 1144031962425442390) (lf 6375612447) (lf 6375612447)) (node (lf 4228341791) (lf 8265096202707324796972) (lf 4228341791) (lf 4228341791)) (node (lf 123710025162911) (lf 9371972927815693402198) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178785) (lf 909823886718533654) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 111058056986646) (lf 1335429)) (node (lf 6509830169) (lf 128652189565034) (lf 6509830169) (lf 6509830169)) (node (lf 516129) (lf 8043600170231632674868) (lf 516129) (lf 516129)) (node (lf 53332287299617) (lf 1026943868396666976) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 3375461) (lf 7305793446681575456800) (lf 112711552868493)) (node (lf 26940786663433) (lf 8043735262827291246616) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 8264979114614571089974) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 6493920521460625080328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46731190509587) (lf 756690508633669660) (lf 7969903263730184568880) (lf 46731190509587)) (node (lf 7449468967) (lf 112160655638556) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 1035930176930496570) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 100064887242806) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465887019174) (lf 8412670153098246389800) (lf 104465887019174) (lf 104465887019174)) (node (lf 123709622509721) (lf 1026932873280389196) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8560009910810986151962) (lf 1409392645)) (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 117659824472116) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 9372026979807314968678) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 3162479) (lf 8560262115688654241824) (lf 1187975)) (node (lf 11879653513) (lf 8265123213309972791320) (lf 11879653513) (lf 11879653513)) (node (lf 1495239061920104460) (lf 8633995060882726027318) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957033582820) (lf 7453232278088559411208) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108525703317) (lf 837761898996252712) (lf 1044939574537420862) (lf 117108525703317)) (node (lf 62125695672337) (lf 963856090218020892) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 119860995244116) (lf 1744981) (lf 1744981)) (node (lf 135255098540210) (lf 7969741114352389636108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073868947) (lf 14362435670) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120606761) (lf 1026913082071089192) (lf 8120606761) (lf 8120606761)) (node (lf 120410684874907) (lf 1008922872817385556) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122439) (lf 3342667) (lf 7674755346455666966554) (lf 1122439)) (node (lf 15369347235) (lf 7527082313574408159256) (lf 15369347235) (lf 15369347235)) (node (lf 125908377182341) (lf 8265096207105371308084) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604255219359170628) (lf 972862190162477082) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 2214731789) (lf 3252619) (lf 8560262118987189125158) (lf 2214731789)) (node (lf 129205167038635) (lf 9371999915328597213208) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 119859250413626) (lf 7449747535) (lf 7449747535)) (node (lf 129207784521898) (lf 7674755336560062316552) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84023517438318590189256710) (lf 1008900883859898412) (lf 8560262142076933308496) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 6715425583125804515368) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587159) (lf 123159932829786) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 7674737324360576057356) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223397517) (lf 981896878281670732) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 8412553061706957799468) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 8412697199984778100822) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 891800691847462934) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3359067) (lf 7969759139746015428640) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 8043618169236979400728) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 963883583311200390) (lf 9371927873127721943092) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 972886379418288198) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 3383707) (lf 7969930282029413957674) (lf 11879587985)) (node (lf 1417387) (lf 8043591149838238384156) (lf 1417387) (lf 1417387)) (node (lf 62127843418129) (lf 8265105217603160948794) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 7305577262904345001996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945329673) (lf 963869285632622644) (lf 48929945329673) (lf 48929945329673)) (node (lf 6863008549520194945170) (lf 837761897721184296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108004270019068102) (lf 15301804132) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 25502367860) (lf 972858889278242836) (lf 25502367860) (lf 25502367860))) (node (node (lf 4228112407) (lf 119856096542810) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 8486466138791496826924) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 1080981566367072342) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162407) (lf 96764405612566) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 1044939574134423574) (lf 548869)) (node (lf 14966595743) (lf 1053965467436007520) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866543) (lf 1008900882584829996) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579551) (lf 9371954915616207143002) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1155211) (lf 3539291) (lf 7969786161343779700768) (lf 1155211)) (node (lf 127005338443943) (lf 116558433779736) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 8486529193584326639668) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 5460866824533992112136) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 702645114081869848) (lf 7453340386469849055280) (lf 1543675923)) (node (lf 11879686285) (lf 810733702887145500) (lf 11879686285) (lf 11879686285)) (node (lf 123709085573325) (lf 9371927876426256826426) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792259289136) (lf 8559955859918876213260) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88520954912905) (lf 1053941277911760948) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482901) (lf 119858042454056) (lf 1482901) (lf 1482901)) (node (lf 66526426882133) (lf 139653412798566) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 7453178241490100633620) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204363) (lf 3522869) (lf 1044953867785797654) (lf 1204363)) (node (lf 123705863954585) (lf 6198808653873847435288) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 819754096281436212) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1144037459111116896) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 7674737335355692335136) (lf 7527046280383705464964)) (node (lf 3288670217) (lf 8855392002071987912728) (lf 3288670217) (lf 3288670217)) (node (lf 8043708269824413548682) (lf 112162400469046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500754985) (lf 891787497707847688) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46731190509573) (lf 918820095219302428) (lf 936845486898937904) (lf 46731190509573)) (node (lf 11745452199) (lf 125354795368476) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1144016568390189114) (lf 5839151123) (lf 5839151123)) (node (lf 1007667) (lf 6493974566855176880140) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 1008908580441292858) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220161190) (lf 8412679160297501147176) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159866687640) (lf 8412679184486756958292) (lf 123159866687640) (lf 123159866687640)) (node (lf 3350935) (lf 7453250299084138692628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 7305676349792728727578) (lf 13221568645)) (node (lf 1400995) (lf 8855193843688383250456) (lf 1400995) (lf 1400995)) (node (lf 55531042021443) (lf 128654940913716) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 909801899371872264) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433739) (lf 3342703) (lf 8560081975002093977638) (lf 1433739)) (node (lf 1400875) (lf 8486511163792654336024) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 981884782378696758) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033566376) (lf 7453277314084833198088) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 117110136348821) (lf 1053934681110429736) (lf 8191327254005001420868) (lf 117110136348821)) (node (lf 97318524526761) (lf 8486529180390187106332) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308434414017740820) (lf 131955623329876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 765688909849247756) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 15301959780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1080956277599633448) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 9371972926716181774420) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7674755343157132083220) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 7969930273233320935450) (lf 9739988966106397196292)) (node (lf 15369412777) (lf 8486313005409049673752) (lf 15369412777) (lf 15369412777)) (node (lf 1026937276964839556) (lf 9371900851529957670964) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789637) (lf 909820591472197674) (lf 15369789637) (lf 15369789637))) (node (node (lf 5435957257) (lf 3506553) (lf 7674638261661448142890) (lf 5435957257)) (node (lf 8633913991695816810634) (lf 92369446043676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 131953878499386) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 7969930263337716285448) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 18143619768341) (lf 1144008872681259052) (lf 8560289168072744091736) (lf 18143619768341)) (node (lf 3959873587) (lf 8043591156435308150824) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 14630715482) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 909804097925365772) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805813389) (lf 963886877818667092) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 119858310889516) (lf 1532061) (lf 1532061)) (node (lf 105785658228184424395685918) (lf 8486511197877514797142) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 909818389160312854) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 999906875724562454) (lf 286739)) (node (lf 999903581619609754) (lf 1080989264223535204) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 860289795624386718) (lf 1080958476622889004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371954918371161129118) (lf 1035947769116541018) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155085) (lf 3318163) (lf 7231979448788838760480) (lf 1155085)) (node (lf 127005875364007) (lf 125354526933016) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 9371981916323250487348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108013067185963206) (lf 7674476113383164837896) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10403094675) (lf 10201686040) (lf 7305793455477668479024) (lf 10403094675)) (node (lf 3288719399) (lf 8633895967397272535068) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 8486529196882861523002) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506722107568) (lf 882782497342144524) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 87971199090824) (lf 98965375615028) (lf 87971199090824) (lf 87971199090824)) (node (lf 4228309015) (lf 128654135607336) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882073) (lf 16107110512) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114775742) (lf 6493974571253223391252) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1597587) (lf 3440955) (lf 6493974574551758274586) (lf 1597587)) (node (lf 123705863905425) (lf 7822122132363240767512) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 8043618184630142189620) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062288) (lf 9371981942711529554020) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 647185) (lf 3228009) (lf 7674755349754201849888) (lf 647185)) (node (lf 10920940892388331929608) (lf 8265105198911463276568) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8634058124478159274122) (lf 123157516910646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642281) (lf 7969687068957837836296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980732527781374738436) (lf 1053928084040663068) (lf 1044931877956026416) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 139648446742556) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 123158993305676) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 7453205258689818394636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421711769747) (lf 1080966174479351866) (lf 87421711769747) (lf 87421711769747)) (node (lf 450601) (lf 981877085797302312) (lf 450601) (lf 450601)) (node (lf 12765696389844703002698) (lf 963886876543598676) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 7305703368091958116372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3227975) (lf 7969786158045244817434) (lf 1220741)) (node (lf 12013854883) (lf 7822194189957278826520) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 8265060178308352278580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007363) (lf 720652914045222924) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695879) (lf 3457393) (lf 7674755353052736733222) (lf 1695879)) (node (lf 58827831861283) (lf 8486529178191163850776) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362968260748) (lf 1026920778652483638) (lf 114362968260748) (lf 114362968260748)) (node (lf 13355992209000575549482) (lf 792708308590264328) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7822230220957885309074) (lf 92367030124555) (lf 8191291226307494019142) (lf 7822230220957885309074)) (node (lf 132503030833321) (lf 1053928082765594652) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307415701) (lf 123159664394326) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 7674638245168773726220) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 15704612970) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909018) (lf 8412526040109193527340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 9371981933915436531796) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 8560262109091584475156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 1044919783328120858) (lf 92919001325701)) (node (lf 810742502202294404) (lf 6863008534118911098904) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 12027736546106338197510) (lf 963869284357554228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616163) (lf 936845487368699952) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 9731940489) (lf 3391869) (lf 8560145027595900534826) (lf 9731940489)) (node (lf 26941055131661) (lf 8264916049926136627228) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8855355991966666555450) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 5682263784414951669772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797335) (lf 837768496066019380) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 810740299956912168) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 128657893703776) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147481) (lf 8191327223218675843084) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214846491) (lf 1008923973604081750) (lf 2214846491) (lf 2214846491)) (node (lf 102266662387868) (lf 11543707692) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202833862875) (lf 8486529212276024311894) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473693) (lf 93465870680086) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 936859778536783894) (lf 1106053)) (node (lf 53328528777241) (lf 126453166309478) (lf 53328528777241) (lf 53328528777241)) (node (lf 1144019320927797406) (lf 7527091336166825705524) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018385) (lf 1080983765390327898) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 7969849211738563002400) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 7896125281440327368728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 1144013269855305780) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108013067185733798) (lf 5682263782215928414216) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14161240211) (lf 1053925885017407512) (lf 7969885249331675054128) (lf 14161240211)) (node (lf 4228243499) (lf 8412553052910864777244) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 9371972912422530613306) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958563) (lf 972854491231731724) (lf 958563) (lf 958563))) (node (node (lf 118757994471560) (lf 12214919222) (lf 118757994471560) (lf 118757994471560)) (node (lf 93696104730988573316399126) (lf 918826691014000680) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769369) (lf 963882478497087564) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 7453205263087864905748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3244351) (lf 7453205266386399789082) (lf 872488965)) (node (lf 1008894837821505680) (lf 702645112806801432) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 9371783757939645825076) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 1144039658134372452) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 647215) (lf 3391851) (lf 8191291205416773091360) (lf 647215)) (node (lf 97318121824393) (lf 8855401009271242670104) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 131953610063926) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659625) (lf 7969714090555602108424) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117108525670547) (lf 1144000076588236828) (lf 7969930293024530235454) (lf 117108525670547)) (node (lf 62125695672361) (lf 8634031075386093895708) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 131955086458956) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 720652913575460876) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 14227767303) (lf 102815008776339) (lf 102815008776339)) (node (lf 434217) (lf 1008898683561574440) (lf 434217) (lf 434217)) (node (lf 122610245066955) (lf 8412724220483030745172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 792714905660030996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3195211) (lf 8560145018799807512602) (lf 188423)) (node (lf 11611218083) (lf 6715425574329711493144) (lf 11611218083) (lf 11611218083)) (node (lf 125908377247941) (lf 918833288083767348) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 972858891627593748) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7600842271574581133446) (lf 3424627) (lf 909818391576526886) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 8634112137980363456536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 112162668904506) (lf 5436465227) (lf 5436465227)) (node (lf 15772434602) (lf 7453367386077380771848) (lf 15772434602) (lf 15772434602))) (node (node (lf 30238650343447) (lf 11543863340) (lf 8191327257303536304202) (lf 30238650343447)) (node (lf 1080961229026328744) (lf 94569274638376) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112082825364) (lf 131955757547606) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798679) (lf 7453340366678639755276) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279038238836817932) (lf 983051) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325083) (lf 819749698234925100) (lf 12819325083) (lf 12819325083)) (node (lf 52232909938767) (lf 1080980466855444564) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 972862187813158934) (lf 3211543) (lf 3211543)))) (node (node (node (lf 756683911430455428) (lf 3359063) (lf 8560036935707285307424) (lf 756683911430455428)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 8486484157588052852788) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616103) (lf 999903578733396030) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 3506557) (lf 7969903260431649685546) (lf 10805715081)) (node (lf 164929965760524) (lf 98966515908636) (lf 164929965760524) (lf 164929965760524)) (node (lf 1712209) (lf 8412670162993851039802) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 12080734260) (lf 5972893719) (lf 5972893719)) (node (lf 12282388627) (lf 102265856147496) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 126459138850916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007723) (lf 720657306387398676) (lf 1007723) (lf 1007723))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 8523341883) (lf 8486457131592242069548) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862863) (lf 1035945570093285462) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211553) (lf 936845484885409814) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 972891874627551254) (lf 1597573)) (node (lf 6509830161) (lf 1144042957541720170) (lf 6509830161) (lf 6509830161)) (node (lf 4228259873) (lf 8264961099116549947444) (lf 4228259873) (lf 4228259873)) (node (lf 1585320401457315920) (lf 1035951067651424352) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479093893) (lf 3391845) (lf 7674728328156437577760) (lf 112710479093893)) (node (lf 57727649128487) (lf 8265096191712208519192) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 8412553067204515938358) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 7453151213295266594824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122323) (lf 774704907143184412) (lf 8191264192615101841456) (lf 46732801122323)) (node (lf 7449600047) (lf 116558702215196) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8855491099955487916090) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931))) (node (node (lf 32437539397651) (lf 12483387450) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161190) (lf 954855488033030184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622493337) (lf 8855473095452583051340) (lf 123709622493337) (lf 123709622493337)) (node (lf 3252619) (lf 7453232284685629177876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 2886000675) (lf 7895963151853741735960) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 119858847760436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1144040757646000230) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3211631) (lf 972865487824945184) (lf 1302673)) (node (lf 15637815465) (lf 8634058094784834912280) (lf 15637815465) (lf 15637815465)) (node (lf 1495237412451287052) (lf 918834387595395126) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080992019110461608) (lf 8191102041038283653128) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516071190661) (lf 11275427880) (lf 891820485741428804) (lf 99516071190661)) (node (lf 7583703081) (lf 8634058096983858167836) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 123159530176596) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 8560036924712169029644) (lf 991349) (lf 991349))) (node (node (lf 6862900449933387776138) (lf 14630871130) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120606745) (lf 9371972902526925963304) (lf 8120606745) (lf 8120606745)) (node (lf 122060489244874) (lf 9371954912317672259668) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260685) (lf 7305793440084505690132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3457357) (lf 7969903251635556663322) (lf 1368199)) (node (lf 15369412771) (lf 7822230218754297856024) (lf 15369412771) (lf 15369412771)) (node (lf 1026937276964839618) (lf 8412670159695316156468) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603345245998456930) (lf 909818392046288934) (lf 1603345245998456930) (lf 1603345245998456930))) (node (node (lf 3288473613) (lf 3375481) (lf 972868786359828518) (lf 3288473613)) (node (lf 129205167055019) (lf 1080947481506611224) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 123157785346106) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 7969903241739952013320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546404981246148614) (lf 1035922481624170540) (lf 972891876104011856) (lf 84023517546404981246148614)) (node (lf 1080961228892078224) (lf 6862999535715749363752) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 125358956118106) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 891789699415851020) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805813403) (lf 1008918476045942860) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 837764096744439852) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 8486484176279750525014) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 909815090625380374) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106507) (lf 3391835) (lf 765699904965525536) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8264979098121896673304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 8412724202890844700724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798918) (lf 972891876976427088) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3408255) (lf 8191327239711350259754) (lf 14027071633)) (node (lf 11611234445) (lf 8264952078723155656732) (lf 11611234445) (lf 11611234445)) (node (lf 12396644407632502292496) (lf 963872582892437562) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129454063665) (lf 7453151215494289850380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 981883684142137396) (lf 5972893717) (lf 5972893717)) (node (lf 1482805) (lf 9371783751342576058408) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101254) (lf 139653278580836) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2089087) (lf 1044916484389912596) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 1144034161180262490) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 963864886311043116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099679) (lf 1144031961552978006) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 882809985133166614) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p40273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bae0fc808125d54bb61ca923ea5d7042c1ca928aa5d30b5c00781a6a5cf1b7c6c652e5806e025a971c7b1101d4b4607284df25a14b8626b8055085611ba96fc05508dd4b6e96d80b8a5bb218c28052db8f921ec403447cf8f9e02e296cc78107fd4b5e02a816d02b94b563658492a5a7186c8d652d185561e7e02a879ea59f1f1405c52cda46209ea965c173247d4b0696080b8a5931c241ae52c782da038c14e830f247d4b1602a803b00cd4b0e05f80d10f021bcc37b835ca47f0154931888f100a09e40078005247d498e02a87b50fba498a92ad25504f94b063e58839918620e2182c305257f1c241ac52bd85da0d5295dc10b03ee020c1e48395034e4acc92c87e4a48b005405c92450f354ae64478812909323744244855907a2152928d25101711f1e3e380b8a35b02e428291ad0f894ade122826ea56b1ec43de52b38216056a168c3c905a14ac629285cb0b61488e02f9222a55f0824956c32508294aae04182d0a5530c8c1aa52a791fe20b6478882ca54b230c40852a39026223c3e0527f81e60c141aa4b37810e03cc182927e8f4b1e944354a35946a04840928b36946b2a940948a34a543223c3d1529f86460a4294ec77d11c223c447747ab8f5621ca911c323244521fe478887ea537496440748e391ca238a3e6c7cd017121be478886ea5330a241cf47878ea617443c352978412106294ac36707fa0f3a913c0f1244d23ee47e88fb241d4a4e60285d917fd1ff607787fca52302e4922880c901723a4405528f847e19f413f528d91ba20023d8c8dd0f614a2e02b80b924ae058a944c0ed017120ae47e882a8f7723ac3dd522ba4560d128c8c72f0efa464446a5287a5061e1a942c73f241e4a0e3be919111f54a068bf889ca4731cbc91c889ca4ff012c051526f8106016411f926f05a61ffc93ec8eb1019495692a8800a4f7016493752518f8a23a43dc47fd810e010405147a790aa1e9605c87a70f9d1e663fe88050f321e943d6885324a149e63e480b88f3f02e43e287c90f321e7c3d6884f24a349440345277817211bc3e4927591ba213a939c805111e214a938c4f30c2549be11f827aa4db10ac2b28474a4d7015c01b80db24d305cc91451d38086474a933c10b24a5499602b80e5054e05cc05c87c50f921e643cf87ad0fb2498e032800302b5498602291aea4bf023492ec4eb01ad496e92b80b8a4a7494c05c525991ba1f6292bc7d924ab23743e452538f96473c0ad481f8f4a207a928c00708dd489e04381e3244d493e47487d4a453019405c92290f59493646187e6a47748ec3fe524b83ee056a03ac05d00e9492647487fc80e70174039524791d61f8a425c8e91095491647587c6a4871e643fa8220838702240e152418fb6230c401523f82b6019491ec7d5247723a43d647d191d61f4291cc8fd11a948be045922ea37f02348df52378f4a201291ac32b074548ce47f88b791e222da918c80501721e943e6522f86520b9a916c23f04f148ae05c881b245323a43e252278092028a912c05f0656488e122829080f3017403c522180be0cac1228292a43f2404467c7030f531ea4467521d803e00c4137521b808e469290cc4f70995071e04481c6a42f13d4309441389ea18ba208c41301a2104290ac24f04a21cf23d5c7ab11cd484e04d84d2a42306840e9520f8e9247f2906c0ff046d480e3be8623240623ba905d1c30065482631087430a42225c4388544a40f1d543c352058c3e21bc901c8f111294806294859b23ff04f42a951fd8eea1e1a46bc8d70e5d47ee2888710a3f31fb4438c8e510e121f643e88fd0fd547de08a873ca3eb23f443e51f390fa23f446f487791fa21da8f8d1ef0e79208e4728822a3df00b40178656a3db0ca417151eb88ae132a8f4c49f0995479e3ba87830e02479647d88fd1191147647188e5112d145628a80c30a39478e00d802f08c1478612382fd05c5476e27a91daa3bf15cc08c51dd80ba03e415e8072a35710d48d551db8ade46e28ecc08d09e210d425751d7868a1ff4474881aa3ab018423f876308f9474e02e80f7030e01d28e8c851239f230c3ed51cd80c213c4343c47f0d061a1c39e51cb840e46e43af860ea39303240678032a38f1d0433191c58efa228447288f2a3870924125873c8af31d8c2bc806109e211fa8e0c06109e211f28dfc4f3095d46d602e80ff236946f6089853aa3771cc439b857aa373081c3054385805e10c42198153070a1cf28dbc0f700ba46d60c68074847702f40658236846b08ec05f8234a367034411b51b180ba03e415e8076a35f01741608076a35b23a443151ab811a13c4253457f8afe1ccc2bc51a98af615e43b191a6a33b0234217919ca34f13b4306c061085a11fa304c60d01a618228d2c05d01f601da8d1c2070c5613bc30751a180ba13b423f519f80ba03ec03a519d898613ac253519b89da11f28ccc26d04be00ca8cbc779091246562d791938efa21f48c8c8fd11d9463e12682e2a31b238444fc8f1113d462e17891898efa205c46888f4a30f1cec399918585120e8a8c1c73b0e6608241d051818ef212242da517f91fa23ea8bec117038137a68be8dbb0b0e37a28bec58b0b2236b28bdc52d0a5e00ca8bcc33b0e0d45de3bd836707e60f328bac24d064e0a5a8b9c7790b9614942d751719956162c657516f86760bc23b9c73f0ee5) (ReplayFast.packedGroup 6 0x1dd494248f583e24c5a478c061260123be030930e91d707c496b48e983e24b1a472c4d925bd237603f92e491af0c5493748d18ef64a52463c775240d01a602a806880cb0154032406b80aa01aa033c05500cd01b602a806c8da31ddc36846cf8eee1b3a366c7770d9916ce3bc85b28b5f1de42d746618e8219820d3c081034d09e602c8278812f01fc04b42d381060b4a0d4c081035106b604081ac88e3016c238446f80b611ba049c07f0125123e042848e88db016c236447580b611d2239c05b08e506ae04081aa84ff016413f427b80b209ea13ec05904f9058e02b816282bb015c0ae415f80ae057a0b0c05702c1056e02b815a891b02142464491810a124204ac07f0129231627d84ba87071d141c145498e8615222a3c7430a8d15163a1854485af020c16b4493810a124a3c1c7750f050f363bd83cc8b6b1de42da45b18ef216c21e9c77b07a50f463bd83d0879f1dec1e745438e86150a3c2c7750f091e263ba87888cc71d04331465d8e82197232fc7410cbd230e47288d690f7239443d48a191ca228245ec8f111dd1e7646e879c915f237445747d391ba1f4a44dc8e9259d1e5e4748796908b23a445e4843908a210a419c8451065209e42288269033211440c47f3908a1fca44cc89b1131221644d888490e7226c4394861913621823f8c89b0fe122ee46888ba91572344455485f91a2217a451c8d111451e8e47e87a2916b23f445a48a991fa22a241ec83d118d22ce41e88b2912320f4448486b907a21aa447c88f118922c644788b0911b230c44647fb91861fea3cdc8eb0f351df647c877c91e723dc3be48ef91de1df2476c8ed0ef9236e47a877c91b323cc3be472f91b61cba46ac8d90e5d1e8e46a872e802b1e8c00a47a18f4200523cec79d00291e6e3cd80148f2f1e5c00a526380b24be2925c10b00ae492a916c05f253d47b63bc92b08f0f1dd43c351e1811647b28edc62923b5470604591e0a35f014c8d7519b80c2466a253c08d094d02a604380a8814f021c053429180be0a42254c08d095112b604684ac852f017c14b429580be0a52149c05f05250bae04582ea85c7022c17142e581160b92173c08b05cd463e045918e85d3022c174447f80c211fa03dc05d00f5029604380a48147021c051517d811245f20e0c089038106fe04481be838b02240e2448180c21202241c061090511f6030847ca36f10d48e0517581f6498288fc047236d441e02f91749e9b078c0c387e6906b01040778074902f1d648c848139d3e073c746480d8ca600ca400c8d1102d1f9e07882308fcb03c4043830901451f8e3f181cd03963bfa3f1cf2f039e3e5a3edc08303f20f2499181a68fb3020c3fd87f7118623ac40887e325d105a60b487d92192441c82990ed20021f6c21090928fb708fc08581f701020c3c02c87db1eae0bbc169880f11ba20041c887e48fb708fc187805907220a6c9168803118620043ed88dd02b6203c0b582d31f720bb491347d98836413486190e51fea02040fc83c90216016418d823f072a0b5c16a880f101a204c46e88eb111e1f6441a87e90faa058c1ff81a702ca08542ec81c9210a447c07b820704611f9614d922c8fab07e402c8395256505a60b4931f20a5176e010802f08fd0b56040932482d33d3498c90c321823af481f8fe72512042c0fc80e500aa0f24041831102d206b40d381c90bae434c16a816d20e603c42ed42d583f2039402a83c901060c4495987d50fb623a446187ad0fca204419982d48fcb01540419263111e204c97d82d68bb705940ba823321a1175e2eb928b02c6176c3ee883b07fd175e2ec85d725820ffa0b4c05501061f943f388dd11861f6440892b305aa05b40b482ed20e6489c7cf53199e9a4a2418d805926323ab482690491fa6039414e8083047e07f4963922d247e40dc400816911ba3e1c407922705da0b4a98cc31b00b2020499383c9047e0b5c40788dd10024c649165327a64e4392119c2070c5208ca994c629046912160308484a64f0c6c0fc8feb1d864b2e14e92caa64b06b4991d24305ad4c863078611254b14c42e25243a54a1f9a7a6d243263e4a247a6841b218520ee447883a9e9b07e418d92a108363b1c7fa8f4d02e6036c91f52cb81ca4b2a950c29b25414c7e86491071da2400418780e5053a05cc98ec1f726370e4491f531988364a861508ec6a5130e341c78fe6a48740fc8298ead209a3f4c18d829d072a03940b981fd247d217641e885ca3bb01148ee47e191d21f82402c015254220123e2c0e9010a4a2430e92430f894c5e083816702b54c56044820b261101de02e8076a627043c01951b1808a46c2988c24504e14a4694882d6a33f011c8cf47cb81ee01d205cc7cb01714a2626b9288a577016495d530f82024c3627680d6a61714948cb530982024c1e27780d6a4a3494404b5301858601da3e4c055017201543e287c911d223743d687d900ca4c040ad53058dfa1402981c6290af94c0614c838905214bfe42587ac8f4f015404287a725c14bf621592d4a5f700140325255a4aa02e297cc31524594bde426885791d6215a97ac08b0642035a255c08d09554bce02a80b90f8a23a43d68069000a4b321a8c35101ad17a63c085e8a4af02e492b815c909f02e43e287c911d223743d6884f00ce001c23652f18b321182257c08d095d4bbe02f832301ad)) (q (ReplayFast.packedGroup 6 0x435c86784dd063249e2405cec71d7a430c79d80db006e430481f90c9101643943d68066901740fc8608ec71d7a430c79d80db006e202c03351cb86060d52405c1cd20e643240fc83c9062e036c02a80810f5a1f84405889b05ae003c0d685ab239549fe3158236a397135486b84dd09d2433c869862b2346472c3c750c3802a430c14c92b1064a49fa958d2b120e6107486452b183ce2cdc00a50c3802a3b1c75e903f21821f9483980e32186448c8648325256200e47cf81e983d22cda958c0e303de01943d687b3249e1f843fd82211fce042c47592b1034e06a42e58389078e434c950c20d081d448e87287ad00ca000c00287daa1cb0f2418b87e11016421400782d6a18703cc0e481cb1f3e012418380a2a10b0f240fc81a68ffb07a43fe504d864a08349844ff58c9a1b6a763d1b10029399e19282bd24fd04be1839226802b00540978e671d8e05cc7fa4e67a64e42140b78ff4825f005482690e52186399c950812ea243226c88dc7ad00d943ee02984609ccf005486190e5062a413487d90851cce0a8c89091752236448c07581ef0102016493c925926a23fd2891c4dd22451fde11080950f761fda87dc0f71cce0a6487cc04500ed399e00a90e521864134097d2eb1fe9005600a812f1cce43d676181731fd53d3697484649ccf399483d816f1fd539967f5816b23a63e9a097c015025e108483d4243a68a0f32097c243002a0a6c824830f025e03b407290f51d863fac87d8678825f090c00a829b20920c3c0978ec3263a3faa3e9c01308dd1f46216847c8f970c3c33b86fb0ddd05a632386da825f00548248045267204ba096c093025a1f4c3de412f802a3d347a2824305364124187816907e21f2c0c38feb1f4e042c1c8924b039e00f409787d70fba1eec3e89237012604b413c82ed06fe08f413746798722492c120d24104f904be01e81cf02120a6c7328e67061e0e4492587d70fba1f449239237058204b409781a9034e09e413e90f90702148c1e682410cf24cda7a6c1690486005414d9049061e4d5c7a6933983ee3faa7a6c2051e9a3e9c084808100b24d7c13e933924f249649ae5339a67243d487dd17521f619dc87c535f9006473c9aec15b1fd54d5e1c88fea802b090c11f830f26ae0bbc169880f251a005414d935ba4c64d661c88fd2a6af108400a8f210fca40da9aac4f508f94d4e8ad84e922ad4d461c8924aa69f0d941e646c18dee1b029a6c4b90129090e81f824321814d2e30e8220a69313b428b5347910a16ba9a2c82b11d94d0e216856f08f94d062168460a67f00c42315333a66601b299ed1c304e1475e18786770df6475c13d533b8aca058a96ec89b25b94ce626e90faa66f20cc39740158842005299ac6db0c8e4c5e32a8274802b090c14d80149ecb10b424243aba2ea3d9200ad317002a090c072823f061a0eac99882ef006e0b4c97d880e8757039411f830d07554cce3d68e5f847e397a1d5d31f05de00dc1d5533182e63c4a98bc0150fca4c5c997c1731fbd4cb61e591909cbf492440582791cbe0b5a995c80f0f6201b2921c55b0cda121276bc1a724860b5a41ad1c304e90056121823f061a005441a932b1dae3cba995c23f061a4c9c76b8e8ca64f05941c54ed785de3b5a41ac01502ca1f9441a8eb4a5674acc407532588d6104276bc2d3101e4a341d88278802b090c00a93171dad3b6e213846e9daf037c98f47c18de23b92235c75f0f1900561219317260208fc02c830d01061f0474682ef11ae0b4c336880f2572496475481f7021605743e6855b08d6135476d8485084a10b400a803f1dad4c8e421877c8f83474c98f82ef0f814c7e9758f128f8308fc18682d325721f049758f7b1e2600f40e78092a6334bac754531784864c3e3f29301a5d63f7a97ec1e701454be68e28660a5d70e44971d2632482492a8d7d1f50b5d03be07780769cc3042c0f787bd0f7249643f0815b034e397e1c483c7081d17368fa85cd0b5d1576216846287570b4c97180648487090c2109072872745d48d784ca848705a43f28f3b05de037c12192eb053203dc96a8f9f039e042401e80930f7a1f4c92c804500e63f9c0b2924b075604b2121cf3b01be0bbc1218f9f039e00f404987bd0f620e4c75e817b00c90e4e79d8f9f007a037c0e780930f7a49643e981090716059497c812c871701143e542439e76037c1778e611cbe0c348e98ebd006e4bf40b2818900ca3f9c86887ad03ee042c972924f10160e2c1c9815d05a615741219190a5fb037c1778205061a4bf407f90cf24d73f9c0fb926b09ba435a97ec0370462072404987bd25f71ec403452f98752492c7f352eb854e3af2974c43308621cf2972c065247a492a96fc75f0be61e3296bd2830f054b5607b8187008601ca968c1cf07494b3e47988990c3d4b3607f8516a58f12ec961c86111e54b060228074a5674a3493152b182da492a3f2c04b03ce1f921d2c1090fb50e761ce8735074949ce939846e8f93017c3e445d78402175a94fc4e92585494603f9250a52b0164966525580b24952943c775250d1a1e0308686870b01441c2528f808601d2942c08525a11e9e26f87a68f33016c3cc526b80fe49aa2bcc5790af5473621a91cc8fb70c5c3ed42d181060b42937c08525a949b604292fc8bd313a42f4520786364baa47ec05b251d23e6270926c91ef) (q (ReplayFast.packedGroup 6 0xe41c69263246e1ed40354393821a079c06d82c907260a8498f44698542498a1d5ce5f0f5a01aa1c9c10d03ce0b2415080e3261d0c16276847e83cf043405582c9002a0c1475681e720a60c941c98f2101c2037482e903708d20eac8e98f8688d30a64151901d20c50eae9ac83aa8727079c733905283cf11a41c98f2101ba079c81b446981563e1c1c98f2101c241741c683ab054645d483143aba4c6200c8e78fd3020e056a1c9c0d908d20e4c59b4305821a0b2400a87fb064a1f0418283ab1d1a038476e8ee30f820c1498c83ab8ffa0a6496a83aa8ffb3d5c06c8205030e2042183c5290aa10c163e0832501b20c1418387fc8f830c9411f80ab015a3cec8d88e9f10263a3408480e101ba3b5c76e8eb5078e0814207841507121dfc3e0928d24c63b8e14c82a3203a3b8a1d5cfb91fd6037415183aa9fd70a8c8ba90b29f733ee406e80eb1ec13ee679780e1215d3d5e98f80dd26013cee19280d923620c163f28eb501d63b7498c829905460c1477147c1815e02b406c880f11820b4c176835b0dee1f023fdc10d05921fec79d8fb921863d5a7dccf3b0ff63fac164810d20e6012406c90c321813cee7f582c9021a02b479d4f9f876e296279dc11b1e751fee00a82c9021a3fac056811b1e763e7c0e487fa9e773ee479d4feb859208fc08680ad002a3fac8d883a49eaf3d5c06e9092835708fc0d543a59da20e9474f4feb83923fac59b87e29fd7072486687fb847e1fea79dc23f1e753b9694d82d683d308fc76881ab87920e3495982d6821b043400a82c9035641241508ee51fd607a47d34ee59e8a00dc7724feba0920a8401c8ee580ca1eb492793511fd506ae00a810d23623b0a086c2c9002a043477281aaa03b0404964501ba68a0f3a772c2a11dca446c924935a9dcb0a847724f6789ba3d9a772c325062a3b9405f93329dcb08fc18a932b05a60c9418a82ed00da1eb4924927b06aa0afc975901b0cee40720d5c10d03560b24772905305423c8401b80650f5a492481f4ee5a0a611a48298315047e0a841c692630ffe48dc93e87b505a601941768039244e3e1a724c75f0be61e42405c0370972019c95a80948357043416482a1021a0b2400a8315047e202c80083c922460b5c0e4880f0f62019401b81aa90170c5498e410d85920054086880b23623ab2723c4e920c9202e40580bf01f203cc07e81011d1a3ad476e81cd1d5207bc1928315047e020c02c810b1dae0f1c20783892496473c05c84dd1dc9202e8d8880b1d5120460f2823090170c9418a823f010601640fb935125d60a8c3eb91cf05323b8c93e80b905a60bb41ac87091dca137476e47e1803201da3edc6470cd51f661f683548b9b4af416944f987ce10520d5cb371e2504361648315047e020c02c8015021a03e407980fd02023ab47688eb51d1a1f8476e83c9039a1f6476b82d721ca0884001927d0f721f1c27c8094821b0b2400a810d20a63ab40d58469883a40da0d5c46903560e4e7e98041071a078c7c38315047e07f4083815b0fae1f7493e923705a6498c17682a3014e0e4c8314469966e06ae7908fd3072a07f40d58f8703cf0af496a41ab862a08fc0418059007a041c0ad87d70fba473c3cd92370172109413f84d508d219b423f9058821b0b2418a823f0106016400a81e710161f847cf91b11c8e39247688eb507921f6c3ec82d7021a0884408927d249a1f1c47685cd03553e7e18a823f039a424c1e482d7101e49643ea8fde901743344058f9f008a43027cfc315047e0f2496892bb05ae203c9468f9ea19b0c5411f81cf1e763ee68668fb925aa0a649759000a19b0c5411f83c905ae203c92c928d0faa3e7e7bd92d505324a2493141e785923e7c0f3880b219a3d5c20e8f2ea19b0b2486180412183430480050c3a57610747ef480b9da24aec75441e79f3e0b240f38f5725763c4a0f3c1e710154306975829900ed41ce768841d1d6940fe1c692629f3f07244054f3b9da20f2416b880f24b21f54754480b85920c5411f80150ff72cdc7ab83c905ae203c92c87d51e251f860fc81ef21251ebe92c87d485934304164831921ad0b2600a903f21823b1c75e90c31e76202c164907303de4ac406d803700aa02043f08101219e019c3d687af0f66226c3dd87fb012a13e411047e1a182005481f8ec71d7a430c79d880b2562036c164907303de00dc02a80810fc21eb43d787b311361eec3fd84d5012a0884258861509f2145c86747e181b600dc03342c9802a40fc8608ec71d7a430c79d880b2562036c01b8f9f0166019c3d687af0fc21eec04982c9034e042c7f34f9f802a430476390c31e76202c7cf903f1d7a079486a4f9fa07e3af495880db006e3e7c08490cd01664c9c03350cda07e3af410280fd25620c9406d803723961eb43d788450f76024c176835506b60a6437b926b219e435c86680b503f61bc4869877f0c5613bc99050cd8fc23e7c0848ebd00aa020444d81a909d2139c2d590d3219a18ac8ed81950471472e06d8325006e472a993c7ad0f5e1f843dd81a70592024a86ac0fd040a08dc958832501b600dc8e587af0f76024c176835505320afc86a926b219e18b486887711659472e07e80650532472a958c0db006e015404081c9039a073c8398f9f01fa081411b8231031243447f381f70216019c3d687b1249e05742b090d30c56) (ReplayFast.packedGroup 6 0x138c215867d08e94e1e33e8472a70b042c92b5383a5a212ba9c0c17502c1451e8a386170c3a428a8a3d1470c3642829bfc20907be06fa9bec7510f094dee07e820501ad4de607e9377840e035a9bac70909da14629b3c32105f2091c1714ecd840a4d9a760cec11d9a0a848634ec185520a6c1538ec0a6e71aa46c153718d461a7c6bd48fb91f6237a9b7c5330aea10e439e50938a62424a9b6c63d0cc14dae25a84b31df5397e72f846ca6d33c0c0ba8eec9edb01842bf4f6781fe03c47804f619ece3db42718f60a5470bbc9514f6789ae3d9a951c09325464aaa9b3c325081d4d9644c88f2a6c7022c19480d6a6c31b5c8ec535f820e042c777525780ae495a9aec23f25554d6e0298032a6b317cc20853578c9e4ce63b2873ca667139c33a846ea6630354061932f8526007403b532b8ade120e27a8482a56313c4958525b83e2496c0b0532784120f7c194840e86bf0f7c8f0435786be03041ab531f8c76197a98ec5210b0a151298cc68111522272987c5d126031e1c96ac6211207226448152d18a6217020aac10f037d053e0aa801b029d4b263708784a57f0fc43c352bb8efa20cc1e852b38a561542958c43508fd4a6e32e8467914222e222fc45f003e119a94bc8db0f521c1a948c0f5014d131e02684c7251f10bc23052898a56154a93fc86f113e19743948542a4d714ac2ab523b87ee0f428eec52b08ae155a8edc7670b01474e1b690d68aab14a42aa5189a3120bd28e5c8db11761b42891c7370cd6014c2188460a23714a42a950f5893e1712872c50d0c6d435e3b383a0a1ab17242e050d38b0618ba867c545219b21cc47950c98c8e1b52861c49f0b7d43063f888f2a167192433550af8ece166c2bd5093836a1702839c7f303ad41961948414828b05142ab50638c961924019506189ee187a82ec52b0b7d414e39985be86a30d241a847fb8b3e1fea824c2110c6540fe19d82f2a00304a40eb4feb9176236a7f3c82b0fd50f4e476836510560f4a7efd29d0ee53f4e1b283d29ef702140418f7a9f73238c45c4fa7810201fc7cbc21b03a920464089289072243227bdc63d0da13d5e29185b49e770ca41ef92969dc71d7c3ca4ee180b2214c93a923724f2002c13d4ed7810e03c406b4ed5803609ba768c04d01493b3e25584af085e134a763c0ff24fd3b163dd884c8baf11bc97f8068845b13d410185730bae16e4116860a9ccf399c762831f1d9d3b0e10380ff260d3af602b856511f247440b14ead807a015c06e8ead11ea3ad692787b89d5b07440494ea98076039415580689d3f193436a4e6786260c4476a4e65807611bc72fd2ff00cd204694490008bf717ec3e0c5310b7d175e2dc917c8b9b1be433a86ee8757182c3af878e85ab0afc95f41e9871e056a09dd1c3009e04ec1be873d238600cc324827483c707f41ca815a83b719a423141ab8a6217ac2df412f821e080c0ed81be812f038401f84b9012d04363b886b2807306fc0e181170b7d005600a8039021a43d40b280f91cca41ec0bc928f1f4d043601c8015021a06ac07180db265e175c0979330835706ac01c801503c60eac08680d90072059494741e382ca477416a41ab8356078c8e98eac83c717340d5c03902ca00540d591dd1d5906ae08680d90f8200e400a81e30356059431681e9040a08e20f1c10d0072078c075816f202d078e08680d9007205940f18811251e3ad2408c1e30b9b043406c87c10072059440885cc83c7078c01c8e5f1fbe05ac7cb4e5f821a02ac06c87c1062a08fc01c8165002a07a41928e67040a08c472f84f89ccf47747544e5f82ca08e431482310392042c76b83c71c8f1ff420741e982ca47740f441e3821a1f0401c81ab03c63f7c0bb90b083c703640b285cd040a08c40f18e4702ee45540708f629c8f405c0708f128b9b474c0f441ab83563f240b59018835705fc0bb8f7a821b06ac08685cd0071203632a880c8b9b060499741ab821a1f0401c8165002a03f40d58e5f20ba173411c862d030a417a2e6c0fd01a2081410390531fa6418472385cc9cbf05ec7c380fd02ca397c40890529cbf03f418a80590106059472f8239054206141c6926320be48dc314906109b608043e64e5f81fa0344103906109b63f4c2e6c315047e016404181fd072a1f3491b92b90b9a498a0d5c01500721f0408685d701fa05940d58811840a20423eac6570e7906ae0d58173200106ae15081aa8baf05cc0bd8f7a821b00e40868ec707573ad40b78ea885ab3ad40bc8e9e83570c540d5410d8f8200e40b2801501fa0eac08691d31d5a0b5440843a5864a0d6a16ac315047e016404181ed040a081c7688ea91dc20f2408583950bae0b52086c0fd047e05940868ead1d3e1f540e483a5040a08e4316817f1dbd1f5607e81650faa07a23fec7610f190eae00a80fd0f8208fc02c803902ca1ff48e98ead1dba0eac40841e9862a0f040f448138be618ba3fec0391d8e3a7c0b58ea88ff703f411847d5840a08c22e6c2990b990eae0f68205040e3b441d58ee0886f10e421b873c8f8300e47638ebd02e63f9a1d5c4db0727020c18b83c9252104360b291dc8073043401c8ec71d86038c06d907b0fca3d12164d23b04f5079e1ca87d5248209e201cc10d015a0b2400a81e701c6036c1c990371e4200e40978f8680730a8401c87c1064a08141d547c1a0a6)))) (q (q (ReplayFast.packedGroup 6 0x3a82a63c7570e9a1d4c71f4e95830205dc0bfc17f1d29531608080fd0c69530e71b8e31191238346ce8df30e8a176498552e7a9824b9c6c354c18dca1b846c054bf8eca191434746a58d4a1a8c3578b8c8d4b2e4c3528d84a97b0eec1e28a5aa9771d9c1d154b99afa1abc5c554b788922e02a5acdcd08923682a59c69d0d523612a58cd7d26e235da90bc573242d52be33188cd0e0516e608b85b8a95b49040b054ab857e0be433494a9848e09c2a53c52b0b8152961058154a947038426e9250a9431cf4974949f8ca200caa4ec5912741526e07b807a9c8f391c20a549989e616ec30754978ca6127436a47d981fa1f641185495848a0a5a98cc63b263e1b9498c54938e621cdc15c921506460a4a8d6c31101da1bfc8d65491809a028aa47cea102e63df2a46c5890b1a163c6de548b86c64642a1ec67d2879522643788950c491fde01e87f6a6cb4d9431254878c4e16ac30551c187aa4702a42c1f101d2495aa41c389264d52068e88474a8ff14ec39e547d83a2072c791547b8b3e08c2a3cc1ff28ef15940ae54758e6e1b5aa39c1d128e51e6e041823f0f3551ce06e8094874f1d9c1d347f783a21fdaa38c66b0e6e155aa37c5290aad51b617d835aa8d7178ca34c8910fbd140e3d28502a8cf086c31254658042005c1f483ed02954e5611f9294a4f70c5493d4edd8ece4e52747cedd096e3a3aa31c85124ea473c93c800902b951863bf855b0c21517e39b87310af9517642b87fea5db18ec32e469786364bb2349c6970e621a4aa2dcef128b307c47765457801a11d2a2ac7490f05514e24f86d49d671d74759545187ee483a9c2c1f72709175e00980050bad513e29085429ccb109c732544d80c214a42be4ea582de3a5274ccea502d63a62a25c14d07d605420c0c18102f605cc7bb544984fe49040b1544790862412759c06100be1a5a758ceb1053e3aca838c2a5055641c274ecfb51d3a0a947ce5205a40a150aa22c6450d29510e139944187d209c2a1fc7b310a211b40038066a63705cc98d47998f3209eaa1ec31d04f550ee2a88150a5f74bec43353ed808e01e2424c84910b13fd68e4847e9357023404586cb27da26b47fa89aaa0ef422c14e9076a87328dc1dd8a28a86f10bc25354358bfa1062951c109039e06a242dc7610f1d16e62dc81c68fd3485414847bf891e1bbc447885a81270f241778093034e000c00792a281271fa492692b90f7e0b440028092a8670f9c05154318b5a06b296cc201063e4b62951c30d254550be0fb810b02c550b602b81ff0f9950ae2999429887a1cf2a13c5bb2355509618a827ea79b0144231481583fa058a1a0c4970bf50cf602d867d066b0214365823f066a4a5413d88d7100e0cf441e86ee866b0cd4169881524fa20f43e383410ddd0cd619b8335279a1bbaa11c3c107722dba9eec59927b950862f7878ca83f0b1c24386dca68f1934390871f268d507646d88bb0d994d1e74f86d7090e0b1c1e693471061506e41888850b61220e45d8882a8333b3c2675417a82e506451981251669506609081291541505e5328b010246317aa0ac05f052600a406b541391c2227c32e487d8b6221f40ea54118eba1e32a07c74b0ee55036294940b8ece1cf2a04c63d0cb9501e3b394058a6216fc9588580a80714ac315862d0b8204bc9445401840a4d8a9ffc7490ee514fe394853f0cc14ff624f84d0a51f19ac029928e8983024446d885f09814fee3b38576a53718f494d86cca7f300cc8bd8553026e04d411852c38b9e16ba462d2c311894fde36f863f0d994fd62cf9288a7e702340458ff4919b228446653f181b600dc92842c9859201a29f7c777273e26b29f6c08d01161bac36c89aca7d718fc8c853e98eba1e3a9f3c74306ce0ff479453e58c761d048c853e3811a02242e14a0b94163c542598f0e941712d425b900c93ef282c4fb85d11401282e2e585d914154f8627d92cea7bf4d9431053dd8a5217cc3af857aa7b745fc3c253d1811a022c0b48087005600649e853d990e6150a9ebc5c911ed4f561f8878ea7a7023404586db141a251c1338988a7a3119426853cf8b32446a9e6c88f0f9941ce839877ca7970234043850d099d4f2631e865ea78f0b2c7c053c5811a02242f785c29f03022c7c093c5039a073c7c653c59f02021c0458ef503963c929e1c5230a894efe0468089277d4f0631e82cb09121b429dfc52b0b894ef6294859b0aa54eee2e48790a773236c3d48700919f233c46d53b791b64ed6451865c9f03021c04580891e3a40b40e88f80a767191439e53b19fd61b3a9d7d2830f091c1646d87a90e094eb62ce93a2a73f023404586d89e531dec1214f1f810e02247948f1ea0633eec0e78f589e534e7c7c881cf1e513c7e78f9030a757068480d53a98a36133a95ac03700ce4ad446e49e993d216444fb496d87660eec4b647ab8f5615129d3c523219d4e968668542a74717cc31853a18e7e1dcc4708f83913e22f4391865e9e3f3e0c0e88f1ea73f072c0e68ef8a73b073c799539b864e09341495399a47a056a9cbc323048a0ac414953958a5215442bd857d09ea18329c9c7750dd622f447f937c84870b2c121425384a6095439e5391a2e6162c2e5938f90fe2254310538d81060c343e652f7848a0ad41495291a5220fb4052449389be10ac23a92f709254e2e3148610a713) (q (ReplayFast.packedGroup 6 0x1ddc47988d910c22284b0541d583aa121cb06cc430c7a1ddc3a188f311b221844508c570892582e25d95e70cb95826080835483ab0f943bb81d52c0f30e4b02c77729971d0ca6588d883ab1d0c2438c8b18a22f3c048877d11e61fcc43084bd09ee07540cd92d118d6161caff41d59f2e07548248c7ea9972284a65560389ee1c4ab00c76529bd57fe385869b2a4157f604895fb91e6218425f55f9887a10bc33586bb04dd572eafc95cb18c957e61dd9588abef0eec59c55f589ee12f2af5d5eb07055426a8483bb2b8d57ce1d48ccaabe3308461195ef8d3e503aaf6c2890d2957261dd95c895c70eec57155eb8e5a151aaf4c32f0845579e27b95e58d361c2aaf1c7650b01578621e8656aa4713dc3174c63aa46318a612c3bb1849577e1d48cbe982f0ecc60b55dd83364b42aedc4eb0e21576629c81bd0b812096412882710e61df43928546a413174490450cd8b0e35522a4d0cd0a91575e09490ceabab1124a2755d386e64d5aae8c5d127bd573e21a84f1095157361d483bb1981572e1d48cc0ab930edc5db55c787522c42ae2c3a9198d570e5b783af184d57060cd85b2ab7f316c60c8c5d18ca319c2e783f911ed56f65838c7b0436173c9ef55bb8eee18f4adcd1c50cbd56de3bb863d283956d626184eb0aa214b429584aeab671d7c39e55778182030cabb55b18e220d3c36155af876635f2ad6c08d22f615442a9842f026e00ca7dcd3f71f7255c2ad5c6a9189156a6450936cab4f1d4c2ec9286ab4b12bc27584d2ab47085c9b254e9811a00cc0a594e8ab430ee4569559f826a0462acec3bb2a69566e38f91fc8a3b188428e8772a62702342a88553085e4c4aaccc3bb1c61565e0e080d3095d56563548d8a828b11640a254f58e7e1d04644412f825e18c250dc3b31961266e4cd94f4930f286c4c3559384121052ac8c3b7178d2d8e1e18b62ab1f0ee457040cf804a033aac6c5330065562e2a4853f0a8556261d98c18ab0f0ecc60e55858446035aac1c2890d25033e06784aeab0310f4257557d880a55f2532c3c514c955fe1e28a68aafb1d843ca557b90e62292abcc75d0d3155de1758031095d55d62c88d74aae716446b755718d46503aab7c5911ae155b63968544aad70ecc60f55698d521c0aab3c5830aed55967218e130eea464aab1d0c103b1558631d869d276d557e8668546a327464caa848b7916e232c380555d8c7e472a6e8c7510dca1e0a6e4cdc91ba1556e20183a095bb0ee456e4dc98dca3722aacc6e10dd6360aaabc31b20ed555637086eb1b9528e609481251471554e2c58d3aaaa3148c96151f38a464b0c2c891f327fd553e019837b2a9b14d439e4de78bb2379a9c8cc7d161231c49c88c96aa97014c232554981da4b72aa3c3b707762f12571c3c315c555168f98772aa8747d4449539184364e424cdc3bb0752266a991d3230845550636f8dceaa7f0eec6e2553d87ee3452a9dd3ff0ee61d3463853018ba216141fb821b260154e643988e727fd5306a608d88a9131614094821b29124c72a9bc05309a554d61d48cceaa670ecc61055318776349a50dc3bb143522e646188b8aa5f1cfc3a18c64aa5b1b949be552b840608c2a94c45b09a5549e0c894c915193a5674a8a8ca4b7015c92d51cb8eee472aa92c21b26c9548e1dd8dd2aa431dd445e88e127fd547e7dc940eaa3b1c6c45e551b965a54663548b2aaa2f164459655158b2235f2a89c5911b1554464708772aa1f1d04a7d550d8436074aa85c3bb1551542658383b315e5541e126832705d53e467c7841b1f21541606080bf05d600b40df5503821e054aa80c5910b0a3562a7fcc91184b0ecc61254fd840608daa7dc77729f5295e53583b314ad53ee31e91ca87a71dec1e954f987762d3a839c743025241caa7bc5910b0a31baa7ac98d076625aaa79c3b318512dae1e18b6aa9e31644625543f8eea1ddc6495431982a0ecc62547bf89c61efa19ec30d0679024e188809283b7014c0ed439383f20e4a98cc69d26311fde06e87f6a637039ca1f507785424c6a838d07120ed3b762cd8edc9d7b07fc75e45cd89ce17320f3c31b03cd475e14f91d6a5970c3c96547a781ce1e9a2b5c74d0ad51e6e02c879aa84707eca185387878a508a9b9c4e7270d4d3634f937281c303849a6537582024dd29bdc32526f54e2e103938a85ab040416a41e983fa07a2405c0e110150b4618b82d0a4df138c937526d89be49b22f4c2010bd123f618c88fc91f3016c47c52238566488aa55c0532955526e0c6949aa933082ca4c5473807a51caa77c69d263d524e1fc88c6a52303d49484ec7840e3b1a47ac05711e923c607c88f091bb036c46e45b9841616e29f7c6852925470619491c081df1dec9f74041808203ba8c7c327231d53b60258274a9d712ac254852b29d310bc2ab54e78cfa175a0dac1b50b854d0e27a9342a9cb1d143bd88daa9c71aa49ff54e1836a529aa6fc373073d53763a68772a9b70fc442d484f909e00040068e5ea5fb03c497e54d98e721a52a6bc16d0d2d53561c88996a47b48f403352b78e760e8a911c045256d1e66158922288e3109c23845d78bae1e62a12c23f2849534e3af85310bfa15daa68c5fd25a1533e0278152a99b0f141dd8a58a99711249b6456b8b0e14842b5547d87762c22818d03120a94e76a3e939d207553260c08eab02d6) (ReplayFast.packedGroup 6 0x1d0c1dd88ed23ea55441f38b4498ef236445083810a7e4642639d1d9090e1d0c1dd961f2b6e56ec66686eb0d36383c1d486930512331a57fcc730eee464c1f38afe98e71d0c63a8c7318f61644a90869b0d3e1ab41d98c7716ce560c60e55e7abce0eec1f38b54abcf0f9c58455658b2235728c9c743232533361db8bae96e30f0c5b8472783aa0f94af88726981b1dd43a188d91046228443883830e561cb4b0a865e95f31434255472795f207541f28c47025236343ba8743090e0eec6068e311c261c9c29188d92aca368c4388e23199a1512aafc4492abd2be61f281d52be25834b038af902521ddc3a181d52c3a5884286862f0b06588c46c88a12bcd588e3bb8743274e3832b10c7770e86121c47691f51ae655446b3561f8eee1d0c70e91931c195876b06960707ca075471b87432c3612bc018801f04e9586e284870b2c2f1a6cadd561181e2028ab06c3bb15f1581e57c81d5095612b41f295f90eee1d0c47688b509d6030c06a84870e16576c1aa86b90776586cb0b8e372c1e38b2af6c12314d92be657c8c4aa82f007c97e4af98eee1d0ca0b8af92c0d505e3bb874303aa121caf683e511b223b443891f52be2072463a8c8b0a4655442d78c7f0bb21434635862f0b061674a0b8544abe357e4b0884aeabdb12b41f295f918851c9e0948726abd3007491653b38ba21e0a904c7330f21075661181d4997f0eec5884c238f261e3439983d70b81307e3bb8743117a238462583b32be1306e3bb8743117a238462583b3183e308461185912bdd07560ea8c3b077635225eac77511e622643be88430c4a54849ef84f70d361e04af4870e930f1aec3894363843a4d920eac36307ce07544b5c3bb16590d8e5ea81d583aa0d8c28686330c5e072424b9073241202342d282270422160c65f812907760ea460d898712d6334a65fc1d503920d8c286863320e618bc9048cbf18994826968859d037608c2839c0fd0e2132fea1f85830a1a1d0caff8c6f0a424e9422087e509a52d961b9898d8eca0e8a4b5c0d708020e74977871086c726344b583631b2635cc09483a916ca160ca808cb906e64eca5b2c21b183648246698dfb06e62d9260dc7430eee1df447987f310e6074c65f8544931b07544b58363192e320ca78821b2bb23244a1f87430936023424388db27be22ec2e8960f131a31bc64685310c8a1ad43b1866b2386116c0194b65ac1a4eca4b5c3bb06c650fc6268c4103aa126c6238743090e236c839874311b2238caec808d0b22086c1d993ff27be1a6c1e185d116ca25ac60d8b5d184614c43b191c304d200ca5b2c3732c1a2d949d9c53127f61d9c9d992b096cb46dc6368b650c8a1d94af6560d8b4214c4a038767276557de0688230a74b1d0c9d24363abee0d8cb05c3e7165952160839484abef0eec1b18bd4abcf18f4af2865e97ab0f9c57b436383aa2f541b195cd8776362aab6d56d0705434e2988a118ece15ea1b1c77703aa2f54094874321a6284446c882307060d8c65c54df8a1a18ca508ca110eee1d0c3be87f311b221c441181292b760e0c34d872d0e1615142868d732a1a5774a804a1182521ddc3a18497011a121c46c877d11b621c43f988bb076e38dcb078a11177a38b4ae686b905121d94286871329be4dec31955cd9c3a4c74a8695dd1be5434e0ea83bb17a9333628690d2997b14343174c818a1a1c2a60cc3530696035a5ead43f17aa312a60bcc970dd632325eac74315f32be4620850d0c5e1c2c2c1869b2a42313257ccaf918992c3e64286eb19012be63a1859104365484af39364897b086c7cb82ef084507561f281d52c2612f457c8b0daafa573257cc3e503aa584c25e957d18320ecc63244bd83aa0f9cabe84bd15f22c341d48b0e961b121cabe83e707762d2cb0b83a916192be63a183e7090e2be4582960b160112f60ea957d07ca12f460b8129090e333465e83a917aa1c9e0488726997b0ea465e4ccd8752333260bc1d5097a55f424383bb182d577e27b870a982f5674b0b95de897b311cabe84872c1a305cb02953283ab0f9c0ea84bd2bee2bea25ec1d518c60f94b0981d507ca12f2a65c04b015112f6a7c8c650e8a121c3bb8bf911e621843be88191b8a56ec34d8d95012212f417b84f7299553e61dd8c3aa9970cbc38741d587ce0f940ea961d29f20f941f381d52c3a1d0cae784870eee532cafc84a909d62fc41dd8b552c322d32a65c3e507ce0754b0e83bb0eee2cc4a658b4aac3b1d0cae78487287e2c24582961d2bf212a42758bf12c322c0ab0ecb0515f2121cb0b8b00904b2be4a658b0083ab0f94b0983e503aa311c1dd8129090e30346d180911af21c9e3a18449104a12fc1c1885f0e4e236aa14c43b285107561f2961303a9586e3bb8da51b42586646d90739176583a5f8c6b50d261c3ca5f879883ab07541f28bf0997f147c0cd85c097e30eec5f887430eee23cc43988610efa1fcc0948487197e0244b0b9073097a07640cd84f704221704319851f0a8a187470e4cbf8e861ddc46d88bb0efa209cae784871b4a583c6ce95bb07061a6c1b1870b09d612a421e8da1197e1d943474bf1890e2fc460596178e86582a6f2c5870b223792b0ac7710a89582e224960a83ab0f940ea9613abf2584425455f98062007cafc561181aa030c27595db0e161aec1aa560f8c7e1bac366560b8c7a))) (q (ReplayFast.packedGroup 6 0x1a6c02483550ab21ae42c18b0f27fe4e422bbc73f11b2228424385770b0615442208bcfabca19722bbc73f11b2238caf7857715ee2f3c6204577990a323c1e293910eca29b42cd857698d713dc27595b5095e160c21d95d32bde2c3ca338b0298c71cfc47691f518ea322c5808c7f0b9e4b0c8b995330436147c63587672ace4f7a5e6c3e7179931768c6877295f30f9c57c4c51827a51c260dc70b0aa21a6c60bc583181b1cfc7ef4af987ca2be25eac73b0a5a14bcacb83e0979f086c5ea4af995f218cca0b8bcd81a62f3256ec8d90fdf208c45083831836198225fc52b179d00960128add097e00940ea852b0b82066ca70848708ae155c3fd811b182e2c1c64683e5181a320ca8687ef1176583c6118c96982f075425f802507ca1d1422b87fb29c21ddc2438c17169a23b445a960f18462d5260bc4570a56155c6068745023617040cd8777090e305c612d0c12a19305e3a287fb0eee3fac6118b62897f00943bb84bf0776075422b852b0aae046ca7085c10e7e066c1f28c0d11e61fc4620950d15ed30362868633244e134a3fdc6450d6a19aa25fcadd004b0754a7083e50a5657642e081bb097e31746068025165a538429585c103761fec0cd8d730e8a1ddc612402583aa538425f802516592f5e10e8a36804b075429594e12bb217040dd8025181a0f9425f8c5d090e35cc3a2852b0b82066c3bb8c1711e622f4a87957d0fe221043c983f1097a0ea45eb4c0d83aa53841f2852b2bb217040dd84bf18ba1d143bb8c0b18a23034286862f0b3e5682606d4e116961d1429585c103361ddc70e88f304361fc4a86811b0242154c606858327be17446118e3698a32d2c0cd80251b3a314470e4c5d83361ddca7a8bd118ba1fec5838c8929ea1ddc6418c2591b223cc10d88a10fe230940e94c5d960e066c0128c571906314604888f30fe23e5a627c7630e7912fe1dd84be979f1544944842f279921861448b64897f0754a708af707ca0754a70852b0b8206ecaec84bf0a5617040dd94e110c231043fdc50d0e2218cc3fd862e90c31cfc3bb88f30fe214ac2e0819b090e086ca86811b0aa6160c62195b717aa308c62644bf8e7e066c3bb8487004a236447988a10fe2218425f8f972a1a2f3c612c11b0aae307e220936c804b2f342548031004a007ca74859f26252f3606184eb0c6651ec31744bf979a313c04884bf03ae306e220811b0aad2f3e6288091179d305e3bb874511e622643f888d91142086ca86811b0242154c2ab8583088218846c985d126da3036569859b1be52d8e713960f1c3d2c3629580530587013c2ab41d58586075463148438dd6583c919937c83ab210c0ea82c3161907560ea960116c607546068af910862d0e5a1870a981b0b0c42181d50e8a1ddc8ec8487077636cc6ed8dbd0b9e0e0447988ed1b9a22148bf91732586524c6d7851f2bc633025f8c37307c12d8e161953f10852d0e3a2961690870b0c632884305862d0a421c2c303aa210cb008c5e90870b0c6328c6703aa210c57c84870c5e160c5a88c6105861c2c35c8b6296a3583c34f951e90870b0c6328843168755f4ac4484383aa0b0c62d8c5d23b2121c63385cf10862d441f295f9095e14245a14b51a3b2121c25584eb16872fc41c08c6090870b0c62e81d518b6319c2e78c650e9254bc3bb848718be4a1ca7d95bf11e60fc41638373110a57041f04381ac1e48ccaf342c383aa58040ea8381282255f416194ff0e8656644218e3919a6384c31d87590ef2148ca45484387020b0cabe8c24858707541618af907020f943198843282d2cfea0488a5a7b22292421c7770e86210a582c5211bc1210e3c983f12bb60cbc3be88430c66084421142c385860754b004add87ca584a161cadd03aa0e041618b05081312bc21780cf011a1e4c203840901ae144438880f309a52c16abe87430a121c2c34d95bb2b392b761c0957d2822306a161c1d507025044abe84ab0f1a1d7c3c98add095a00bc217843b003e13acaed870b05861a6c3a195ba85870cbc3c6875f07e2030c06a877707ca0d5416185a10e864c8c108819728762c14a8a8e94960b065ca6483bb15a52b7660f94f72ad6320a412c68f0d321ae41484727889234d21c0c727104a0e040ea8af915ba2be459f85230eea1d0c5828c91169e18cc11588f30c5e2b6c4398583024a1512582caf907762c14319822b2afd2cfe63c83bb1c252b766498b510c6608ac56e4381904a1c9c0ea848707ca0e04afc84af095a14241f3870b16862cfc5a88b4f0d3647ca1c0c4871b1a0e046068c171c4530366b795510b9e16448f9887f0d362254aef861e87031dd43a18c791c16384c70187490b22303447988db232621cc45183812b1614fc32dc65b2321464e7058e131c061d24a4e4c178eea464a57fc449274920960ea960103aa2bfc57c8727182e209257cc4eb15f1305e319862f0b061c2c34d87430776305c11595bb2c4604945694c17ab762d2a412c3e515fe1c9c0ea8487104a1434319862f0b06505c06a80c32bb61c2c3a195ff19120d5435c8c172b6d57feaff960ca82f12bca0b8eceabff1d0caff560d9612325c1159607878a29b2412c72707ce1ddc4124aff83aa2bfcb00c3e52be1579e37587510f05333629193a498e70a24b004aff8e4e07548ec84872bce2bfc6668c72ab070e048c84ccd8eee) (q (ReplayFast.packedGroup 6 0x295aacbc7330aa14606acb9180ac971d446fb5649a70e29aaaa3d5471921563eac78c96ac8f1b1c3475645885a1202b21c63d0d99590635686a9172157963a488e12bca1dcab1fc3bb182958f620293e8ac771d346065639889234e2b1bc5f328211d6e31e875aac6b53dc4764cc58ea61d5466256338186184ab18d2832a5958be47f8784a47348e4a77562d889234b2203c4070f1d36be29185251b5d141e287850701ad220e4419180ac573794b14c58b1b4d54ce1dd9532ac4f1d0456e4c8f8eee323ab12c3b91595588e3b1873d293f193ca4f4ded8b0e37b2b10cb3d0065587e2288556ac3b14a42ab961b80a6118c0188270ac2f1cb42d84e158d3e4c7a539ca731c2958562e4878cac2717249ef560d8b0611042ac560184b2099401955ff87763132a79c3bb29e557ce64b83a919a957c62999356ab4356848b755e3abe6320aac3c3bb2b0d577ea08870d209a1c2aae2d5c518f548ae07686fd062648aaae6c6ad231b1dcc8c693c8ab2f565c9b655c1889234da9edc4491a5d46be8d7889c91934f6c46455bf888218e433052d5a30e2842919d2d523f91e2636792330f1156f627d9364ab7711043305447a88e108aadac6e10ea64b5a556c5cf0ba22ab2ad2c3b915851b3e31e86ceab4356849e444098eee1022ad0c819114d566644186cc8eb71d6c8c85597a3ea2272ac5c7412b7556262e491ba967f112459f557f8cd6014c137556781861842aa9c77711e555460698516aa7f14cc8cc43638e86164c1b15219890e4862382c33b0e0912ae27984aaaa6b14cc39e552989d612aaa8fc3c3170554063a493df29ff107494354fb8676233aa7bd1f50b61234e44c88d2a7ef12249fb54f18ea2354a381c33b0e0553862c893dea9871dd43bb8e42a94322f447f8788a93b13cc254548d8eee22f23cbc797108e113aa45c5c92821519e29185b0a877148c8c05417803a00c423053fb8e3e4e9299cc64526712f3e3bb8bcea7b31724af350938bfa424a9c8d39115294f362c8859515192d761d983c316b94ea604f9528a723164c6b9537d866e0bc2985ce050a4636f2961cc4129e230ea94cd4bd1896499e1dc8a9496eb0ea45ba51f3876e292252bca7314ad479e2798610a327021c04680bb01924ea27f5cfeb2a02554c6a4461ba2ba42f430d9166a2e73faca808cd3155252346d74feb9a7e35cc2c38d4e9fbf162c61e4e958c7e1b7c3674e1594d60ec46134e0b8e9e30325a0c5511682155a701cc6918fa172c6384c698ba2173c6344deb98921abc5b04cd38b2e162c5444ccf8a5256ca660ca8d0b1e353a1bdc0c30c150de61bc837b006529ce1dd83a9077229ca54bcab509122a5a5bac3b716e9324ead284d0991f23b48fa9180991710bc2544c8980ae499a63cc7490dca1a8c8f34c758eca31ae14486450d6e1a421c0c489070130863b29298983f0eecaf94c1b8dc21b3438e8784979f1dd43bc8e14979b1de46664b638eba52825a1c42f09592be66c486a91af1209602480a28aef086c3104025804a10f6ae68c4685170a2c200839c88134714a0441d58ba237ba067c3230e1900960ea802515f215dc62580250812033cabe8577095a12ac27583e52bf22d0ca9a40cf804a1024256842f087a10ec01884ab01aa15dc8ec8487019e31ec62b8c83192e173c1c08c8d0ff6574c41294f50ec64c2c63740cf87ca033a587c8230e560e0a067c3e7004a10242bb81d5095a57e401884ab0e8a10bc21d801f005e13ac067870b29d2154434d859b2b76530a204c577004a1ddc243840918f6320c58783e52be253d447691f522e61e343af8c6e961f0f942bb8409190600943bb83e718f6325c2e791d9090e57c4a7a95bd117a23b42c188ff23ea524c8b985af184e31bc28f93fa881300942bb8b0f07ca57c4abe95350e8a586c2044b0f87ce2c3a5a0c13d0b4d2cf63b286510e792c3e0ea8577004a2c3c1f28745167a14b4b0d84ae967b1d143bb88ed23ea236445088bd112a18f459e8b410882130c5e74b41890e15442ab95c52be645cc5a0858309ee13ac257802f003e052c2cd861f0b9e37fa59ec7450eee23644508c1f06e615442ab8583167a2d062698711009203cc0514b3d8eee23b48fa88db1176121c27b84eb095e10f49ab940d16c654945a0917316792c3e1f28b0e96a317642e78dea961f1d142bb802523b21ddc24395f11c1a38dc70e8b4b0b9e086c45e88ed27be23fc8fa858329264b0c8b98ccf0a3e4fec6f94577804a07542bb8b0f0f1a1d1c256842f087612ac275877718352c3e0128577095607545e683e5077600942bb84ad085e10ec00f802f006212ac06781d5090e57e461083e709d6030c06a84870e16576ca74855106aa166c2c186b9161e2d446224c2198ea322c63f8c210b9e0dcc9ab8381190d15de012877703aa2be42bb957d08121e3428487470ebe1c2c34d8c6398d630322bbc3e507ce00942bb8031095e1424061801d03aa0eec57c873f23b21ddc24395f1014623642698c631142110431e8bce8aef0f941f3857698431cfc63a8c8b18fe30842e7874907f24a1a2bbc3bb0aee2f52635c3b322e12f561d98c14961f4e446424577890e07541dd802515f21ddc8ec95f118c6543c163873f2b6e18f4479889911b2238c067808d18d615dc296852917aa45ec257840108b2030c38584d32bb6) (ReplayFast.packedGroup 6 0x4424210909683631aec12d83530696029cb8781b123c65ad4b6b4151ad461aec0a8870c83c30a141ce4151ad461aecb8b824307ce04ecb2c912306a60d2c15880a72e1e478c230842d09f20544b5186bb2246090cb7c813b2e2e0d2c158970f08c210b40f084f908820af4a97970102365c141f88bcf1b2622f42a4964b11fe5b8c3c241e1ae2e5a8c35d824307ce04ec1a5970f08c210b48f18353014e0ac4b2c912309f207840a8c1510b4a08920f0d6a30d76090cb7c813b2e1e110415e97010236078227cc7671bf213e41ce41e1979e54bc1dd8549187504ee09d96a30d761c3209dd6a30d76090c52b899b07ce448c15e970102620784b7e859d0ed204ec04685c52df654bc4b6964b13e227f42ec96a484875a8c35d82430e19024e06f80928bf7307cab54243ae265a8c35d824307ce448c1a996592e1e478c12d97172d6a118421685fb2a5e29cc2df85c92e2a36ba539d52f14e62d446d7d64b2d4929ce1dd96792e2917eeb7391da84875a8c35d971706960d4cb8c83e72246096c4cd82430bf619ac32496bb1b5e5b322fdd1e308c25ad41be802b25d217ec3b44a5794ae29cab8ad71511ed5aeeb5d84ad1b5e4722121d6fb2c7e090c6b9563f876658fab8cd6a30d765be2b8bc2692d455c561dd83f718555c4e62683bb1b255bd62d496f50b415c464e08597121d5c3e33582b12dd55c1eb51834b01a65c1ab86c7390e620e824dec58f137939de7608e77250d5c2e1428414ae13172431856ff82a208961a596ff044a5c1e20a970585620e72b81c2bd2df906c60f58089036207aab80c22b031d5bfe31b8631262a07aab7ec22b032d29be1fb8a6e836306c406b850b0bda18cab7dd4f31b255be6323928f21914d0635d864505125bc41349340adef083420a56f5a1ae5bceb2f818e8a2f145c38545fb8b7e17142fd820b01ad5bc63b28694addf01c408156ed8a5614bc0e34e038776380ab75c7391bc31cc41d1415180a205425a8cb511bc23812b74cdaf00655b9eb3d870aadcb08140f556e39b9a1bac6e956e186e652eaa9ac7672a692dd6a638b74adbf04f4115859f0c6207ac2dc8552adbb09bcb6dc24529755b661b69356a4770b2c91d56d780a2078423084310b895b5616582f0ada717ac96856d18912210aaedd6ad2bb5348e3bd87771a45341e3bc877b1a0d57e622a852d0aad12b6afc84acad9f1c848fe557fad5e4d9cabf554d8ec65532b66c5c5011200cab5ed18f2d795ad604696b4ad971cdc3988580ad930fdc1e756c7acfa502ab62d2a50b865b0e2778610ad8302ec063835498530fcc61456bf8e661a42b5ec6932c9e46daae1c1b32b85502e298940aad7757e425456ad81aa5ab2b5cc3210dad554605f9550ad6f5a1c1928354ad5b030c1aa40e1807e0382abfd0c92d6e5ab2124c739049255fab5bd5db2191523ea47817b02d63aaa76ac02d1da95ad62178032ad6710bcaed84a6ad53337c2c88cd884871dd4a978bef1d82090c63d8d052d52384ab58c15d0012226ab57c6470dad5ab6afc84a684872fbc2e78ce9250e1c843a882431c7159feb3f8bd085a71b2c16956ab8876129ab54c36504855a9eb4c953f86e254fab19c0bf2c655a96b529286aa5f1d14a97564ba98e592ab52c3f719d15a8e1f59694ad4352ec86b969f86560a4a8f9d66f23e5479e8f385c4ad3b13d423f569b8aca4e12b4cc36d2815292e1e183c514955a5e182870e9b5f14e40d98daf293a17126d7c5bf0b8212a40d991c8960b36bc5828db2a90b02142719484ad2b59bcb49cb93076e312ab48cca9195e164465c568f8d4e2faab46c7652cfa1cf2408ccd51c86369470c848910215a2e5b983b317253fd61fb8c988f7f1b2c3df4b959b0e1a9c5ca4cd3885a3fd2660ccd319815a261fb8cfaad0f030405f8414ad0b0fdc9c956839a92046cb40c7430a9159fe61a82cb19210dc63b3954c86df0dbc1b88032acfb0dd4b3e565980be0334b2c567d86ee00cab3dc4ef0a2d4f369e68a870b2e34fab3cce03188159de880913b079241aa19ac31d066937862e88de0a7234e446a44b5f87760f0c5af55c99a421bac68e4b69ab922da25b8cb7107760edc5e45675835e04c411181eaace71d9c29a83770e7904de8bd8033026e154ab38c3bb258559be1e183bb16c155d66c995751a9559b6508857f0a6611fab35c3a91949581e39d839eab1f563c1dd9606acd3476c2d043d38e8a0f4ab33d2c32ccb0eecb31c3a91971326e2c88c9aac9308ac31a538798f61764637510b883610748434aaf87e62a12556caad157a176455750999586172c55d5089a112106c2109098a113442c20e9088909f016c42751f3ac924e1c8f95661973e0edc6324ec187f20fdc6524ebb9d820ab415482a31d75561608881130e7908a61149584acbf081420a4b7196e2325ab2ec6a51722360c3538d8e96d3320c1e18b68acb70fdca965659819610541ce55c38a7217026fcc5f50b012dd63a58df896bb2d745ba95c296df325419f8b6e96bb0eec5ae4ab587762f2a552caa50b0e165455a56578b1e2a9ab2acd49152a16246ac4dab9bae2b7c2c48dfc892b133c7678495237d2fce1dd8c7c94a32fcc2c3859514a12fce5f9858f149d2a966d5858f154943368668d44aca734f42c38d4caca3148cb1a564f8ec61a42b26cbf917fe162452a4a57878a))))) (q (q (q (ReplayFast.packedGroup 6 0xf3ab8ec20b037d3a960bc821103023a92b8dc05300661154b6b571989ba139c7ae57178cce5b5ab8ac02f08c54d2e075934aae2709341938290ae1f0c8c1ae57079c3637042c88e2cae0713c421a8484ae03040415b8076adff3b8423796fd801a004c94a56f5885e5272b77c4e909ba187ab74c5ef0b815b8e2e58620adb7135c28056d780a609d2b66c28d04dd5b2e14380d6ad8b193c23c8694aa7314842c395390a895aee1b696a5adb65a82b51c6a92d0b1d049d0871d0e3656e2b26c74b0dd61e0a5fac4f3094d294e39d87350af5293e5fa8a530b22293a5fac5970b2a2fd2528ca512c99233638088cd0cb959fe37294ef2ad32334ab4567985121d94b3ac64d0d21599e8bd8550ac97134c28d849909a157ce1f88277073d570e24384caab5b12942df5281aa5a4a04a7755a390560f3a45bc8b70d9955fe02996b48f8317f43e0556b8ef6568a92ec203011203fc92e54f5840606fa982c0ed26094b6e02a92daa9e71a24306547384de0f8c8f05463848a0a42234c39108d14c1e07d805d041a4c1a9f3c43523b24d843268484a7c7137c215846c835304240f781a884ab0b9c17182550da94cee0ff933a9d6b51cc75a88f4898b03ec313967a814b03d427584c5014a007c25353bb87e24eea9c3c0e500d14e1606d803725c925ce4ea83bb12e5149e08385270ad147b60d091eca6430d941e7531b82a6065298cc77b06ca1e8a965c0cd0196017c1b683e3073a0e8c3b084148f571eac3b9529f8ea24c62939c3912595341e3ba8d069a471dd469152538e8a53d28fcc31f253d447e02b9252a217015ca3151098cfa49cca1e4f8390061ecc032800504f5397e0b6931b239e23ac00880031cbd39de04093849cd701149054e038e8222f26fcc77b2d0136be3a08f82998b1a4c348864f08f9324610a89f498d350449f486b5209a1c32628c05108c12f3e2cf855294e71dec45e4a678676108a4fbc6a3181927d629181230a8a47e4908499da19a17acab98d4491f723ec9ff41378dae463c34c40a787d60fb4b5186bb014e320409b498f8d761c2a408c087011a13423dfc089011a17123b4d5930741183e2be969d0af5131e3b2918483bb59f41b84137826e4a620a8c76714ad04de05396a30d7604dc22b8c50826f0f9c40896a304d21aec12d81510cd61cdc39c8649026e1da401991c9035f022404680c526424f8a09bd6a30d76054433586490e721cdc12d8137014e09a46498087006604c408c81312d461aec3358649192606bc0ee84c70b42064a263c6490e621cdc3fd84c709961424182860f2d951da609887688a9328941dd8994898f47648df858087030e84121c2852b2505460538453088254bc1f396a30d76096c09b82e909621bdc0a88089010e023406280c7019203bc26784152d8a183c3df8243023615244c784c70b421d9c1c090d6931f0eec1d4899c8f7f160c7f5897b2ccd090e06480c50c1e031c20a80ef011a1bdc121898f098f25ec23e870d0562131c4fb87bf13e9131e26390ff062e44e24bdca110e76435a2a4c54912f5263e044808703d6031406384150b42447cb7a876707030e7439d8289234e1602121c24329e62892121c98f143a26c44ce89ed27ce25920a8d6a30d76029c229825b04d200cc0a88131070213243f282430e25263ea9785fb2b0e173ca8047bf96a2153e1dd9678898f43fc8a9916922ce436c8ab867b08561efa1c0c4cf2cea142428880d706961c320a8c4c30e1504ee3998735023104de05396a30d76191c09b84570cd504deb5180a707ce1aec12d86470cd6116c86484c70986126409b8811011a5ad4b3a80d704520d4cb77413786961c3a053c3ed2d461aec12d813b04d212b405383e7102205449df8033026e570c313870a82a35a8c05386bb04b604ec13484ad07ce20442a78a572b1e05441c0891b8c8a266a1c0c3e72afe246c4c7938718f63234648838118ad263e3a283b915062b64b428ada92370f14a6683bb07ee29a45338a612da229722a7d6df0b3e021c09b4151814e0f9cb5186bb04b604ec13484ad102248042cc88b9026d029eb5186bb027612b4134825b014e0f9c4088151277e5ba20a8d6a30d7604ec053825b02a219142a7899b14ad22e645c891b0772263a45cc3c50776242a2a7c3e705d204f4900899b0a9e160c38682bd0329153e30488b92be633142a748b9a9e617ec70188b9083a23da4cdc76512db0a24348454f96a23b042a79286917317ec5e78e030e7e4f7a408d65913350546b5186bb07ce054438683532e0e145a2a7c7452cfe39aa256c64908aa19aa0a8c13b2d461aec52b92010c12029c25683e70822096c386834b052e05444088cc516a239da0a8c3e70bf653cc1dd8c692e29029eb51813b04d21aec12d86470cd611540a893bf0a56029c1f390c92cb256b4b5a967d0a9e1da60d98118814f04ecb518151277e1aec323866b08aa09a412d899b14ae04dc019813d24024324ae181b309464e2c30881eb017e029a0a8c3e72afd04eeb5186bb02761fec1348461085a0542121c2bd031d05460a8870c83632d446c9415185621a4a09dd6a32e2e090c09d81510b061aec1f396590e1a0f9c35d8353014e5c3c8f197032dfd0546b5186bb04860f9c09d96592e2e054438686bb2246096c0d8970f03be478cb5a85c489f30d9445c4225a216) (q (ReplayFast.packedGroup 6 0x1a6c9e2847d0d1e31e2498c3bb12ed24b64e689c6924f4efc4df4917818a02ec11b49138ef61ddc4d649119222161c2c889ee9223279c2c589ea921b022404685c30b921714298851f277e4f2c7f589bb240a2702485c7370e661a3a484c4fb0c491f8e048812903b11516bd087370f7d075e29085870a89051e4ec808701125ed4bdc87e3122e5e5c0a3890903ae25fc4c589892f621abc0f5893b12423e0413182cb12a5075e0a381d72f6226fa0ebc91707d224241e397970fc65ee4bda81d713b1242648988b8828f22e448988b92f6a051c1e389172f2e1f8cbdc89d907d2075e48586af0d46075c32283e9010e02240f5865927a6099c48e93c71271075e043808903d624b450a93c712bd051e0eb97b9004e0064a258977028e24920ebc11b0ef2245c4ec873f004e00640e481a1029605341f497bb11e61fc40eb890d12220244484490d8ef224344ec49178fc624564ec89c70d522742486c73f042a23cc3f881d29217021c04481eb1262258c7c047e38fc60fac45c47e3af7227643f183c512151f8e3f1890d12262454046808b01120fa42e289090e6e0b2c36d8916922b0f144ec491393b20f8cbd9490d93b25ed43f197b11f020f1448347e3af6a281cab587e3273e0f8c07789d90e7e023404483e9124e236c45d890d17c22584bdf895a921b244c48689149227022c04489dd13422444bde8f44921b021c04480911226243448b89ad042a068478d4913810e022c4bc8912921b0244046808727821224797890c924f24a4491892b124e24bc48f863d0912261616591ca922b023404489f91352245481b8a0c93070b2c78e47e3aad6281cbdc97b513b2009c00c808b0296260c3f1869f2e9a2612ab5ca072f725ed401380192f2e55ac0a587e2aad75e5c50397b507d255ac49283e32f6a0234044973d17c22584bdfc90912aa40de24481a1042a40dab9ec3e32f6a0234043973d2f7a0244bdf890d135a1224797c2151e5d5efebda8087011206841658f1b042a245abdec9a105962782b9ec3e30116022478e89a112223d160d0821520593c760468087011602240488f451e3a12240d089acaad70f8c043808b122624a44ee895b012225e64fd82151e491f8e4bf892112f2262424487e2940f281c9ced7b912ed281e0468087099e27649e589c12e2213dc1f1873f121e2494ab5899e940b4e74b9e4943928e5e5c4a14a0393b2022c50397972e9a280c34f8a048fc7023404380890fc65ef481b81d11e415ef6046808701121f8c7c357bb88ae20424d2c7790ef62692bdad7b511715ee61dd89d8af6f27644e386ad127d5ed606280bb07d608c2bd9c3c5121927364ec869f13995ec69df80270032512aaccc4892b3216ba0f2c0c501761fec9a1870d2362065c0ca81e5046d5ebe39b86da835f03240d75205811a021c267881109ee11049024f9d854a0aac7ce57ad819200ac96f847cab6f1d04adb57ab87ee4eba83dc08d0116022483d83c9206d5ea6043808b01123c6c1e48f24af4f1cd439c868ea05f0a241624f8f9f1e287e79381cf205d26ce4d982cb143d27ee4d282cb13f55e9692681aca9b31cd4a6c47e181761f82bd1c08b011210145f857a1811a022c36d4a198a5216642be49af839a08824b1c96314320b2c4d7579f8eba193434745c78a62171aaddc51f0e5256ec2ab579d8c8a1a3c34c86b72e255e6e01785372e3b1714b8e85be98bb3174a045799892e17b42df5797811602340b457958bfa11aabc9c73f0d46233abc8c699236e1b52bc7c44928115e362dd91b8af17041c0af578987ee2a0abc3c7ad00c9211e42588469da3132476857858c764edabc1c3f711ed5e0611385f50c615dfe0948b2caefb0eec61e577b8c0a1e3284cc51321315de66a086a91a8d36e66dc859715452b1e2c88595158d5dde59c8125160d2b262c8859515915dd61a5828505895dce2ca8ab0a13308bc31b4aad955a426456657718eaa1dd41fe93ae8fd31a643f483990e79568616595a0aedf15bc8db47e986561fa2bb6c43b0b6e12babb5d58500655da62028c72aecf14ac2a997658b8a5446a5285bea4ff49fca88533f803a4cfabb1c04901515d8622b855083bb07740194c698d6a31a438541b5893e06d2bafc75f0c0e1e42baec75d0d213f960fb81ef03f63f92753c05500ae016c753575b80aa039418680b8ab3f14ac1b981bd2b3d5d6629497578ece15f2baac59f0ab12126214848f1092113a857c529215d46be291863d0892197424491aeaea74f3c2cc975180a21542ba7c3fd06ce0f32ba6c64d0dad5d2e28684caae930e34a735747a5022b82b03cdf715b216246e654e7863609f260dc7332c0d240627394e68e2f1ddc48088bb0d9a306c38b92829203240446d87150f095d1631780ff0c615d0e3a188bcae831aa420449a3934604a44b7573d9e063e240e68f9aae7731241d6ccb7075a363a5e0d73b2e7a2f045dd86a317715cfe0d0965097831a7c3548bc0ae7b1a9c35686af1c555cee3528d8e98f327444e689d918f2276ab9cc6cb139d3cfe14e8f3eae6f0aac0364f83853a3e0ab9ac02b08c55cce085815cae6356140a5572f84a60b8ab96c20907be00e2b95c4f3286d5ca62198462ae4f094c8f057258e9e1d346555723817e034c28c4c8b89d6322aadacd8f2b6a364ab90c1bf2e2b006cb8a571f86ce) (ReplayFast.packedGroup 6 0x154c326899d2b0133de40388b30d6649243d68cd1878a5cda173c6fb0cee0a7c1878ca1010602040058ef51dde475c13d83df06520bb440382e7107a1b243774ca1861e4a5411f91c11de922be0f680b5115e13dc6508f671de207bc0fa8cd0994310d427880610df619dc14f80ef061e4d8c77a927b1006201c92491cf107a1eb437786c92b9e130c77d8ea91d0e466c96091d50ab614c40b28eed1cd60e44082815e915f02d478085cd1dfa22bc6504cd19e0a16ec7774ca1886a13c437d91ab095e12c436485010f9621a64478868915f22bc2dd8c9f9e0a32760ff8eec8593000400582c89937021426b92f298f349cc7764c579df22ba60fe8eec94eb136453a88c1108a49d4431846f260a109c2588ae91df529d618986fd01da136437786f30d921dfc53a846f24ea219c2828615293222ba53ac42514ea46fa627c67d26e651843794ae9ae5629d62dd88af9dde07dc776481b801a0c4c37e80ed09b2016c96e842b084e392c72695fa8b9b0aa433a83130dfa03b426c805b1c96393440d846f10a649d4458888f10ce1ac435985cd0de6141470188ed11fe22d47bd927907f61754907481b8dfa0c4c076867509b2016c006881b08e6214c93a88b1111e219c93c86b30de614141fd85d511ed206e00686fd062603b433a84d900b6392c40d8867118249e428286f30ba61d4c1fd92869037109c77d8013000e1bf418980ed10360d1417686750f624a34457806904f61ac47438ef30cb2011c410c2b32621206e33a83130dfa03b426c881d1036208493a884510d64ccc23985cd0de64c1428284250856174436484b11dfe52747824a6f9dee0c4c37e84d9053203b45378f07155e207c1a282ed0836108477c8ef1040a29d2557c8530f6a4ccc003806894eb2404779832b048a19d4458888f0d621acc3798659078a1dfc73284151df60f8cb6b4a6f862603b414c8901056a3bca52ec4211ded28e62108ef0946303bc37c86fb1e023bdc19288ee945f19f421384e708e928561ea83ed23c1281e98185809407035c3c684ef0e2126ce3bb89b293f74f349c849ef945e28c42c88a36935b26b41dc83c518ad27ae2ca85971b6d27a61fb8cf693cb33441f98d1693c30fe41fb8c9e8ae30fe41fb8ca08adb15c42b6873c93bf15cc2ba9214927b2abc0c1ca6f14e905f676083f7127a0fe464d417582ea05f40c18f7693bb24ec55549cdacfa435a4d9c7790ef6340a4d6ca99077629724d5c9ab1f8e12dc78049ab897212cc77f495b81ce4bec4ad49a7884e4cca4d0d19b003e5c024c5d4b51c5926260f8856302c125e626c861d0a09259e00f847e92c7041c88f49618bee1e3206dc0db2569257e259895b0d96219442b848e92bb01440a9495b89665b6a4acc3a1041204624aac04700ed254e217846492a3495c885801108d9252e11386309287250c4a58e8b053e3a224a5c2a505563ce24a1cf531e7e3a4a4a0d0711d623ae249dca392bda2c2249cc93b127124f61fb83f9193924ee10e821515d124e6520821b144d24be74e892f1d460a747d04937822a06fa497cf9d053e3a6a494c3f91fe92456b5c870c85eb1dd43bd8cea83cb1d4ca78418183023a9474c4147a51e117a077c92f12520bb407789d9003200a413783e3078624f2077c929125e1a6c4ec814705ea245449b80ef07860f1c32c80c7018a023404580891286251416581e512a210541fb90ed208a16b447b492f93b224a449d892f1271079649681e492770f0c4ec493793b21a9c494893e925f0fa41dd893a925b19143ae97ad0d1d079632294110eba07943474929922a099c9ce49278a52313a491c01926352456bdb939d07c6276448a80ef0ef21cfc045892d12ae267cba689cf11da0b2c41591771332247e1b684c6922b5ee41f4897685eb0bd448a490d8ee22f3217ad797139e274407789d905ea255c3bc873f06764e7446d894b10025b5217ac9d913a21abc131893e81df249c9ce83e9273a0f8c077890d13b21cfc06280bb07d60bd4197892312b22f844aa891f12a622f411b895d1082164410d952508465ea425a907a92474e7448683eb05ea0cbc1f180ef13b21cfc46d8801273e24dc49180911251248e1f189232daa24ba49bc3e313c25b544d0492987c62764077873f0c47236c40082f685eb4e741f189d9011a0224311895305ea24a449193c5128224da4a9c08d0112256c4aa93c512ce25062e183f727ad0bd64a08623121a4e741f180ef13b21cfc06380c5011a022434d88bd11b623fc42f939f05ea4f1420a85c30b92257c0488953136623dca2a83f7135657d43874953810e022c7a18f41083e254a4afc9a12f0627924a9c08701163c94763871285eb276439f939d07c603bc46d8801121a277404889fb05e9188e492890d273a0f8c06280bb046e021c04589570c46277c50189a701220b2c7a084211e49188e9ce894107c6276434d821b01de580c39f88bd112a0234044862326ca172448885c713d12506486939d128224524a5c3e3133d250605d80c707d20d6c4ec89410786099c4a5494187d62764043808b0d5e254c4af833b12c20b2c4a08f41012224924a0c267128125861f182671279257e1f482671271254ebcb8267128d243648689bf2326022404685c30b92021c26784f712a5243648689be92a7022404685c50e6e1ccc95280c90056))) (q (ReplayFast.packedGroup 6 0x3ac9e3846f1df22144104820d239e4d7c99d8f04a8c33c1c7a982a91ded4cbe14c80bf01a24cbaa2ac4e71e114f4e06894551e0e4bdc77694551e0e3c243448efd09ce4f4ca248efd0aca19b40f6838902c21f7c42a8a5ca8ab0ab4743544ba3a20582a24cf05041a081c7a18ef0a87b0e2c7a98ea8a60f139c27484e31dfa3c14bb78efea3f347e477b4a5d8aca11ca3e5c7cb040a3bc4983816d14ba3a1a3e5cef90f963a1c0b98e871df20c7c7a18ef10406081c7778f0509d20ac49ca80e51ded4e463d9806aa60f2974122820d1e0a13a41048eef01024d7c0f680d301a23a1c07193912d364c1c77e53d787124f4e0689462a79b0e3c77c53c783da0c7c27393c70aca3c141058eef26be020488f53c7a216496c041800d1dea11d4336939aa78b107c77c435985f20d621b8c37108f94e56085808103da0e3c88f539186320c7c1898ef51df23bdc9adc79908064d9a983c0811cee1f242ad803b0fa31f4477d529580aa0c7433b929511360014bc35305863a0a9426a84f509da13c43798f051e023bfc0738c9b0baa1412981c7991ded4bee0b98eeca56b03bc05b80ad0616040497788ef09d63bf47848eff0cea10ac7a98e87240b3bb40b98f2ea3ef3c1c077816509b23bb41c48f531d0e039c0c782ad01fa01b43d6884b249e492c777820325de4e5c33692e108e63bfc2b284f31e093d4e07c82b721f13c7615d8f529d730adc15d8ef70b9a3c1a51cc38b1471297615b8a5c8fc30cac07d838b1de207c43f0921b00ee4c1c77d801d1e0a109c14985650cda52040b048b387163ae477848ad87163c72422c38f1dd9207697d91a08f970adc902438ba56a0a6e8fb8f071de63c2433b831d11660a64981838b1e060af477b87710d6622b492488452e9209ec14d8ef9103a1b243e5438b831a0e2a981d1f71e0e22cc37d82bd1ded22ce7798f0911664bfe8d88ef6916747dc7838677063a0a7c37d949b1e063bb43b8839104fa201c45986b2a5f7007c03b52d381ee43e295ac0f7008a0acc03b424184820582939d2b11dfd498623f842d1df5481620d8ef6a3ef03dc930429b853602b4735827ca3af107c77851b583fa015c1ca800b24f24a2c946800f04fd002e004800b289145d61958ca11de543b61858323064a3bcc77c823f072a41ee13f9241285d41c637e9548933b3c2427384e909c63bf47828eff0ade3c0cba6856f23b2446c2f585fd2aea1bb44ce8d8a866b138c19a48af9dda07dc777866d0ab608fc78190711df20c9477b8f090ec6035406680c70afa11e48e18033022a1a1c4578f06a0e30c2c06081fd072a09fc40191cf02c24e040b280751d0d41160b68eeca06f0e24a178eec9feb136c9694fc789ba3c023e2c3df0b72018410684f526c603643e28ef701f23a1c7e390771de53f1e8c7834d2e264e6c3b283990d161cf23e2c3df0b7213d410693630f8a3bfc8db85bb2aee15d40e386d323ed1f167e383df0b7213d4106936301b20ca402b808509ae1f3c42e87c51e064d0c2b78efb26d611f4214848f00621b2417547c580ae0f7c04581710f8a07249bf9505264e006c017864d2d193f1e02b92b12d3a4cac77f802f1e064dfc0b881c90f89004e2ad8fc7002619dc8ba8f069f8f200c8e7839102c1004e18e839104f90046008801302ba490413d4f9d90a2214c8e7923702ba003c13d4f8185323dee07d90f89eef219c43192592d613d4e344933108fd3d1602e80f901ad3a4e1c48e931dd93d0e20e8ef89e7f19a453a4f3983e60c4444d4f2f855a11bc97f806c862f020c18b92789e4b46dc77f4f1d883a3bc278dd2e926b53ae652e80f924c13ac63bf85e68ba7174c2824ea994ba3bc2752c24505660a4a751c0e700d129d61229442903703b437f85048ba7139c47292e108e6206c77f85d314ea3c1274ec2b72bd201da74dc2ad00d53a66279976c9d2705bc9254e6b87223bb267bc08327290b9e8ba8f070df60114745867d09ce0b9c0748ef1236a3c0c3b886b3115a212c9248e6a85cf45d478386fb063a139c33e8e8b1d12230437786c90de603ec02e832f2dfe07b41fd8ef919ee2074782910909de10ac9b182e71dfd3a2e14f829d1e0e3a1c65091751e013a2633e84e724ea4a34735c46f002650f2650c5cd1e0e322c743926101ee28e2645c0ed063a0a7448042e79dee3bd418a82e71d0e03944804c4f8986322a173c4eb1dee3bd418a823f0cfa09ec403883d09ce09dc046805d01f601148ba8f070df61bcc1738ef9065a107c3c080d71de2081c78242e790aa19f42738c4f1e0a0b9c77891b51e06157c23942e781d207d41734c4f8df613ac18a820d1942516c41e885509ce313a650c30d047e19ec14f827b100e20f442a820d01061bec2e684e719423c0407484ef1de2313e3158c4e9a0716ec8ec48af815619dc14f927b100e20f43e586c90d963bfc45791d899ef13a464e82e6903b1bec33b829f01de0c3c02c823d0016004c002823f1dea0ca417282eb05da0f7c1a28eef103a49d43d8933300d23bf47438cf71e0a13a40fd8ca099ef018419484f5041a4c1c9b18f0101ee137491581ef1de11f2e07787cb09aa139c26e84e909c63bf47808f051dfe018467b823f1dea0ca47618a3899ef10d478286fb0cee0a7c34d830f04ee09ec40388b30d6633dc743919b23425dbc2b9964f1e06) (q (ReplayFast.packedGroup 6 0x3be2240c31d1e1109463c687310da9093e24089df1e0a093c128856d1e060934018801d08fe3c2477a831901060c6c06184f11dfe1b7436585dd1d0e0aec03b45dd8c2e137402a8d6f25be06ac9738d8d1ac614142ee87a4890300c42404ff583ea3fd27c0c677063a0a9413d880710d620f49824f7b8d963bd2011ceed09ba0c6c336803100ae008c7bd8ef3049a1a2477a8f0701060c6437c87cd1136223c43186ef0d921b2c77f84f1095212c42804f7b80463dec04182471de93dee18e805709ba0c6c11e9279251a0e4413f40238052008c0ff81f103fa3c147788ef909ea4dea7bbc31d0aca19f483d4f2589ba139c2718f011dfa3bfc04688ee95d3107407e8ef094730c6c033438d89ba0c7c93c405980b20c6c150838d24c64a34574831691e319f423741e78642079a456c29d270d1f16403924910aa1eb4237800700d513169cb8ef288db16e43f442d386320b4a14dd10b08d9004e009829b1e0e007c47885608537004c21a8eff085a3bec00f802b09ea0e2c778805d00f60a6c78084cd13560c6c26b84c52656516433687c501f24bbc7a292f500ee3bcc1858ef5053233da3e2cf010d363bdc37f870f1a6d1316780838b1de23c0c30e86371a5d0a6e009842d086a0a6c07d801f00ea0e2c0c9429b89a21312009c4f507163bc402e807b2d3a11f42ad856f1e063bb40098ef30d123c2478380ef07ba0a6c78080fb2d963dea14dc4dd05350f7603d830b062628e214dc1f100ae0c6c30e86f91eee1412009c4f508fa3bb42b9855b2d3a19b41c58ef100ba01ec0098f01115a0c6c14d8f070d061a1c784831d1cee46d43e28eef1df20a64022808907ba045403b968d038e0304a1a429b915a004c78084f507163bc403d80ef05361f14185830f14733d1477b47c5ad3a19b427a847d0ab63bb40f882d51df20c6c67b8e771dea1f1477748ad80263c043f0c4dd1e110b561ca94ad29cd0a6e14f92fe802713d423e80131e11039691b942480270e2c7788eed03e23e04009407b81ca3c0403d84db289101ee14d8ef100f63a1c21092fe83c7156c23e407b85363bc40728f01063601ec77982d5010200040048eef04123bb477c816d247a078a16acf0901ca3c0418d82d51dfa01ec779805903da034c97d831d24f21ec496280671df6000c216847d0ab6495c776429b81ca3c0418d807b1de607b414d82051d0e3bb4aab8ef88637039c07587ca85ab3bb40728f0109b201ec77981ed05aa3bc407587e10aca3c14106820b1df23bbc9af831b072a020488f816502da3a1c05f92c08fc3039478082d51de203ac26c87e11df2082477788ad02de39da456c07b1de60c3c77b80e51e020b5477884d901d6397c45647e181ca3c0416a8ef109b203ac72f87e085ab039478084d900f63bcc14d8203040e08147438eef1e0a3be40738565240d039616a8ef701ca22b68d88e868fc322b474342d581ca051e51c8e8681cb01ec77980e51df2082494a8eed1dde051c8e79350828f051c78380e51df208347828209040a3bc407187e11dde020403d8ef300b207b416a80b88fc313a478442d580f63bcc0688315061e0b52072ceed25f601ec7798395063607b407287e11de2038c83b40e580f63bcc3ee9237054201ec7798395028e3c1c0f680d10d2e498c07282d59dea3bdc0f3c2f905a9051e03d8ef3054a051c0718ef1040608147768eef1df20e5497d87e103ce473c0029390828f3c9403d8ef3054a07b40a38efd0cf65bfc18d8ef9252a47e49254147a5f6051a94ac205208b41147784147828e3bfc042807b1de60a9479281ed252a3c22129cef726ce3bd20a3c43500f63bcc152935b0d36034c06892b1236e475433681471df600ec03487ad249249ec77a967523b24e0c29881bb04a60baa0a3d1b72562130caa895cf279e19340a34f2580f63bcc15280af26b63c142728efd1e4a1eb42708eff086a01b40349369006a00ec77d91b709864bc4aa8535b80f63bcc0f6820d040e3bb49ca8ef89e4b492492780b700f63bcc9ad866d04f609f40078eed072a3be4102820d1de23c1447584e10ab63c929add24f015e01ec77981ed27023be49ad8f05040e3bb49cad4d71de14e061028209041a3bc4776935f1e0a23ac270855b2e063bfa9adc4e124e54cbe07480e50f973bc41c58e8680f701ec77687cb1e11492e0f68209041a3bb49af94771e091f861018eed24963bba2b0c38b1d5101eea1e93d700f5032e344829280f73bb403d81ed1d0e4bec06580e30fc23c0c2b0938123f3473c3d9806c9e8705cc7434ae59dda0e2c0b78ef081973bc41028ef9040e3c141018eef01a2032c14982910cda0e24784924b09d20c7c3ee9395111e03948fc40cb9de2081477c82031dde01ec06980d1019603147258e4d049e093477a83e1079228ec114956315c91f867848e8702da038c0f6930727ae1f840008003223e0c4c18c8f431dee4d6c77a47e182da01ec9eb80e303da1f84032800927311f8697d805500f607b407193d725ca48a4777831f04123be22b0cf030ac2512203dceed05321f8403d8e8702e64f4a3f0c299017e0344148801d0fc2059403992fb1d0d1f8614c80d10522007405f807727a501ee997866d053202fca3086891e123bf43f0816500f51f8627380bf12aa3bec1c4838b1de24f1c78087e1115a3be29e3c4e7084e) (ReplayFast.packedGroup 6 0x1f1c92390850392107c9948ef0850f066c002869b03c704ecbd3868f00271cdc08c4005800a004c4228ef880273bb402b8013101e078c77983931dde07dc1298081133a1f3444787c7248e1a247838f09066a0a1c346868b0cda00141c48105005e006c0108027005a01ec5188419078e0de4aa783dd0a7206b437986ef25821b248ec877f0c2647e24cec335101e078c77982870042009c03d80d90636035c2768f00883310643bf878d0de613d441e80d701b21f3a1c9c115022e0f7219ac0051dda0cd41c945db864a0ca477b8ef5265e0a7467b4335800a0e24016922d2e260a4477b8ef506564cbc77c83f30669078e77683910009004e0028eed0bb64f340f18e8709aa203c017802100f6004c9b1899d1e12466c7e3401381f6004c78084db1e09176e0f18ae51d0d078e77685db02e6078a2edc4d5101e00141c48027005a01ec2ed80c11f063c1c15582a51dee4bbc7794f838d123d0e1508ef28bb70a6403d82911de60a742ed8ef683c7078c057806c83c700bc26a8105016a3bb43d6924f03c60572772ceed0042009c03d8ee4901f00bc407847e9dcb41340808ef925de0e54779483b8dfa3c2240ac03b0636256c2808eff0962509a407c00507123bb401680d5052e0e4e1c88ef2800b001427a8f051dda13540ff84ed1e020c6c082825309e23bfc042911f02ca030c00d80751e8500167768253005e006c03d847d08fe156c33680051e020e4c743838b247a03ec778807700ea07c414c828702ca0904779439387263bdc017847d0a6a156c23f8eed020a203c2b78f0503fe058c8e78173265e19b477682531f063bcc1ee81151e123bbc2748e76901f0e4c77b932f005e11fc336847d0a6a4754129857b26d2203c8e787b31f063bcc34497371e0d0e4e0028f01005e11fc23e802100f60e4c08092f513390016017847f0cda11f47768253063620ec782856f1e06477c7438ee5101e4da477b87dd239e205491b87b31de6019c002827ea3bf0e2c00981711de13b96017847d10763c142b78253101e1f748e79369246e1ecc41b82791de520ee18d802f08fe19b423e85350ab63bb4129810503fe136c945808100163bbc779811507b920de99792c52e6e3beca798f06902b01ec1c983230bb509e614e88ad000a09e2407ceed020a156c2b7936902bd0b2615282c924a90e4e7768105005e0e4c191832506423bcc77c8ef508fa11fc2ad866d102a122e920942487273bb412981050042009c03d80d71e8a036407e8e871de205b40f8815b223e473c00087b300cd0cd60418eed04a60414013807b03fa0cd477b83931de60c8c24592ef1e8a03f47438ef102da211488f85db9e4a3c22245c3351dee0e4c77983231dda07f4041805704a600b426a84f509e202e43e68f051dfe3c2441c888f0d964b643c083890dea19b414b43939dda07f4041805704a60e541c984d509ea02e47828f0910724b621c9ceed072a08fc0fe808300ae094c082802f0726203c41b927905ae0ffc3768f08866b3bb40fe808300ae094c082802f066a3bbc2458eff0bb63bcc1ca883b072620dc93c83ff083e135c270877f1de23c047828ec70366468a41dc4d509ea4e34782883b1e11176e19a8eef022e045477681fd00ae00b41ee85db01aa135427a8297271a3c147848389107720ec96c45db866a3bbc08a811707ba176a245c3351dde045c08a802f09e2122c77983dd08fd122e27883351dde3bb40fe808300ae094c082802f047e0e541c9880f106e49e416b92ab07fe1b241998d0324c63c1440185df239e20521c9d259251a058c9219424866b3bb40fe82c700ae04140cd9261035a16ac96092951de608fc19a8eff23b21b248ef8392866b041477681fd24c206b412980830b564b0494a8ef3072a08fc02b802f066a12142ad928b285e122c77243358cda0cd478452c189ea13c478285ad1dfd4a5604182531dda07f402b82c70336477c9c6888f1e124a54336868b0d124d847838eff0df61b2c37752959dda07f41298105005e12142ad838f2515477e26a8f0909d2138c7828eff27ce4d8439c91dea4c33bb40fe82c70106015c129802f249a02e426a847f09aa00bc4ce847c99430a5c24283890ab650ba173cca105ce3c02903d2f325b619b4797c03b24c13aa61c589011d0d22ce1508e86853f01ec14f82a51dee3d1474347d98b8212ba3d2c7d91de117767b381011d51105e27382991d723a1c53782b90f3e19d478343dd8d161a3439e425384a63c221b8cf011ece040407d8ef11dee3a1c0b6973684a7094c77e85dd0f4a02dc056830b005a0c4c77b83711dfe10ac7768e9f05260adc15c8e871e0e05cc33a8f2e86e30c4c77b831f1df2094c2ee87a5061600b403d8371052e0a4415c979f082d0dc62ee83191dea1b4c1898ef7063e3be41298efd0f4a02dc056839b1dda4e5c336868f06e222cc743437182e63994a558efa84a73c2418f8ef9004e0c2c010807b04a63bfc27880d70f4a00b418c831307ba3bd477b937b06e20a441a682e307c6063c52b437184a63bfc27885dd06323bd4369802f06ee0dc2129d2071e120c641898252a4970c7c784523d8042009c07d930ca40f0f8c2438f090bba006c016831921923bd416e8274a3f33c14a118efe8bbb1e9478483191dea541c18f85dca2170e2475e8eec8f4b120477945dd87aa)))) (q (q (ReplayFast.packedGroup 6 0x184c369867d2af2272a0afc15f1dee05647798eed00ae094c93c928d1e12001477e82530cfa3a2c13e415f82b23bcc0028efd1dda015c12983211e123bd433e8083246250920acc00b1e0a001477e8eed00ae094c03d815901aa0c9c19583231dea3be477b8f09010607f499787cf10ba06cc0ed8ef102be156c2b1860b0c523c0a0afc15f0cda3bb402b815906463bdc9978253064e3bd4041832b1df207f493c9275000a11cc77e41db82b20c8c77b832b2789057e0ac83231dee0cac77c815f23ad06ce0d38eef000a3bf42d585bb24da3bfa0afc159064e3bd4041825306463bdc9978eed00ae0cac77c81fd0f9e217478480d500163c140d38eef000a3bf40af855b0ac63c0c31482e723723bfc2d5926c82bf0e2c743815906463bdc9978eed06563be40fe83271dea020c78480d50182002c78281a71dde001477e8253020a00b403d928b24ae0e240b29369052a08cc3148a6f03663c041d591a282b33c240ac81db00163c140b780051dfa3bb4082802d04723a1c0f1866d08e6214442a91cf0f6e0a1c148838902e6057a143ceed053205cc03641e384723a1c0028efd005a0a4c9cb8a6e82b3076c0058f0502de069c77780051dfa3bb4129802d0ab6158c78181e302b23c2411c8e8702da3bc431482e71dfe02143d384170cda0a4a0f1c1db03c63a1c7848239834e3bbc08b80051dfa00bc00d8021004e00b475c829105265a343428f071ea6173477b41e3800a3bf477685631e06156c0ed800b1e0a05bc0d38eef04a60414016807b050e078c0f881fd1de23be431482e71dfe0c5c06182390c1206f420a42399e12002c782862903b6069c7778117022a001477e802d00f61e2c39e8335052e0a4c5378239057247da19ac0051dfa10ac0058f0502de19b434292051e0d0c5e2ad80051dfa3bb42b18f031e12069c7778117022a0084013802d26f24e2c77b8a6f0f161734149873d0d0a3c1a173c4f32f190a1e0058f05034e3bbc017807b010a000477f806709e616ec25387b70c1612c4435861509fd078e02b911f0f9e1f241c48855000e0a5c33688e483b7002c782816f034e3bbc0028efd1dda015c1298105005e0084013802d00f63c0476184ef1de2035c0f880fb1d0e05b40f1855b0ac63c0c313860b0b5616ec77f808508561f1c44d87c910ae1eb401d848d06e23bec25881db1e0d078e0028efd04a6213a0b7c021004e01ec06c831b01ae13bc780400b80163bcc0f1838902de4cbc981416f834e3bbc2e4828703c60e24016800b1de60cac14b82e71dea020c784866d05223bb40ff80051dfa159402b8253020a008492b87cf082e215478088f91dfe05bc92e8ef085cf504479d41e380163bcc143832b1dda07fc0028efd0aca069c7778117022a094c082802d26761f7c42a81e32516020c042800d1dea3bfc23a83df0cda541c14b86d307361cf20f1c0051dfa00b499781e31dee0b9c784428780163bcc0028efd005a3be44228287265e3bdc1918f0903c60b9e33a866d1e0e0ae414942879df2001477e81051dda211499d87df10aa49640058ef303fe15940d38eef022a015c129802d25160c5c0068ef508ea0c9c33682971e120e8486b87610f0227ca005ce6b050e3bdc0028efd1e1219f41738eed03fe1594129810503c6002c94542e7800a3bf4776810506420c9477a8ef9072a122c99d42879e124cbc77681ff000a3bf42b282530cfa3a2c0d6cee12dfa11d20d3cf09034e3bcc77681f7000a3bf4129867d09ce0cd40d68ef7265e0b9c1438e87072a176c77c41ad866a03540028efd034e3bcc33e8eed03ee041403d8321064a3bd477c823f21da0f241ca8f770ab6158c47e82871e0a3c0c3ff831b248e3c04a4381ac866b001477e81a71de619f477683350722078a19aceed034e3bcc1c88287800a3bf42738eed03ee094c04080570f9e21543e69237034e3bcc33e827f8fa609fa0f1c0051dfa3bb40828021004e01ec06c831b01ae3c0427784eb1e0a3af477f41a7800a3bf477681050042009c016807b034e078c06c831b265e3c0477b832325de4c2414b829309d63c24782838905723bfc78386751d79078e0f18eed050e0c9c19583231dea3be477b838f06690a1e78480811dda07dc12980570336069c0f180b9239e001477e8105005a01ec14b829307120ddc20b928b26760464780855b0ac63c1429c8f0309de189c30541e3800a515477e41a78336001477e802d034e0cac14383931dee078c148838928aa3bb40fb808104a6041488f926502de1f2a0f1c19b000a0ad40f143938f32020477681f704a6066c0d3832b050e015c0028efd07263c0426c80b9239e041403d8389206e3a4c88f933b0ac63bc40b28f051e0603f431482388727066c0d3832b000a078c15c901c850f19b40028efd1dda04140108027005a01ec06c831b265e035c7808ef703c613bc27582b9245a3c1477f83891d79069e0cd813b005a0a1c78381a7265e0e4a0d3c2871e0e066c09d802d034e0e4e77b82b9245a0ddc1d041a79dda19b477c8f09108a015c0028efd09ce07dc12980810f9a223c19a8ef5034e0f1ca8386c907ee1bd20d3c0051dfa3bb404081f7020a094c94585631e061594782911f02ca015c3e39247083e069c77881c926510cd60028efd1dda02040fb810504a64a2c2b18f030aca3c1488f816500ae) (q (ReplayFast.packedGroup 6 0x44783807b04fa3bcc9f792ef0dba5ce4784427d804606b474392e110a648dc129c2a124f508e6190946c84674a34a12420186420d620f3c15f00f602349778ef31e023bf40d68e871e120c7415081ad1d0e0c6c48041db835a22ca0afc01100d60c0cb56406b857e3c1a011c0111e0e0afc0118ef30cda00447838f090cfa3bf4958806b1e024dd48d384d080d701ac19082fb06a901ae18d80111e0e3c240118ef30cfa3bf433692b11dfe138c042831d035a3a1c77a823f00d63bec216860d2d3a5ab478282ed05a64ae4a168eec80d71b2c27b84e3007626ac214884912be1964360406980c2035c015847e804719b49cb4011802219b426280110cee3c22008c01113920044030805f0d3653644c6801100be3bcca6a8eec802306b474382ad1e1203bc0d68e8700f6008c779831d00224bd406b8ef502be0c9493d8ef924921eb40368eed26d207f41ca93070591008e0348f0901de1a6c03d92ef09aa008c77e97a703ce3c0427584ef256a3bfc7828799035a3a1c215933310aa1edc042832300f60a2464e81db0f3e01ac07181650f49079e0d68e8701de00143cc82450eca3c6c77d8163007621543db8ea28047135419180ef000a01ec47784f509e211dc7808f051dfe079c01a80232391079e04281ad1d0e0c8c077807b11de3c0437c831b00aa3a8c4ad87b50f6e1ec477d88b110d61ac428285010cb2185c258845f1e06152c1ee8eed03fe4b6c1c683191df23bd41cc83db081d01a603484c483c7485414940699e1203bc0d68e8700f60c7400892f501ae3bd40af927b24921eb40348efd09ce175a034c1ad1d0e3cbc0344011863a03bc0d68e8700f6035426a80110bae3bf447784f509e23c047828eff0df2326c7c081fb040208fc7778ef91dea0f7c9b34011835a004474341db8006442c3cc41b380ee4cc44b3416f81f62072006c4d903e205c42b1816f001a25420b7c17102dd06b68d88560834f157c6a7416f83e2158c14d416389b23b6a0a3cef7048a13c477f84f51e0a3c24997800505260a6464e814702b30154042831309aa41c496d936b006a10b48e44063a72e4cac78184f500aa3bdc0ac84850ab6277c7769369106e1eb43db87b1249e21ac0b1829902de0a5c65083891dde058405a806310763c1c40a94f31df505be18d832b064e3be477a8f0903fa020c1c64163852a0a4c1c4832b02c207f477c41598636109421684351df63bfc26b815905324e6c77a8f090dfa257a0acc42d1df600ec21a8eff1076256a031c0630b0606143b88195152902be77d803b053a20ec4ad9272815b31e474340ab83ce3bd2008c0ef265e3bdc18d8f0100f6018c0af88ef1dfa02bc0568eed25f600442b28f052612017c1568ef30cf60e443e2827c80234bec77680ef265e3bdc18d8f0100f6018c0af88ef1dfa02bc05580ad02b23c1498484ef00be3bcc14f867b00223e742374159a5f63bb4077932f1dee0c6c780807b00c6057c4778efd015e058c0ac8a5d00be19ec779416390a221548e787b728f2000c74d415f9d0e3bb49978ef706463bcc1528f090cee0c8477a927b24921eb440191cf064a3be40b981e9000601aa0acc07b01b20c6c78080ef265e3bdc78488ef01ae3bf4275933308563bfa07cc3231dda05cc07c8efd052619b403d842700763c247928e6508de0c6c42a8f010f6e01ac80e82ad1e0d03e619182911dda0e641498765071219b402f800500f6032c21b83dd1e123c1c7a98f2501de28c474388ef006605cc1568f01006a0c6c51c92e50f6a1edc77788b110d6043435885011e06196425880f91df626ac27885bd094d03e62a5845e81cb28549bf400b838e3bba002c0051dfa5154784800b1e0a03940b7815f034e3bbc0028efd1dda094c082801b0042009c03d81631dee4c5478081ad0532056477881f11cbe3a1c7a280f909e601cc77f8165010a495a0acc1ad053203940058f050042058c77b815f02b23bcc12980051dfa19f4013937901fa13ccb56835d26e63bfc37b8853111e0be47bd86ee835b03940058f05000a3bf40ac8ef30cfa05bc0af8eed04a606b40f88ea91de1058e0028efd02b23bcc33e800b1e0a03940b7815f1dda094c01080271d1606b40f88ef107163b0c7438c8b1e0103960af81591de6001477e8eed04a606cc0728f090cfa46d477c832506523bdc77a8e8b22ea49ec780880710aa4e245178eff233a3bea072c0d502be0564779800b1e0a001477e8eed020a02ac18d932f1e023bdc772832102c63c2477a87dd0cfa03920d9cf090366069c777800b1e0a16ec77f85ab02be056477980051dfa3bb4129867d236a124c77c86cb06523bd20d9c0d502be002c7828eed020a02ac18d932f1e023bdc772832102c63c2477a87d710ae06ca0afc1591de6002c78280051dfa3bb403d855b0ac63c0c0af831b265e05bc7808ef701aa189c77283210c163c2477a867d284a51740d9415f800a3bf477681591de6094c0af81f11de20e2c7438f09054224020afceed02b23bcc1c8855b1e12057c0ac8ef3000a3bf4776805704a619f40ed927924ea4a3413f41db800a3bf40ac8ef30cfa002c78281a71dde00bc010802700f6020c04289cb1dea3bfc27985bb095e035cb1986d32af1057e0ac8ef300163c140d38eef000a3bf4017807b01aa057c04180851dea3bfc2dd84af1e12) (ReplayFast.packedGroup 6 0x3bbc0ed80c3017a02ec0d68e87000a08b40368efb10762052036c053085a00cc11e91c304f615d43368f6480cf001c06c81ad00da3a1a005c1db0016001a02cceed000e03640d68e87010602040588ef51dde520c91f40239dda001c06c81ad1d0e03f477881f120ed0046776800701fa3bc40f8800b81b206b4743805522410006776800701b206b474380551df207f40008ef701fa3bc40b6800b1de60e5434b82a500b23c1a005c0011dee002c3cc4001801606b47438001053a008c1228ef28003001c06c81ad1d0e01547768ef903fa000493c928d11361eb40088ef3072a09e2008c00b1dda3be40fe81ad1d0e015400380d90002226c3d680111df6019c01a80ab848a001c06080bd017606b47438005052e0a4433680332d6a10b477f82b51dfa4a1478340679dda3be40fe81ad1d0e015400380d9000249a2008c1ad1d0e00ec008400180163be47768007017a06b474380050106021400080091dea3bfc123957f1df6008c00887ad249e05cc0f44023800e03040d68e8705320a741488ef28023001c06c81ad1d0e008c0328f672089002e77c8007017a00140088ef30016020c0428ef51dfe0934033957f1df5019e005800900020e2477681fd000e03640d68e8701563bdc07e8ef102da4e6403340ab8016002477681fd000e02ac7b391d681570e2477681ad1d0e02ac927817302b502ae0d68e870f5a0a9c011400b9dda07f40d68e870712002c9328ef680f7091478d405980b2226c88f87ad0006019a02cc0071dda03640d68e870106002477a815b2956473c77d87b32589004613b839c80172ba4003c0ad1dfa02ac00384f5193d001e0568efd035a3a1c0038ef301563bb40fe8ef900f601849b18ef500161eb49248468801701640058f01015a3bf40d68e870022001c779829d00461f4202cc1ad1d0e00440038ef3053a002c780807b015a3bf403080591df24d8c77a80af0cda49ec92487ad00463bec0558eed03ee07fc7778f05011215cc2b780d700a622ba057c00b1e0202b477e81ad1d0e00440038ef30c1a02ba011c03b1d45002e0568efd09da01840d68e870022001c779829d265e01ec0ab8c5726c63bd4005866d234e3bec01d802310b21ec49468065028e498a011c0ad1dfa13b4005866d08fe10940118eff1e1201ec030815718ae4d8c77a86cb016a0014937848f0b5612c49a4815f1e0a07d40fd8ef11dde077c0e0415f8c56516a0acc1f11de1002e0118eff1e1202b477e84ed00f601840ab8c5726c63bd436580071de608fc05a8011061e06b4743829d000a49ec3ff880724fa215c41e82d70dde0f1c37b8519096212442d581a30015055e00880071de60c3c99780231dfe02140d68e87016a02b477e84ed053a481a011c0ad1dfa4ac43368007015a3bf400880231df202d4779830f265e46dc2ad91b51dd9008e0568efd09da01840d68e870022001c779829d00f64d8c77a92b10cda008c93d8efb249200ec3d688ac815b02b405ac0b5015502b60038ef3015a004418781ad1d0e0a7499785d6828f055c77640ad8cfa3c22055c011000e3bcc0d680ac80d7322c7844007800e0cac77c805988360042011d74d189d001e02f8011035a3a1c03d80071e02497c77f80591dfa0a9c0114059800e3c0402f807b09da035c01580ef1e0e1a241824023800e3c0402f807b00463c1427780d701de3c1c15a893e8047137c0428011265e06b474380231e0e3c241898c9d0f3e19b497b40238856004499781ad1d0e3c2433a86fb155e4ccc45888550d661edc668400780be0044197807b000e3c1c07780d700b2051c0118efc80b306b47438f0700221bfc15584f7265e0cbc00280591dfa13d42788f090e1e3c1477f8b91050632740ac40598022008e2e68f08800f004419781ad1d0e008c77e92f70cda3c2453783130dfa0164153932f035a3a1c7518035000e00ec4728efb10a619a4122881f04e20bb41a240598dfa13640d68e87265e1eb43db884b10d6174a011c011035a3a1c34480631e0a136c784824f06260a5c1c48c9d25623bfc04292651dd9004677b80111e0e02ac0118ef30d124e5a011c1ad1d0e0a840af8f011dee02ac0308023035a3a1c03d81e71dea49ec3ff927d040201ac77f808d01ae0c947848ef909ba0162035c1e71dea3bdc011927b0ffe49f4100806b02be3c04055806100223c1c0d68e8700f6121c26b80591df20c9406b89450d061b7478486cb128d080611f806b1dee02ac06a84f11dfe3c2495e82d283cf01ac0af8f011dee02ac03080111e0e06b4743807b25ea0804a5584f10dee3bec77f803b12b501ae77b801100d5057e77b80111e0e0afc03d80111e0e02ac276815f1de6018497a8ef5047e1c24784802306ba0d5c19282ed1df2079c3ff880324fa223416982d11dfe3bbc8db855b25623c24341974d26c2340c2d585e91e09079e0d682531d0d057e15c83230d125052055c0111e0e079c38480ab1de60ae4b8740ab9dfa0044783815f03ce1c2411c8eff04fa3bec2138f0903b602aa13ec4c30a3108e677e801103ce3c242738f070e12008c215846f109a02ac93e829906ba0d5c19082ed1dea08fc16940ab89ce442411f80aa83cf3bf401180111e0e06b47438f01063613640f38eff25c249d4433827d1dea08e437b850129564daa13ec2c703ce3bfc77e8f0102be))) (q (ReplayFast.packedGroup 6 0x20de26e922a903f3accaef433d89ce0cf240ec74916e9206e2e69654902b0dd459e480f9a9a35a42e88d5c900f561cae24803809e482a06ec0dd135d1ffe19193788fc307dcb9947d38b7646fa3e8c733256d1b2631d869f0b0e1b223e7c3d7255d1f2e3bd93228f9311242c8927e86e31cfc2c883708f8f050c9de47c58d3e36021b8c52311e62f3444283710b5d1ede39683ce8f6b4fec15047b18c3e48642d747ad8e9627da3d3c9030aed1e5e31d86430f2d1cbe2e8872e8f4b1a7c606479f8c021e32364c6c9289d1e6660687730e46504a3c5c85502c51e0e3a190ce8edb1cfca90472f87fa4a1a384c59f23fd1c060d0963483bf1d0c0ef456f8b3e15ba37dd2b3189e4172377c22b0c651b7610481c28da70d9c9d5456f8a5215bc2a8440fa9be1434113878d0f261c443b08325081e537c28683e5004a5d2c267804d01e250ca366d3410ff51b26abd865c8d832ed41e18e228d6714ac586933c8d630e1c0a7469786761a8c372921f1ba11a3e09481d28d1b117c33dc465009a133a33bd54707762daa33ac6751c761bac72046758dc21b9471c46239c7e391436f8e428c2f1d8c2be461189da03ec02e8323056e5c044d081b31d3a00643b1937b1d8605642bd45fb8c06170c2df8209241117a606b86010b8616fc01c87330e6e55f43ca93270db9177604886228bb71d841d145d78e821d0c6a042eb8c9a19441754049893e5d9429c814d00a201249fe45d39b62165455d41478dca051a2e6c5cd0b1e165469d45cd950e161c54445bd8c5a4b322b9ced5299d15be8d4862e8ac30d941c141e387420e8c19581e289df0cac14b44eb834208541f992111fce5c7a26fc48911061b3226ac36d2d4d13161f88794892717f48694491a43a08f4b3e96dc84f30fc413c448f8bfa14c4861448d8b0a4c3a245c69b0e1a347c6518b7b1a4a1a7cb3c8d1a890b18e436b448180da1cdc87a44778b0a575223ac3f70f0d11be0f583e72dd911a640686da88571aa46c94429ab82351a212c16d02e23a4220cc63b0eae1cba20bc26b2d8d0f7e3ae896087b7483c47f882d10fe585c1e743c79416402a1dfc43708f90ef619592a087570304afb4395988630e42248c3a87272e2ca5b8b82871f01347a6438b89d6129a1b8c4b3259d0d661658e94868b2364391865c866b044cac643278be218d4276857e8637050c2a9852d0a5e580218bc36d2db25882187d67d0b365d6429483dd29750beea8892a485f3430490841c1821e0702174c5390a6e466213bc76304ed0b9e2fd95e285bb3b0466a42d78b9e4e3c2d842d199720ea462542c98062525c17442b98eba1b0a152c49f0db10a862c88c0c853f1954036429b805a006c1384295808a01e2143c4fb0e010a0e1b9955a84ff112432e427d88b2155a13dc52922365d642a88141026a11e4b3e8b6284f30b1c1e641e9878607a496f874d0e9e330c3a58ddf0e361c7439f8ba318ea37743b695b884a7228432f41e98e9a1d2c3a787490e8e27fc7038de31992384450081e918fa094c561859d077a2ec413bc289230e15f4a5d8479047a59f2129c74903d20efc63e41e98e921d2c708874f19921d346f181e9045a0a3c127c36d21ae16741f197810829093632784790d1d08f60278045032908e61f18414845b0db4a5d420186da1914b5341f586da46120f4c3c51585079e39f88ce83bf048c86741db805e007c0a541ad835a2ccc0908c5a835b048c0928afc830b1a249584183958e36e20bfca3514d105de04684f326ed05ce6ef85d11c01057e2ab85a482b31ccc39d83a082af393c7289562828f1a7431d88cc821b4324b9486d481f3258484c80d680f7017c03d40e58a525d8205ec091231102d62c395d48163169c2a940af841a1842056c2dd0db502ae019865505c201b624f86da80d7132c033c4d100c703d405140598ef200ee3a1965080472d443c140118e721cc41cf400ba91e05dc0c2817e800f060c1fc893c800b0824b724003a9624d34a598d8e8003000c1c480111de61e64005800080070004005800100063bd418c8f08800700ec77c80111de6000c77681ad1d0e008c778816d000e0364002824d01ca3bbc972803505620be4a39403ba4960002008c4810001000e0d68e871e860004001924b1df1000e00180108047000400380fd00173bdc1898f088003000400387e10bba3c02001c0070182091414c82930eca02f405d81ad1d0e00141cc8f1b054e3bec07c8ef68003001c05e80bb035a3a1c002800100163bcc001829900220e641cd82a71dee091403d80f91df5004614c922480073bb40d68e8702e63bb400181590006019c3d6884b0002002c7798023002200ec1cc839b00b23bf40038f67018202f405d81ad1d0e0014122807b1df6058c336829314de3c2202cc0071ece3bb40ff8f0503ee3bbc0d68e8700c608b41ee403b800e3d9c108800300ce1edc43587b511623bb40ff800100163bcc01180111dee03047258e4d244a525415a866d1e0e1bfc40d810d27bd000e000800b1de6008c0088ef71dda001c06c81ad1d0e01549148035000600ec88f8efb071202aa011c0050106020477a8eef049a0392005c1ad1d0e3bb40b980231dee076c0008eed000e06b47438059001607c47788f6700ce1eb43db924910d601b40358efc80db001c77681f11de23d9c0ff8f0503ee) (q (ReplayFast.packedGroup 6 0x2d547138d2704361decaba93de875b54bcbca83bb190a2c2461b8c6704361deca70421f82422772109c1a92f2a0fa4ac783e507d2045495285310b8206a4bca859b12e6087cb7d41a98a6204542e085c9254a0f941f687bf07d20bb438b81a90426160c4b992890aa210bc1d68715026a200a38ac5832512046c56387150e3330d41dc8a828e2b312c1fb821b0eea1d144bc83b9107a528490183b70102067448c8836875b25cc64183a91996589410fd2890a621544028842f0f7e59f4b6385ff2f2a04d4a4f89e0842706a43ba85310b82172495283e507da0fa41d683f7043e1c542a8842f042622f494389df112a1d543a887190aee332c40a8e1e8e332c4440a8b4c8e2b14c42e085c907ee087c2cd8212843f1c543a291fd19061e9c58342138eea084cb128c82842722f444a93df0aee2f5a0d4c5310b820fa41f283ed05da16ac2e481a90b0625cca97877511da20ac29887bf04261c6459c968919f63194a50821f26411c661f283e907da14c43df85c905da16ac0d4858312e6084c674952f0eea15b41fb94a12a2e087e040952f0436067490187cb09ee0cbc37e871115d2288414c8836842754bc3ba88bd11fe524c6658c831a1a0fdc9438b6907721d4456582771c3d06a6a97877511da20ac1d6856d07ee5284943871f0e420f3418c81a91b7a320caeb8b448353020445e889527be15dcb778213043e24cc59c80b9219e49340d44717877614c408a85c10b920f941f49783185504561f283ed2f2a0fa40cd81150b92529438b873f0e321dd445e889511fe15b41dd89a115ea15dc2c18591251230b238cc3e52f2a0fa438c9531186d1c6638b873f07ca0fb4bca877b117a225408a94a50b920fa438c8c85161215dc2c185912512319a38cc3bb0e2f0fb41f28115294a17240cd979507d21c5c5aa8e27192e349c10d87450ef64f7c47985830fe24a243478dda8e2f0f941f681150bfe06fc01085c903365e5429887bf07d21dd438b8c35075a0ea41db83b90b0632945be8a8304ee2b9238bc3f70ada1c5438c91fd0d0f4a9cb64456d87ee1dd4476928710561c84b64441787e20e821d6cd0d163630d410d8b18830b5b3cb6441158a620eb41f683e5280a20542df8581086a01842bd8583090e5e543df83e90e2e430c691818514021ce449b81152cfa105c10480a124a60e74144867716d215b45b684f70d0e56dc9b2821b15d51a1e92986868adb0fb41f2893704120e7414489af0b065e541f4856d07d22da41f283ed2f2a348c29888150f7e0454b3e80a116d613dc5b6d57f09a52daea978687876e0f0ca928b068adb348c2c1819b23e62dc433b8b690b361b84a9788bd11da22544158b6b0e1a1c2c3e784f721ae187c1b08781079e15b20c2c43509e2061434389ab93560e725b5cae907762db238bc5310b7e573c17e974c8adb2d7c5be43ad8a6216fc1f285810af60fa41d681b90e2e573ca02864d16d615b238bc3e50a620eb40dc85bf0b0210d427883e90e2e1a1c5b5d1c306f92d8e6138c97186a2d469a288d08e2f1c5c1f483bb05a11c5e1f4871716ba2d261a7870c96670fccb8f47178a62430c1f48c470b7e121c1f2979507d25bec5ae973b04c61b84adb899d0e2d0eb629885bf07da0f942c084f100c2121cbca87bf07d224dc39e86391666430c1d68d23188e50148e68645155e494cb7d973b0dc2507216ac1fd05a92cf6ad58c4a9667573c32692b0875b14c41f297952186348c1d649f787d2572c52b89f716b90eb63a2853107ca0fb449b873d0b7e160427880610af6160cbca87bf07d25beca0291cd11b21914471959d155e0eb4a7182d096331d149ef4b15926e47c40df4afd84364f7a574d59119292b9649b89e0958f50e456383c5160d2b1e1dc9438957701140c74aaf86a21c32543ce1f1c46579c7134a6f8e722782534cc7f04362c0251ac50d0e2528ae5158a35182528ae1dd966a824b29a458a8125145529a6094812114f1299667c8b19025230ca52ec3bb194915e60d585eb0af128e61d48a35876630d2518c21b0a3928be46885c92bb928061ee83a293ff4194a83839c93ef0fb41f288cf07d227da4d7c3ed07ca233c1f489af14ae2d744fbc25713bd26be1f683e5119e0fa44fb89df23e60f941f483ed119e27dc3b385310f7e26bc02f8289280a17f42ff89e1161a59f24d7c8cf13be1d9c29883a30e720ddc4d7971d2cb22c34a7449f78ece14c41ba9215074527ceb8a971c93cb0fb41f4826b2e6127861d183a12e16078a4efc5310f7e4ef44b989009397389410d8b52939328b410e8b248af314c42bc49af8a6217f4a68875f0f2256cc4d5c209126d26866189451190926764f089e49313310c1dd8d7c92f354344b3cfe7128d257eb6985eb025d256e0cd90d492a30eec532494787ee4c824a2d519169124fe39c87350d220e643c7492d822a0712481d05d1acd240609a8141006503760f780dc89cb139452e400d81d6003247ec171131123e6075897891df1d4c9d948e58d6a24b2467c49b2f352336041975a91671cdcb5f481f903e4fa2049c1f9012507a630a81e8849b1d8c1264821808a2082458c64d2eb922be1259716915b166cbac485d864a597a42cc7632d8906a60e581a890af1d7cbbd484f8a525d4a425c0f51da121261b6953e908b1dd4a80483d8e8a4c8a41dc3770745) (ReplayFast.packedGroup 6 0x18542ad88ad006e1f843ef925910aa1fe406e90b127c642a201bc411200a10747f14007822a156c1f683e907ca0bb417d80510efe001c42793cf060e052ca3281db005a009c082810f00aa396c7eb80e90baa467c42581250b923abc791903b02da038c01b88eb239e1ecc032856d1f3d03a602b8307109e18bc31b90670bea17c41d593f91dae10549bc80d901ee3c8c82a904f1d5e0c440fe803702fe417ca1b84b1294641b202ac007279e0fb41f4884f02960444a3282fb00a21dfc1d6811505da03f4092805501d214a449386830c2d03a631785f1060e1834074405587da0bb41f4811505f60eb400393cf28ca03f41d580510efe213c0a581250c5e17c42fa8ed707ca10540b5802d03b6009c9fc80f726f2020408883070c2a1c2c0a880551d9e50dc25880e502ce11fc0018ea7227645748958f711dd645ac18880372945059e1f2892705d65d320a8c0d90ab6121c0b5808102a23da478b8f711ea23d647b08057235905460a880b71cce059c25a88dd0f8621ac27f4167a26e0c448924055a23a3b7c8ad915522b20aac02a883682a305ac0b384d702a105ae0fc81f72009054680f8ee722be07dc271815082cf02040a88ee71d563b2477584b500ae1bfc28141518102015401b927902fe496480f913707f250ba092d1a30ba903f69e7884f0296041401383070ab618c431b85f5233a467c42580e90aea469cac286450aba12c4283830b01fa3f8c8588eb71e66015c0fb891927e103f604081cd03de3c5c7b18f731d22109427180e324ad03a60a88a18814b06b454e812914c1001e1f2811507da001c2fa81c307d2053c028877f075a0bec2ad80fd08225a1c20a9065064a0e24118830b0c6e281405286d901d204940b381a1039606b455f907d217e1b2c85840e99f363e247be8fb31fa23f2404081ef021603a4271928a81fb0f9408a83ed000e17d40e185f107d2053c028877f075a0bec176816b0c6e08c406c80f701e203f481881ed07ee049610c812514b107b67c48f7d1f663f2c750800103f2015c188803702fe3f240f694a31fa107b625884b9286e3f020bfc4b50f4d05ae1f2811507da070c1f4814f23460c245024167a0763f5c82f904f20da059ca42400787d20fb40a783ad05f6084c3188717040a001c1849030800f0f9417d8051042618bc1f686310e2e08141f48115075a05ac0f691bb029e1dfc0038389043e45a47e681cf1ede029418091570daa43fc365817e843f04542ad83ed0f023f4481481cf020e5e2c7b987d7014a0c04923915b22060f24a1141eda0d241543c0906c82d7053c0f68fd702d63e220f6c6310e2e08140a781ed034206b41fb8fba83db08640f68fba843304840918c2c83db3f343c08fd082fb08fc83d4051875a0bec30a81150ab60fb41f483e502fa0144109862f0c621c5c0f682052ebe294c10c81210baa053c7c48fbb1efa3f34a9883f3034250bca3485e484332b0c54281a120aa435c49e405182fa0eb417d81150ab60fb41f483e50bea17cc0e184eb0c6e1efc3c28215158606840288307029e087c7c440518432467c4258eaf140a3c8c01b8051029604147eb88eb239e1ecc1db80648f0b1efc17d84eb07ca04541f685f5038617cc0be83ad0f0a40ea3dfc3e50be61efc0be491989c642fa275c11507ca17cc1f685f502fa0eb417d823101fa13ac3dfc3b915091e9e26b925089d717d42f983ab082a070c27590550f0b0684ad244ebab4a06841fac41b209d05f61d682fb022a156c1f683e907ca05f42e485f50be617c40e18c7d132a29b461b8993132208544fa81a118ce40ec42793cf075618ac118814b02364de420a906701b2041427592111fae413c82a87eb06220fd48fa928b09ae16ca0bec3ad05f604541f683e907ca084c318871704220814baf8a53237631f45368c3713ea06846339055281a05f238bd745046218c22eac529235215422b8c2112e110bee1f683e9158e0bec1f48599022a0fb41f285d50ae11c561e28c7a8bab0ee42ea83bb05cd1756a8583bb15822a0c9e18365034221b441596c885f7166408a83e907ca0eb42b885d502520eec38a875f0be61e441f883b915820bec541471595c2349c6488e188bab0ee4a8545718ae231941e28a5e8ae354bc2b8812314b515c62ea85710ef60f149d38a608bab533461a457198f6324453543ad87da0fa456342fba7860d940d095a310d9084e1f697452a5618c208ac3ed07ca0454b6985eb0a620fa4109859d14ae47cc3b391db280a280414489aa85cf0b9cbbb812302423192173caa9146e04a4535421387ca04541f681a9ada617ac0d585310af6257c31786311eda15fc3b1925d086a0eac8d0819482fb30a461b411582fa14f41f283ed022a1d9c29883e914ae166c9de855105f6050421789f707d22d74131846282fb04543b387630e8e0f94bca83e905da54bcb7d87750352572c5ae8299117a23cc42088ff0fe205f494387850b921754968819b04260b9c2c883bb04363e9c1d99525084625a441b42e791e61fc45b1821b0d1d084e1f495cb07ca0fb4b7d87752a5e084cae38b6284270fa45ae83ed0542098c109869f07762c0a109d59d160105f61f4952f07ca5bec3ba88bd11c23b040be85712bde098c4ce41a987d204543b382e6822b0f941f697950a620fa408a85c10b9206a4109952f075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c434d80ef01ae059c0a5873902fe10b423c866b000508961f280a500aa001c2c18a5302cd087e63d9211160d0296003858307da0fa4052821f042717ccac7418587da0fa411285f31276277459d812118cd02961f483ed022a001c066821307ee061417382250b922b1c05283db03420292112c3ed000e160c10f4185819a0fa41f68115000e084c2c181850b92087e3188717043308144bd418587ee087c0c282250b2a086457d418598f62c1c53582150309087e1dd83b9155228dc56081a10a46506c4a342138ece160c29493cf023615ec2e48213043e1d141dd83b9158228dc0d0856c843f0fdc10f8a6b044b28a400a8a60843f2b1c10cc2150e2a06161fb81a124221fac8bf882b0309084e9ee958e83f70b1cba64151805e007c0a940138e72004a0a5c76703f50336003858307da0fa41f28151029601540668213002e008402e931a8427001c2c183e507d2052c0b683ed022a054402a80cd0ece059c39d873906ee294c2be85c90be617c406b81ad1d8e04440ca817f003e10d4216847900ee1b542658285073a0fc41608263155e000c10983bb11ee30da109ccfb1a0a348467891af1a2906b60c981970086054a0b6c22f0c6e03ec0cb4167a1ae52ec19592df082903363b38529109e4f3c9ee8307289a04d4066949f14dd052ea668718819b59cca06814b019a59f2073d69d28bd033621688ac806f191422a9585100500560d083da800f0f94003859d00aa0054409803700be039a030d1ab2d5615f202fc76700be0184066857d082a1cec1d340e781ce001c02a859d002a18bc31b88130be208bc01b83e5022a0fb40e1816702221d9c0ca816d035a07ee2be81ed82b20cac3e841ad87120f9408a83ed038605940bf801f086a11e421c86d500ee27fc14c8285068e098c160871100064374835902725c644020bfc23d00c905b63b3822f0b3a105406b8159073a022c01580ef140e3c74b3b41678ece08bc2ce884f060e5134456842d00ca105406b839d011603bca79967681cf001c01b859d002a18dc117862f0be2204c02a83e907ca039cb2c8111109e0c1c456842d00ca035c0a8c96f077626c2032c0c72cfa0192088c3e507da0fa40888415065652ec1bb94ce82230fb41f4970d2ce6533a073c007006e0e2408a83e50b3a00544098637045e18bc2f883ed00aa070c0b2855b07d20bb49e780e7022205444d18167186a05ae0948cfa82cf2d7cb2c839d050a035a0a8cb1b07762bd2088c85d082a4194185832b0e2229940889067209e1bf483641118212044480f912521fa436419f92e2822304447fc86fd2051044604081f70fc21f5c93e811109ba495c07690c526ba43a2088d10326ba437a073c1650ab63e247be8fcb010207dc3f0925901ce217420a8fb3061603b473b84dd1fa1039e7be80571f76039c750805d073a106c7d987ff056e2d7c4d840e781ce0e347e84037822a0fb41f483e5100e00dc51581a12a1103de65f8af280a329746094037800e16741f2805502a204541f681c320aa0c0c1fa401587ca04541f6800700aa070c1f48037002a03dc2ce80511d8e04449928e4920aa5bec76083f707f20eec60940518b3a4eb481d92ad00a104467638f6d0afe294c8dd897b09da52ecb39937b0c22248a07bc01507ca04541f6800700aa070c2ce81650c2a156c827811107123f5c20d842120aa40ec1178ec71eda41a42bf8a53237607fca5d80f702c20cac82f87df082a13844488eb08223001c2ce8055002a0f9408a83ed038604448274151a6b24c92088c41b0842415481d8ec7264901562ce9780802b0054003859d00aa252c7b6974502ca185408a855b0afe46ec07b8303225244740b58ff8802b001c2ce805512963db431897450336059430a81150ab60f940b3857f2376044427680f722ae4064a0081fb0fc243dc3ee87df246e2244992838925be105419590d1002a4d4c8ad94250dd6179a088cf6d02ca04542ad83e914a615fc276940102da05fc81281fb0b5a13840a88889111a491c4668eab030e3df408892a329763c5c1958ed682ff156c0b28f6d0afe13b4a00816d061a07dc3f087df112205440bf8e7701be0c247b7417f89c645a20b6d0ff1fda05ae0fd85ad09c251ac3f04167800e167402a894b1eda5d140b28615022a156c20d913903f640142bf91bb0fc203dc3ef9135112205462d684e10bc5044681285ad100d03f612b8261006503de92f91d905b21b5a049c1cf0125015631585f10be617d401b80070b3a0152071d1e312b901561f683e90326065c02e804301f6054c013802f0222035c03283e508220fa402a8b5c80cb1d9c91a89cc80ab0d1c1124037800e04541f683e907ca1674183856f0c564f3ca5285f5026a4f7429481650ab6065c90d8299006e3f5c81d81f101c615d48d3866d00aa410416a839120aa019412040e3915a1044028c41d20a900de2ce8307279e15bc9ee862b032e486c42585f5026a14a40b280371e663c5c02888ad082210747ac40518532156c2ba91a70cda015479e82d50cf201947ac40378b3a0c1c90d8299279e01748ce856f0c5617d409a93dd0a52059430a855b00a215d48d3866d00aa038c01b839d04ee03a6063841481c71f843ee9259246e1fe406e90752e9219e484b80658616105202ad21507ba0a241be40518b3a15bc31593dd02ca) (ReplayFast.packedGroup 6 0xfa462681250ece1e320b3d4672a8615da0a8c3c316c1052e49681c30412435a092c3e92c7d044640f8c4481ef046c1f493bd2531033600c9734814b11fc8ed406990b609e4ba6406187d20f941dd8c2a80ab173c00a403794ae4ef4ae54007822a0fb41f483e5006e015400383b302364f3ca9792df1a0e0ea464b8c7b160e017e0d08b50800f00dc02a80070b064b7c08a83ed07d2017c1d48c9718f62c1c0d088d1106220cc3f88905043e15c4a49405f876600da02ac03707ca0fa451c4051986a05ac58d403787d200dc1f283ed022a001c02892df2df60fdc02f85c900c20eec5888cc7034201544a34061983a2bcc00a8c2680bf160c96f8d070c62084402f811b279e305407b81292b95017e02f8c1d15e6309c39f82f880bf201c07b81a112ce484202ac83110662214482959b0b6100de1f280612c6e5964003858300be0184034850b006e015406580a5142218ac0c940a587d2029455786b923e5032e2fa8a1080ab017c030963700d2144c28580070b061d9c08a83ed00aa029406585f5029618c2065c7370e2e035c90b828f0d3102961f488b880ab0f9402a873b02cd00de08880cd014a0fdc02f80612c6e01a4289850d0cda1d9c1c480070b0604542ad83ed07ca14a442793cf060e513450c85d5024a15742fa94a504c6191435a803700ee279418182fd018e03bc112841502da3b4c84d900711d2432a052c05f00c258dc034850d000e160c1f683e9014a213c9e783070196118c2ae88ad03b5032e1f4826316e10296030963700be01a428980070b060fb405286310196052e10c82308197001c2c18f6d00c2276c1f4827716e10296003858300d20fb41f483e50bea18ac0d6821280d3001c2c1805f00c20f9431788130bea01f41ce814b0d121c2a030c767000e160c05285f500c201a450c40a5819615fa030c3ed000e160c02f8061014a1c5c1188ec720e5036e17e86da80c30454003858300be18c42fa93a307d20fb40528061019a0f940a585830c6e144c182801f00ea053c2c1800b145a068453083bb1581029602f80070b060fb41f483e500aa029406d850b2cda3b1c0d640db80aa017c00385830c5e18dc2f8822f01b61c42052c05500be1d9c003858307da0f940a880a5019617cc763807d0739029602f8767000e160c1f6857f0afa17cc76380a482a30f941f483ed000e160c02a81ac80c3001c2c183e500c215fc2fa85f302971d9c2be81590296105206dc34f06465052052c3e502b201f620a83250e2101a60038583014a1834183406180c201a400385830ece017c0658711000e160c31b83e50be621741ce406187ca04541f680070b061d9c02f80cb0bea070c2e480a507d20bb4315850d0a26469c0308307060a007c9b7815125220d840d6807500fa3e1c7c28e97000212dc0ba80da80fb03341f683e905ce0614343945080d3001c2c1876700be032c1f4806906920a14388862b02de065c8f94069800e160c3b3805f019617cc2fa80a507ca1054034807d0c6d01a62898068819718bc2bd853306090296276841280fb001c2c1805f0ece0fb40ac8a11242a3b1c149834f0e21017e0038583014a017c183856f115a10b42f8847f014a017c2b788ad000e160c183842d279e04d43b3944d27ba213c29483e500aa033440a80332d6a01f404380bb018e03bc9f9841502fa032c315839d044b0a2490d8196819710b41c483e90c6e133c0c38463073a098c065835d16e219dc1fb913d200e3b4c88683130dda07dc932417d80be14a40528767115a01549ee83e5279e04d40038583060e10b4a26884f102a00cc06384152d6a15bc07780bb010e04541f681c302fa133c231839d04c6032c1ae9057083641420bec8ad0be20c1c315817d29e60e720bed03d083a415a02fd2df00bd05b686390511ff643ac18a817c80bf089408d80a500aa03340038583022a0fb41f483e500be05b41fb82410b92064c108823f0846210441f882d22fe51448fe87210ea25b240bf8b07126a2d341db827715d908fe1f483ed022a0334112816d0482172411f82ab05aa2dbc094966085ab0fdc1dd83c3002a2d9a155cae3055508fe12080070b060294112811b07d20fb408a80cd02da17240c9823f0ef60b541758b390a82471c1318b4a85d70eec57b42d587ee0b541dd8015187d0b56a97817f0ad90aae576833f16a505fe0d0817e84830f9405280070b06015450881ed082a25ea0bfcdb3025231ea0b6c16d07da2d541f4947c82db0f9405280070b06015402f822502360fa4a97811507da070c0668767055606840c9816d032a15240b3873b0e72294c2be85c90be208fc06b817f003e10d423c86d500ee0b0483782410776188a155cdb5025231f2112c3e5014a001c2c1805507da0fa40888225035909063bd8c672e7e31f2112c2ab044a17cc1f48549014a08bc1f280070b0601542f985f102ce08fc1204111844a17cc052805502210aae1f280a5000e160c02a83ed07d20aac0d642b79e3e24d20d6c1ad06ee059a155c0cd07ee0f9405280070b06015411285f30be208bc088823f02ce06543b383e50e7615f4120802b018e10541ce8f1d1f7909063b3873b0afa1ce40ca83ed07ca017c08a81c302ca035c0bf801f086a1b5403b89ff05320a141608f8b1f523dfc9758fa0847f029411783e5000e160c02a85f300be)) (q (ReplayFast.packedGroup 6 0x10410f830d1fb23c347fb8ff90316510c7bc866903a23fc40708ec502c50c3602282b300ee03047528245044a09cc10f866d01f60104a2186590cd20c348118f1920220c4e25c803f084e058c423844e861b0114159807701f64b4c18684211fc10c36159804500ee03047528245044a09cca2186690ff61bf418684b506150c3602e8045056601dc0608ea5017609141128273288619a43fd86850eca03ec061804107321fa420984d32d560f1c69b421fa3623fcc15992d308423f72059d1b10166152417e80b6839b091402282b3044a01dc0608ea50eca4b4c14a8399043e064a0b0c583018602fc05d837308261cf40ee917b1fd618d4b19840507b902ce2b680b302c202de91183e3231d02ce02e8045048a0acc03b80c11d4a0a5405d822504e61a143b2856d24460db420983eb104219a40b280fb017e46c49698041096a1fa426a917b22fa15d405b80b306320c4c8218f4121ce41e487081cd1cc20382059c0b302ca0e240208565061a062c2d0861506623d54893908d22263edc25c87f6861b44b418691028aeb0acc022824528e515b617e856c8adf1e2c3ef456d85da0acc0228295048a08941c491b125a6010405b81610acb159418c831320f23d048748ead03163e8a2b2c565061a440c7a3907f03163ab47d54565a25a3d54846818b1d5a3eda0b0d1b102c102de159804500ee03047528245044a19b414a8165236202dc0b0c1611fde0c347fe4161a3620c641898fe8816f02dc05983890ac605843ef885508e515262a491190632438a2a4c30d062643ca2a3c10b0fd113960ff85652896139229bc1f103fa4252042c07f010a3c8221dc0811911087e046873d0876087a282c5b709e65aaa0e0d13f09723d7a096d0a509723cda085c0892306104c0e040eb89ba015c04081f7021604b488f80eb210508e606282388a070df443484ed89ba0c4c37e86f288e34544238914489d71d9c2be945f0e76077219fc333067e303a270d17b0aad135e21384b683bb54d40ee43ad875a423225bc05b09ce49da25ac765084912c60e18118884b0db41d044138e7a0fe629c853700650fd621d96d8878f282c1e38f130972405a0b8c1f102e2056a1eec78f0c25037688b908320963d2c30e80dc87b7161c2c88ba48793081411b4273848a52fc13943ad801a4462139d31107d209ca1d3c3a70ac6107c88a43a7a006158c8994391978e0cec5ad437d89ba1bf4282435d8226533a103c637040e18ba1a4c54d23790c5631f86df2b310c462c387ac820701c41178102861f144c388430b9b1e0c261dd8c48860b1dd43bd8d268603169c25f42fb9656086c6b842eb8caa0b6c36b42dd883a0fc420d8a1f1f210b5e8c7922f073d0b562c3965685571c2c386810125510a460de82798a7204620d9c2bb1e3a1a2401881b301820a4a120c6530caa240211fc69f0e96317211dc02520b9039e07391ba844b01dc0608290843f0174021976a84331c443c680fb2cf504c609881ea842714c42bd421198e2161c633412d89ba41c206fce3f1c8a1a7471b403d807a037c1778109039e04b2041c083061a49e20d6c55b198235cc2c68a94830b19d4311417f998235620b6c7350e721a4208ac4cf2922132a028c75727c900de1bb8118800f05b40038017022a014401b83e502fe343470281a10772307c56587671dba36f49858129030a20bc41888710fe222142a390011eae110425b808f090e13446cd418583424c844a383f1083a389c3c892110b9253dc3f5417f822a005c6b3801707ca05fc0d08ce882ff0f9408a801700a2086c0bf81290d1e1fb443887eb23ea20ac1d4818507e206b416e82112786519c2c185c912f5084668289791c3106b61f28115002e014410d817f0d1e1fac8fa882b030a0fc43af87910b92519c6b34185a64233a20bfc017022a01443a283e907ca05fc6d98cfb0ef20684ae58185268a4c820c2c3e5002e1d9c1f896890f1e376a0bfc01700a2598c00b8051006e3b74933417d8296004a0bac7790ef630ba0b7c74114e504863a0840880a30fa400b8c4a806f0fa400b8c4b000e005c6b98017022a359c0b6821b00a21dec01b874505f1014600b83e519d100de3a2801707da04540b683e907ca046c094812100a205fc1b2877b002e0fa401b966105120e741f8901a824305b40038017023604a4090816f04361d141f681150cda0fa41f282ed0a524ef411a8ac115061de41b281a114ae0edc8f9814b04c60a2417e8ad3205640b446b863d15b905be6de93bd159505b61f68017165905ae294881501ed054e27d8706802f0eec00b40f78a524ef42cd88ad120210b42a84061925233aa010c5c90aed005e1e2816b000e04541f480610e7e0f9400b8a5914c2298c3bd8020802f05ac003811507d20fb4030873f07ca005c07b89a5130225bc4bf802184360be200bc0170042017411d818f032e166c0a940f787d20f9461583e917aa03dc08a83e9187e001c1f492c302d601840d0816d278630ea0b6c3e910ea1fcca868c4082d70fa41f68af681ef14a49de8141115a42bc2cd84f50aa210b4187847e80c3001c1f683e9077603dc961806115ed049635c881e80c3001c1f483bb00c2086c6204061822a0fa41dd8061024a068461f4125822a0fa41dd8c3f01ee0eec1f48c3b0776001c1f48c410a46059c16b85c90776) (q (ReplayFast.packedGroup 6 0x87e228855083fb07f454a83b1197107f61d983c514e107de2d2800a83e314843c141ef8d8a19aa0f5c52303bd07464a081d11285073694881ea8383196c9d241b38c764ed20d3c973259627541d9899682e3086c2464163a8a61cdc86141618c821e5a096c63b0d3a1972085c7412ac1041e5c98d850d4235f2082ccd709f6339a075c45728e10376385870d2c12030406a8516816f1034baf40b388ce590a04bd19b0e1502560d083d280ff4d149a7405d95f238c4aca8e4080af2064b6a403f807e5904a5c8d7a807f363ca5c86ab1725002602e8045048a0acc03b8225017603040618ea5001206cc345803f085a59f40ee847c807f01143359442801f1494380400daefa3562004c245008a0acc112807701823a943b2866d052a059407d80d9018602fc05d91b125a6010402e82730d0a02cc79f81f70b0613ac004805b007e1364006800f00ae3fc47ed8f0f0dfa187403f88f90a063fd4431877f201e3ce43098fff0732104a02bc163062649d47868f0b10ce18741be400f9e320c4c808400d89b20e24006856309ca11cc93a8867001e13fc02b812c801f160c30a800f1e6a0c4c8a3405786fa13fc84084b91e4d00fe3b2866d02ca0e2406c803f1fc2427c79890b90ac6109c03f84e709ca12dc73b90b70a6e40e43f481610b7100fe05d858309d61d9433681650712036406180bf00ae00fc0b080950ac623f43ef885508e2139ca2b925a812b19b48118f15201a01fc26b81f303de400c2368fd4807f160c31a81a7007d015e1c486150c32003c01fd02122c63dac2b184e700fe496a007c583007d002602e8045048a0acc1128077017607dc2c180c11d4a09cc2758f3f01f6030c05f92d30012429c00786150c32453c01fc60b25663faa007c2b3008a01dc07d800922a24b4c85391b1222a03047528245044a09cc0fb85830d0a003c271914b039a107c899400f80ba0114159807701823a9414a8245044a09cc0fb80fb0012404c96990a703e201047ae807f00ae02cc342876502ca0e2406c91b124b6226c88f843b0fea041c82d82211f8607241d383990a8d002602282b300ee091411281f7008246c4059838901f60364969800f1e223cb47af8f4b00ae07c430e971906fa219c4319259113600240b8400f801e405400780450566091411291b100ee030475282731e7e510c3fd803f0dfa3fca01fc00f008a0acc0208245044a01dc0608ea504e63cfc07d90090972134c69b400f80fe07dc2c18045056609141128295236201dc0608ea50eca017413986851e7e02cc0b2838901b24b4c02b800f215a420c84e84dd0dfa12e401f850125ba03ac43281fd206a1eec848809507321fa40e4810b0325003e0fb82b3236202cc969800f08420eb2007c2b30082011403b80d9048a08941c4829502ca02cc8d880c11d4a09cc79f81c103ee18740f8805700fe137488f843b11361f34082800f0f721fd443192b92696072404b837d1f5d025e02282b3048a08948d8807701823a941398f3f01ba02dc17680970842443a06ec1f70b0601141598245044a01dc0608ea500ba02ec1398f3f01ba599ca6740dd85660a540fb8583008a01dc0608ea500ba091411282730d0a1d940b291b125a601041b684b50a8e073482380dd20b20bbc16941f785660a548d892d3061a07dc0c59117084242a20fbc3dd061a087c02282b3008209141128295236201dc0608ea504e63cfc0598165071203ec06c92d328861fec0fb8f2d1ebe3d2c00081f12e321bf4083911f14460f0c4a441f787ba0c3410f80b30566011403b80c11d4a0a54122822504e61a143b2816507120364969807f089e3e54856810709ba447c0fb81fd03fe40d484883d72155113e1ee830d043e015c02282b3008209141128295236201dc0608ea504e63cfc0598165071203640f881c11f8a3efc7d784dd097200fc92882ed05de02dc7d241c183e201fc0838eb5223e13740e043dd861a087c159804500ee0a541228225071203ec8d892d3008244547ae914d214e062c7e18ead05da0bbc05b90f0861b0acc022807701823a94122822504e6010496991b101f63cfc18683dd1e9e108479843dd8566011403b80c11d4a0a54122822504e64b4c8d880d901f60e243b2868501663cfc10f830d07ba059403f844f1f3242e408384e7223e07dc0ff853720720f5c85b444f80fe0acc14a8165048a0114112838900ee03ec06c91b103e210848938fb109ce258a1eec18b224a108485a430d843e02cc02282b300ee03047528295048a0894139866d02ca0e2406c91b125a6010418683dd089e058c272885110a6473c44784ed0316108479944ed8d3619b40b28389288600043fd810711ea056c79b81fd0dfa13b447d8d8e889f0f7412282b300820114112829525a646c403b80d901823a9433680b3043e0c342108f2a87bb09141598041008a089414a92d3236201dc06c80c11d4a19b4059821f061a136413986850eca05941c4807f06260f740c584211f26041c88f81f703fa07fc819908f21460f5e3f483d70b710f7621090a08627058c189884d0cb21eec98882ed012d0c36022830d031644b48438f51222207c403f84d6861b05941c494430cb20c340008f271e9215bc47a430d89b201fc18990811f5a07c44b1421f808a0acc03b80c11d4a0a54122822504e619b407d91b125a6) (ReplayFast.packedGroup 6 0xe9e31e84890a4611249d2840906fb323ca87876b26590c7e2eb807f035a0c74224837d0bae01fc0d6831f06390e36b0a91ae863f148c22485d7006a23b446d93a5116a228c42f831f00ba1224b2186f909750c7e2c184492812362cab990cd0be60ecc1e18cb525aa2e3a18ecd5f1af2148ca459196847f33946708cdd19ce33a429186a906222cfa0d6c003063a0c7c22481ad1b12363c6c186c9047e355c96f956e86fb359cba08d62835b11240d68d812e82361218fc0031abe35e46be8d7b1aee148c24486df1f7218fc18a84df116e160ca8a85950b92068427b8d6b151e5924593431d99ca338466e8ce719c6122422486df253500eea45803a86332f34188ccd92d52161c96f8cda85b75e7c8d58e9e852300d414841f98e6614143c6407f80fe46ac0fc8d391a6e34a469886a9052e1d2c3a78d33194e1934abc979f05121b1a14bc03505423034697858725be34aa0fcc07f235607e432695792f3e1b1c144875d28220ef43c741f98bae00d40fc8d47052e35020fcc00303f20b6a03fc07f0db10b6e00180351a8235f46bd8d770e960c4415082c39aa24b7c6b542999a920eec1f48c3a835b00d4085407f80fe3a7c01a8003035a34e46948d311a661d2c3d282a10b0e34bc7248d2a835b01fc74f85d7006a000c0d681f91a8e0a5e6a1829191b6228ca7741f9889200d48e341b587d631120d6c003006a35046be8d7b1aee1d2c18882a11aa239246b5409587d2310a03fc07f058e02541948254812b175c1f881b5006a001c1f48e9f012a357c69e8d651ac2112408540958bae04140d6809519b106b601a85230252557c0018d7d1aee1d2c0d641b5806a34b466b81a1257506b66a88d7d0b0e1eaa082cc4b187631141ca8c430d9230f203fc32904aa0fc416385d7006a0b6c1f48a15162601fc57b40b988ba0b0a055c3b31975016e86181b50e6e016a01ac0350eea364c1d395fe80b7127c036972d0b8500d621e80ab035a041401a864700b60a44bca8fea80b7069c01a97970c8e02ac0d687770e361dd418c805b18d21b5cbca90c928a616848db928f1d0639f434d86bb09ce4e6c731831d0cfa1bd46c28d531a8623043b9927511c223c44378427289d016e01a8647035a041402d875d21925abc25b85fd0b6e46dc39e83732f39016e0d3837d020a06b401a83d707aa39d42fe84831cfa016c301860106325e5c32380ab0ef61dd486496af1d06514c2dd928f05c20b7c18f84e70a2a397436280d71cfe02040fc829901b20e3405c8e891072398c1ff8389052d0f561ea96ae87af00d432381ad28a606b401a81052bb20f5cbcb80ab282e014c23843d7af2e1f6c362825b04d211c21bec319015606b42d0875f0bfa11ca18cc1ad0bde135a01ac4d9006904266a496391af900d605583d7035a135c2fe8feb0b4200d408287770eea120c2458e7d0dee3a0c1f383e309ce053c0b2837d0f1e39d442d8731063e1b5c3788e5907b2441c4608e5d0f5e398a01ac3d7015606b401a85831fd614c43af85fd29a2124ca6985bf086a13c423f974d264e1e5201ac3d7015606b408284d70bfa168472b84dd07ca00d49f483d52e9900d6741939f0dee06b430186010bfa02ac08287770eea120c73e84e709c6007401a84e50db239a436b82a50b760c6439c845f07c239743788e7b080a13bc08488bf084e1e6c73144e5834e139c02d877b0ef20b7c1ec83d501ae397473a80d9010207e4084831f2f4a02e2271c10507c64c5c08283e30dae0b8413a44dd81560f5c2d0848b09b31d741be878e89af06b46118104896f1d74239448b80061af4740447386fa1e42238c1a707f256b401943d7835a0f5c236c73128410f5e0d68105052317bc3c983d50dad04361f19298815706b429583d70aae4efc082843d052211b408681a708c643d40de80aa821b06b429583d70aae10f42368451085e0432236cb0d0359119e1dd8c42889f0eec6204379883e1cf2148c1a7020a06b41eb83e30a5610f432393bf0aae1174afc83790e7a1d845ae826304b60a44b8d443d820a1ddc6c583e308770eec62343d787ae0e9c94c441f834e20321eec1a70a5617bc2cf96e92842417431793130e620f7437d43d7834e06b49df814307ae09042958105083e17141ec86da883f069c08281ad277e050c1eb8241094a24041eec2e10dad0f5e3bb843c87a75dfc6a443ad8b364a221d3c3e302090df60828405062759941f19430861b128c2f441ad8ef206b46b342f58ca62fd20d6c779020a0eec1f18c3e82ff06b40bf42d38ebe5012112d41119c504163bd810514ee0f1467441058ef60bd4186822518561ddc672877919ba1c6c0828cd90a56050c9fa928919be160c67483c307662ddc64c83eb06da2c4c39e82670436193467082d3269a4e82082c77b05ea0414186c76105db32641d98ce8820b1dec3bc8cdd05ea0414a108cde820b1dec082859119d104163bd8225185633a41e183b316ee0fac1f48b1317b2086c16982670ef6339c67086a902090b4e0d3877b19322ddc3bb877919ba0bd44cf871b0dee1e3c3cf82670f1a103467085c91832122c28e4273912a15da082c77b1626086c29e877719ca1de466e8ce7020a127c467827309ee19ec8f442738c4a234c8bc41058ef6338430a853d19ae041428a845f089239e2112c77b077633a2110c7792329)))) (q (q (ReplayFast.packedGroup 6 0x1c4218ec523063a25ac0d08129278621b443a91f50fe616c490885c920910c76291803518962bdcba1870111c21724af7941118890bce1f48988859b175c6708ce9059a0896b548cdf077630ac1f58b1304360892166cce100fe00ec66e85230a1a0b3418e83bb05e630aa18ec5830b0e204c66d42f399ba00d470188e10a460ecc9d295ef1932110467184cb28220fd48df42cd99ba01fc2eb83bd00d1089601a88d927be238c2e495ef04490a4667086a919cd00ee03f803b0522351a14cc3eb29f10a4666c8d411a921aa42eb803511b61ea41488d450812110414c8be3059645e490c950e852300d46a08d490d52175c46d829917c62004451916f0cbe06b61638484807701fc2eb803b052206b46af8d651ace358c35480350776236c2048c3f10021ea422083e917ce0cec165917905e6543c27b808f090e13320d6c2910076175c01a82cd035a017446d88010796363c18e82c317dd0c7601a877d104e0fa459e831d0ac10f2e01a877d1066000c3ae803f0d520ecc65b828907762cf41b683e9073e2fb41f882cb07a206841f58944835b175c01d8291059a06b41b5d58b1b150c761f683d2835b175c1488523035a0ecc65b83bb18921d8401a83eb16560bd618e878c835b0a442eb803b059a0bd401a83bb0ec2236c45d88ab0a460f2c623897112ea1024223844d035a31141b58c0d079a1c840a88bcb05123ca41f8839c86d7148c2c3836b25850f3601a8c0d0e9a001c61e43cb8ec2148c01a96a30b22161c1b58feb07d6474c592840b081a1c042e48e4685eb0ecc17a8cb307763054291803507d65044585831d8b921c02166c0351afa35ec6bc88db1002119c1f48be905870b2c8b74095806a22f44708d7d012a35f41d98cb10dbe0c746bb874d07760f0c6a88c4317160a241164095806a53ec04a8be8852300ec6708ce719d20b3467240698766326201dc5d700d20b0c01d8d651ace0ecc65682911ac2193436b82c70ec21aa401a877d079620cc39093d507990f2e01a82a1181a357496f9652871b0eec61f4371878a2a4a01dc5d700d20b0c01a803b0d3600fc001979f1162193474f936105120b1c3be883322ee0c4665b86a9197100ee29185d700fe01a4161803506221d843be8833071a00ec6c2864d1d3e1b5c24382c7044217243ca83f106e20f3201dc5230bae00d41de83cb1b0600ec1dd81a118920fac59543cb879659c4b5143cb806a5a8c2c88d6d07d600ec0d08b24877b069ca4b876127a2216c3c6840b081a17242838221090e1a3426543a7877631121c6c03511b6228c98f43718ec2148c1b28c4b006a1e341f585c90e022cb21b5c03525be1e3461e85c907d61c0459043118a4600d4188877d10660dac8bb82c707665d346c2436b99663a7c18cc48729160882188c523006a18ec17a8367102d0bd601a8cb90e960a846068caf0b0e4b7c65542c399ce33a418896a280d3357c6708d7d2b5e32c417a8d77058601a434d803f051222c2034ce9f090e148ca0885c90b5e220444388e310661dcc390806885eb35f401a93710e960b0c606409587760252167c8131aa1015e02b88a6852f0ca412a81f92e4d09461f58b2683471b6417a86d680ff01fc2eb82511a5234b42918d3119ae34e401a829728224fa42e483f104fe34d431e8701163a068c390874d1e5234ac0038be0834700d48c8836503450a5e69c8d311a661d2c34f829684a301fc2eb803504a226fc6af8d3d1ace58b446c88e310e202d46a682cf1ac6102434d869f05b7207c6b042cfac5a00d496f8d5d0b2257bc3da8d610d360b6a128c31900fe175c1b58251059e26ec6a4837d1a86207c35c951e859f175c1c694110b92112401a8371074e46bc4ec82ce86e350442e480351b160dc45e68d6f2c6e43321c6c5d70a4600d41c683bd1b16361431e8489239656dc64783cb0ce646421dec035074e1f121c6c523089200d41c684890c7a46bca0485c9113a228c3c691f5116a1d1ca1d86d1079623521c6c0352f0a3602128c36b0632175c01a82511a921df4419837d1a86504474f93e92e9a172424383f1058e088439683cc86fb00d446c88a11c29094603f825104ff1d743268e9f27d20b6c8d581f90d721fa2128c36b089201fc2eb803504fe1a6c38584f704a2121c9634251834e1c2c386939f04a21b5482687310f1d09fe224803511b22f34450827f25da1c746c287c90b0e35b496f8d5286d70c6403f85d7006a35046be852306d635e42448c8f232e1724a088d770e9618fc996955c86d735f429182c306d635dca088e9f27d20b6c2e4848707e21a6c2d793472a890dae3a58342858735f4a8a82c28687271c01a88bd11c20c7434d870d0e16286c18fc1a70ec2216c826878c863b00d43b982a10587161c161431999c233a466e8cd908920c62167c69b103d068e1f58c3880ff01fc0d18d391a6e34d469882cd8d52562a11fc3bb187106b631e86a90dbe1d2c9f286811d2a0ecc1e1836b06d2201493141a380fe175c01a81ad1a7a33644dc8d451a8e26dc6a08d49091208fc6a1875d0d52122447697412a1e56dc8fa882b088a112c16782cd0dc60c740d18c8f0b661cb42e481a5898a0f3a0d1c1a3034a491218ec4fd06864a5a11fcd470dbe56da0d6c07f0bae00d40d6875d047e0c7418f8d651b12363c1c6863d0912148c224837d2749) (q (ReplayFast.packedGroup 6 0x113c21d863d2efa1d341a1837d81de0a821a1c0350a421d343d182a106ca044634d8110863b127c152945304aa1cc4194878e85e70fac2f782fb063a32f420785a4820b00ec2eb81051a82352414c8b1f079a01fe69f821b06fa01fa14cc2991a91041604a82250076175c179810506860e54bca8408885357bc1d9838c881300d445e889511b221c44718feb086a10f4af7842928224fa42e483f1081211149d2944f07d21cb47948be4881311249ed857716390e562eb803b012a0bcc0828343273e5e547f5830d08120e54222c03511b24e9443885212efa10f2204d795006a0fa420488d8861b069c06a80c301a60c32204c871081210f669c8d5908ee35ca204c87111c60eccaf784090ec20c6409b84299a6635b423b8d528813329c657847719550ffe3c9878d0e661cc43b085c1264e1b5a1a1cd7d06865e546a84105844a00ec2eb85ef05f65044169810507d210241ff4105807617bca0882d3020a50843b0966488130bec16d842887ff17bc6bc8d7717d218fc16591cb090e414ca1042f380760ffc17983eb2f2a175c7f5840887ff0ffc112803b0bae17bc17983ed063a1ff4214c429006a23644768871105610d416591771972329c05a8caa886b34d46c580b51aa910a65f783b317a5109e1f5846687ff00ec04a85d72f2a0bec7f583ff07d610261ca803507a90e5608483bb07290ffe6be8d5106871d341a142fb8bde508423687930e661d8436b93272dd10bb625e83d0834b18ec3ab9238807300e42e14095844a00ec2eb809505da06946c78d49006a0bec6b988bd11b21df444a887110320ffc2e485fd1fd6356430f8577289e13dc596844109a647a41f6808f1b162fbc165903e87ff0f2c1f0c7fd19710f2e01a88ed10560d9c599917703360b1ca6885c10902356428f875b1b150bee1ff803511b223b441582fb05b632e217dc03506ce2ccc8bb819b058e5ba4240851f1b1618f446141c18e9a14841b381c12c7506961e58d470076175c01a81a50b9217bc6b8956f07764f7c62483eb05f5069611283cb0076175c01a83b3196e1d841f087210e9a355ca68819b11da20ac0d243e18796089404a803b076632dc1f0869b007e000c14488b1116636242df84870776543c62482cb07d22fb21f0c3cb1a8e00ec1f0956f08110f861d982db196d0df61d9837c87970f8401d83cb0129102601a8c0c87c300ec1f083cc87ff1d1ca1043e180760f842c394210ec21d7c1d98caa87c35a8c04a43d7878a28b2176c0950076175c01a82ed1a8e34a46a486a907ae34fc1d984fb06fa4d941ecc421252d0f5e6a483cd87660b6c65442ed812a175c01a82ed079a363c214956f07ab4e9446c8729114219821e6c03b0bae00d446c8871079634e40848d73118a11dc24387c11ab10f2e1d996a306fb160c7f584932d210bb604a803b0bae00d41768d371b1e236443880b51aae0c763af942085db00ec04a85d705da00ec01a8109021636143ae942085db0b6c01a83b311b221c465380b52f2a32aa04acd7d08ce00ec1be8d410bae0bb46b5831d1afa35ec1d98cb106da1d8401a88d911c655c46bb8095230a00fa04acd7d006a0a8404a874d1af2123c6a842ed85da00ea1becd410076175c6988d7d08ce35ec01a82ed1ad60c7427d952504a10bb66be83b305b632c2112cce10076175c67482ed05b6089218cc36d077d0bd622487c90e3a1c7c452865c85b71d84a1042cf8c760d9c3ac933716650b36b60870c8077175c01a803b1a7a33646a08d49077630ec1f58b1f02ce0df46a1416791da20ac0d0941127d217241f887b72c6901fe01a88d927be238c2e495ef2822350a01dc07f0bae0b34167803b02ce0b6cab28d6685b73fac3af80350a460b6c17a8b2c85b7148c7f5875f006a164417a8b2482cf175c01a81671abe359c6ae8b23117a086c47082db27bd059e2eb81670a4600d418c8d73165a0684a928bcd11da13dc22091f52b8616d218cc523006a2f3446c88f30882238c44c95ef07660c641c685c90442486430f43bd890e3a7a1c6d4110f1a1d846594319806a2c946b68229a9161c020b3cd6b164e06840b385c90b9611ac6a8403b87d60e340d3807f00760fac16682cf0bae00d418c858325863fac4fd836510ae0c741dd89d91ae61df446c882711420e0c08d854103264db433091c70452544c31c869b12290c76a8a8d6a86330bcc29183eb006a0c646258d73179a23b44799665088247d444c87612c2a1ec218cc523006a2f3447688d911e611048fa88e3113257bc1dd83eb18823114a4587b085e70fac4c442db8b9257bca088d60859f0b3401d807f0bae0bcc16783ef071a143416d85830c6e204c115881a85b700d4291850d274a110426584870442172465e86ef25be1692167c2b9279600d41f582cf01e2160c18c8d6703d230343d2869b05b503c62868cbd0c6e125407892fd022a007c8df431987d600d418c81a106390ae60d393cb0a1a525c96f870b0e220ef42fc85f708fa306436182b9026f193409b43bd8c661e4c3c687611d990c662918035165a380c9d288e1088257bcba5831916510b3e2868d5f1afa2c9c0d083bd0b06161c16743bd806a0c7629188ed274a47d422085b5090e5d2a179c07f0076143416685d707d20bcc1f683bd063a0e361c68d66877b069c9e5850d0b0632f410385f706a2) (ReplayFast.packedGroup 6 0x35ec5938d6b05a6262439f821b0ec20fa45f4833b27be4eec3e543d789c2160c2d383d725321d7c01a81cd09be1d042738ce9152a35cc10a93df02de17241f4884117de299c1f88ee289cf1d0401a86a9078a29dc546821b2a4a0fa49ef816f149a1724420834329f50f5e02b83d689c3160c006859f09be13840fe929906da1d843a0800d039a139c01f800305221aa41f48289152a2fbc1cf821506760fc43e544e78e824f742718ce9152a08541f48bef09cb0ceca6d87ca89c700d41e2963b1511138602b800d0b3e0f5e1eb8b2c89bf35f426ec3c5151d136629596e8869b09f40194347868e0d3406b44d7ae4618ca262c18906da10941d187e5040a091426280ff09a6133c2a5845900f6510c08c82890386127c58a44d5818246ca266ca9509930f0c51e42d1ac7e0b42262d47b046d12f630280d689673a3c25984b91d190f662fc879080af0f9c02b43bd8776125a1b8cd7d151e163c6a841a59ace2a2c2c78d4c828b102c9f4405780ae27641f5893080af05141f581a50522262459e803f00064a641dd869b00ae1cdc4cd82d080af363c006813d00061a6c8ff855726860fb4220979f17de017419d805726d908960cd8b32828b0dc400683eb24a608943b09299027a262418581a50d521a6c01f80031ae6076414485571162110402e83bd1a720514b0f83a907450ef601a88c5090e122448141a587d626240069299240208943b0925306e20f6428f852b061612f401a83bb19d235cc6ac8d6706ca172c0d2958b044236141de8d8a897b00d46258c3d092e58ea1ecd299027a155c22091ff0b06480401a83d9028a587c1d4873d0c724eda25dcc4b29ba30f21ecc03509760eec6c78d391ae613ec1ec95bc897700d462584b7ac7630f224bcfdf1881124625f905c844b0fac1b8800d006a0894900973b05a25c94a9986a918c5123eb6a8d8a85230a446744371801a0134112c3eb2531076639b899a839b0dc46c7404dadbe1c2409e859f0456156431b8631009a13242dc81cc820b0f146be407f8d5a1a7c5c64021965a161c590400d801a352411294f8801b01fc010800d044a041496183bb03b1069e0d384e08917069c2754413834e104a1fcc1a707f107760d381dc8483069c12040f7834e03da0b5c1a702d512160d3880281fb069c07e4483834e2402032c1a700c912060d3849088ef069c60c4469834e11a218dc1a7063509ee0d3827a8403069c10042e9834e0ba20bbc1a702ed0cd60d3833488e7069ca4f4471834e588a13bc1a704ed0c5e0d3831681f3069c07c446d834e497a235c1a71e3511360d3957e8897069c4e64447834e280a222c1a72d1910f60d39062886b069c6344429834e5ad2207c1a7109110260d396c687a7069c26a436f834e0dba1e6c1a70a0d0ea60d3967c872b069cb00438d834e4d8a1bec1a71dad0d460d3919881af069c06b4033834e00ca186c1a722f5076617982d0820b0894006807f0042175c0828d7318960c341f38b2d07a6086c01a9525184a13dc0cd83a903b10c36010803502125a045e683d32126359a082c22500fe00842eb846707ce00d446c88bd11c622541d995ef020a17241868577161658f4594430d995e58f46b642738d361a7c40f8b28820b5044abe8cb2801b01fc01085d7020a08940068feb07ce0c346b98b2d18960f4c98e837d10de1724139407f844a01fc1a88c4a86fb55f4b31435180420c761d48cb905b31d8414cc4050f1d01fe14c807f0bae0084082822505b2143418e830d806a22f447083bb187a0c340a8431d8b3a204a186c5872bde50c4bb48c4485b300d446c8871077630e405a8c3d10ae17cc2ce96372cda50c215fc2bf0e210a66112929880ff008403f8d4907c653e20ecc03511e61fc40ec808f10e64f7cb4090cf27861724220851f2afa1334656849f092e126c3ec407f80fe0c7414c80210bae0b646b9835107c60c321a8c035165a23cc3f888d910e2086c1f18c4b07a61a3c9e1819b29a2359a1a1c6fd0f2a0fc421142d9820a0c7414c80210bae0ecc1dd8343006a236447195ef07c60b621a5c3bb07c6310a1a1d2c32d2210148e9431da5be0a62186d2c3075232e4179c373080a435a16cd43102a2218462242d3943635f214cc0210bae04141f1800d07c600d414c88d91b1e312c45083b707522e4ca778cb92ed2361214cc74d0b0e00d41dd8b3d181908961f18020820b008404ac3e3131101fe1f38020807708240df8539162900860108d41007602540828299163e35242eb82d300fd008601d97950076025408282f305b20b4c11285d7006a3fac1a180211ab235cc6c58b2d0a4254949d290cf09ee11041e984cb1896121c1f4950f05962fba010c03511b222f447188952bde0c34010874d06fa0c72010cb21004210a218ec03511b2238caf7874d03820a841c6869b0b92207c9ef821b16510c364e08d4f1ade35b43a695cd103e1ae45c442d9834e4e7c24f82a5061a0c742fd82d906a247ec2f443438076025408282f305a63fac2eb80351afa35ac5938d510a421d34a9293a5054213dc220869b09a62cdc38942d38bde1434a088cbd29be0b4c2d282270f261c2c3888e4706961b0a179c03b044a041404a85d707da0fac179831d13125e541a18bef1b16312c178c2cb06ca5394794880108360bc21a1cfeb006a236447688e32bde))) (q (ReplayFast.packedGroup 6 0x55e00683b302a31db465d4125862232c2088c2d307660c42082c00d1afe10ac6c84061997632b4ad38caa8043008458f405780c20fcc4948cba80a3086c01dc09102ad003e3a093b6801b0034007803b063a312a01dc3e3001b003c6be803b152a015c0068105022204941f78ce918960d9401a92011ab20b441db8b9302a2361431d80510a3e589a0a8c13d28221ae40ec828923fe155c9a18692824b312c67489d907da0edc5c981251b0a0b446258741006a35cc59688ed23ea3b746ac91ed1ace14ac3a088d906ca18ec3f74111820a00ec0078a951afa00346b9874107d62cb410d8ce9006a29cc476889523ea20ac1f48bef04f6160c2cd93df1ab21724b7194111ace36141ff905d0c76362c2438984820b003402b803b001e2a546be93dd0b3e01346ac812f165a359c0888ce918960d9429281a1020a1d044ec803504523614b4982cf083232e44198761079e3f4c4b080f907e20b1c23b828506590446007800d27ba356401d8a950b3e04bc6b3852519d2015c0268b2d034235f40a183e90ab209fc2208d8b01e2460469c410d89ea0efa007c00f0e7e00d4086811105a20eec20283732afa435c62085c907ce125c57e83ca82230f8c007410d801e015c006810d0b3e04141f182d10ec25e8c088410d821a003a088c40701f104162fc894a801f059c082800f001a04440e482d1077605441f79201187a125c3a68761006a1e946068c450d360a2449f83a283930414007800d27ba01340e4411182ce003c02b873f006a07341dd8977117a23840038497097657bc08841cd801a0fb4082800f27ba07262cf812f0e7e0eec57b84eb1855059e0078988820b4a64007c251020a003c0e4800d0f8e0f0c1d983e902861cfc01a88ed11b647d445182970ec20ae417681cd05f6059c8f68e151aa507369df81cd0d650bee4df81cd170d0bb64cf81cd16ed0ae64e081cd17110a5e01a873f117a23846579171043657bc9ef948b196507260068251028604140e489c705a613841e1876106da2e2c1328259034e11acb8a83a3098a09ce004818e84a30414007800d0e7e00ec54783c303fa28f43b08a8d006a236c451821b14ee243c0e6811b05f23094545819b2f2a529c0bf9612839b0db41328259061a069cadf873c834b169c9444105801a00ec082814304a20dfc02b83c307d624940e68ae70b06166c590826504b21d340d3827308821e620d1cce3166632ca007c1a50392015c00683e9001e050c2cf93f5179e1564399873b0a5e068c078933f019a11aa0fac6a71aed003e00693dd0e7e00ec53b8a8903fa1d8401a94210f1a2a2c2e4800e834b0dfc00683c3034a01342cf81cc834b00ec082c3eb145900ee0b2810d02ca4a640fa8105078a35cc10a8d7d0e8207240b2823500ae00d41f48bef1c060f044208b9300765e5442b80350efa1fcc476882b19d227640e48d6703420be45998f97023632e404780b7038611dc16e82ec807707d40e48105078a35f46b980351c06225410a874102ca00340bf8d5927be5b8c1d885c91ace32e4a0894a707fe1d8401d410582ca4a640b283e9021a07d40e48105001a4f740b28057078a2fbc6748d59042a06940fe876103460a5c29596e90bde0f7214bcd8b0ec225840e48d670a4a0a5c69c850d2832023c17d85c910f909fe00693dd1ab2359c2928ce90e82015c01a82b9034609fc3b08d85059e32e21eed411007700ec3c842fb8ec21e44a6f840d0fcd0a5e44193c083eb05940fa929883470bec15c878f0f1a0a5c0d141f587d60f1459641a58336068426c8d66812b227445a86ce80af025402b82d905a1042e9fa814107b902561f1805780ae0254006803509c21d040d281f519d2363c59683e11ae6086c47988ed110a20ac13d82d11896042c6b381a105f24c8408d83f1032a00241ce410b806a14ac94492b3026a0504220971d021610a440a8d8484f727640a192891ace06848f68b331ab209ec65c43e199d200d49ee812f1ab2359c29281a10e0223b42e4882b16660f820fac1a5012a00341e184ef001a02540d283bb09c21aa427382d112ee09ec0068057012a13840d284170776125c0fa44e7806a139a20bc3bb078604bc20b84ed09df2744185831b172113b61e183bb039a4f743a080350d52139c275c03505a230fc61e876103421494b0a963489cf050c272c55909c711048e34417933e30ac18d8b76839b2494573831b15ed0696006809509c21d0402b81cd03fa4a643b0836d034a33a454a8b2d042a0fa45f7833b082e1f2a0d2c1fd0e820f1453b8a2d07d229340d28a8d043613920d2c3c503fa0fa45268a770d521d0401a93dd025e2a2427181a50a4a1c042b884e489c3271c6be84df13120f0c0a18b8b07af099412c8343861a154a13dc27b1db904be29592892dd217bc0974095812a1d041a1858300ae00341e5810d0b36167c1f182d106160f5c6b9821b006a4f7c2e4957c87af1aa427743cb965a0eec1f18af6812b02541a1c00d07ae166c27080570b0600d4273874109d607d46748d8f1ae6356410d95bd27be549445e8d390b92172c4208d670a560f2c861905d1972362c2438761068656da0fac4e707660eec276876109de00fc00181f5167913c61b683a289df00d4b51963b1aad13b601a972506223032275c035165a2c84a8d963a89cf015c01a8ce11afa) (q (ReplayFast.packedGroup 6 0xeec1f18c5e82b70f44213816502a21d2c1e8838907760f842e883e3160229a42bb848d112a225c44983fb10de21ec8bf815a87c30f446a8417187a20154b158d7f07a2054402a83bb0e9605c44f48c5f1b4e0fac2e883e1166905c61e8817107d6310a208c3f707c105c61e8841107ee2c9c0b88d5088230f446704407875a0452200c3d109b90ffe1e28aa080ab01541a5c3d106950ff65628591154101561e880551ad50ec61e28ad480ab0f440fa80971afe33841fb83bb18860fac8e9822d164e0a1402a9593082a5bdc6af85c725620ec20ead0af115a4dbcb4e415187a2025c0a88d0f07760f8c643415187a2025c71787491c360f141fb8acf07fa1dc40a883eb168e086c91987c703a90ff61e880971c5e386c1fb87491b825c1c1dd8c8707d62d1c10d80552466123470485c9280e37ba1f9c3bb18d90f8610d923287a3025c34f83d11b0d0f761e28a9087a30f4404b869f07760f8c62243d1812e1a7c6b68ce30d3e025c01a81670e7e1dc41dd8c4507d62ca4a928a7309ee579200fc031003e09c20d1c77b03450f3ea5384f3076907d604b807f80fe07d45c5425584aa1b62021c193032e010c8d243cb831e25542ab43bfa4d65c84a5343b58a565d921d9c30d0e790ec629885ff23b50eb605f9566872f14ac39e41f3861a11120ebc7750ba21cfc47688f3250e4f7c8bf887710e607cc0adc8ef03ae1484a2785270ace15a40ad91d1134d0e3eb148db686cf2e642c58b9a85f7102c06b42eda37a532455642ab8802100c06b41ff829207fa112c3f1275d025e17682fb02ce08943b2869b012e1a6c155432d865a154c2a8845109050cb6296830d090611642ac431d8ca21cdc32784830aa50c6e265838f099d0c4e6a885871a810c465c285871705025e34986910c9e025a17dc69b05da08940b382fb05570fa415542fb845a0bb6112966e85a70f1451e42cf8e6e1a2c2c04291909e0a4215cd7510aa50a5e113819684a31a6c640422584a20892148c463060d09fe242855684a30a2434d816d82da52ea112c16704a2089434d827f0a161c2a13fc2890eca331213dc5d30b0e163c555425185121d9434d941104531a44349864f26a908961dd8229044a0fc46268c3d1882174447b41a98a5606a2114c289073908961448765107603bc34d822482cf000c01f83bb02ce0a243b2883b01de1a6c59e822584ca067a109c7752ba107fe09c803283bf14840ef41fd878a28ca0fdc58f0b0e2a820ecc3c5156107361e28ad083930fac4a841c18a421d2c33886430c8215ac2b387a103fe473c0ad41a9961a20d20d1c7771a21067e239899a82cf00fc0018765051213c44c44157878a2b3a0a8c3bb190d04161d983c316e502d6299847081570c4c02bc015197235f40068d9300ae35cc674874107fa1d5401a81250e5e23b49438d671ab220ac2e4822525a1015e168800d002a364c6748d7d0e8232e44ec81fd075e2e4c0108057020a359a02bccb906ce0ff43aa803507d22fbc47692871e5220ac2e48d8b166645dc0cd82c728ea170200ac3b3002a003405581fd05a60b440a880570e7e32645858caf00aa32b405a8143075a45c465585d1108902d66578055195a086c3a4873f19525a4424692331956172405a8531218616fc24383e9196a18f44c28bd2816b32a439f8035194e112457f88db1bf2228c29f4015876607f4168899907862dcc00a80218b3e0c6a00ac1511616326400680ab03fa0b4c02b8411004200d465480b50b061dc42c381c9195a00542e48cbd194e11248e340b599521cfc01a8e0311b221c40ab845f194e112405a91310b3a32aa0abc50d2bc904462cc830680c3129436a405f901e173c2ec8d4e8043003401a802100c2364c6be8cb919d21d040a88b2d00be359c47683fd22fe20ac46385c902225c7a0a8c3eb05a104962e792868223066ca53406185a20ecc030406982864fd2030c3eb00d200840068cb10622015c0a8858300c2050c0fe406199762c2c39f9289195a00542e78061279e32ba082c00d1b260d9c3aa8d7d1a92175c01a8523232223b431e882b1b1606b4ba7402185a2175c00680211b26363c65c8ce9020a20ccba782c72ee21b943708d852e9a362a082c0350ef90086088802100060a4408297790e92055c35481252ade160c2c38d570ec605762f58212824b0084bbc8111052204143a481570d5204942eb80350382355c1fe803511da4a1c4158a2e82af041409283fd0006175c01a8d7b034623fc964805d11da20ac0fd974e80430fac08885d7001a00d40ab80ab02ce008465493452e9e0b1c6a397710dca1b846a1974d1a89008608883eb02ae059c00680ab0b06175c2c381c9004255bc0d48d56804300d49a283fd06ce161c2ca85910e9216ac01a88d12e9e066c01097432ee206740cf9287105213a437283b50bc6222c92c928d02ba49ec1cb402180425b4c59241c98b065a440d48caa82cf160c66c96a90b0e06a466d41578bae055c0b393ff14e623820d1c0352e8635020b3c00d006a382c65d4157801a1db46754111801a015c1f5816702220fac006805702ce175c0ab82d30ede0ecc02b8035197632a465b8c99195a2c2c0e48523034223fc476952d259247d441581a3196a16d41e8864d283d07260b78c9882af003402b83eb02ae059e2eb8035197233a46b386d31659) (ReplayFast.packedGroup 6 0x1304b478b56846f2e043538d3283ef2b9c3538b2883eb1a6c25680ef0cd61cdc398827e83831a6c25680ef0eca1fec32280530381038e02a81f5131e0154053804303ea0c0c128869b01c61c320ebd77501ad038e285805504ce03bc34d9397057a11dc0eb96eb0cd6038c11381f7046d0c5e1dd943e86071a6c48d42ed8c8a25b20fac69b0e1a0c0c0fa4227844e063a0fac69b0e1a015434d81f50062010c18b80cf073a010c34d832507f507d602a8043062e0f7434d81f505d90fee1aa83e18a261c2a1eec25100850c5e07787fb00a60f740178431062e48721eec6450d36320417641d78ece1434285912303ae189c8ed847f234e42ca1ecc6472ce50f467b78ee9204a4e1483443c9a7361b5a067c0cf05250ec6325829300210e16201839c86d3597c1ce435d8786289a19eccf30b1633d219cc765051e1a420dacdbf0b1636c206ec1b50745010e02a80dd04ce010ca5e41d7a246039c2be866b085a0bb204bc7670c1d010e34d805501ba096c05380ef04ce010c2568269061a120c1d48033023207542c180972bfd07560c9819500e253f204bc055012e037405382670d36010c25680ef04d20ea40ea873f07761dd457b8c41187a086cae8404380aa0374133809700861a6c891833d06723fac0eb95fe86732844bab80e706965a720ebc0dd012e010c02a82670e9205941c483bb1876310419c81d718790ce602a826706710d2e216866a867b025c02195ff0b42160c19cc74900aa1a6c891873f0776310462283390cd60bb421691db0b92211219cc6472e1a311c1f886eb291a58ba176d0fb0cd5037634d80432cde0fa406e42b3a93a0092102d5512419010e02a82050086099ca5e42378776296a102c043012e03961e280e481d703bc34d843d08d619aa072ca3d0d4e2a42057c4530cd5017e1a8864907a5010e02a80a701de039407585a1046e114c22d83a90086096c019805f032a064c03882b329fa1f4408c405f8d36017c8d8871300aa08dc22d80ef0086096c02f82b3073a46c40c38071014e03ac133950306ba098c07285a1012e59147f584c30a12171405782ab23c2153c834915322ae436c89490ff22d23f9419e405f80aa029c075869b008603942d0819700be1c4c176970480bf010c02a80e501d6168411b845b01de1a6c0cb9775014e099ca81835d09ee3b1c0fd82052e0a017c6ad8d4b189a35d4a448b2e80bf130c2e28feb0b42017c894841b22710bb61a983c88087015411b8453012e039407585a1014e03bc137804302660d42021c26f01d61a6c2b9825d0672065c02182ec86731354149839d07ca597a176d1b10e2509be0ca92d3032509361d19221074108de072805501d61684077869b0cd61ce4398823704c609a421e883b050a00240cb83a1032a489c10281fb09a508de04b80550d3619ac0fac73103c71ce439b81e281d703bc34d84ad08ae03ac335864b0905039602a81f50b3603920fac055012e03bc34d81f501ce19ac229845b046e096c126848a846f03bc1d496a481cf192407341f580aa025c077869b03ea114c22d83a9046e096ca5d8033050a435c29a824d2cd208340fd898e849b469c385423781de01540fa845308b60ea404b96a483eb1d9c04b805501de1a6c33587370e7219240fa94bb07420a1415896972cd2083438781fb8a22142406b41f580aa1a6c335873904965a8404bc05501de1a6c3b287fb0c8a014c0fa809700aa029c3fd81fb046e014c077869b0d9a448c8f1831723e508de02986450eca03bc34d81f500a61d9434d84610b4210b4a228009070a06520fdc09700aa1fec02986450eca029c077869b08ae114c2d08feb0d220ea41468009082600cc30495852672045c0fd823505da42ec7e69069039627220fec0c301a608da0fdc0550ff6014c22980ef0eca1a6c32280970d220a3401984570b4206d600495850329025e02a87fb00a61914077869b012e06d200bc01704dd07d625681c18d220a340f941b5836a12b42948444836b0934230409781de1fec0298453075219143b2967300f60e8a041c761081a0f6202ac00d00aa025c26e4055812e020c02a81f501de0084233404d87ce013204bc69f012e0f7404b81f500aa020c34f80ef00420e9a0d5c1fb2ee6369a0b3c1671b52163c55141678b2a161c55941278a422bfa08ec3f72b4d020e0d58427035606d46a081fd1aa2161c29089c3138a00d46bf8097103a01540b383890e7e1a6c59383c513120fa45f48c811a625d0c3c193a511da21e447f8127023a110c1f181c119c21e8ca288369017a17742f085df0f3a0ce404141fd835601540fa80ef1afe119c1b684df04ca474c116859d07e20a0447b958903b907662449618836b025c6bb81ab82ce015404b869b0d3e06ac6a98d430b0e148401a8aff190234ca0d5c0970d3e06ac1dd81b48357025c34f80351a86059c02a873f16520eec62283e917d6094469984492bfa121c0d5890d1ac101560068054839304a43c1417188ee035c288871282a347bcb39405587a235ac1e88d7f08020d2c1e884270ee201540a8874b07a235442e88ce108222c9a02ac055012e3b720adc66f0f4501561e88d6b07a2056c1d8815b07a20ffc1e8805502b605c41f1895082e307640b881c903f905c610d83c5091a0fdc540415b82b60f446bf415b82e20f4402a962b02b6))))) (q (q (q (ReplayFast.packedGroup 6 0x10b4148453d895a0d420dbcb2d1a72352454a81b717dd024e895906b220244ec7e780931ee107460e8892e816b553405a80328a73193449345379b1e34e427d8d7289c3097c33484e08a6746dc8644501a526304227ec50109f9149ea54851d8dae1b64046841e8a2f273c4da899f12ae24944c189be8a1343346c540b381664f22280d2e70a01141e6fe8e170bb23912282c2cb08c1140e5708e27042e2d52280d5591b2113fe1658bf889eb13d423e88cf0c1513f6a608d8c82bb1d9c2ce815c84bb26f448740f5af76115cafc8c930096069c12e80a3018603d425791ea89df32f4286974b040e49c224ad0e50a1a125410387e689db18fc37595e70abe19fa24ac50d092a32f2275d35708e61112124c74b0e920922114c00d189904be3b0828928221ae411441058dca53ea00ac015020a58fa085c59f021604ba168c1a12d91005600a82d0868b2384471889f068913a65fd85871801139e6e385871be90ff632283fc89c309b40d344dd987a161c61d44d98aee256ca8644c98b0e3032262c6bb1901130e042835089831914493436f88aa0dba25ec607097912ee0068d4a81cf191407342f58e8a4c62167c731059d041e2c882f480ff01fc08344978a1a134a1a4c431069112364728434815f00346bf40858c9202ba040c08101091226296961e88f700d4ada44718ef61c02230c77727610d163a0834485f31dec17c440f8e6e103a0b3c1672c0d116e22d85870b2a29ea22dca790b1e33ca1e7c3b50952034c0aa83ce877f034c1df40ab84ce02aa229c73d25d21534628444388c61562215c52f0a5a0e52213c529279e213c09c84708473031c11c44199ab6161c6a540ab923e02aa208cd2318191006691812f13650ffe68d869f1a250ff63ae8412876338d434f8e3c871f14942ec870085ab0b546d68595156d0d2e10d8908863f370c2c38df086171b8471741b5836a16446f641bb83761712172cde5071d05ce0b985cf1bcd09ae6e3859515a909266e785911c4107de4f583fc83eb08f413a41d7a38a4db20e0c77b0eee34620dbc091036d037606e801701560416133810481630c3405841b7824600020c8c7250a8503ae1fc81b90b89037600b963e802b0f8c00a405588f61a4a021c2450525005e02a804304ce005c94c4043808601543b080dd063e07d43228190802f015407580dd002e010c077869b095a09a412d830d0ec209fc1d4848303821cf41d081190cce1034202926b1682070a075c0dd00aa03bc07581b706da097c136830d267207d20dbc0eb01ba0154077869b03ea19140db825d03ad06de34d805501ba03ac0fa864500861d8407781b683af038c33540eb81ba010c3b0805501de1a6c21a84ad01d603bc34d81d704be033a075c0ef0086037402a869b095a100c21a876103ee097413583ed061a120c1d480eb0e7a199c1d8811924d6103420281c281f3100c3b080830b3e03e20fbc05500861a6c12480ef086a1d8412640dd81ba0154133804303ee0b94185431990760d2a0fbc04301ba015434d876105d9037618f81f501ba010c0fb80550d36005c1ef8761063252fa06ec31f01ba07d20a6d5850299037602a81f706da010c34d8645002e03bc3b0866b0b420f4c004807b2b0a037400584c883ef0c7c0fb43d38c8a1a4218fd66f01de010c02a84350d361d8412f80cf04da0db4075802f03ad0b96077869b0e160c7c38640178776015400b82e507a6099c1ff43d3802e104402142e580aa0b9400b405f8c8a0a24b398400802f010c02f80550ec2106412680ef00aa199c1e98375002d106634d866b0c961ce4b50405f8776010c02a80ef0c8a10d4b39805f1bd5105e29a8096882303bc34d80b710ae11dc386401780a6005a201c40b10b5038e22a80e28803216413f43ff98921a8c62243fb861a15421eec52f04fd0c0e94188ee821f1c245a0404380aa043c1dd830300861a8c1338c4480870154021810f0776099c6244303821e0c0c02a43db87f216fa1a5c34b04fd0d9e5648dbb0b2e2a9a192c69b0643191c3ed83d904b6113436a430b86161a8c1d342e58d36191414488592ce603bc13fc25b04d200ca087c04303ea043c02a86450eca0646077869b095a064211bc30d0381043e02181f500aa1a6c322866b08821d9411b825f06da03bc1368413021e09fc357803517062e1c1888ccc84ff0f0c0218b90846f010c0fbc3bb1bd507d63528b910d4e360a0f9c3db06cd075e41d8350836f48740c8c691051a038c335410f8c8a03bc1e940e580f61f42071c64508ba07ca03ac5a10321010e02a807504c6015402180e300ea043c0db869b095a03bc12e830d01ca07062418bce836f043c077869b04ba0c3425681f680eb1a6c03a870a821f006c22e81f480eb015434d80e3095a010c05380ef0a26142c0e0825b04d2099c18683a9006609fc3338075122a035c1f781b70232120c94c407580aa010c05380e30a26142c0e082670d3612b413480ef04b60c3401983a9021e2f3c03a81d702321c34104970483af03bc34d81d6821f1a6c28582e50a2603bc087823717e20fba172c2e506421c3213fc69b095a03bc13483a90a16144c3358731074208de15583ee83ef191422241c18086143402a80a709ee1a6c07184ad01de07045ca877503ee110433581f50e6e192c76a81ff0aad07de39f81f7046e) (q (ReplayFast.packedGroup 6 0x23fc08341139a46562c2b9863b078a2b5a083c1cd02ad01661f185df04ca0034057858306da041c3b391d3045a016411c8281091610dc01941078bbe005c0578013001a041c691873f063e139c45e88cb11fe0d2c2dd85871bdd041eac590cc80b304cc0ff401387c60fac08385df002e02bc02c8173036a0db412c82650a8e194c39b85830492032c0e185e30226004a083c5df002e02bc02c8173036a0db412c82650a8e194c2c181a30af20d9c527818303ee0cecb3f83c5020d044e08980968493341c39f8367149e060c12494fb078a1b9455582a1159906d613d845b14a20b540b3965b0dca0b3a0b9c38704b2152c2ef826507d601640578583002e186419485e302e65e842a7839501a2035416486130c5e13dc683873f117a23fc465833d063e139c1a581b4867b1cfc46c88a1263e06d42b48dca836b1cfc45e88cb252e45e420d84e91806569c5fe4173903a1cfc0da833d05ca37a40b783f711fe54b40b992868a97177c0578583070e096413283eb0652178cbd0842384b20fe42a58394865307fc0ca87310012153c1ce83290dad058e14083a280b3058c05785830bbe0fac2b285cd00b2020c2f9871680b31d8439f8367149e07dc19d83c513de1644420885b0f1a0fc42e4842304362a7c55e8a7f034201622c8ca731c061de453e45658ec25084bca917282c702bc2ef826504b20e1c3b0858306da07fc2f0816283ff20ec004819482c7107c01994290da902be05583e30bbe005c0ff81630bbe02bc0ff856482fb05f4b3941ff84b2177c05783eb001a005c1b681ff1a46187c3a38c0c839b0d2c0e641ff815e14ac9df826504b200342ef83eb06da15bc0ff8591093e430c36a873107460e8414296f68b23118c2f340eba77e14ac2b780330f8e164407597148c1f15dc32b80330e7a1534408421d843a183a30ec42b034e187439e461f8a560e5c30f95e12ec9187e9df839724d618768f7846a8aef1144a14806a8acb005c3e396850aca30343a6874b1bdd0a961528c0c87ff107c39e83a305020c32057c3eb015d0d2eb2d86e50e062f72152c74b0e9a0f1455941a3893e1b5439b87310549058e39f81a311c2503c3b981570e3a1c6c2b940af87c602ac0b185df002e1db4057416382c6177c30a881d0587005c3b988e10e7e1db445e877b2742345a0b1c0ab02c5094e32697908383018c26541638efe058c057c5df002e1cfc0d188e10ee61c7438d88d91142197c05741a3913e22f4391865f0ac9058e2ef82db02c6177c00b873f03462384a07877303821c7446c877d1142206432f8d0f1c5630241618e288347005c39f889f117a1c8c32f81a282c7177cbca80170e7e058ca0787730e3a1c6c3a688d904a637ba0b1c0170e7e238447388bd11321dec38d834b274215dc2e4816286971cfc47088bd06961c6c3bd83ff1a250d2e39f88e1117a1dec4738899002e36bc6768d0906962c5a30cc26506da08b40a582810a8e178c39b8133023116ee2dd870317b62fdcb2d8bfa8c2f0fe40754615a3a608b414296f72b264b42152d70d2e4e0a92308c5c92a451646010814301160234bd78bce867b0cf42c3859119f915de6848577162d0ffe6778d0b19f20ffc3e441d3842a074a307c21515dd12fe25f97668c1b085410e8b448c0f38c46ce8e2d1c6e5b4470646058eea1de470c455d9b161bac6c242b98aa20ae42ae42cfa3ca1c0a083ca9b1556041c56641eb859e07aa301cdff15c2376c2c483b187622b820efc58903bd18065698dc51c1a34546488b4a8bf714642fd43bf877e27ca2ffc50d09a6254c08a45f5a79600822e9c8110be906ce46d81b30ba517f656d8ad910862b82183c583060e05fa2fdc207046218da2fcc55704b209942d543fb82920fea22ec6390ae5101e7a6840708bd0dbe22e836e80af0f8c13380568beb10ac2ab45f1aa525c8c2be81550c4e529a2f7cb4f16362bc491d8b548b6316c433145e99a2a0b2c605440788ca1cc416440eb893e430c07596c3080d179e2d5855688c7118cb8a84290b7d1796060964a8bc7107c2f0c08b0a390efe5a196f5077e53aa2efc3e300ad11fe958847f08721b522ead5c91a4d174e0908e3889ff374c27f8cfa8b7716ecaaa8dc88b8f194c164c2c90a85170e18288bd238e23fc2da45bf8ca61b522ddcdd92a8237522dcc071045e065a252c77525ad10fe252843e824f2364ad481268b6b34547198e372cb638b22d9d58b238e1c9c6a245b1a6da0172093cdd31b46049c6fd42bf857e1c2a15bc917056d16b656f8ad92e8e2b4a1d8cdff1bb6077c5aa40df8762037a2d5c7372f420c322cad0ef221a0bbc7ad457f8c7615ca2bec4bf076915d63a08f288ae71d04adc447f88fe4ac406a82548ae31ae4ba6864d2d7a3a7a2b7c02f0a9515b606880bf06b515ae9e494ef1c7115a6331931f0892367a2b3c7790ef634122b2c7790ef634022b1ce412b1638ca0d7c8cf035e00ca291c52327c90ec61d886a30d5238ba2afc91113da28242c289f08a9f0b8c36b454b894a5c722a4cdd715be2d4c70b89f51a4915060b385408a8f5e840ee4543893a1b6a185c6df0615140e8f385c0807700ec60842cf95b237342c98e1e83d72d3456c8dcd03d6383a01dcb550a0600ec6d240b5859e02d22a0ce0f27863732148c77b1a2d04462cc811125d20a4229fc5990222) (ReplayFast.packedGroup 6 0xdb412c83f9023206e436a84a308ee074c1428009056a035c389851303fd074e02b839d23821b5a0aac03b02860762059c20b00260c14059881b04ce0424b4180b307d2004ca6581b6816700ec105805707d20db40098205027205241da848704ce0c041af83670e8e35f40aa828507360ac415a81d30e1e000c0c280b31b15074e2be83b5090e046ca0185f10a26074c23641558e8214ac05780d102aa0e742e083f10b92364c8fe88ff291a362a0e9c627041e066c0e987411c6238b471b84111085074e18288f311da1fc441585ef1b26074cbc485fc86bf4efc21142058076076629583d70aae099c1df411189e2015a01dc3870416015c1f494cb040a00ec1338013086206d40db40518e8613fc736403b8856082c02b82050f8e1d9c68383e906da004c1af844302365d8c133838b0e82044411a8051007618340ec8d1d169a0be470741d99b1634e40ec8d66835706ac02b444386da096413382650c3910ae02b820506da004c1eb940d027205244ec841e840b0814105801304ce364c0f2855d085506ce3a081b2887f11d46fd44318212341c19a838b8822181a1c0c0030d7a3a142e14205870e0812161d65f2dee135c20a42058026082c02b836d04ca10c413385d70586081439b8731083e20ec1c08118858728944d889f1023a27f2102c43f00ae0db436a820528520e2c15f420580ae1b541b68733040a00bc08c84a701a6070a102c20b00ae0fa412c843f0daa5e840098431299609940db83950942081400482b1056a1c4c1618194840b081448a82e30a390816a6581b7058206540db85a1044e0e74102818e887f10c410582671a0e004c21cc5d7000622f446d85c311fe228c4c5931f0b6910de3a092f888630e1c1eb442b9afa364c6ac8d670e8210662ec84a4882354f471b43fb85020a142a743d784ce096413284630bf10dc62f48e30859f0b3c0194367879e50a41da4051846a01421afca1d126a26c44b289e3130627f219ac741040d0c6e09c83948417099c00642099be62b4c30085891b89081e8e281998cc24db431d8e3883072d3434e8b4a80a3295454c8a3700a22b2a090c77b0eee3482083c5a913f65322055c1c30412082c3c8401387d2099c0094039a5d251fa009c0ab07c6041c2ef836d0072004c0cc81210052060a090c121027205241f5876706da06ac018830683571d9c1b6816300650486244812083330fac0098039020e177c010876706da04840cc826528564ba403341998ece0db4090942b063504860a88394804300640fb4013802600e42ef81ab07d60cd42c181990a1a4f2c87282070042048411841998b060fac1b68cc10286154c1eb8733122e0664004839f001a08e2187c2b514690c1e0a481390c1d0af60a18259091209941f5836d061a0e5408c82bf0a2253f40c782bd05821c320d5c0130072041c2ef83350b063fac28690e504f606ac115822f04ca028c2ff427b87d60b6c078425d822617fc090c353061d044e05180f3061d00e608385df06da00e400681210ece14a43e3811104ba160c2a997110b06044c99f830682231d9c088425d9a46005c3b68c0d0e96361a090c3350bbe00e42c1827b020e003412e83711a46005c12c8265061a1544220873f2f0a04846c0427b84ca050c2a9852d088505ce00b82a48073177c01c8107001a348c0b980170b66137a0b9c25923a608b414280092cbe063c0a881728357160c528816708b62a9413d81ab0c5e0fdc37582cb0b921e2219ac5df020e003440e8366840b18b403e41ff831e081438941738ece0db413291d304725bdc0ee8335006610e42c04039820e00342ef8017103a05cc01c81fe82e72074691873f02e60c4c20c9653219a23b446d917f1152228c21584ed03b234aa0b9c81d082100e62ef810707d60034691881d02e6005c1af83fb06261064866873f11da236c8bf88b5114610acb26960f0b92121c4a58038885734ccbc78d4287f7177c006810706cf005c208435f8bbe003408380170b0610420b9c01702e509ae11682b5056228d4132836d04b209ac2a3415782ae07321a5c5530b4e143415f433dad0e028a194c50d23d213ba18fc7d102320c2e36e839c827707dc0e6883b02760e74398835f0dad0b5651a85a1032906d61b691d3045a06d414281330a6a04641f19592859f0fe421f42c38b7a063a083c5df04ca004c15081070a3a1b5c398883a820f004c2ef83e30542096408342a185620ad4386426b88fe16a4a2f42498e6e022cb8641ff90360b0a0fbc02b08ca20420e6c41f059200ca0dac26506da474c11682390502107c0ee41739fd63032083d1e1073902be1ce808bab265bdc2e040618a3a022c20f80610065004e0558013015e160c083852902e5060e01586572819041e08380af04ba004c12c8265061a02bc2c18173870e154a0abc2392e1a5e82089c139029200cc97483fa820f177c00983eb015e160c00b836d0e7e09941f18143251209643e385590aa6110421887330e6e14bc21591c90852022c06289a50db6041c11c8613073e00240cc89170c5e13dc0898a0d141e0c2c9dc41138b064a244d291c6820f160c2a99289134a1ccc28f873f0f1a172408389a912561c044fc41078b064a244d284e4802702ac1f1801280b34a04af9929e8027004c0068d230bbe005c05780590e7e044c13588bd1196))) (q (ReplayFast.packedGroup 6 0xba404480bb140a01cc0a540ab835606dcba689b300ae05fc009801506ae532c8b981b3015604e419f8150815726cc11a876101ba30343a680ab140a2c820bfc0f304da02a4295852f038a14b402b82350366004c1a880bb00e605fc502814ba992241a02bc1b7091a06e440d94cb035606dcba68013002a0d5c0d982db13661d8405581cd0296074c19f8fb31ce23d44827877d039e206402b41cd835603cc0db974d002a1d8404181b305b626cc28f836d0e7e03741d180090e2e002c2e488ed181a47d43a681e9152e16ba0dcc1b7091a0f7c0d980f30a5a14bc1a880bb0bf500f68958fcf220241ac85e8f71007a0bbc10e41b7802a1d841b68013036e216a0d9c5a707d200340d596af036603cc0d596af002a0b6c0dc85a50a5e145c29e41b9802a06acb5782db0b4a145c27041b7a4420e8a0dac00d01e600543b0825f06da004c1d181ed0525057e05f860b06aa032422340f381e60032080c6c30e1902fe05f837a81e700541b687610e7a004c99c864b01e65a7c42d40f3839a00541b687610e7a057c2a9917307d24ce400986650cce09b40da803503b206e420181d106aa03cc08084d3036e037415241d1846a1c4c4a0806303a227220ecca3d078a2e4a0e6c15f002a0db43b0873d0c964ce40098553039a5a7c3c741cd8c8e005416d89b30ec2020c1f480130cca06d440d81b90806258424a851707c2035a0dcc3572cba3bac86e912b054a0a741c841b580260a520d9c0f50b49057e00a836d0ec21cf4333815e83570fa41f180150ec20db48c783a2834b166c2aa4125824a29245d5858d176d068e36181092291068624c80d682732e5c5cf8bc7175e2edc0d081390e861de49f04133826604fc01941a1975e2eac2e58bb6812b02549e4419b83fa46e20c1d1c30fa905f66868cfb0b0a33fa0b3c0451d75055e163848702d105560a1926b0d664efc322836f072d054628a85371cde23b48fa8ce91ace35cc59691ed1ab1052e1ab8b5b178a2df45768391175e0b2c0d0904282931b14261413b88925e1207ad1dd01e9049609285970b1628fa092cba50b1e2902059c013016504460928ec70cd2134a00ac13b002a044209dc0132d1504e60f98bb7175616145cf41259d8e1c2a08cd5db095104461d78cb881d70c345e740df8536149a059d61b24d502c624f90c880af2bc4b6a8b1a80a31c4459b936709a6014c28e404984be09b4058403b88ba1cf2009c05706da131c1f1801280470f34267401387d600ec02b83e906da0144009802304ce0964132815103ee0812011c20b00ae004c028804907d200ec0da826a80270e1c059805100760124105805707d20db4009830504ce096413285d704ba3fac01180df035e09e42d081d481bf23b48bf81b1150e4b3c27b82be80470c142eb825d11da20ac8bf82a1046a168c1d88023035e09e41ce819b03721f3c38685ef00fa0b0427b95252a4d008e0f281d303d61bac01140b3870e014401d80490416015c1b683e90026099c12c8265080e07dc0e680b302760ac415a800905a902ce2d283290c2e08d42d2881b0c1206c47e690bb02f22a52028c05101be02cc0a481390076015c3b3826707d20db41838577005206aa059c0df029204e401d80510416015c3b3826700920db400983ff01664f2c5128a171362284c4fe8a090ea20fdc3a0812481bf01443e3820b00ae1d9c1b6801302aa4f3ca378259045a05f40a5823508d60ac40438239126a0b7415b4051870e0144024803b0ba6110406f85f50416015c009803b04ce012418282bd01de06cc50940df80ae0124150803b06da0e8c399834a80a3082c02b83e90076082401d82670092082c02b836d07d2174c12c826501be03ac24f81a50daa01446f040df8416015c12c82650b5600ec2e9844104ce0fa41b68013060a037c08881cd01de471c50941118232070c1018273063d037e105805704b209942d5855300760fa4024836d02ae169c18f805185620c3a024c20b00ae0fa41b68013060a01240c280df0ece0b5c088805104ce236447688a122fe16d4001816682230124105805707d20db406f876705ae004c0c2830504ce000c35e9105281a11741b840df870e0124105801304ce04442eb8185060a236447688a122fe07642da816701be0794bd541678ad6158a088c0490416099c00981850076174c22083808093082c02b83e900921d9c08883fb0e6e0a141b6876707421054106847f23b5012601d820b07d2004c0d1824304ce0124099813f0bc65e8416483948093175c08d83050092060c46c88ed02ce180c438917f0a82374437294fb0a01090e01d805707d2082609c814904b2055a0d1c05707d200ec0d1805704ca0db410487370e62178c4ac84b08413015c01d836d07d25e841fd82c9063e0e52102c1dd00660734af0843300d507fe4f889ed0abe07c20eccd1d1a2a53bc692418396a636ac56f82150a91059e10481830d3a34746e68e0f02ce324456c41d3969e34847098dd319222b6a01dc3eb07c600ea059c52b277e15bc18d403b8076082c05981558c2a015a059c20b002602cc0aa82670212175c0ec80b303a604cc01d826504b201820e9c013041600ec059815504ce175c08483050872074c0ecc305040e35f20e9c05704b209941b6854508460fe408c81d30e625c34121883a83a7015c2a282650846) (q (ReplayFast.packedGroup 6 0x167c18680eb046e154409a8441085210cc33188a31142036c09c80ad0372236209cc7410cb212fc13588da81b71d84229837301b604e2069c00703b1029620a96f701a6029214ec2a1053a0a1441d40dd8786037205fc3e9017d0afe3a4874d07862eb205fc0bf2cdd03a632c86c6817f001c05f40cb85121d9c2ce839d2dc2461c2bd80cb0be603a413b4279877608a20fdc59b032e245c07b40bf87da07ea030c761080609e441d844705d61e3403080be83f7004c0fd9298857b005c3b642b7821a040c47087412a3a06da15ac26b1179040e1dd953a813b0a2413c83df028a0f3406b8347013a040a158c01305210a961dd929d2a7507ee00981fb0523005c086968483f7004c0fd876505120644127816f0b3e078413d80c5018e03241f2841508fa004434c427b8b3e0784139c2890eca20ec07e416f802e0ef41f283bb02dd087629588cf102a120c1a641918512004c00b8659043a052c2cf8273018a031c1f280cd082a0642139c26104ae0a243b2883b0026005c32c80fd061a1544ae98441097e09ca10ec013002e562c0fb843a83f7196435e821d0462087432c86bd002606d400b83bd07761dcc470887f03f60a4415a827a85230f94152427b8026005c160918d188e09ec1f2829083f7005c009877311c221fc1a7876108060f940fd82a5a77e25f4490898112de47b44bf42a1861a0a741bb81350ed200da14ed49700650a4612b8483031e0e7426a965e84f7079c228849d05fe13420fdc7110f1e1e3410681fa84f310341ce421d8cb21af41a78013002e095c13081d90b3e0f9425f82790776087213cc59f0b560bf45e78551026a5acc066846883b3005c0a5c3bd2d09041e37287752f26106c0a540f58026005c08381d90eea0eec07a41d98ae6471c31d83bb03b109ce8e3826b8eea1de45f9409f813e54da133c275048e4cd2132c24704e9097646c8b0f0ae5095606a849904a90966a4b86d705c200ca127c6590019090e094838284631434ad88c80843f4cfcb6b421dab16311a108d539173906ae39b81aa80eb0f1403a420b8eea0a42104c2812975041e1dd8c5918a631543ba86e5020e052a102c72908e103d6633821101e907fe04187610f1a216c2fb82fa83fb0f141ae41eda3a607b4195822c83f314fc45641f78ec20a2412941f38c9a111207ac44901e9074e3b681d301ea12ea0b7c76d2a7630dc0b788e083df03ec28c41ed8046093a0e9c65903a507ae295856e83d300bc20b410fa402043a0f3c6530a850786296821e804f009c41a41db8eca28020eccc53089231820e9c44909750746b1994c4839f4efc2958444839b10a41ed41c1881607820bfc3bd181904e60bf84010e7e236c45d83bb188e312409c8c3883731dd43bb8d8c836f0c5c60641519dba054207ac73f01ea23843b9871b27f503d643780f4836b1d343a583f2836716740ca41ab83f21b520cdc63f0a09025e2948455012d064660d855082ff5d9c94492b3085e0f3a0afc4550aa105566ba858b1ab504de2958137072d05469e785290b32076c04b4047832a5d5c0238cd2829b1674073414b8e7e1d249d741498ef62dfa09ccc3f27ee311209bc9370a0504361dd84dc820f106c0f340f5832222f2079c239096903be146898c81bb008c0098ba10b0e2eb2061c3c300260b4a055c0230026292a04acd9501222fe2044d1b7026d01d61e18a4280e70cfc1c8402387d60f8c011402b80265aea011c3e9001a00541b681b7004600ac116918f2e9a4b7c3e393390a3e14c4004840f1366245c0cb818f0b06046c3c189ba80570fa4006802b0012463c00a81b7051a1d840118089012a0b6c1b6933904da0ff4b57851f01de244c48b8075023601ca04ac01302a902261c3802b0012005401187610f1a06540c78629033501ce2af81ff0f0630343a689e680af10f4209402387c6008c0db801500ae00343b0836d0c8a1304136814c80af003402b8015036e008c1b68013267214c429a81c5081e4b7c06280bb0462021c4fd85a9140a241c1e0891c80c70b2c04a405787d2008c294801506da5034009824b00ae09c413e961c80af008c294801506da5034333855680470e1c011403dad3e0e82015c0150ec213c2013c0132679008e1f183e900ae06cc0798737035600543b0836d0026008c20186d704f606dca0893e900e63a64206828d02be13d41cb88cf12161ad4138954b00961342011c00d01e6015c011803d004606ac079873700ae1b5c07a8013002a09b414a89fb046a06cc013802f022e041c5468a2d140a028c03180c3017e12bc015861b002e2a52015c6690995009e0d580f30e6e015c01386d701ea0054136876106da14ec01c83f50382134402b4027804608d40098357036600ac8b980270d7e2f0474090bd225624e48b982a5067d009e011805701e6009c01ed19305d1009e079873700ae09b4011802b22e600540d981ab0ec2009c08b803d014602fc3c6403d802600541ab81ef046a2814009837f27da19a4083803d002e28da013c02700260522015c0570366156422b800c804703cc0d98057002a0b6c04187170bee06ac39b81b50dae051474c800d01ea008c013c027005614ea011c3cd00460df431b405787d2015a039d411021a55e202bc00d036e004c02b84350d6a0b3202bc05702fe45cc11a81b301e6004ca65826d0156) (ReplayFast.packedGroup 6 0xc2c01b406d81e205d4008800501ea3b740098115028205dc045823b00da0eb4228849b104a1342045c7410026530c46d88a3026a050408d852b035e0a040c492b3031602741ce869b2eea022a0c4c441033104560788011000a03d43a0865924d611040c4873128a6530c103406d8026567c11d8033075a0a041c2806d2d861f4c08a41898a5609f424483a9072e0e8c14082850066195cacf82a082eb03c4008800501ea004c0ba818902361964302800301390626008800501e205d407a8edd0e82196430281b10006471c46d8441114615642c1931f169a2bf470f417581ea05d40bb811b0026196400194c3013905de120945282eb14ac32c85570882000c0b7d1c702b31dd46c9414780260fba078c24f01e104f66cb8d9b19e22cc48f68d98827301a44568479090502763a088db11464c7c04e8c8c81e30014008813901e2051c01a81591dba04f20accedd0a56046c3a0865911e61fc444c81550d3635cc0ac92b30b0613645964159826a050499f81cd075a5b9a0aac57f1b09051e09a81410d72067a078c011000a004c07a80f1027a011e03485290b3606940f48046827b1d0430288ed22fe236c4008d731ab2364c69c8b2d17de1e1c048841b05ed03c632c80f0827300140088139027a051a0a5c609036214dc8b041478cb2000c0a080131dba09d46d7828111fe0e746ac8d73257e364a09ec1350282046c32c80130e820474239813d0c0a06c413a83751336308434d83f10ae6027438e9287192d04f629581cf2ba60fba09cc515000a004432c80130e82087ca6581a524d618240d8860511b6228c09080030d7a198c8b08f75263e12e46d04121a30e155a08ec59b04ed040e64b8c8318de11d461a40f58512004c5b283ee80db14ac281400587da093c002801101ea35cc09e920100da06c43028d67027a1a6c3a088db1c0623b4451889523ea56ec1108487018615642c187b08187004c32c8441115e5b5c4cd82470db60662036c0130e82196493583e70352030c22088af060a1d94036820681eb0044009813d0e82196407a860511b623b445195bb00220f9c32c8013020648048c38d850c76312c6748d9303ca0bd2081c13d043e155a002c659001a0012059cbff1822301408e8bde800b0f9c08181210272004c09e84890cb20014059812f29da324a059cd0709c50016072812f04aa04f42ac852f0e6e4804304801329da134c0a38511000a071c36b838d016611ba002c223000a460c10741478bca153a072c52f0e761ccc07241399a0e04f42718556825f0a043e8410f821e1cf2096ce43087e3482090c13d00220f9c18284e324d5043e32a829c8207093c08141078242471a081c0110026196407a86050ae6471c31d8441021e461c6c240f5827a03c610f926a804314dc94b40118042006401480110cb209c401080131261030e586826481670624244839d02b20a14140827d006e472406b409d8e820972046c2bd0155008601080c325320086008809d0042004c11680170cb2023498840a5820e311204ed66f00221964010801700d209d4046d6850b0608f2034c375041100b61f1850d07d6004c2cf80690536014407840218042004c016808d07860c42046c02100260f0c0438023002e30343b6877b07c62dfa016c021010e008c00b83e3028600b4034809c805b00840a180870046005cb4281550eea0232010c2912cde00b405980a500220084069c59f0a1a0cb48728cbd045e04540bb828b07dd008601081b5002e0ef43b988e1002202cc3a083450882034c15a80db85b20fba069c3bd004206d40528011002e1964935814104ea4634123829f0875008601680b3014a005c3a0876505121ae4097883b0042034c2c18103056a2382016d66f014a036c2cf832d0502037401640cd8b3e0cb414083750bb500b6052859f065a091c12581e1005a0eec62480f5025a11042a680cd0ec21212096c6590aa2306c1f88c45250208a2066c011019903d600886590ab2110400680cd8dae0eec6248ab50676033206ec59f065a0a041ba898c81b703741de801701b5037605980a50eca0a2441d80d3077a005c1dd80dd181a1d34bbe40dd84d65da40ba40d38a56087406995d3102a120a069c52b043a09f41b984ea8167005c059408981123a7a059c04d0295029600b80a50166004c32c968501ba1dd41e18393238d02fe35c96748167029400b8659021a074c11f40a580221964052859f0166004c0a1961b0ab102ce00880a50b3e196410f85510ab214b424182450fa1029600880170cb20764011808707c6050c059809d9a0e0236606960d238d021e0118013057d00461f4801080cb1d941d483a080431d940104041808243e407d84d280b301940524011802252f2010c31d0d220a341964011acde016414480bf02da0fb4043805905121d9400b8659011a0044010809d04a60ada008c08d051202fc127827b1336031406383e5082a0042046c1910561021e127816e80b3001cb3780bf16920fb4b37865900b2034c043808d1022133c22084f7061209e40a383a681a7016400b80d3021a036e127810311c2227c18494ef074d034e13080d30b3e078412b8236819b0c241d384fd2ad204b2056c7d10aa10166069865904ae098406d859f015a03342a887330e760c2413c8059074d036e32c800d01e902b606980170e82)))) (q (q (ReplayFast.packedGroup 6 0x55b42c181f4819b1d0463b40c39b0a18ec3a0803525f102fe14486b902d902be35c902e811f1d9414480be80d700140354027804e001404740a18a42560c0f8408f802219646c78003011e001c05040ad8eea1b949dc40a18e821964006809f806a36145f781051b25009e1448027002202741ce94bb2dc2461c1b080071b1e0fc43b280130e821964b93800d006a312c6b98ce917de5a1c19d883d1e52086c6c58b2d03ce09540f9851b013d02760028011011f1d0432c8feb001a35cc6ac8d9300e31d4c2e8877529fe5742035c0111a9101863a083d480631dd43728302804f196400280110212117c28a85371cf21d0401880270b060f546a440318d7a000c8a140278a2a117c13b81091fd614dc8a040259a6611246a14005800a167c0098027009a0094196825701a5009600280270022013407c859f0cb207e401883e5069e12fc0358025050a023c14b82bb0e1900961a78659004a095c162806f00c203aa035c50b0e21009632c802500c201aa012c6b907ca03e4182834f04ae0984075811b004900c6002859f00e20a04018852d061a120c0378194806300c4002408f8c265d1406b40718cb2167c00987d1043e1542018c59f00621542030c1f901f201342cf8071030e18c431b839d041a142c0508612806319640304027800a009c018859f04ae0cb2018c031000a1d842cf878d0bee020c0478285015d023e002859f00621d843c685f70cb2009c035809901060d1c04786bd058902660c381ef0c6d023e0028027006201ac0a080110ec2167ca1080830f1a17dc1a381452ed2035c2b38071205e1a6c12b830d09c61542035cbcf0a5e01aa018c011000a009c04c859f0e8219641f680030d7a023c0a0813500620c3404e8551088210a405680f1050a167c25f8491037617b4057c5b901ad02b62cf8659058a01c41ce80a10c0a471a050c4bf092217b4155403180624cfcacb80c2813b19640018741061a1544220842901e212fc24881bb0bda0d1a047c59f0e824fd42ac86050882023a04cc59f0cb21d94144831d107601ac0a080af060a461c2a882b908825bc434d91c680d72f3c29680fc804f00140088027019a196406e859f065a0a04035811b0026000c35e8099058a01c4056839d0fa21104050860501390286bcc81770556041a04cc59f065a0a0432c80dd0d7a092c001806900d60cbc2b6809903a20e941ad8c1b01aa5ae42a88613030a11048b694af0a0d026619786590006167c0bb92b3030a1104a578d8e804f19640068011000a009c00986590b3e000c04c860502a9026610f92b2804f01ac0a087650cb2461c013406d885e1b52035c59f0ab203945e740618026087a012c0130131001632c800d004a01b4035806101423b7409a8141000a004408181b129861d04090410387ca095c0d740c38282120c1d481628143525c0504061804a0014087806d00d60044030824f1dba00441f287410026530c476917f11b2208c09a811b02060474295971d090e362cadb85610ba901861a7813502820284018852d01861d843c78379073208640fd806081873b74061410f8cb200340088005004a01b4035810f0cb2145400186bd030a14dc8b2410f81423b7432c800d01870f940f5811c814304d407e406b80da050409a847300d61ae44cd406b800a00940368141026a11cc05781390cb201ac00680a0815f1d941b9825707650286008874105121d948c380a11b1606c423d8d58814304dc06880ae80d704e4144806a80db093c01281150912030c036926b0aae324c29780a1025e00ca036c06d0186009407a810e824336146c588ed22fe579c6c9410f88820044a61833481870454244802500da03d4023834f000a0044087845907520f9406186090362095c019830d053a00dc04581c30736080c84440c38a56030ca294115804a01b407a8047000a004408a81212986051a08ac02500da03d4023800500220454090d26b07ca047630287411ab2364c5968d67071e33a208ac6592e2a4cfc130841f08521b5207ac34f0d721c32036c02500da03d4087c4890aae14bc07e40f58022009403683e5060a196424482730006138a061c731021d01b6012806d008e004428a865900061af4061844124d6052a078c605011d030e3a083e5060a023ebc28d8480db00443a0806d0c0a236c451808f0242196422085b0811f1d94144811d04a501b60088289023a1d0432c926b088201aca6188db114616c2035c76504a5009632c800d01e2001400980110e8203d476e817500da1824302808f0236050408a88db11460624012806b0882471c34d80c2831318143a088ed22fe236441181b102060e0c2b087211a4e17542524115811e04d40a080f10482096408a4099858a1a6c04e408f802205d4078800501ea3b7403681b10c0a18240098741013223b4479917f11322a1c0478025028e1564265858320c1051e3a080b391b6228c0c4408f8e821814479889911da45fc46d8801114612240d8812d01664db422085591926160c047862108420bda04cc01102ea03c400280f51dba01b40d8860500261d0432c81150132062c28f87330e6e0a0c0a3826706a6144424387130d3608842b9863b1c1d062e0098557115e004c32c96d7048e1b5a04cc45904fa1ccc39b8283028e144404c84d2828f1b5c16f81a10da9045600281468117) (q (ReplayFast.packedGroup 6 0x7404e83a2816b29d41d1403b8022000c06e80630cb21afc03f80b50ece0db403983571ce6033439b803a816b000c06e802300222f243ba80b481c30f04554409d85260c8c08040798d7e01cc1ab80ea80c7018c1c380dc80c70374011800300220f8c1f4805b013a01e4031958b01d1018e5e48bc3178a2df4375806281a72eac0ef8b9e80f3004400180dd07d219641f1800f0046023c03c80610e62033406982710096014c24b85a51036068a066c6bf06ae034c13883c902cd01e606e836d000619641f483e300460334070801d048a01e43618ebb2d6e0e72070c27100a6155c3618733019e0e8a066c6bf06ae0334069c01d01bd03361388053008a155c75d87370791023e18280b4801f03741f4800e809f0f0454c400f809e03740118003001e1a6c04791d307c6027eb5b870c811f03741f5800f01c2023c1f1801101ba008c0018741060a034c04f8e030efa039447f88192daa0aa45db80cd1791023e32c8003009e003c070801f0eca004406e83eb0d36008c1b6874107c61acc182808f01fa18240d880c30096014c02282ad05520a8c4768c931db23afc76591f5027a04641479609096503360668baa81db0f0454a405b80b62d6a070c003001e027632c807e801f037401180030cb2003c00f809d23a608b40158245001204cc1f18102813b0374ac5809d07c6034e3b2801101ba008c00183051c0623fc04480f0813b03741f580110006027401183e32b160c1405a809f1c0615cc47f863b01e238fc19980d2813f2bc46038c1117fe2fe49808bde813b0fac011865907c60c1404e87650d6606c4ac5809e813b0c14701857311fe18ec70f8e3f1bee11d468e400f81ba0fac027809d0ece1bdc06e802306da000c008874101c203b41f18305001e23b42b9803b10561cac29883c115c228dc54182d11581003e5248aed173e048c00740ed8a72562c07a40e987822b6a070c01101ba008c00183e3060a02d42b9863b07822b6205ac57f1785003e1828741149224e44a6894f176e2f245768b5b173e2df41fb83630b26003c3e58c2515fa136c07684490662067496e409d81ba0fac06e80230006004404e80b51b5e23fc1e08ae115962ae423a8a82816b0f8c06e409d92721d045db8bc9024a084c5d5405b87822952027c0dd0006004432c804f013a0fac02d409d807e0fa48e9822d06561d9c1b6802300e60d5c1f196f7231e597c04e828d2be202d40998aba813b1afc0f186d701d5016e0018659007e03741f4804f01ba0e1c0018357002201cc32c82350ece0374011836d0e820e241f1830505360384336803b238e36bc3be853110320714074908b1f6a414449c89cb02f2016c0e5809c81c30d5c03986bf01c1013e0018659007e03741f580dd07d2013a070c23501c2422c30685ac81eb2b6c1e08bc4809f03741c380110cb2000c039835701ea013c06e802306da0f8c07c80fd008a2634081c28f2de503f6988898c81f3037425a80f481e304b4360404f8eca000c32c801101ba0db4011823507460024988828f0096013c1f180f12b2606045658a3704363e3a07ac65900060d5c008807301ba008c3a086bf1ce623b42b9917f0c76387c71f8df708ea0f8c67440f18eca109406e40eb830a44ba072cd0d02fa33fc0388d2681c308d420e908a81bb004462583b7000600445c940d38eea1d042b981ad2315033623a8b7c81870c143a08aed16fa2f245d5838f175d02fe5a781291ba502be6e681291699027e0448d21169e384c3a082050ae502764658809066e4df438382f701c2202c3de8233055d023e3b2974d231e59d2007d3a50e52003a035c7510ea62ea2030c36d049901763ba8148804b471c2b9863b0049016e6038a55042e2bc202ac7530831001e14486b900aa02dca08840308ee12f438780fb015d001652a83b917a1000e0099299000600444ec4003849e01ac1f2805b000e0014008800300ba196406182510211017601a81548007016c008865900061d0404f8d8e80b7001c06580050022196402d808f01a6042402e94c30e82236c03088a326da142202ed4c30e82075c6e9405b80d631cc1f880070196001400887410cb23524066809d006a23b48bf80bf1b1e364c6ac87532b4e4b249438d6700b6017205fc6590e8223644388823021257ac094960a813b0fc43a0809d1b2635643a995a72b164a1c6b38d8b00b7172402d409d8cb204240b7406b8cb2003404e80bf069e01ac34d870c80d700440028007013a01ac05f8d49060a1d0432c8d85027608c469c40bf8cb2003403580110e820c146748d931b0a363c1fb963080d7027407a8659001a004400383050512032c3b2874119d2364c6ac8d8f07ee1d4c9d786e100d5027632c800d002600446258011000a001c04e80bf1a920c1406e815d1b2633a46c28d6706ca1d4429140dd860a33a46c98d591b0a07941b2852127c902fe00980bf1895034e35c8c80817f15c46748d9317de362c1fb80be813b196400680130022027462540cd8026312a04ec011060a196404e800302a9009e3728026813b00446c78ce90022001c0658d9305121d945f783f7017e362c326809d0d361a4205fc3650ae90276ad0806b84a6362a013c8c90e05001e127809d000e009c04e80bf00d601a400980110e8219646c2863b006a312c6c987510efa23644138871019a) (ReplayFast.packedGroup 6 0x1d840ff86470b8e026c28793a924260ea401c873d022e04c2006c0db000b0044003807d1b1e36146ac952f298e2fbc002800d006a364c37293af07ee006a006c0351b2635245968d390efa1b949d787f3083a1f8a002cbef298e54bc0028d931a921b9429080551ace02c41f38d8b0c7e00d467484f90019006e1f38ce8800b531c01a8d931a922cb437285210392129438285830c2100064d68005158e053c1738000802301f400380110d7609a412d84ad046e4a62008cc4b00fa31d43a2800700fa00443b092990b3e0134085801b0f1a17246c78d851a72356401a8bef165a359c3be80910a4a0c5440c903f0442055c6c54011800e01f494c859f003601346c987450eea2cb45f78d8f1a720cec2ee40018122532c000400d99d20d646c54007ad2a001c2278010800f004400b80290042100c01b8857016e001c23b80d7001a261c01a9299074e03fc07d874b182e065a010c011006e00840178029074e1d2c184929905e607040b2806d006a156c00b873f071222f460688cb0b0659c4249801b01ce333c8579201008e050404b892d0956145411f80a90b9212f404084fb050e0f1c06c92030dce1ba492d403780521d840108c6b002206d400b803502fd00a60088021005200dc02f8057002e4a641d380590e9659c40db4037804200a40088037002e029c1de801d187a313457b881d0ba228c201bc3bb002100a600883bb189a00a40108011077600bc05283088053004400b873f006a0ef41524021802200660018466802335cc00c8021002201f402b8bef1896362c179874505e233a2008c021003201f402b805f1896364c6c28d8b0e8a4a643a886eb00b2129400885cf1acd0086625801900062fbc6be9299004201e46c5802905b233a2014c74506ca536c7944021800635f46ac8745014e364c0388583006e3faa00ccc4b003201f43a28bef1b1e00bc6c2803b05e633a419d80211b161b7c0cd40219b1e00d419283d90052008201dcd931b1e2fbc01a801900fa1d146c286e50ea200ec6c5807f19d20dcc11290d680ff18fc37287450a0900ee19286471b2636143a88d8f0dca129405685cf0a6e514c6b3401998961d14047807f17de363c01a929906761df400c88191b0a5da40fb848f19d100666c78bef006a274c4eb8d590e8a00647f58d4903e20224094960b19d100663b08019053233a200ccbef0e8a00d46c788db117623b46ac875706760d941ac8d8b0076006429b8d67252e1c14292815a811f003403f40898a4216143ab833b0ef629cc05081f1274a232c095811f02c213ec0a9866f0e0901fe03e8d931b1e312c3a2807f18ea361203fc0311ab101f60018d7c80f31d843c796af0f1a432420684052e4e13cc2db860a80db01a417981c105c65aba02fc6bb00bd015e35d8320803b1d9435a82ed0eca1fec35a83d300a65b3200cc52b0ec2191c8e18397017214cc1bb83a900da0b3a008c0790d76096c298876700320dccb70828300220a14324801d056617140de827e803b0d040b8401980f200743a288ed11b245fc411801904b6029c3b3826900ae01f41b08b550486376a03ec6bb04b614c43b38057087a00cc1b0866b085a0e0c8ed80af27b202fa03cc6bb04b6191c1ec87db04d2102422685be80cb0dc4718863f0dd6118201bc6bb04b609a42568033061a120c0ea803680c71d44919405982d63b7201dc45704b609a40d39497090500be35b805e8053171c13f40258eca1adc322828906321a5200ec3050c0a530c1b986472815006e0f083dd2ec1006600d802f0a6a016422540118cd6014c0ee400f8c9a018a001c65900060374007802900325102007c0dd001e00740f680dd07d2009400e800f01ba000c00880790cb200ec01194c30e820e1c032961b2eaa042421b81270c7a1422032c38707c600b4286801f2a96134c020804b044e01f403240798076196401f836a80771d941f18088804b03741f480dd070e03741f580230006004432c807f0076040459b865900060374011800f003a0a6c1f1807f002200ec047807901aa034418283eb003e1d0408092ad18362f3c012971d095202cc24b40258cb200ec012850d283101e603c8100811f091404e407f81ba007400780030022023c01183e3060a19640308733179e02d40258053092e009603f8024816b196406f408f8022000c06e802307c602d432c8bc10d7e0d5c0478ebb008a037a05ac3050cb209141e4809d0c722f042b94079ac121b0c385401d81ba0fac06e83e9016a00743b2800f01ba0db400180110e82196406183e32be2016c358829b01a60b5c03c80e90096014c07285310bd6076c2c040e986da29d44c6407994922bb45e28b9f16fa01e410a812305965b4ca7a8f8c81a703741f1864d2d32018c3e840c386da109a05ac0dd07d603741f4801101ba008c05a94c3003a1d94007836d0006196406183e3019a03a4070829b003e0e8c03d828f2622012c072824901a6134c24b919b2c8d039607080e91926034eb02804e819b29240698aec81870044001801d0eca0374011865907c61acc07680c2816b03741f480dd06da00743b2864d07460f8c031d18f0dad007600180dd00c61d9c1b68659003a0fa400f81830fa2488486b407994922bb45d78b7d173e085409182f880772f0403c401d81ba0db403187670cb2000c1f4803b016a))) (q (ReplayFast.packedGroup 6 0x8c009933908d6038c1a4883b0742045c1f583e300125a1cb2f96f70206028c0c085a50c6245cc50281fd146d000e003800106da002c07780030002004c00d813307d2007a005c00700020db44c680030002004c00383e30046006c00481030969001600083870002008c000836d000e263400280070eca00041b683e30012040c1d0400580220014003800106da19143b283a3051e1cf4136825f061a0f8c2d283a12cbe5bdc3184005800200441b680070c8a1d9439e82e90c1209b412f830d22e6168c1d1800907c60fac1f483890072003c26183a1022e002cb438aad000a459c01383d0801f09b41f183eb0c8a0fa43b28669001e005c1fa80210995005e1b6873d05d209b41f183eb07d2324c19e83a0802300041f48001001a0044003836d131a04fc009931080230004011800106da001c4c68001001a004400983e907c6001c53a8009231e012c081801307d20a6c1f583e3002e089c0df8003004a082c1ab86c7007e16540148410802f000c00983e9004a0f8c1058019002e0b940184019805e2ef2008c001001a004c1f4836d07c6001c3b28003004a082c1ab80fd0096014c02285590aae160c39b86c7007e1a44081918f0b2a00c4208400d80060004009801a800f00041f58007070e0002003c001003200cc000800d0046004400c8007005a097c136801307d20f8c00e83c30002003401180110032001c016825f04da004c1f483e30b06007400b805d00610076a65801d172600d45f78743060a34e401b8b2c806b376c1828b391b2a5a245fc80950666177472a96b71ca500b613683e9005a19a4640402d8226125a003c0110032160c006800104be09b400e83e907c6008c00986c5000e5be401a4007801a000400986c50046160c12f826d07d20f8c04284c3000e1ccc398802d006b00d400b8d23006100d6362835700e65974075402d81620f24045401980220004006826d04be0fa40168343003200d401cc00110360234000801307c6008c02d8305019a03840278743078228dc01bc3330bb900d665e90e52c22044200cc3e900260d5c1f1881b052a1b1401a801701564ffc00c8fcf1dd6237c0bd917f148a291cb2d8a3a806b1b1440d835700e65974895402d8b4a160c000800d04da097c1f1802307d2004c0d386670cd200b4067809f073900b614a8357005a3aec02183c90756348c0c08173152900b602e8173172500460088001005a00ce009826e802300040068023005a00442d04031810e3032008c26d04be0f8c009830d002100b6000800d0092004c2d1829500161332013c2ad1dd100860338514801b00041f480030002004c0128021001a008c1f18027005a0f0c14d820b0bae2d2c7168e37066617740328d9d0a1a0142016c20b174e2efc5de8b9d00d6005c2644021801a0004011802100260f8c0a183e9004e00b4b0d9754804f000c0128027078600be5a58e371be6104470e83330f0e086ca234027974e2ecc5758bbf177a2de45dc85d10436162c1fb8062801b00041f4800c803344ac1538eea801b00040098bc100460084001800d004a006408d813f005e4c44030839d07861d1c1f88e2d1c6e009c71940198026000c011802107c60064018826f003e000c1ab86bf0b06552c0198ebb008243e41ce80c1058500ce1058bc1177e2ef40358c0c8063000c01183e304160064009829b004a0d5c35f8bc100424e6c98892210012012c2ca8227082206fc014c087182e0c4c04940198bae008c009802907860062017cba7177e08445de402596b20f0c605400d80020db4010814300260a6c1f183570d7e008c001800d179e5d54399807b00a60e7cb4380771d762e2a006c0010042050c1f1801306ae1afc0118003004a1ccc2a9855700a629d40148ebb031a0032014cba716b22ecc5df8bbd17722eec2e88696804b000400980608043004c001801b80ea2ef41e08ad2803338747168e371be600c4719401180220032000c0012d29004626a829306d1001e1d48006801b063c1e580092d0e0e72003c033007a20ea000c00104c6000c4c44001800e4a64012859d09024a6401280070b3a000400180cb001a4b7c0f48011014e119a008c0690b3a00440fa400d800e009494c859d001a006c0039299004a167403481f501960082008c14d0021003600380252532032c2ce81e9001a0062012d69500324a64000800704d2096c00e810d002e0eec01a84b6803b167c11b830d02bd006600c800180025a52002c04b0145000603e8005005e001400392df00fa007435d825b000a001c0538151190200042ce8021829a07a4008401d800e01f4002929900d216740a681e9001a004400dc22b032e064c1938098802303dc2ce94cf036601bc019848b085a0b04335400d80d203dc2ce800d032a065c11594ce801b01bc01982c10109001603e8007000a004400e800c80231d8404189610806035c23b8513130d003603e80050022001c2628c4b014e54bc6a48bef003600346c98d851b1610749c9401b814e1aeca978647251e05a416381591a7202f4596400daa5e2fbc69c8b2d1b161f8c3f89552800b01f40128c4b1b1e001494c8011000e01f4a97800d00360f9c6c2803511da22d45f7876119d20d646c581ff018206acb9796ae8037361400d83e705b6159c5828d5919d2362c3ab836527d5006e11582db07ce) (q (ReplayFast.packedGroup 2 0x5992002c0012861000e00a80018002000c9ce80008007000c01180f28007004c00080c9018e031405d9415073a008c11c4001800a000c0008201000600041b680052be200348e9822d051a04cc1f180230012040a002c00300560002001c0070eca000c322800106da00143fd805304be104c35a833907d2) (ReplayFast.packedGroup 0 0x180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40273 : (runProg 6 (evenMask 217) (s40273,get4 s40273 0) p40273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h64 h75 h82 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s40273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7259 u75 75),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4648,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,Z5284,Z1590,Z1590⟩,⟨Z2441,Z5818,Z2441,Z2441⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,Z7436,(R u7 (R u1 Z205 1) 7)⟩,⟨Z945,Z4820,Z945,Z945⟩,⟨(R Z1815 u100 100),Z5398,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2635,Z6695,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z370 71),Z3884,Z7683,(R u71 Z370 71)⟩,⟨(R u94 Z1110 94),Z4946,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2053 u36 36),Z5560,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6896,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4288,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1291 28),(R (R Z5127 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2241 u75 75),(R (R Z5698 u36 36) u100 100),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3231,Z7056,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3551,(R Z7284 u75 75),(R u65 Z25 65)⟩,⟨Z780,(R Z4721 u124 124),Z780,Z780⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5321,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5846,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z3778,Z7464,Z292⟩,⟨(R u28 Z978 28),Z4862,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1909,Z5426,Z1909,Z1909⟩,⟨Z2670,Z6744,Z2670,Z2670⟩⟩,⟨⟨Z452,Z4060,Z7721,Z452⟩,⟨(R u71 Z1158 71),(R (R Z4993 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5582 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z6926,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,Z4380,Z609,Z609⟩,⟨(R (R Z1390 u75 75) u92 92),Z5156,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5745 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3323,Z7105,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7328,(R u65 Z62 65)⟩,⟨(R u1 Z827 1),Z4761,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R (R Z5356 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u57 Z2521 57),(R Z5869 u124 124),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3821,Z7572,(R u71 Z321 71)⟩,⟨(R u82 Z1012 82),(R Z4881 u124 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5471 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2715 u100 100),Z6816,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z481,Z4148,Z7808,Z481⟩,⟨Z1201,(R Z5034 u124 124),Z1201,Z1201⟩,⟨Z2151,(R (R Z5666 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6971,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z647,(R (R Z4488 u36 36) u100 100),Z647,Z647⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5184,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5774,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3378,Z7148,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,Z7385,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z902 82),Z4791,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1760 u100 100),Z5377,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u18 18) u54 54),Z6427,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩⟩,⟨⟨(R u7 Z338 7),Z3859,Z7635,(R u7 Z338 7)⟩,⟨Z1067,(R Z4903 u124 124),Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R (R Z5526 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2827,Z6871,Z2827,Z2827⟩⟩,⟨⟨Z518,Z4240,Z7846,Z518⟩,⟨Z1235,(R (R Z5076 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2196,(R (R Z5682 u36 36) u100 100),Z2196,Z2196⟩,⟨(R u121 Z3057 121),Z7022,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u94 Z684 94),Z4540,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),(R (R Z5247 u36 36) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,(R Z5794 u124 124),Z2420,Z2420⟩,⟨Z3441,(R Z7197 u75 75),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3509,(R Z7265 u75 75),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R Z4668 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z5298,Z1595,Z1595⟩,⟨Z2448,Z5823,Z2448,Z2448⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3752,Z7441,(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,(R (R Z4840 u36 36) u100 100),Z952,Z952⟩,⟨Z1879,(R Z5406 u124 124),Z1879,Z1879⟩,⟨Z2649,Z6718,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3984,Z7701,(R u1 Z392 1)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z4951,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z2059,Z5566,Z2059,Z2059⟩,⟨Z2923,(R Z6900 u119 119),Z2923,Z2923⟩⟩,⟨⟨Z585,Z4300,Z585,Z585⟩,⟨Z1341,(R (R Z5131 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2246,(R (R Z5702 u36 36) u100 100),Z2246,Z2246⟩,⟨(R Z3235 u64 64),Z7064,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7289 u75 75) u119 119),(R u65 Z29 65)⟩,⟨Z795,Z4735,Z795,Z795⟩,⟨(R u1 Z1666 1),Z5326,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z5853,Z2487,Z2487⟩⟩,⟨⟨Z298,Z3784,Z7470,Z298⟩,⟨(R u28 Z988 28),(R Z4866 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1920,(R (R Z5444 u36 36) u100 100),Z1920,Z1920⟩,⟨Z2677,(R Z6758 u75 75),Z2677,Z2677⟩⟩,⟨⟨Z459,Z4092,Z7727,Z459⟩,⟨(R u71 Z1169 71),(R (R Z4997 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R (R Z5653 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z6937,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4400,Z621,Z621⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5160,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5756,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3335,Z7116,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7337,(R u65 Z66 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4766 u124 124),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1729,(R (R Z5360 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6007,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3826,Z7599,(R u71 Z326 71)⟩,⟨Z1025,Z4886,Z1025,Z1025⟩,⟨Z1963,Z5487,Z1963,Z1963⟩,⟨Z2719,Z6835,Z2719,Z2719⟩⟩,⟨⟨Z486,Z4179,Z7813,Z486⟩,⟨Z1212,Z5044,Z1212,Z1212⟩,⟨(R Z2162 u46 46),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3019 57),Z6984,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,(R (R Z4494 u36 36) u100 100),Z652,Z652⟩,⟨Z1461,(R Z5192 u124 124),Z1461,Z1461⟩,⟨Z2401,Z5779,Z2401,Z2401⟩,⟨Z3385,Z7159,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3694,Z7392,(R Z164 u36 36)⟩,⟨(R u82 Z906 82),Z4795,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1777,Z5382,Z1777,Z1777⟩,⟨(R u82 Z2602 82),Z6479,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u7 Z342 7),Z3866,Z7639,(R u7 Z342 7)⟩,⟨Z1074,Z4914,Z1074,Z1074⟩,⟨(R u7 Z1997 7),(R (R (R Z5530 u36 36) u100 100) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z6878,Z2832,Z2832⟩⟩,⟨⟨Z548,Z4253,(R Z7850 u119 119),Z548⟩,⟨(R u57 Z1253 57),Z5081,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,(R (R Z5686 u36 36) u100 100),Z2212,Z2212⟩,⟨(R Z3069 u124 124),Z7027,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u94 Z695 94),Z4560,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5252 u36 36) u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2427,Z5799,Z2427,Z2427⟩,⟨Z3447,(R Z7227 u75 75),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R (R Z7271 u75 75) u119 119),(R u1 Z16 1)⟩,⟨Z758,(R Z4686 u124 124),Z758,Z758⟩,⟨(R Z1601 u96 96),(R Z5312 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2452,Z5831,Z2452,Z2452⟩⟩,⟨⟨Z267,Z3757,Z7454,Z267⟩,⟨Z964,(R (R Z4844 u36 36) u100 100),Z964,Z964⟩,⟨Z1895,(R Z5413 u124 124),Z1895,Z1895⟩,⟨(R Z2661 u119 119),Z6727,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4008,Z7708,(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R Z4964 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z5573,Z2072,Z2072⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z6910 u75 75),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R Z594 u75 75),Z4310,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u28 Z1349 28),(R (R Z5135 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2254,(R (R Z5706 u36 36) u100 100),Z2254,Z2254⟩,⟨(R (R Z3260 u125 125) u128 128),Z7073,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,Z7298,(R u65 Z33 65)⟩,⟨(R Z805 u96 96),Z4744,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1694 65),Z5333,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5858 u124 124),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z3799,Z7475,(R u7 Z308 7)⟩,⟨(R u82 Z997 82),Z4870,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1924,(R (R Z5448 u36 36) u100 100),Z1924,Z1924⟩,⟨(R Z2689 u36 36),Z6780,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z467,Z4112,Z7772,Z467⟩,⟨(R u32 Z1184 32),(R Z5010 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2121 121),(R (R Z5657 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z6941,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R Z4416 u124 124),Z629,Z629⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5171,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2318 u46 46),Z5760,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,Z7123,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7351,(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z4775,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5367,Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6043,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3830,Z7619,(R u71 Z330 71)⟩,⟨Z1044,Z4891,Z1044,Z1044⟩,⟨(R (R Z1975 u110 110) u118 118),Z5498,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2744 u54 54),Z6850,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z490,Z4188,(R Z7826 u119 119),Z490⟩,⟨Z1224,Z5053,Z1224,Z1224⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5674 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z6988,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,(R (R Z4504 u36 36) u100 100),Z663,Z663⟩,⟨(R Z1471 u30 30),(R Z5206 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,Z5783,Z2407,Z2407⟩,⟨Z3413,(R Z7169 u119 119),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z184,Z3710,Z7412,Z184⟩,⟨(R u82 Z913 82),(R (R Z4801 u36 36) u100 100),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1789 u36 36),Z5389,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2616,Z6517,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z362 71),Z3875,Z7668,(R u71 Z362 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z4935 u124 124),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5540 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2849,Z6886,Z2849,Z2849⟩⟩,⟨⟨Z553,(R (R Z4265 u36 36) u100 100),Z553,Z553⟩,⟨(R u121 Z1271 121),Z5087,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R (R Z5690 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u28 Z3091 28),Z7032,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4616 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5266 u124 124),Z1553,Z1553⟩,⟨Z2432,Z5804,Z2432,Z2432⟩,⟨Z3456,(R Z7240 u75 75),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R Z7279 u75 75),(R u65 Z20 65)⟩,⟨(R u32 Z772 32),Z4712,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1605,Z5317,Z1605,Z1605⟩,⟨Z2461,(R Z5837 u124 124),Z2461,Z2461⟩⟩,⟨⟨Z286,Z3762,Z7458,Z286⟩,⟨Z970,(R Z4857 u124 124),Z970,Z970⟩,⟨Z1900,(R (R Z5419 u36 36) u100 100),Z1900,Z1900⟩,⟨(R Z2665 u119 119),Z6733,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4041 u124 124),(R Z7717 u119 119),(R Z436 u75 75)⟩,⟨(R u7 Z1145 7),Z4976,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u100 100),Z5577,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2937 57),(R (R Z6916 u75 75) u119 119),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4324 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1378,Z5148,Z1378,Z1378⟩,⟨Z2269,(R Z5730 u124 124),Z2269,Z2269⟩,⟨Z3318,Z7077,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,Z7302,(R u1 Z37 1)⟩,⟨(R Z809 u96 96),Z4750,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1701 65),(R (R Z5352 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z5864 u124 124),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3805,(R Z7482 u119 119),(R u7 Z317 7)⟩,⟨Z1003,(R Z4874 u124 124),Z1003,Z1003⟩,⟨Z1937,(R (R (R Z5452 u36 36) u100 100) u124 124),Z1937,Z1937⟩,⟨Z2699,Z6791,Z2699,Z2699⟩⟩,⟨⟨Z476,Z4124,Z7791,Z476⟩,⟨(R u32 Z1196 32),(R Z5019 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2128 121),(R (R (R Z5661 u36 36) u100 100) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6960,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,(R (R Z4475 u36 36) u100 100),Z638,Z638⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5178,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨Z3372,Z7139,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,Z7377,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z892 82),Z4785,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1756,Z5372,Z1756,Z1756⟩,⟨Z2560,(R Z6219 u75 75),Z2560,Z2560⟩⟩,⟨⟨Z334,Z3839,Z7623,Z334⟩,⟨Z1053,(R Z4896 u124 124),Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R (R Z5522 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6860,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z500,Z4216,Z7838,Z500⟩,⟨Z1231,Z5067,Z1231,Z1231⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R (R Z5678 u36 36) u100 100) u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z7005,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4508 u36 36) u100 100) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),(R (R Z5223 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2413,Z5787,Z2413,Z2413⟩,⟨Z3425,(R Z7191 u75 75),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3718,Z7423,(R Z191 u100 100)⟩,⟨Z938,Z4816,Z938,Z938⟩,⟨Z1805,Z5393,Z1805,Z1805⟩,⟨Z2622,Z6611,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z366 71),Z3879,Z7676,(R u71 Z366 71)⟩,⟨(R u82 Z1103 82),Z4941,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2032,Z5548,Z2032,Z2032⟩,⟨Z2884,Z6892,Z2884,Z2884⟩⟩,⟨⟨(R u28 Z558 28),Z4272,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1279 121),Z5109,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u75 75),(R (R Z5694 u36 36) u100 100),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7042 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4628,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1560 32),(R Z5275 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2437,Z5810,Z2437,Z2437⟩,⟨Z3471,(R Z7244 u75 75),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7260 u75 75),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4652,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z5287,Z1591,Z1591⟩,⟨Z2443,Z5819,Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3738,Z7437,(R u7 (R u1 Z206 1) 7)⟩,⟨Z947,(R Z4824 u124 124),Z947,Z947⟩,⟨(R Z1816 u100 100),(R Z5401 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2642,(R Z6699 u119 119),Z2642,Z2642⟩⟩,⟨⟨Z386,Z3885,(R Z7684 u119 119),Z386⟩,⟨(R u94 (R u82 Z1113 82) 94),Z4947,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z2054,Z5562,Z2054,Z2054⟩,⟨(R (R Z2900 u54 54) u64 64),Z6897,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z564,Z4292,Z564,Z564⟩,⟨(R (R Z1313 u18 18) u30 30),(R (R Z5128 u36 36) u100 100),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2242,(R (R Z5699 u36 36) u100 100),Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7059,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7286 u75 75) u119 119),(R u65 Z26 65)⟩,⟨Z785,(R Z4723 u124 124),Z785,Z785⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5322,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5848 u124 124),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z294,Z3780,Z7465,Z294⟩,⟨(R u28 Z979 28),Z4863,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1911,Z5428,Z1911,Z1911⟩,⟨Z2671,Z6746,Z2671,Z2671⟩⟩,⟨⟨Z453,Z4068,(R Z7722 u119 119),Z453⟩,⟨(R u71 Z1161 71),(R (R Z4994 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5583,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),Z6928,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z615,Z4384,Z615,Z615⟩,⟨(R (R Z1391 u75 75) u92 92),Z5157,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2291 u124 124),(R Z5748 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7332,(R u65 Z63 65)⟩,⟨(R u1 Z830 1),Z4762,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1717,(R (R Z5357 u36 36) u100 100),Z1717,Z1717⟩,⟨(R u57 Z2522 57),(R Z5871 u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,Z7582,(R u71 Z322 71)⟩,⟨Z1015,Z4882,Z1015,Z1015⟩,⟨Z1951,Z5473,Z1951,Z1951⟩,⟨(R (R Z2716 u100 100) u124 124),Z6823,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z482,Z4168,Z7810,Z482⟩,⟨(R u32 Z1202 32),Z5038,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2157 u46 46),(R (R Z5667 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6973,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z649,(R (R Z4489 u36 36) u100 100),Z649,Z649⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5185 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5776,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,Z7153,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7386,Z141⟩,⟨(R u82 Z903 82),Z4792,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1761 u100 100),Z5378,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2586 u18 18) u54 54),Z6435,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩⟩,⟨⟨(R u7 Z339 7),Z3860,Z7636,(R u7 Z339 7)⟩,⟨Z1070,Z4905,Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z5527 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z6872,Z2828,Z2828⟩⟩,⟨⟨Z519,Z4244,(R Z7847 u119 119),Z519⟩,⟨(R u57 Z1239 57),Z5078,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z5683 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7023,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z689,(R Z4548 u124 124),Z689,Z689⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5248 u36 36) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2423,Z5795,Z2423,Z2423⟩,⟨Z3443,(R Z7198 u75 75),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R Z7266 u75 75),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4672,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,(R Z5301 u124 124),Z1597,Z1597⟩,⟨Z2449,Z5824,Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3753,Z7442,(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,(R (R Z4841 u36 36) u100 100),Z954,Z954⟩,⟨Z1885,Z5407,Z1885,Z1885⟩,⟨Z2655,Z6720,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z3988,Z7702,(R u1 Z398 1)⟩,⟨Z1129,(R (R Z4954 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2064,Z5569,Z2064,Z2064⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),(R Z6902 u75 75),(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z587,Z4304,Z587,Z587⟩,⟨(R u28 Z1344 28),(R (R Z5132 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2248,(R (R (R Z5703 u36 36) u100 100) u124 124),Z2248,Z2248⟩,⟨Z3256,Z7066,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7294,(R u65 Z30 65)⟩,⟨Z797,Z4737,Z797,Z797⟩,⟨(R u1 Z1672 1),(R (R Z5328 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z5854,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z304 7),Z3789,Z7471,(R u7 Z304 7)⟩,⟨Z989,Z4867,Z989,Z989⟩,⟨Z1921,(R (R Z5445 u36 36) u100 100),Z1921,Z1921⟩,⟨Z2679,(R Z6760 u75 75),Z2679,Z2679⟩⟩,⟨⟨Z460,Z4100,Z7728,Z460⟩,⟨(R u71 Z1172 71),(R (R Z4999 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R (R Z5654 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6938,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z623,Z4404,Z623,Z623⟩,⟨(R u28 Z1396 28),(R Z5163 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2295,Z5757,Z2295,Z2295⟩,⟨Z3337,(R Z7117 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3642,Z7346,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4767,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1731,(R (R (R Z5361 u36 36) u100 100) u124 124),Z1731,Z1731⟩,⟨(R u121 Z2542 121),Z6029,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3827,Z7603,(R u71 Z327 71)⟩,⟨Z1032,(R Z4887 u124 124),Z1032,Z1032⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5492 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2735,Z6836,Z2735,Z2735⟩⟩,⟨⟨Z487,Z4180,Z7818,Z487⟩,⟨Z1215,(R Z5045 u124 124),Z1215,Z1215⟩,⟨Z2164,(R (R Z5671 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z6985,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R (R Z4495 u36 36) u100 100),Z653,Z653⟩,⟨Z1464,(R (R Z5196 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2402,Z5780,Z2402,Z2402⟩,⟨Z3386,Z7163,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3696,Z7393,(R Z165 u36 36)⟩,⟨(R u82 Z909 82),(R Z4797 u124 124),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1782,Z5384,Z1782,Z1782⟩,⟨(R (R Z2607 u118 118) u122 122),Z6481,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z3868,Z7641,(R u7 Z343 7)⟩,⟨Z1075,Z4915,Z1075,Z1075⟩,⟨(R u71 Z2007 71),(R (R Z5531 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2836,Z6879,Z2836,Z2836⟩⟩,⟨⟨(R u28 Z549 28),Z4254,(R Z7851 u119 119),(R u28 Z549 28)⟩,⟨(R u57 Z1254 57),Z5084,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R (R Z5687 u36 36) u100 100),Z2213,Z2213⟩,⟨Z3079,Z7028,Z3079,Z3079⟩⟩,⟨⟨(R Z700 u110 110),Z4564,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5253 u36 36) u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2428,(R Z5800 u124 124),Z2428,Z2428⟩,⟨Z3451,(R Z7232 u75 75),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R Z7273 u75 75),(R u1 Z17 1)⟩,⟨(R u32 Z768 32),(R Z4688 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1602 u96 96),Z5313,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2453,(R Z5833 u124 124),Z2453,Z2453⟩⟩,⟨⟨Z268,Z3758,Z7455,Z268⟩,⟨Z966,(R (R Z4846 u36 36) u100 100),Z966,Z966⟩,⟨Z1897,Z5414,Z1897,Z1897⟩,⟨(R Z2662 u119 119),Z6729,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u65 Z422 65),Z4020,(R Z7711 u119 119),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R (R Z4967 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z5574,Z2076,Z2076⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6911 u75 75),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4311,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1351 28),(R (R (R Z5136 u36 36) u100 100) u124 124),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2255,(R (R (R Z5707 u36 36) u100 100) u124 124),Z2255,Z2255⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7074,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7299,(R u65 Z34 65)⟩,⟨Z806,Z4745,Z806,Z806⟩,⟨(R u65 Z1695 65),Z5337,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5860 u124 124),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3800,Z7477,(R u7 Z314 7)⟩,⟨(R u82 Z999 82),Z4871,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1925,(R (R Z5449 u36 36) u100 100),Z1925,Z1925⟩,⟨(R Z2691 u36 36),Z6782,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z469,(R Z4113 u124 124),Z7777,Z469⟩,⟨(R u32 Z1193 32),Z5013,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2123 121),(R (R Z5658 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z6942,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4420,Z632,Z632⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5172,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2319 u46 46),(R Z5766 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,Z7124,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3649,Z7364,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z854 65),Z4777,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5368,Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z6057,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3831,Z7620,(R u71 Z331 71)⟩,⟨Z1046,(R Z4892 u124 124),Z1046,Z1046⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5504 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2764,Z6854,Z2764,Z2764⟩⟩,⟨⟨Z491,Z4192,Z7827,Z491⟩,⟨Z1227,(R Z5054 u124 124),Z1227,Z1227⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5675 u36 36) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3030 57),Z6990,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4505 u36 36) u100 100) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),(R (R Z5210 u36 36) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,(R Z5784 u124 124),Z2408,Z2408⟩,⟨Z3415,(R Z7182 u75 75),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z188,Z3713,Z7417,Z188⟩,⟨(R u82 Z914 82),(R Z4811 u124 124),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1790 u36 36),Z5390,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2618,Z6527,Z2618,Z2618⟩⟩,⟨⟨(R u71 Z363 71),Z3876,(R Z7672 u119 119),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4937,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5542,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2850,Z6888,Z2850,Z2850⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4266 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1274 121),(R (R Z5090 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,(R (R (R Z5691 u36 36) u100 100) u124 124),Z2226,Z2226⟩,⟨(R Z3092 u64 64),(R Z7033 u119 119),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4619,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1554 32),Z5268,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2433,(R Z5805 u124 124),Z2433,Z2433⟩,⟨Z3458,(R Z7241 u75 75),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7281 u75 75),(R u65 Z21 65)⟩,⟨(R u32 Z774 32),(R Z4714 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5318,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2463,Z5838,Z2463,Z2463⟩⟩,⟨⟨Z288,Z3763,Z7459,Z288⟩,⟨(R u28 Z975 28),Z4858,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1902,Z5421,Z1902,Z1902⟩,⟨Z2666,Z6735,Z2666,Z2666⟩⟩,⟨⟨Z440,(R Z4044 u124 124),Z7718,Z440⟩,⟨(R u7 Z1146 7),(R Z4977 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),Z5578,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2938 57),Z6917,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z599,(R Z4362 u124 124),Z599,Z599⟩,⟨Z1385,Z5150,Z1385,Z1385⟩,⟨Z2272,(R Z5736 u124 124),Z2272,Z2272⟩,⟨Z3319,Z7078,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,Z7303,(R u1 Z39 1)⟩,⟨(R Z810 u96 96),Z4754,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1703 65),(R (R Z5353 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z5866 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3806,Z7483,(R u71 Z318 71)⟩,⟨Z1006,Z4875,Z1006,Z1006⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5453 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2705,Z6807,Z2705,Z2705⟩⟩,⟨⟨Z478,Z4128,Z7792,Z478⟩,⟨(R u32 Z1197 32),Z5020,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2131,(R (R Z5663 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u121 Z2963 121),Z6965,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,(R (R Z4476 u36 36) u100 100),Z641,Z641⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5180,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2336,Z5771,Z2336,Z2336⟩,⟨Z3373,Z7141,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3668,Z7378,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z894 82),(R (R Z4787 u36 36) u100 100),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1757,Z5374,Z1757,Z1757⟩,⟨Z2563,Z6277,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z335 7),Z3841,Z7627,(R u7 Z335 7)⟩,⟨Z1056,(R Z4899 u124 124),Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R (R Z5523 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6863,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z514,Z4224,(R Z7839 u119 119),Z514⟩,⟨(R Z1232 u96 96),(R Z5071 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,(R (R Z5679 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z7007,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,(R (R Z4512 u36 36) u100 100),Z679,Z679⟩,⟨Z1484,Z5225,Z1484,Z1484⟩,⟨Z2415,(R Z5788 u124 124),Z2415,Z2415⟩,⟨Z3427,(R Z7194 u75 75),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3719,Z7428,(R Z192 u100 100)⟩,⟨Z940,Z4817,Z940,Z940⟩,⟨Z1808,(R Z5395 u124 124),Z1808,Z1808⟩,⟨Z2623,Z6615,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),Z3880,(R Z7677 u119 119),(R u71 Z367 71)⟩,⟨(R u94 Z1104 94),Z4942,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2044,(R Z5549 u124 124),Z2044,Z2044⟩,⟨Z2885,Z6893,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z560 28),Z4276,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1280 121),Z5112,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u75 75),(R (R Z5695 u36 36) u100 100),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7047 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1563 32),Z5276,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2438,(R Z5812 u124 124),Z2438,Z2438⟩,⟨Z3472,(R Z7246 u75 75),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7261 u75 75),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z4656,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1592,(R Z5290 u124 124),Z1592,Z1592⟩,⟨Z2444,(R Z5821 u124 124),Z2444,Z2444⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3739,Z7438,(R u7 (R u1 Z207 1) 7)⟩,⟨Z948,Z4825,Z948,Z948⟩,⟨Z1817,Z5402,Z1817,Z1817⟩,⟨Z2643,(R Z6709 u119 119),Z2643,Z2643⟩⟩,⟨⟨Z387,Z3886,(R Z7687 u119 119),Z387⟩,⟨(R u82 Z1114 82),Z4948,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2055 u36 36),(R Z5564 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6898,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),Z4296,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u82 Z1322 82),(R (R Z5129 u36 36) u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2243,(R (R (R Z5700 u36 36) u100 100) u124 124),Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7060,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,(R Z7287 u75 75),(R u65 Z27 65)⟩,⟨Z788,(R Z4732 u124 124),Z788,Z788⟩,⟨Z1659,Z5323,Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5850 u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z295,Z3782,(R Z7467 u119 119),Z295⟩,⟨Z980,Z4864,Z980,Z980⟩,⟨Z1914,(R Z5429 u124 124),Z1914,Z1914⟩,⟨Z2673,(R Z6749 u75 75),Z2673,Z2673⟩⟩,⟨⟨Z456,(R (R Z4076 u36 36) u100 100),Z7723,Z456⟩,⟨(R u71 Z1163 71),(R (R Z4995 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5584 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2943 57),Z6934,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z618,Z4392,Z618,Z618⟩,⟨(R (R Z1392 u75 75) u92 92),Z5158,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5752 u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3326,Z7111,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3620,Z7334,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4763,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1718,(R (R Z5358 u36 36) u100 100),Z1718,Z1718⟩,⟨(R u121 Z2535 121),(R Z5872 u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3824,Z7584,(R u71 Z324 71)⟩,⟨(R Z1021 u92 92),Z4883,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1954,(R Z5479 u124 124),Z1954,Z1954⟩,⟨(R (R Z2717 u100 100) u124 124),Z6830,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z484,Z4172,(R Z7811 u119 119),Z484⟩,⟨Z1205,(R Z5040 u124 124),Z1205,Z1205⟩,⟨(R Z2159 u46 46),(R (R Z5668 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6976,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z650,(R (R Z4491 u36 36) u100 100),Z650,Z650⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5188 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5777 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,(R Z7157 u119 119),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z162,Z3690,(R Z7387 u119 119),Z162⟩,⟨(R u82 Z904 82),Z4793,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1762 u100 100),(R Z5380 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u82 Z2590 82),Z6469,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u7 Z340 7),Z3861,Z7637,(R u7 Z340 7)⟩,⟨Z1072,Z4907,Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R (R Z5528 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,(R Z6873 u119 119),Z2830,Z2830⟩⟩,⟨⟨Z546,(R Z4248 u124 124),(R Z7848 u119 119),Z546⟩,⟨(R u57 Z1242 57),Z5079,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5684 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z7025,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u94 Z690 94),Z4552,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5249 u36 36) u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2424,Z5796,Z2424,Z2424⟩,⟨Z3445,(R Z7199 u75 75),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R Z7267 u75 75),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4680,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1598,(R Z5308 u124 124),Z1598,Z1598⟩,⟨Z2450,(R Z5826 u124 124),Z2450,Z2450⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3754,(R Z7443 u119 119),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R (R Z4842 u36 36) u100 100),Z958,Z958⟩,⟨Z1893,(R Z5410 u124 124),Z1893,Z1893⟩,⟨Z2659,Z6725,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z405 1),Z3996,Z7703,(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z4955,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,(R Z5570 u124 124),Z2070,Z2070⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),(R Z6906 u75 75),(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z590,(R Z4306 u124 124),Z590,Z590⟩,⟨(R u28 Z1346 28),(R (R Z5133 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2249,(R (R Z5704 u36 36) u100 100),Z2249,Z2249⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7070,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7295,(R u65 Z31 65)⟩,⟨Z799,(R (R Z4739 u36 36) u100 100),Z799,Z799⟩,⟨(R u65 Z1689 65),Z5330,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z5855 u124 124),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z305 7),Z3793,(R Z7473 u119 119),(R u7 Z305 7)⟩,⟨(R u28 Z990 28),Z4868,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1922,(R (R Z5446 u36 36) u100 100),Z1922,Z1922⟩,⟨Z2681,Z6773,Z2681,Z2681⟩⟩,⟨⟨Z461,Z4104,(R Z7729 u119 119),Z461⟩,⟨(R Z1177 u119 119),(R (R (R Z5000 u36 36) u100 100) u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2117 121),(R (R Z5655 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6939,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4408,Z625,Z625⟩,⟨(R u28 Z1398 28),Z5164,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2310,Z5758,Z2310,Z2310⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7347,(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R (R Z4772 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R (R Z5362 u36 36) u100 100),Z1732,Z1732⟩,⟨(R u121 Z2544 121),Z6031,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3828,Z7612,(R u71 Z328 71)⟩,⟨Z1038,Z4888,Z1038,Z1038⟩,⟨(R Z1973 u118 118),Z5495,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2740 u54 54),Z6837,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z488,(R Z4181 u124 124),Z7823,Z488⟩,⟨Z1220,(R Z5049 u124 124),Z1220,Z1220⟩,⟨Z2171,(R (R Z5672 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z6986,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R (R Z4496 u36 36) u100 100),Z654,Z654⟩,⟨(R Z1469 u30 30),Z5201,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,(R Z5781 u124 124),Z2403,Z2403⟩,⟨Z3388,Z7167,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3707,(R Z7394 u119 119),(R Z166 u36 36)⟩,⟨(R u82 Z910 82),Z4798,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1787 u36 36),Z5385,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,(R Z6489 u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),Z3873,Z7654,(R u7 Z344 7)⟩,⟨Z1076,(R Z4919 u124 124),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5536,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2839,(R Z6884 u75 75),Z2839,Z2839⟩⟩,⟨⟨Z551,Z4256,(R Z7852 u119 119),Z551⟩,⟨(R u121 Z1265 121),Z5085,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R (R Z5688 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u28 Z3080 28),(R Z7030 u119 119),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z705,(R Z4584 u124 124),Z705,Z705⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5255 u36 36) u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2429,Z5801,Z2429,Z2429⟩,⟨Z3454,(R Z7234 u75 75),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R (R Z7277 u75 75) u119 119),(R u1 Z18 1)⟩,⟨(R u32 Z770 32),Z4696,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1603 u96 96),(R (R Z5315 u36 36) u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2454,Z5834,Z2454,Z2454⟩⟩,⟨⟨Z269,Z3759,Z7456,Z269⟩,⟨Z967,(R (R (R Z4847 u36 36) u100 100) u124 124),Z967,Z967⟩,⟨Z1898,(R Z5415 u124 124),Z1898,Z1898⟩,⟨Z2663,(R Z6731 u75 75),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z430 65),Z4028,Z7713,(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),Z4969,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u100 100),(R Z5575 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2933 57),(R Z6912 u75 75),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4312,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1358,(R (R Z5137 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2258,(R Z5715 u124 124),Z2258,Z2258⟩,⟨(R (R Z3263 u119 119) u125 125),Z7075,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3608,Z7300,Z35⟩,⟨(R Z807 u96 96),Z4747,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1698 65),(R Z5338 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),Z5861,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3801,Z7479,(R u7 Z315 7)⟩,⟨(R u82 Z1000 82),Z4872,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1928,(R (R Z5450 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2693,Z6787,Z2693,Z2693⟩⟩,⟨⟨Z470,(R Z4116 u124 124),Z7783,Z470⟩,⟨Z1194,Z5015,Z1194,Z1194⟩,⟨(R u121 Z2125 121),(R (R Z5659 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z6943,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z635,(R (R Z4472 u36 36) u100 100),Z635,Z635⟩,⟨(R u28 Z1403 28),Z5174,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2320 u46 46),Z5767,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,Z7366,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z4782 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z5370,Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6065,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3833,Z7621,(R u71 Z332 71)⟩,⟨Z1047,Z4893,Z1047,Z1047⟩,⟨Z1977,(R Z5508 u124 124),Z1977,Z1977⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z6855 u119 119),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z492,Z4200,Z7833,Z492⟩,⟨(R Z1229 u96 96),(R Z5056 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2186 u122 122),(R (R Z5676 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3031 57),(R Z6991 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4506 u36 36) u100 100) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z5218,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2411,Z5785,Z2411,Z2411⟩,⟨Z3422,(R Z7183 u75 75),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3715,Z7419,(R Z189 u100 100)⟩,⟨(R u82 Z915 82),Z4812,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1791,Z5391,Z1791,Z1791⟩,⟨Z2619,Z6587,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),Z3877,Z7673,(R u71 Z364 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z4938,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5544,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2851,Z6889,Z2851,Z2851⟩⟩,⟨⟨Z555,(R (R Z4267 u36 36) u100 100),Z555,Z555⟩,⟨(R u121 Z1276 121),(R Z5100 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,(R (R Z5692 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7034,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4620,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1556 32),Z5270,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2434,Z5806,Z2434,Z2434⟩,⟨Z3469,(R Z7242 u75 75),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R (R Z7282 u75 75) u119 119),(R u65 Z22 65)⟩,⟨(R u32 Z777 32),(R Z4716 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5319,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2472,(R Z5841 u124 124),Z2472,Z2472⟩⟩,⟨⟨Z289,Z3775,Z7461,Z289⟩,⟨Z976,Z4860,Z976,Z976⟩,⟨Z1903,Z5424,Z1903,Z1903⟩,⟨Z2667,Z6737,Z2667,Z2667⟩⟩,⟨⟨Z447,Z4052,Z7719,Z447⟩,⟨(R u7 Z1148 7),(R (R Z4991 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),(R Z5579 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z602,(R Z4364 u124 124),Z602,Z602⟩,⟨(R (R Z1388 u75 75) u92 92),Z5151,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2275,(R Z5741 u124 124),Z2275,Z2275⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7305,(R u1 Z40 1)⟩,⟨Z811,(R (R Z4756 u36 36) u100 100),Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5354 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z5867,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3818,Z7484,(R u71 Z319 71)⟩,⟨(R u82 Z1008 82),Z4876,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5460,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2713 u100 100) u124 124),Z6812,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z479,Z4136,(R Z7796 u119 119),Z479⟩,⟨Z1198,(R Z5027 u124 124),Z1198,Z1198⟩,⟨Z2136,(R (R Z5664 u36 36) u100 100),Z2136,Z2136⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6967,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z644,(R (R Z4480 u36 36) u100 100),Z644,Z644⟩,⟨(R u28 Z1409 28),(R Z5181 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2339,(R Z5772 u124 124),Z2339,Z2339⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,Z7383,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z897 82),Z4788,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1758,Z5375,Z1758,Z1758⟩,⟨(R Z2581 u54 54),Z6279,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z3854,Z7628,(R u7 Z336 7)⟩,⟨Z1058,Z4900,Z1058,Z1058⟩,⟨(R u7 Z1987 7),(R (R Z5524 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6869,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z515,Z4228,Z7844,Z515⟩,⟨(R Z1233 u96 96),Z5073,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2193,(R (R Z5680 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u121 Z3055 121),Z7017,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z680,Z4524,Z680,Z680⟩,⟨Z1485,Z5229,Z1485,Z1485⟩,⟨Z2417,Z5790,Z2417,Z2417⟩,⟨Z3428,(R Z7195 u75 75),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z194,Z3733,Z7430,Z194⟩,⟨Z942,Z4818,Z942,Z942⟩,⟨(R Z1813 u100 100),Z5396,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2632,Z6639,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),Z3881,Z7678,(R u71 Z368 71)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z4944,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z2046,Z5552,Z2046,Z2046⟩,⟨Z2888,Z6894,Z2888,Z2888⟩⟩,⟨⟨Z561,Z4280,Z561,Z561⟩,⟨Z1282,(R Z5113 u124 124),Z1282,Z1282⟩,⟨(R Z2239 u75 75),(R (R (R Z5696 u36 36) u100 100) u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7049 u75 75),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4644 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,Z5280,Z1566,Z1566⟩,⟨Z2439,(R Z5814 u124 124),Z2439,Z2439⟩,⟨Z3498,(R (R Z7247 u75 75) u119 119),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7263 u75 75),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4660,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1594,(R Z5296 u124 124),Z1594,Z1594⟩,⟨Z2446,Z5822,Z2446,Z2446⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3741,Z7440,(R u71 (R u65 Z221 65) 71)⟩,⟨Z950,(R (R Z4839 u36 36) u100 100),Z950,Z950⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2647,Z6713,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z3976,Z7699,(R u1 Z389 1)⟩,⟨(R u94 Z1116 94),(R Z4950 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2058,Z5565,Z2058,Z2058⟩,⟨(R (R Z2904 u54 54) u64 64),Z6899,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z583,Z4298,Z583,Z583⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R Z5130 u36 36) u100 100),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z2245,(R (R Z5701 u36 36) u100 100),Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z7062,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R Z7288 u75 75),(R u65 Z28 65)⟩,⟨Z791,Z4733,Z791,Z791⟩,⟨(R u1 Z1663 1),(R Z5325 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z5852 u124 124),Z2485,Z2485⟩⟩,⟨⟨Z296,Z3783,Z7469,Z296⟩,⟨(R u28 Z987 28),Z4865,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1919,(R (R Z5443 u36 36) u100 100),Z1919,Z1919⟩,⟨Z2675,(R Z6757 u75 75),Z2675,Z2675⟩⟩,⟨⟨Z458,Z4080,(R Z7726 u119 119),Z458⟩,⟨(R u71 Z1167 71),(R (R Z4996 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),(R Z5586 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2944 57),Z6935,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z620,Z4396,Z620,Z620⟩,⟨(R Z1393 u75 75),Z5159,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5755,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7336,(R u65 Z65 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4765,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1720,(R (R Z5359 u36 36) u100 100),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z6005,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3825,Z7586,(R u71 Z325 71)⟩,⟨Z1023,Z4884,Z1023,Z1023⟩,⟨Z1957,(R Z5486 u124 124),Z1957,Z1957⟩,⟨(R (R Z2718 u100 100) u124 124),Z6833,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z485,Z4176,Z7812,Z485⟩,⟨Z1209,Z5042,Z1209,Z1209⟩,⟨(R Z2161 u46 46),(R (R Z5669 u36 36) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3018,(R Z6981 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z651,(R (R Z4492 u36 36) u100 100),Z651,Z651⟩,⟨Z1447,(R Z5190 u124 124),Z1447,Z1447⟩,⟨(R Z2347 u125 125),Z5778,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7158,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3691,Z7388,(R Z163 u36 36)⟩,⟨(R u82 Z905 82),Z4794,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z1764 u100 100),Z5381,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u82 Z2596 82),Z6471,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u7 Z341 7),Z3863,Z7638,(R u7 Z341 7)⟩,⟨Z1073,(R (R Z4909 u36 36) u100 100),Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R (R Z5529 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z6874,Z2831,Z2831⟩⟩,⟨⟨Z547,Z4252,Z7849,Z547⟩,⟨(R u57 Z1248 57),Z5080,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R (R Z5685 u36 36) u100 100) u124 124),Z2210,Z2210⟩,⟨(R u121 Z3060 121),(R Z7026 u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u94 Z692 94),Z4556,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5250 u36 36) u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2426,Z5797,Z2426,Z2426⟩,⟨Z3446,(R Z7221 u75 75),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7269 u75 75),(R u1 Z15 1)⟩,⟨(R Z754 u75 75),Z4684,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1600 u96 96),(R Z5310 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2451,(R Z5830 u124 124),Z2451,Z2451⟩⟩,⟨⟨Z247,Z3756,Z7453,Z247⟩,⟨Z961,(R (R Z4843 u36 36) u100 100),Z961,Z961⟩,⟨Z1894,Z5411,Z1894,Z1894⟩,⟨(R Z2660 u119 119),Z6726,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4004 u36 36) u100 100),Z7705,(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z4962,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5572,Z2071,Z2071⟩,⟨(R (R Z2927 u118 118) u119 119),(R Z6909 u75 75),(R (R Z2927 u118 118) u119 119),(R (R Z2927 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z4308 u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1347 28),(R (R Z5134 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2252,(R (R (R Z5705 u36 36) u100 100) u124 124),Z2252,Z2252⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7071,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7296,(R u65 Z32 65)⟩,⟨Z802,Z4741,Z802,Z802⟩,⟨(R u65 Z1692 65),Z5332,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5856,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3795,Z7474,(R u7 Z306 7)⟩,⟨(R Z993 u18 18),Z4869,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z1923,(R (R Z5447 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2684,Z6775,Z2684,Z2684⟩⟩,⟨⟨Z462,Z4108,(R Z7732 u119 119),Z462⟩,⟨Z1182,(R (R Z5001 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R Z5656 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z6940,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z626,Z4412,Z626,Z626⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5170 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2316 u46 46),(R Z5759 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,Z7121,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3645,Z7349,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u65 Z851 65),Z4774,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u36 36),Z5366,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2547 121),Z6041,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3829,Z7618,(R u71 Z329 71)⟩,⟨Z1041,Z4889,Z1041,Z1041⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5497 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2741 u54 54),(R Z6838 u119 119),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z489,(R Z4183 u124 124),Z7824,Z489⟩,⟨Z1221,(R Z5052 u124 124),Z1221,Z1221⟩,⟨Z2177,(R (R Z5673 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z6987,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R (R Z4500 u36 36) u100 100),Z657,Z657⟩,⟨(R Z1470 u30 30),Z5202,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z5782,Z2404,Z2404⟩,⟨Z3390,Z7168,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z181,Z3708,(R Z7397 u119 119),Z181⟩,⟨(R u82 Z911 82),Z4799,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1788 u36 36),(R Z5388 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2614,Z6513,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z361 71),Z3874,Z7658,(R u71 Z361 71)⟩,⟨Z1079,Z4930,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5539,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z6885,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z552 28),Z4260,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),(R Z5086 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R Z5689 u36 36) u100 100),Z2220,Z2220⟩,⟨(R u28 Z3081 28),Z7031,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z707 7),Z4596,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R (R Z5256 u36 36) u100 100) u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2430,Z5802,Z2430,Z2430⟩,⟨Z3455,(R (R Z7237 u75 75) u119 119),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z7278 u75 75),(R u65 Z19 65)⟩,⟨Z771,(R Z4704 u124 124),Z771,Z771⟩,⟨(R Z1604 u96 96),Z5316,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2459,(R Z5835 u124 124),Z2459,Z2459⟩⟩,⟨⟨Z270,Z3760,Z7457,Z270⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨Z1899,(R Z5417 u124 124),Z1899,Z1899⟩,⟨(R Z2664 u119 119),Z6732,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4036,Z7714,(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z4973,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),Z5576,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2935 57),(R Z6913 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z4322 u36 36) u100 100),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1367,(R Z5146 u124 124),Z1367,Z1367⟩,⟨Z2261,(R Z5723 u124 124),Z2261,Z2261⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,Z7301,(R u1 Z36 1)⟩,⟨(R Z808 u96 96),(R Z4749 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1700 65),Z5339,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5862 u124 124),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z3803,Z7480,(R u7 Z316 7)⟩,⟨Z1002,Z4873,Z1002,Z1002⟩,⟨Z1931,(R (R Z5451 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2696,Z6789,Z2696,Z2696⟩⟩,⟨⟨Z473,Z4120,Z7787,Z473⟩,⟨Z1195,Z5017,Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R (R Z5660 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),(R Z6945 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z637,(R (R Z4473 u36 36) u100 100),Z637,Z637⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5176 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2332,Z5768,Z2332,Z2332⟩,⟨Z3359,(R Z7127 u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,Z7368,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z891 82),Z4784,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1755,(R Z5371 u124 124),Z1755,Z1755⟩,⟨Z2556,Z6155,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z333 71),Z3837,(R Z7622 u119 119),(R u71 Z333 71)⟩,⟨Z1049,Z4894,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5521 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6857,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z499,(R (R Z4208 u36 36) u100 100),Z7837,Z499⟩,⟨(R Z1230 u96 96),(R (R Z5061 u36 36) u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5677 u36 36) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3032 57),Z7003,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4507 u36 36) u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R Z5220 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2412,(R Z5786 u124 124),Z2412,Z2412⟩,⟨Z3424,(R Z7184 u75 75),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3716,Z7421,(R Z190 u100 100)⟩,⟨Z917,(R (R Z4814 u36 36) u100 100),Z917,Z917⟩,⟨Z1803,Z5392,Z1803,Z1803⟩,⟨Z2620,Z6589,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),Z3878,Z7674,(R u71 Z365 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z4940 u36 36) u100 100),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2030,Z5545,Z2030,Z2030⟩,⟨Z2878,Z6890,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4268 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1277 121),(R (R Z5103 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,(R (R Z5693 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7038 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1557 32),Z5272,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2435,(R Z5809 u124 124),Z2435,Z2435⟩,⟨Z3470,(R Z7243 u75 75),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7283 u75 75),(R u65 Z23 65)⟩,⟨(R u32 Z778 32),Z4720,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1614 32),Z5320,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5845 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3776,Z7463,Z291⟩,⟨Z977,Z4861,Z977,Z977⟩,⟨Z1905,Z5425,Z1905,Z1905⟩,⟨Z2668,Z6742,Z2668,Z2668⟩⟩,⟨⟨Z450,Z4056,Z7720,Z450⟩,⟨(R u7 Z1149 7),(R (R Z4992 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5581,Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z605,(R (R Z4376 u36 36) u100 100),Z605,Z605⟩,⟨(R Z1389 u92 92),(R Z5155 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2281,Z5744,Z2281,Z2281⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7326,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z4759,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5355 u36 36) u100 100),Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z5868 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3820,(R Z7485 u119 119),(R u71 Z320 71)⟩,⟨(R u82 Z1009 82),Z4879,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5462 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2714 u124 124),Z6815,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z480,(R (R Z4144 u36 36) u100 100),(R Z7802 u119 119),Z480⟩,⟨(R u32 Z1200 32),Z5032,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2145,(R (R Z5665 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6969,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z646,(R (R Z4484 u36 36) u100 100),Z646,Z646⟩,⟨(R u28 Z1410 28),Z5182,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5773,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3376,Z7145,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,Z7384,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z899 82),Z4789,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1759 u100 100),Z5376,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2582 u18 18) u54 54),Z6425,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩⟩,⟨⟨(R u7 Z337 7),Z3858,(R Z7629 u119 119),(R u7 Z337 7)⟩,⟨Z1064,(R Z4901 u124 124),Z1064,Z1064⟩,⟨(R u7 Z1990 7),(R (R Z5525 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z6870,Z2826,Z2826⟩⟩,⟨⟨Z517,Z4236,(R Z7845 u119 119),Z517⟩,⟨(R Z1234 u96 96),Z5074,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,(R (R Z5681 u36 36) u100 100),Z2194,Z2194⟩,⟨(R u121 Z3056 121),(R Z7021 u119 119),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u94 Z681 94),Z4528,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1487,(R Z5233 u124 124),Z1487,Z1487⟩,⟨Z2418,Z5791,Z2418,Z2418⟩,⟨Z3430,(R Z7196 u75 75),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,(R Z7433 u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4819,Z943,Z943⟩,⟨(R Z1814 u100 100),Z5397,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2634,Z6675,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z369 71),Z3882,Z7682,(R u71 Z369 71)⟩,⟨(R u82 Z1108 82),Z4945,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2052 u36 36),(R Z5557 u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2897,Z6895,Z2897,Z2897⟩⟩,⟨⟨(R u28 Z562 28),Z4284,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1288,Z5114,Z1288,Z1288⟩,⟨(R Z2240 u75 75),(R (R Z5697 u36 36) u100 100),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3211,(R Z7051 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),Z4646,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R Z5283 u124 124),Z1579,Z1579⟩,⟨Z2440,(R Z5816 u124 124),Z2440,Z2440⟩,⟨Z3500,(R Z7257 u75 75),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40273 ok40273)
