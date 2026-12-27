import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848890023739420) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 9150593979034708475980) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 1130512369932877872) (lf 121510599237829) (lf 121510599237829)) (lf 3350935)) (node (node (lf 112160656171140) (lf 963880277192015912) (lf 112160656171140) (lf 112160656171140)) (node (lf 4362543157) (lf 1117019159479058534) (lf 4362543157) (lf 4362543157)) (node (lf 1558297154224209946) (lf 738665108095533064) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277119)) (node (node (lf 1269787) (lf 1116987273641852972) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 134700240912404) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848296484) (lf 76967961591820) (lf 195719848296484) (lf 195719848296484)) (lf 3408249)) (node (node (lf 55528894308389) (lf 8043744288718243676218) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 134703328296992) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 999907975236206612) (lf 2007251) (lf 2007251)) (lf 117656200593419))) (node (node (node (lf 106663500726404) (lf 1026906485403975708) (lf 106663500726404) (lf 106663500726404)) (node (lf 35737416605737) (lf 9150611997831264501844) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 1103500668310323256) (lf 122610110881943) (lf 122610110881943)) (lf 3227925)) (node (node (lf 2214731785) (lf 117655261069352) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 1103472077786349576) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (lf 3342667)) (node (node (lf 119859250954395) (lf 9150503893848021368884) (lf 119859250954395) (lf 119859250954395)) (node (lf 98531217821732469624815622) (lf 134704133701652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 7305604284502109274124) (lf 16040911047) (lf 16040911047)) (lf 85770362912779)) (node (node (lf 10847144907794593103878) (lf 102262098444346) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 1103483074781839396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007221) (lf 936849882931986464) (lf 2007221) (lf 2007221)) (lf 136347495776267))) (node (node (node (lf 13221798021) (lf 94566456066088) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 1026938371241181270) (lf 12550824099) (lf 12550824099)) (node (lf 5973401673) (lf 1103496271069052996) (lf 5973401673) (lf 5973401673)) (lf 3244321)) (node (node (lf 3557007381) (lf 8456585256) (lf 3557007381) (lf 3557007381)) (node (lf 35738356162593) (lf 1103492968507588616) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373654) (lf 891787497707929608) (lf 123160269373654) (lf 123160269373654)) (lf 3424599)) (node (node (lf 4228128799) (lf 8265123228703135580212) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 1130507970141470742) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 7969903243938975268876) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981883680853491723)) (node (node (lf 32438747504683) (lf 1026926276613275712) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843418185) (lf 1130496976098770982) (lf 62127843418185) (lf 62127843418185)) (node (lf 16711884985) (lf 7453367412465659838520) (lf 16711884985) (lf 16711884985)) (lf 774704904928591900))) (node (node (node (lf 221195) (lf 1035930175722176552) (lf 221195) (lf 221195)) (node (lf 12819308711) (lf 119854284488794) (lf 12819308711) (lf 12819308711)) (node (lf 136903762043081) (lf 1130525565817438282) (lf 136903762043081) (lf 136903762043081)) (lf 3178801)) (node (node (lf 5972959255) (lf 7896161321232462676012) (lf 5972959255) (lf 5972959255)) (node (lf 15235326147) (lf 1130494775330652172) (lf 15235326147) (lf 15235326147)) (node (lf 123709823844560) (lf 7674674271766769500168) (lf 123709823844560) (lf 123709823844560)) (lf 3539301)) (node (node (lf 2885984291) (lf 7896071256936496496698) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013001) (lf 1130514567479771162) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503584177088541540398) (lf 999883785980035092) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 954875276826345483)) (node (node (lf 26941055131661) (lf 963880278936961096) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 1103478677137915946) (lf 6107586579) (lf 6107586579)) (lf 1040497) (lf 837755299711893532)))) (node (node (node (node (lf 286731) (lf 8043744272225569259548) (lf 286731) (lf 286731)) (node (lf 1062946280693858444) (lf 112158642667596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269653364932) (lf 1130517867491098672) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293449)) (node (node (lf 139275) (lf 954875276826345512) (lf 139275) (lf 139275)) (node (lf 4362543145) (lf 8456634474) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 909801896485748744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178821)) (node (node (lf 50031738740763) (lf 7379562419573154644020) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 16844587028) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 792710503452540940) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 125906229502117) (lf 8265123232001670463546) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495239061920104460) (lf 134704133701664) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 891795194289324054) (lf 2023635) (lf 2023635)) (lf 119853881704459))) (node (node (node (lf 2483101701) (lf 85769424027676) (lf 2483101701) (lf 2483101701)) (node (lf 91882494649641645491191824) (lf 116556689178708) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8191327264458147414166) (lf 1103489673596534846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408153)) (node (node (lf 5436088337) (lf 119853881704488) (lf 5436088337) (lf 5436088337)) (node (lf 1126002723126591642) (lf 1103475376321282056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 8191029983444245594120) (lf 69825498701915) (lf 69825498701915)) (lf 3178833)) (node (node (lf 18143888236557) (lf 8265096207105371308084) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023060679) (lf 138004682096660) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 828739301008474124) (lf 15503777959) (lf 15503777959)) (lf 125351036780555)) (node (node (lf 31338833174565) (lf 1116994970625966138) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712327) (lf 1103489671851704356) (lf 1712327) (lf 1712327)) (node (lf 8523800679) (lf 6789149506826970382372) (lf 8523800679) (lf 8523800679)) (lf 136347898544135))) (node (node (node (lf 319495) (lf 954862082686615592) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 117656200806486) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 1103512763743715396) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 83418980840616371454885892) (lf 7084360466799689891884) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115691389105) (lf 1103500665089097736) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 6125057697579801018376) (lf 6510338129) (lf 6510338129)) (lf 3473755)) (node (node (lf 6375596059) (lf 1008905280094470196) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 1130514567211335702) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 82465519747092) (lf 15906676941) (lf 15906676941)) (lf 900822184887795723)) (node (node (lf 90067113590792198824411146) (lf 105561572851776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226405969936) (lf 1130507971215212582) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056429) (lf 7453376419664914595896) (lf 2056429) (lf 2056429)) (lf 7379508363183486566428))) (node (node (node (lf 42333143965709) (lf 900825483422728232) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819259559) (lf 119855224062042) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930377) (lf 1103512764549021776) (lf 136904298930377) (lf 136904298930377)) (lf 3375413)) (node (node (lf 2214764553) (lf 954857687458938924) (lf 2214764553) (lf 2214764553)) (node (lf 1613893) (lf 1103483073171226636) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7674701293364533772296) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 12013838499) (lf 864793390553235514) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1130534358689366042) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856716849) (lf 118753161642004) (lf 62129856716849) (lf 62129856716849)) (lf 112157300195339)) (node (node (lf 1351106279510458380) (lf 981894678385999944) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916691) (lf 1130511270018580522) (lf 14295916691) (lf 14295916691)) (lf 991329) (lf 864776898818342940)))) (node (node (node (node (lf 548899) (lf 8265123215508996046876) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 9150548947436481200212) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1130534360165761072) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 253959) (lf 981901273039798312) (lf 253959) (lf 253959)) (node (lf 16711622837) (lf 1130480481410842632) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 1071931485487005704) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 8486367063997741006900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412634141899923931268) (lf 137999849668628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 891789696731086860) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 774704900767711243)) (node (node (lf 1026915284114751620) (lf 981886981804605498) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 138003608223776) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 8191246163922941165590) (lf 2056371) (lf 2056371)) (lf 1117015860944044043))) (node (node (node (lf 4630618117) (lf 1116978477951549468) (lf 4630618117) (lf 4630618117)) (node (lf 1573041) (lf 981902374027870294) (lf 1573041) (lf 1573041)) (node (lf 9076798001593970114710) (lf 1130514569895690302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277083)) (node (node (lf 1812111379) (lf 123153758814248) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705583) (lf 1103483072902791176) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756520478) (lf 6272586614173472079880) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3375445)) (node (node (lf 1279039888305635340) (lf 954862084565925940) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1646665) (lf 1103472078725873686) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 6789167508031340363788) (lf 16711999689) (lf 16711999689)) (lf 918828887084204043)) (node (node (lf 31338833174537) (lf 954868681635692608) (lf 31338833174537) (lf 31338833174537)) (node (lf 1827019) (lf 1130514568150859812) (lf 1827019) (lf 1827019)) (node (lf 16712130775) (lf 6789194543922755797030) (lf 16712130775) (lf 16712130775)) (lf 918820090991149084))) (node (node (node (lf 4899282953) (lf 1035926877187244072) (lf 4899282953) (lf 4899282953)) (node (lf 1387137825643986964) (lf 1008926170815397978) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288969) (lf 1130517868967493702) (lf 6510288969) (lf 6510288969)) (lf 3457321)) (node (node (lf 14429642899) (lf 7084387488397454164012) (lf 14429642899) (lf 14429642899)) (node (lf 12953518256) (lf 1130534357481406472) (lf 12953518256) (lf 12953518256)) (node (lf 6510223393) (lf 6494001586253917896712) (lf 6510223393) (lf 6510223393)) (lf 3277151)) (node (node (lf 6509830173) (lf 1026919679543509044) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 1130525562327777302) (lf 14564270279) (lf 14564270279)) (node (lf 62129856929895) (lf 972859988789870612) (lf 62129856929895) (lf 62129856929895)) (lf 102262098051083)) (node (node (lf 102815948431523) (lf 918844282663174216) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206729) (lf 1103492970520854566) (lf 15101206729) (lf 15101206729)) (node (lf 1941725) (lf 7674755362948341383224) (lf 1941725) (lf 1941725)) (lf 8486313007608072929308))) (node (node (node (lf 81000833945388945089052676) (lf 1026926274868150312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16577257623) (lf 123153758945376) (lf 16577257623) (lf 16577257623)) (node (lf 1117012018962530504) (lf 1130534362850115672) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3506485)) (node (node (lf 5972860937) (lf 1026915280557473836) (lf 5972860937) (lf 5972860937)) (node (lf 55531042086981) (lf 1103490769752735756) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 8781532959386884407304) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 15235080355) (lf 900822188511789114) (lf 15235080355) (lf 15235080355)) (node (lf 12175328511995280900106) (lf 137999849668640) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 974899) (lf 828759092217905172) (lf 974899) (lf 974899)) (lf 981901273039798283)) (node (node (lf 97318390292621) (lf 1117002666804641864) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1130525563669954602) (lf 1744981) (lf 1744981)) (lf 794689) (lf 900805695837372444)))) (node (node (node (node (lf 1597573) (lf 981870489130188828) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 8412724220483030745172) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1130512370469748792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 1140957193) (lf 1117009263874179112) (lf 1140957193) (lf 1140957193)) (node (lf 34638576115739) (lf 1130485978969063432) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 6493929528659879837704) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 120409073885339) (lf 7527172400960118521908) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 138001057775636) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 999876089398591500) (lf 61029808136231) (lf 61029808136231)) (lf 963856087935844363)) (node (node (lf 10846892702916925472774) (lf 1026922978078392378) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724033677) (lf 1130494776941264932) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 7305739400187512029210) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125352782102539))) (node (node (node (lf 11074084997) (lf 981879282806915112) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 1008923971792142422) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1130534361105285182) (lf 66526426882133) (lf 66526426882133)) (lf 3490077)) (node (node (lf 14161207443) (lf 126450951569448) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070832476190) (lf 1103489669972656136) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195735) (lf 7453178234893030866952) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 120956816408716) (lf 8265105214304626065460) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933703852103) (lf 1103478675795738646) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644882632) (lf 7674611223571009454092) (lf 16644882632) (lf 16644882632)) (lf 94565516541963)) (node (node (lf 31339370061833) (lf 981890280339488832) (lf 31339370061833) (lf 31339370061833)) (node (lf 1958111) (lf 1130525563267301412) (lf 1958111) (lf 1958111)) (node (lf 2023639) (lf 7674674290458467172394) (lf 2023639) (lf 2023639)) (lf 85769020833820))) (node (node (node (lf 13422895236) (lf 900822184887795752) (lf 13422895236) (lf 13422895236)) (node (lf 134152768102564) (lf 1026940570264436826) (lf 134152768102564) (lf 134152768102564)) (node (lf 119311441764553) (lf 1130534361642156102) (lf 119311441764553) (lf 119311441764553)) (lf 3440941)) (node (node (lf 3825393685) (lf 864785693971841068) (lf 3825393685) (lf 3825393685)) (node (lf 5033746499) (lf 1130488178260787212) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764496) (lf 6789194527430081380360) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391845)) (node (node (lf 6510092321) (lf 98964503085108) (lf 6510092321) (lf 6510092321)) (node (lf 14564270277) (lf 1130496975293464602) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324327) (lf 855768595756695572) (lf 69826438324327) (lf 69826438324327)) (lf 954873077803057163)) (node (node (lf 102266125508770) (lf 954873079682203720) (lf 102266125508770) (lf 102266125508770)) (node (lf 5839167571) (lf 1130522264866586662) (lf 5839167571) (lf 5839167571)) (node (lf 8523735103) (lf 7674737355146901635140) (lf 8523735103) (lf 8523735103)) (lf 810733703289798684))) (node (node (node (lf 112710479093893) (lf 1116998268757737512) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107986675349635222) (lf 125352782200932) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909905947) (lf 7453115184498247565320) (lf 52232909905947) (lf 52232909905947)) (lf 3473723)) (node (node (lf 5973155873) (lf 1035922479812231212) (lf 5973155873) (lf 5973155873)) (node (lf 125907840311491) (lf 1130517865075179532) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542276) (lf 8191246156226359771144) (lf 195719848542276) (lf 195719848542276)) (lf 3473779)) (node (node (lf 1351717) (lf 918836586081779770) (lf 1351717) (lf 1351717)) (node (lf 119860459299010) (lf 134702522892320) (lf 119860459299010) (lf 119860459299010)) (node (lf 1666396739890462770) (lf 999900278654697492) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116556688949259)) (node (node (lf 130303739125901) (lf 9150539935839179931724) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522401300) (lf 1130507971886301232) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3219847) (lf 918820093004709916))))) (node (node (node (node (node (lf 155653) (lf 954848890426392604) (lf 155653) (lf 155653)) (node (lf 1062946280693907620) (lf 9150611993433217990732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 1103492971191943216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 112161729912964) (lf 1026930672914726952) (lf 112161729912964) (lf 112161729912964)) (node (lf 3825639465) (lf 126452293828710) (lf 3825639465) (lf 3825639465)) (node (lf 1558295504352788506) (lf 792708304429285384) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887)) (node (node (lf 50029725442067) (lf 94566456623148) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111478853765) (lf 137998775795732) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789637) (lf 738667307118788620) (lf 15369789637) (lf 15369789637)) (lf 3449251)) (node (node (lf 55528894341157) (lf 8265105217603160948794) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 134703462531104) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1071971067906097172) (lf 2007219) (lf 2007219)) (lf 1008926169741606923))) (node (node (node (lf 1089541) (lf 1035913683316555804) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 1026937271729553492) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 1103503966845255736) (lf 119311441649815) (lf 119311441649815)) (lf 3227927)) (node (node (lf 3288473609) (lf 117656200593448) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 1130493675550572552) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 7453160220494521352200) (lf 14832738461) (lf 14832738461)) (lf 3375437)) (node (node (lf 119859250946194) (lf 918833288486420532) (lf 119859250946194) (lf 119859250946194)) (node (lf 12027736550504451858438) (lf 138002668584980) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911015) (lf 7453178237092054122508) (lf 16040911015) (lf 16040911015)) (lf 94560953106439)) (node (node (lf 15503515811) (lf 102263037968442) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 1130504672546062372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 1071964470836232224) (lf 8523817079) (lf 8523817079)) (lf 8456585227))) (node (node (node (lf 882795696314450053) (lf 864790088797028392) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12550824083) (lf 1035945570495938646) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 1103500669115629636) (lf 8120901719) (lf 8120901719)) (lf 3293473)) (node (node (lf 5704491029) (lf 136347495825448) (lf 5704491029) (lf 5704491029)) (node (lf 4362592305) (lf 1130514566271811592) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 936823494652723208) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 6375612447) (lf 981883682330198068) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 1103489670912180246) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545428901930) (lf 8191264172823892541452) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1026919677798285323)) (node (node (lf 58827831877675) (lf 1035933474928508992) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 1103478676869480486) (lf 62128917192781) (lf 62128917192781)) (node (lf 1121531563521802424) (lf 7674728341350577111096) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 774704905331245084))) (node (node (node (lf 352267) (lf 102261695397928) (lf 352267) (lf 352267)) (node (lf 12819308695) (lf 1117012562409242714) (lf 12819308695) (lf 12819308695)) (node (lf 123709622493385) (lf 1103512764146368586) (lf 123709622493385) (lf 123709622493385)) (lf 3244337)) (node (node (lf 3825393673) (lf 8412670155297269645356) (lf 3825393673) (lf 3825393673)) (node (lf 14161600707) (lf 1130496974353940492) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 8191183105831576469512) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 2886000675) (lf 8043645209526441345082) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 1130517866014703642) (lf 14027399305) (lf 14027399305)) (node (lf 1958118) (lf 101158828113940) (lf 1958118) (lf 1958118)) (lf 963882476215304203)) (node (node (lf 24741897609229) (lf 9150548940839411433544) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1130500274902138922) (lf 14430150867) (lf 14430150867)) (lf 1040481) (lf 837755300114546716)))) (node (node (node (node (lf 548875) (lf 8265105201110486532124) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 1117004866230616140) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269854716100) (lf 1103500667773452336) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3326217)) (node (node (lf 253969) (lf 1026932871938015272) (lf 253969) (lf 253969)) (node (lf 8120705081) (lf 136347898544234) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029609626) (lf 936823494652624904) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227973)) (node (node (lf 50031738707987) (lf 7896071253637961613364) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182341) (lf 134701180551188) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 828739301008375820) (lf 15906676901) (lf 15906676901)) (lf 3219847)) (node (node (lf 125905692565637) (lf 8486484160886587736122) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 138002668584992) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 936831191234117654) (lf 2023603) (lf 2023603)) (lf 119854284357643))) (node (node (node (lf 4630585349) (lf 85770363551772) (lf 4630585349) (lf 4630585349)) (node (lf 91882494649641645491159056) (lf 1117009264277127252) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571222) (lf 1130511271360757822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522841)) (node (node (lf 5436219409) (lf 119854284357672) (lf 5436219409) (lf 5436219409)) (node (lf 9224227823600260169882) (lf 1130496974085505032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 8781325793804024987656) (lf 69825498701911) (lf 69825498701911)) (lf 3211601)) (node (node (lf 15944730714125) (lf 8412670159695316156468) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503777987) (lf 1130488178931875862) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 936825693675978764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126450682626059)) (node (node (lf 22542605918217) (lf 900825486107148352) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827025) (lf 1103490771363348516) (lf 1827025) (lf 1827025)) (node (lf 8523800663) (lf 6789167521225479897124) (lf 8523800663) (lf 8523800663)) (lf 136347898544139))) (node (node (node (lf 581639) (lf 963869282075574312) (lf 581639) (lf 581639)) (node (lf 1387139475112869924) (lf 1117010363788755030) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426865737) (lf 1130534361507938372) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 1237015) (lf 810742498443296812) (lf 1237015) (lf 1237015)) (node (lf 12953567416) (lf 1130522262853320712) (lf 12953567416) (lf 12953567416)) (node (lf 53332689952801) (lf 6493992579054663139336) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 4228112407) (lf 1008905281033994292) (lf 4228112407) (lf 4228112407)) (node (lf 110514274869385) (lf 1103496267982045206) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 792716001010696212) (lf 15906676909) (lf 15906676909)) (lf 954865381221548043)) (node (node (lf 90068884478223274941366282) (lf 1116998268758130752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078755344) (lf 1103489671985922086) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056413) (lf 7674737348549831868472) (lf 2056413) (lf 2056413)) (lf 7896017197248293535772))) (node (node (node (lf 42333143932933) (lf 954868679756480552) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819259543) (lf 1117012562812010586) (lf 12819259543) (lf 12819259543)) (node (lf 9150593986187843240136) (lf 1130534362313244752) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3391797)) (node (node (lf 3825475605) (lf 8412679162496524402732) (lf 3825475605) (lf 3825475605)) (node (lf 46734412161093) (lf 1130504670935449612) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 15235063971) (lf 864793391492759610) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 134701180551200) (lf 58829979623499) (lf 58829979623499)) (node (lf 7583965233) (lf 792723697592205332) (lf 7583965233) (lf 7583965233)) (lf 112157702848523)) (node (node (lf 1351104630041640972) (lf 1008916275210747976) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 1130512369530224682) (lf 14698602707) (lf 14698602707)) (lf 991297) (lf 7896107269240841109532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486484144393913319452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 963886876946251860) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 1130507972423172152) (lf 52232641470535) (lf 52232641470535)) (lf 3326221)) (node (node (lf 385031) (lf 1008922871206674472) (lf 385031) (lf 385031)) (node (lf 16711688377) (lf 134699301371912) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 5682272789415183171592) (lf 14832853205) (lf 14832853205)) (lf 3260743)) (node (node (lf 85232590957989897410068490) (lf 864790092018352180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 138000118136852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 909804095509004300) (lf 1892455) (lf 1892455)) (lf 837755296490422283)) (node (node (lf 1026919682161262724) (lf 1008908578629353530) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713566560397) (lf 134706147213344) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 828746997589868570) (lf 1859795) (lf 1859795)) (lf 123153758814219))) (node (node (node (lf 4630683653) (lf 837764092583575592) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 9150566962934502342742) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1103496270666399806) (lf 1777753) (lf 1777753)) (lf 3326235)) (node (node (lf 1812127763) (lf 125351842578472) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893935505438) (lf 1130504670667014152) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913288357932669026334) (lf 6789095448238279049224) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 9150539922645040398388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453701) (lf 1130493676490096662) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 7231889365801174908940) (lf 16711983305) (lf 16711983305)) (lf 963864884028997643)) (node (node (lf 31339370061861) (lf 954868682575216704) (lf 31339370061861) (lf 31339370061861)) (node (lf 1958091) (lf 1103496268921569316) (lf 1958091) (lf 1958091)) (node (lf 2040055) (lf 7969822193439333613606) (lf 2040055) (lf 2040055)) (lf 963856087935942684))) (node (node (node (lf 79791760605864921497911300) (lf 98963563118632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387139475112755220) (lf 1008926171754922074) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8120967257) (lf 1103500669249847366) (lf 8120967257) (lf 8120967257)) (lf 3195179)) (node (node (lf 14362534034) (lf 7822257251347178405932) (lf 14362534034) (lf 14362534034)) (node (lf 1597507) (lf 134699569807372) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 6789149491433807593480) (lf 123710025212121) (lf 123710025212121)) (lf 3318163)) (node (node (lf 53328528777233) (lf 1035926877858742324) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490512009) (lf 1130534358420930582) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574827) (lf 765696601867108372) (lf 69826572574827) (lf 69826572574827)) (lf 105560632983563)) (node (node (lf 102266125508770) (lf 9150503904843137646664) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085556937) (lf 1130514568285077542) (lf 123709085556937) (lf 123709085556937)) (node (lf 137455329968348) (lf 7969930289725995352120) (lf 137455329968348) (lf 137455329968348)) (lf 810733701947621404))) (node (node (node (lf 81000834017446539126980612) (lf 1035933474257109032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855785096216887446) (lf 1117015861346893920) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1117015867454570696) (lf 1130534363252768862) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522869)) (node (node (lf 5973155861) (lf 9150611975841031946284) (lf 5973155861) (lf 5973155861)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 7453376393276635529224) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 12013887651) (lf 8043699252721969889338) (lf 12013887651) (lf 12013887651)) (node (lf 12175328519691929477130) (lf 138000118136864) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 811091) (lf 882806686598234132) (lf 811091) (lf 811091)) (lf 1026937269984591883)) (node (node (lf 130304007577771) (lf 109959619412040) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522516036) (lf 1130534359763107882) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162371) (lf 7822338307344378200092)))) (node (node (node (node (lf 1335443) (lf 8412724189696705167388) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1008922872280514644) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 1130514569493037112) (lf 119311441748119) (lf 119311441748119)) (lf 3260687)) (node (node (lf 2214731789) (lf 116556688949288) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 1130488177992351752) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 6789077433839769534472) (lf 15101305037) (lf 15101305037)) (lf 3195211)) (node (node (lf 120409073868947) (lf 900818889037381684) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 138001460477972) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 1071933684510261260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 981870486713761803)) (node (node (lf 88859811084653856798556166) (lf 1035930175990972474) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1130496975964553252) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 7674674281662374150170) (lf 2040053) (lf 2040053)) (lf 126451354222603))) (node (node (node (lf 13221568645) (lf 94565113888808) (lf 13221568645) (lf 13221568645)) (node (lf 1532083) (lf 9150593984532266614870) (lf 1532083) (lf 1532083)) (node (lf 5973401685) (lf 1103490773510832196) (lf 5973401685) (lf 5973401685)) (lf 3522845)) (node (node (lf 14161240211) (lf 126451354222632) (lf 14161240211) (lf 14161240211)) (node (lf 12953575611) (lf 1130511267736879112) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 8191047997842755108872) (lf 15101321435) (lf 15101321435)) (lf 3539285)) (node (node (lf 14765236364) (lf 963869283820683316) (lf 14765236364) (lf 14765236364)) (node (lf 44535120453641) (lf 1130500273559961622) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644866248) (lf 6789194529629104635916) (lf 16644866248) (lf 16644866248)) (lf 94566456066059)) (node (node (lf 10920724719606218129416) (lf 1008911877164236864) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1071978771065159878) (lf 1103512761596231716) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2039929) (lf 7969903260431649685546) (lf 2039929) (lf 2039929)) (lf 85769423487004))) (node (node (node (lf 13422895236) (lf 954865381221548072) (lf 13422895236) (lf 13422895236)) (node (lf 12819308723) (lf 1035947768177016922) (lf 12819308723) (lf 12819308723)) (node (lf 136903762043093) (lf 1103496271471706186) (lf 136903762043093) (lf 136903762043093)) (lf 3457325)) (node (node (lf 5972877333) (lf 7822320301741961707564) (lf 5972877333) (lf 5972877333)) (node (lf 13356277955) (lf 137998104789004) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095064) (lf 7231952413996934955016) (lf 123709958095064) (lf 123709958095064)) (lf 3424613)) (node (node (lf 87046201075363972919820304) (lf 1116991671688364084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502109321) (lf 1130500273828397082) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 891797393312530452) (lf 69826438324271) (lf 69826438324271)) (lf 981894675969933323)) (node (node (lf 12483649698) (lf 9150539933640156676168) (lf 12483649698) (lf 12483649698)) (node (lf 6107603027) (lf 1130525563401519142) (lf 6107603027) (lf 6107603027)) (node (lf 8523604031) (lf 7969885260326791331908) (lf 8523604031) (lf 8523604031)) (lf 7527109337371195686940))) (node (node (node (lf 112711552835717) (lf 105561572507688) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287171734) (lf 1117018060370149476) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909840411) (lf 675614712372822024) (lf 52232909840411) (lf 52232909840411)) (lf 3506491)) (node (node (lf 5973155849) (lf 1035922480751755308) (lf 5973155849) (lf 5973155849)) (node (lf 125908377182403) (lf 1130525561656688652) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 7969930263337716285448) (lf 195719848542244) (lf 195719848542244)) (lf 3506547)) (node (node (lf 29140078338083) (lf 918836587021303866) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 138001057775648) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1071964470836232212) (lf 2023669) (lf 2023669)) (lf 981902372551442443)) (node (node (lf 97318390243469) (lf 9150548943038434689100) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237843) (lf 1103489672657010736) (lf 121510599237843) (lf 121510599237843)) (lf 3227907) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 286725) (lf 9150539909450900865052) (lf 286725) (lf 286725)) (node (lf 1062946280693907596) (lf 1117004865827848268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098999269854716114) (lf 1130514568956166192) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3211529)) (node (node (lf 112161730035853) (lf 109958679560232) (lf 112161730035853) (lf 112161730035853)) (node (lf 66524279119913) (lf 1117019159881777254) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 828737101985120264) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 50031738724379) (lf 1116987274044571692) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 137999044263956) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 747674506507747340) (lf 15369789605) (lf 15369789605)) (lf 3506553)) (node (node (lf 88253503491431971867082756) (lf 963872582355566650) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920104516) (lf 138001997414432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056439) (lf 828744798566613014) (lf 2056439) (lf 2056439)) (lf 1026940568519524363))) (node (node (node (lf 872488965) (lf 1035913683719208988) (lf 872488965) (lf 872488965)) (node (lf 91880723694654925561987088) (lf 1117009263874359380) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976533143) (lf 1130525564609478712) (lf 122609976533143) (lf 122609976533143)) (lf 3277079)) (node (node (lf 5435957257) (lf 1008926169741606952) (lf 5435957257) (lf 5435957257)) (node (lf 1126004372998078634) (lf 1103473177297993736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 1286173) (lf 7896161325630509187124) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 134704670638100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 7674539165976971395084) (lf 16577781959) (lf 16577781959)) (lf 94560953106443)) (node (node (lf 15436406946) (lf 1116994970223247418) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898083468) (lf 1103486373316771876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 999907975236206624) (lf 8121147495) (lf 8121147495)) (lf 136347495825419))) (node (node (node (lf 73735) (lf 900818886352863272) (lf 73735) (lf 73735)) (node (lf 1482805) (lf 1117010363385987158) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1103503967650562116) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 5704687637) (lf 8456634408) (lf 5704687637) (lf 5704687637)) (node (lf 4362592289) (lf 1103496267042521096) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 972852292208558088) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 2080595991) (lf 9150566944242804670516) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 1103490770423824406) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 8191291194421656813580) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98963563118603)) (node (node (lf 58827831894059) (lf 1035933475868033088) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 1130500274633703462) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 8191237175415384080440) (lf 2056411) (lf 2056411)) (lf 774704906270769180))) (node (node (node (lf 614411) (lf 102262098051112) (lf 614411) (lf 614411)) (node (lf 12416508055) (lf 119855224012890) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930389) (lf 1130534361910591562) (lf 136904298930389) (lf 136904298930389)) (lf 3309873)) (node (node (lf 5972877321) (lf 954857686519414828) (lf 5972877321) (lf 5972877321)) (node (lf 15235342531) (lf 1103478675124649996) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 8781478916191355863048) (lf 7181475939) (lf 7181475939)) (lf 3359083)) (node (node (lf 11208532131) (lf 8265006138411358617658) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 1130522264061280282) (lf 14564270217) (lf 14564270217)) (node (lf 7584211025) (lf 107756703186964) (lf 7584211025) (lf 7584211025)) (lf 981896874993221643)) (node (node (lf 26941055082509) (lf 963880279876485192) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1130504672948715562) (lf 14698586323) (lf 14698586323)) (lf 1040449) (lf 837755301054070812)))) (node (node (node (node (lf 286739) (lf 9150548916650155622428) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 8265105231896812109908) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 1130525564072607792) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 385041) (lf 1117004865827602472) (lf 385041) (lf 385041)) (node (lf 8120639529) (lf 136347898544240) (lf 8120639529) (lf 8120639529)) (node (lf 9224362949183415074970) (lf 972852292208459784) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439)) (node (node (lf 85231410240267290920763402) (lf 8043645206227906461748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167502018) (lf 137999715434516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 855760899175251980) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 810742502000967812) (lf 981886980462428218) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 134704670638112) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 972859988789952534) (lf 2056419) (lf 2056419)) (lf 123152416636939))) (node (node (node (lf 1409392645) (lf 1116978477548830748) (lf 1409392645) (lf 1409392645)) (node (lf 12886352044) (lf 8412697199984778100822) (lf 12886352044) (lf 12886352044)) (node (lf 9076770979996205891734) (lf 1103490773108179006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195163)) (node (node (lf 1204243) (lf 119855223881768) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1103478674856214536) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 6051225685288554807304) (lf 69825364451415) (lf 69825364451415)) (lf 3244369)) (node (node (lf 18143888187405) (lf 8486457135990288580660) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 134700240994326) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711999717) (lf 6789140486433576091660) (lf 16711999717) (lf 16711999717)) (lf 7516520459)) (node (node (lf 31339370061863) (lf 900825487046672448) (lf 31339370061863) (lf 31339370061863)) (node (lf 1958097) (lf 1130512369127571492) (lf 1958097) (lf 1958097)) (node (lf 7986798679) (lf 7453250307880231714852) (lf 7986798679) (lf 7986798679)) (lf 774704900767809564))) (node (node (node (lf 1122313) (lf 981883680853491752) (lf 1122313) (lf 1122313)) (node (lf 1387139475112869908) (lf 8412724223781565628506) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5973385289) (lf 1130514570432561222) (lf 5973385289) (lf 5973385289)) (lf 3309863)) (node (node (lf 5838725143) (lf 9150395803058917769260) (lf 5838725143) (lf 5838725143)) (node (lf 12953567408) (lf 1130525561388253192) (lf 12953567408) (lf 12953567408)) (node (lf 6510338081) (lf 6789140484234552836104) (lf 6510338081) (lf 6510338081)) (lf 3539291)) (node (node (lf 6375596055) (lf 1026919678603984948) (lf 6375596055) (lf 6375596055)) (node (lf 14027399367) (lf 1130517865746268182) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 828744798566531092) (lf 15906480301) (lf 15906480301)) (lf 963872580610506763)) (node (node (lf 90068884532267570048622602) (lf 105561572900928) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078722576) (lf 1103490771497566246) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007277) (lf 8191246182614638837816) (lf 2007277) (lf 2007277)) (lf 8043591149838238384156))) (node (node (node (lf 42334217805837) (lf 963875879145439272) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819161239) (lf 1026943868799320160) (lf 12819161239) (lf 12819161239)) (node (lf 1008925627905638600) (lf 1130525566756962392) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3424565)) (node (node (lf 5972959253) (lf 963864885774172204) (lf 5972959253) (lf 5972959253)) (node (lf 55530505183301) (lf 1103486371706159116) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 7674728314962298044424) (lf 15369789635) (lf 15369789635)) (lf 3506539)) (node (node (lf 11476983971) (lf 7527172404258653405242) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 137999715434528) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 828752495148040212) (lf 974947) (lf 974947)) (lf 112158642372619)) (node (node (lf 1351106279510409228) (lf 9150593976835685220424) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 1130514568553513002) (lf 14430134467) (lf 14430134467)) (lf 925793) (lf 8043681221830785957916)))) (node (node (node (node (lf 1204357) (lf 981870487788011548) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 9150566961834990714964) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1103489673193881656) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 385055) (lf 1026937269984591912) (lf 385055) (lf 385055)) (node (lf 136352328261812) (lf 137997836255240) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832853197) (lf 675614713043927048) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 102814874558611) (lf 9150449850652492824628) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 134701985955860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 936825693675880460) (lf 61029808365639) (lf 61029808365639)) (lf 918820090991050763)) (node (node (lf 8412526040113556504708) (lf 1008908579568877626) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 138004682096672) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 936833390257373210) (lf 1859763) (lf 1859763)) (lf 125351439925259))) (node (node (node (lf 4630814725) (lf 864785690750451752) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 981902374967394390) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1130517868430622782) (lf 53332287348821) (lf 53332287348821)) (lf 3440925)) (node (node (lf 10403111059) (lf 1117018059967332392) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608856825886) (lf 1103486371437723656) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357932668993566) (lf 7010456377123196321800) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3424597)) (node (node (lf 14765236378) (lf 954862085505450036) (lf 14765236378) (lf 14765236378)) (node (lf 48933166964805) (lf 1130494776001740822) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644882660) (lf 7305676342096147333132) (lf 16644882660) (lf 16644882660)) (lf 1026915279751708683)) (node (node (lf 26940786647049) (lf 8265123235300205346880) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827015) (lf 1130517866685792292) (lf 1827015) (lf 1827015)) (node (lf 16577781975) (lf 6789194546121779052586) (lf 16577781975) (lf 16577781975)) (lf 981870486713860124))) (node (node (node (lf 1122436) (lf 1116991671687872552) (lf 1122436) (lf 1122436)) (node (lf 134152768102578) (lf 1026940569324912730) (lf 134152768102578) (lf 134152768102578)) (node (lf 8120901705) (lf 1130525565549002822) (lf 8120901705) (lf 8120901705)) (lf 3309867)) (node (node (lf 2214780949) (lf 7896044227642150830124) (lf 2214780949) (lf 2214780949)) (node (lf 4765294659) (lf 137998104690700) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 7453250292487068925960) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 53330676293661) (lf 1035926878798266420) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399365) (lf 137999044313114) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574823) (lf 792718200033984532) (lf 69826572574823) (lf 69826572574823)) (lf 105561572507655)) (node (node (lf 11544125602) (lf 7896161336625625464904) (lf 11544125602) (lf 11544125602)) (node (lf 123159329734856) (lf 1103496269055787046) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523800671) (lf 8191291218610912624696) (lf 8523800671) (lf 8523800671)) (lf 810733702350274588))) (node (node (node (lf 81000834017453136398098442) (lf 105560230330408) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1107989974287270054) (lf 1117018059967381604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117015867454554312) (lf 630578715964833800) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035)) (node (node (lf 3825475593) (lf 1026915281496997932) (lf 3825475593) (lf 3825475593)) (node (lf 117111478853827) (lf 1130514566540247052) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 7674737322161552801800) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3482023)) (node (node (lf 15235113123) (lf 8486421110491804434490) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519691862294538) (lf 134701985955872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 811059) (lf 891813885987192852) (lf 811059) (lf 811059)) (lf 116555346771979)) (node (node (lf 95119232770189) (lf 1117002667207360584) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 1103483075587145776) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3187075) (lf 8043699236229295472668)))) (node (node (node (node (lf 1597587) (lf 9150593952646429409308) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 9150593983432754987092) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1103496270263746616) (lf 122610110881991) (lf 122610110881991)) (lf 3293455)) (node (node (lf 3288473613) (lf 981902372551442472) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 134699301470216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304989) (lf 7010438362724686807048) (lf 15101304989) (lf 15101304989)) (lf 3244363)) (node (node (lf 102265051635858) (lf 900818889976905780) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027664485213765386246) (lf 134703328296980) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15504007367) (lf 6125012663782550487052) (lf 15504007367) (lf 15504007367)) (lf 85769423388683)) (node (node (lf 10847144904496058220550) (lf 1035930176393625658) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886822541) (lf 1103478676735262756) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 8191210137324945391642) (lf 2007269) (lf 2007269)) (lf 126452293746699))) (node (node (node (lf 11074117765) (lf 94565516541992) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 1026938370301657174) (lf 1466531) (lf 1466531)) (node (lf 6510288983) (lf 1130512371275055172) (lf 6510288983) (lf 6510288983)) (lf 3178785)) (node (node (lf 945853788618670227) (lf 126452293746728) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12886466746) (lf 1103490769484300296) (lf 12886466746) (lf 12886466746)) (node (lf 15101321431) (lf 828737101985218568) (lf 15101321431) (lf 15101321431)) (lf 3359063)) (node (node (lf 2214846491) (lf 9150548929844295155764) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 1103483073842315286) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 7453277316283856453644) (lf 61030076604459) (lf 61030076604459)) (lf 954862082686615563)) (node (node (lf 1400875) (lf 1008911878103760960) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1130534359360454692) (lf 1712209) (lf 1712209)) (node (lf 1693419988264353848) (lf 8191264189316566958122) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 85770363011100))) (node (node (node (lf 1638537) (lf 963872580610506792) (lf 1638537) (lf 1638537)) (node (lf 12416606375) (lf 1035947768579670106) (lf 12416606375) (lf 12416606375)) (node (lf 123709622509769) (lf 1130517869235929162) (lf 123709622509769) (lf 123709622509769)) (lf 3506477)) (node (node (lf 2214780937) (lf 7896107278036934131756) (lf 2214780937) (lf 2214780937)) (node (lf 13624713411) (lf 1130493675819008012) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095056) (lf 7305739390291907379208) (lf 123709958095056) (lf 123709958095056)) (lf 3457381)) (node (node (lf 1335331) (lf 98964503134260) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 1130507970409906202) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143666995246) (lf 936833390257324052) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 109958276907019)) (node (node (lf 1417261) (lf 954873080621727816) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1103512761730449446) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 7969930296323065118788) (lf 69826438225983) (lf 69826438225983)) (lf 8043618171436002656284))) (node (node (node (lf 112711552966797) (lf 918844280247222312) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989973884518550) (lf 126451354255462) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558297154224275530) (lf 693629111150739464) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522875)) (node (node (lf 10330573028833030750228) (lf 94565517049900) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 117111747322053) (lf 1103512759985618956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 675616911396077580) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 29140078370853) (lf 954865383100809274) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 134702925594656) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 909835981346619412) (lf 2056437) (lf 2056437)) (lf 1008923970718318603)) (node (node (lf 130304007577765) (lf 9150566957436944203852) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 1130511270421233712) (lf 119311307530437) (lf 119311307530437)) (lf 3252619) (lf 8412670146501176623132))))) (node (node (node (node (node (lf 548869) (lf 954848891365916700) (lf 548869) (lf 548869)) (node (lf 1062944631225090188) (lf 1117004865827897420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109380) (lf 1103496269726875696) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227913)) (node (node (lf 918828892453707908) (lf 109959619084328) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 136347495825514) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675210) (lf 891787497707831304) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 50029859659795) (lf 837768494254080052) (lf 50029859659795) (lf 50029859659795)) (node (lf 117111747289221) (lf 16441933844) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497681061) (lf 765688905285664780) (lf 130307497681061) (lf 130307497681061)) (lf 3539321)) (node (node (lf 125905692565667) (lf 963872583295090746) (lf 125905692565667) (lf 125905692565667)) (node (lf 12248998395249496195084) (lf 138002265882656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 882787994900365334) (lf 2023651) (lf 2023651)) (lf 119853881704455))) (node (node (node (lf 1409359877) (lf 1035913684658733084) (lf 1409359877) (lf 1409359877)) (node (lf 91882494582086001678942224) (lf 1117009263874408532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 1130534360702631992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326231)) (node (node (lf 3288604689) (lf 1035947767908483112) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998078618) (lf 1130494775062216712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 7969669054559328321544) (lf 53332690034775) (lf 53332690034775)) (lf 3490125)) (node (node (lf 18143888236565) (lf 8043735278220454035508) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430052551) (lf 134706147213332) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 8781343810401557757964) (lf 16577781927) (lf 16577781927)) (lf 112155286634507)) (node (node (lf 26940786663461) (lf 102263038017594) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712331) (lf 1130507971080994852) (lf 1712331) (lf 1712331)) (node (lf 8121147479) (lf 6494001601647080685604) (lf 8121147479) (lf 8121147479)) (lf 8456634379))) (node (node (node (lf 188423) (lf 918833285130780712) (lf 188423) (lf 188423)) (node (lf 29140480991253) (lf 1117010363386036310) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 1130525565414785092) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 46732801187861) (lf 136347898544168) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477601) (lf 1130517864806744072) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018337) (lf 999873890375434248) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 4228112411) (lf 981883683269722164) (lf 4228112411) (lf 4228112411)) (node (lf 12101460473106039095304) (lf 1130512368188047382) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13355938164155175485482) (lf 693636807732150292) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 98964502642699)) (node (node (lf 58827831861283) (lf 105560633327680) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632368042000) (lf 1130504672680280102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056379) (lf 8781532985775163473976) (lf 2056379) (lf 2056379)) (lf 6862999529118679597084))) (node (node (node (lf 1155085) (lf 102263037575208) (lf 1155085) (lf 1155085)) (node (lf 16577405079) (lf 1117012562409291866) (lf 16577405079) (lf 16577405079)) (node (lf 136903762026697) (lf 1130525566220091472) (lf 136903762026697) (lf 136903762026697)) (lf 3326257)) (node (node (lf 5973155863) (lf 9150539918246993887276) (lf 5973155863) (lf 5973155863)) (node (lf 14161633475) (lf 1130500272888872972) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 7453340364479616499720) (lf 6778806339) (lf 6778806339)) (lf 3391851)) (node (node (lf 11476967587) (lf 864793390150582330) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1130525562596212762) (lf 1663051) (lf 1663051)) (node (lf 7584210993) (lf 114354578259988) (lf 7584210993) (lf 7584210993)) (lf 1026932871938015243)) (node (node (lf 1351106279510458404) (lf 981894677043822664) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 1130507971483648042) (lf 14295916739) (lf 14295916739)) (lf 991345) (lf 8043645193033766928412)))) (node (node (node (node (lf 548883) (lf 963856090620674076) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 963886876006727764) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1103512762401538096) (lf 52232775721031) (lf 52232775721031)) (lf 3195149)) (node (node (lf 385035) (lf 963886874261880872) (lf 385035) (lf 385035)) (node (lf 12953526453) (lf 1103458883646619656) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956382669815962) (lf 999873890375335944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 8412580087702768582708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 134701314785300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 882782497342128140) (lf 130307497435301) (lf 130307497435301)) (lf 3383707)) (node (node (lf 1026919682631049378) (lf 981886980865081402) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121510062301387) (lf 134705073340448) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056403) (lf 8781532967083465801750) (lf 2056403) (lf 2056403)) (lf 123152819290123))) (node (node (node (lf 2483134469) (lf 85770363600924) (lf 2483134469) (lf 2483134469)) (node (lf 1450156) (lf 981902373625217110) (lf 1450156) (lf 1450156)) (node (lf 9076798002144061472918) (lf 1130512370872401982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244315)) (node (node (lf 1543675923) (lf 123152819290152) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 1130500272620437512) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 6125012661583527231496) (lf 69825364451359) (lf 69825364451359)) (lf 3342673)) (node (node (lf 1279039888305635348) (lf 954862084163272756) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035945575462789314) (lf 137998775877654) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15504023753) (lf 7453223273088327909388) (lf 15504023753) (lf 15504023753)) (lf 8456044555)) (node (node (lf 26940786663433) (lf 8265060184905422045248) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663175) (lf 1103492970386636836) (lf 1663175) (lf 1663175)) (node (lf 16712130791) (lf 6789194542823244169252) (lf 16712130791) (lf 16712130791)) (lf 837755296490520604))) (node (node (node (lf 2751602697) (lf 1026919677798285352) (lf 2751602697) (lf 2751602697)) (node (lf 11363446580124630417428) (lf 1008926170412744794) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8120901717) (lf 1103496271203270726) (lf 8120901717) (lf 8120901717)) (lf 3326247)) (node (node (lf 10256777031044682629126) (lf 810742499382820908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624272048) (lf 1103512759717183496) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332287299617) (lf 6272640657369000624136) (lf 53332287299617) (lf 53332287299617)) (lf 3162463)) (node (node (lf 6375858207) (lf 9150611980239078457396) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614601) (lf 1103500666028621846) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307430383788) (lf 936831191234035732) (lf 130307430383788) (lf 130307430383788)) (lf 981886979388424203)) (node (node (lf 90068884532267569981440010) (lf 1116998269160849472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206733) (lf 1130512369261789222) (lf 15101206733) (lf 15101206733)) (node (lf 2007261) (lf 8781541992974418231352) (lf 2007261) (lf 2007261)) (lf 8412526031313100505116))) (node (node (node (lf 80999653353768227677749252) (lf 981890277923356712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577454231) (lf 1117015860944175200) (lf 16577454231) (lf 16577454231)) (node (lf 1117015867454570708) (lf 1103512765085892696) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3473717)) (node (node (lf 3825377289) (lf 9150566939844758159404) (lf 3825377289) (lf 3825377289)) (node (lf 55531042054213) (lf 1130507969470382092) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 7969876220142187741192) (lf 15369789603) (lf 15369789603)) (lf 3539307)) (node (node (lf 12013854883) (lf 900822187572265018) (lf 12013854883) (lf 12013854883)) (node (lf 12175256454401242972170) (lf 134701314785312) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 974931) (lf 828753594659684372) (lf 974931) (lf 974931)) (lf 963886874261880843)) (node (node (lf 97318390292645) (lf 1008916276150272072) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1130517867088445482) (lf 14430134419) (lf 14430134419)) (lf 925761) (lf 9150485866255372320796)))) (node (node (node (node (lf 1335429) (lf 9150566931048665137180) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 981901275455766612) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1103490772705525816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 9961448981879765155846) (lf 116555749425192) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1531963) (lf 1103464381204840456) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 6272568599774962565128) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 120407060603027) (lf 864790092957876276) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412670172896167501956) (lf 134702522892308) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780423) (lf 972854491231715340) (lf 65428391780423) (lf 65428391780423)) (lf 954848888546885643)) (node (node (lf 1026919682631049348) (lf 9150611983537613340730) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130306155323589) (lf 1103473179177041956) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 7231952423892539605018) (lf 1728691) (lf 1728691)) (lf 125351842578443))) (node (node (node (lf 9463472261) (lf 954857684640038952) (lf 9463472261) (lf 9463472261)) (node (lf 1482931) (lf 8412724221582542372950) (lf 1482931) (lf 1482931)) (node (lf 48934106603593) (lf 1130525565012131902) (lf 48934106603593) (lf 48934106603593)) (lf 3473693)) (node (node (lf 12013723795) (lf 125352782102568) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719620923834398) (lf 1130507969201946632) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913288357382577635358) (lf 7305604282303086018568) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3473749)) (node (node (lf 120956816408716) (lf 8043744285419708792884) (lf 120956816408716) (lf 120956816408716)) (node (lf 40136939708425) (lf 1130496975025029142) (lf 40136939708425) (lf 40136939708425)) (node (lf 15436906696) (lf 7453250294686092181516) (lf 15436906696) (lf 15436906696)) (lf 94565113888779)) (node (node (lf 31338833158153) (lf 981890279399964736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1958087) (lf 1103500666968145956) (lf 1958087) (lf 1958087)) (node (lf 2023655) (lf 7453277332776530870314) (lf 2023655) (lf 2023655)) (lf 1008892084880736284))) (node (node (node (lf 13422895236) (lf 98964502642728) (lf 13422895236) (lf 13422895236)) (node (lf 134152566751396) (lf 9150612001129799385178) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509781) (lf 1103512763877933126) (lf 123709622509781) (lf 123709622509781)) (lf 3375405)) (node (node (lf 1543675913) (lf 8043618180232095678508) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 1103464381473275916) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 8191120055436793167880) (lf 123709890961617) (lf 123709890961617)) (lf 3375461)) (node (node (lf 4362346513) (lf 98963563561012) (lf 4362346513) (lf 4362346513)) (node (lf 114912455598217) (lf 1130494776270176282) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 828746997589819412) (lf 69826572574767) (lf 69826572574767)) (lf 105561572507659)) (node (node (lf 12483657899) (lf 8265096218100487585864) (lf 12483657899) (lf 12483657899)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 8523735135) (lf 8781587028970692018232) (lf 8523735135) (lf 8523735135)) (lf 9150395794262824747036))) (node (node (node (lf 95118293049477) (lf 105560632983592) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287270038) (lf 1117018059967430756) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 5534653800828964536328) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 5972959241) (lf 1035922479409578028) (lf 5972959241) (lf 5972959241)) (node (lf 125907571876035) (lf 1103496267310956556) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 918836585679126586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 138000520839200) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 936849882931986452) (lf 679987) (lf 679987)) (lf 116555749425163)) (node (node (lf 130303739125925) (lf 954875278705459276) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 1103486374122078256) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139) (lf 8486421093999130017820)))) (node (node (node (node (lf 1597603) (lf 1008892086894460956) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1008922873220038740) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 1130517868027969592) (lf 135804653084887) (lf 135804653084887)) (lf 3326223)) (node (node (lf 5435957261) (lf 1008923970718318632) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 137997836353544) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (lf 3260747)) (node (node (lf 119857237680274) (lf 7822338320538517733428) (lf 119857237680274) (lf 119857237680274)) (node (lf 12027736542807803314182) (lf 134703462531092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007335) (lf 6789095450437302304780) (lf 15504007335) (lf 15504007335)) (lf 1116978477548142599)) (node (node (lf 10847144907794660253702) (lf 1035930177333149754) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898132676) (lf 1130500274499485732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007253) (lf 828753594659684384) (lf 2007253) (lf 2007253)) (lf 7517061131))) (node (node (node (lf 13221601413) (lf 1116987273641295912) (lf 13221601413) (lf 13221601413)) (node (lf 1466515) (lf 9150611998930776129622) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 1103492972534120516) (lf 66526426882121) (lf 66526426882121)) (lf 3211553)) (node (node (lf 3556941843) (lf 7517061160) (lf 3556941843) (lf 3556941843)) (node (lf 1581121) (lf 1130512367248523272) (lf 1581121) (lf 1581121)) (node (lf 14967070935) (lf 882780298318970888) (lf 14967070935) (lf 14967070935)) (lf 3408215)) (node (node (lf 2214846487) (lf 963869284760207412) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852101) (lf 1130504671606538262) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098570) (lf 7453340366678639755276) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963869282075574283)) (node (node (lf 25841543503907) (lf 1026926275673751616) (lf 25841543503907) (lf 25841543503907)) (node (lf 53331750395977) (lf 1103475378334548006) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130777) (lf 7305793459875714990136) (lf 16712130777) (lf 16712130777)) (lf 8043555121041219354652))) (node (node (node (lf 106507) (lf 981886979388424232) (lf 106507) (lf 106507)) (node (lf 12416606359) (lf 1035947769519194202) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930391) (lf 1130522267282505802) (lf 136904298930391) (lf 136904298930391)) (lf 3522861)) (node (node (lf 3825475607) (lf 900814490990870572) (lf 3825475607) (lf 3825475607)) (node (lf 14161584323) (lf 1103473177566429196) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 7453313342881852227592) (lf 123709958062288) (lf 123709958062288)) (lf 3506533)) (node (node (lf 2617548835) (lf 1116991672091082804) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1130512368456482842) (lf 14564335817) (lf 14564335817)) (node (lf 13503584177088541573166) (lf 972862187813158932) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 109958679560203)) (node (node (lf 26941055131685) (lf 8265105225299742343240) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 1130534359494672422) (lf 6107586627) (lf 6107586627)) (node (lf 1040505) (lf 7969930297422576746566) (lf 1040505) (lf 1040505)) (lf 8264979100320919928860))) (node (node (node (lf 94568470126724) (lf 954873077803057192) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515577) (lf 1117019159479009382) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275482) (lf 74768938336264) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211583)) (node (node (lf 10330573028833030733832) (lf 1116987273641803820) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 125907840344261) (lf 1130534357749841932) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 693631310173995020) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375481)) (node (node (lf 55528357437477) (lf 9150539925943575281722) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 138001460477984) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 972886377069330452) (lf 2007267) (lf 2007267)) (lf 117655261069323)) (node (node (lf 130304007577741) (lf 981896877409255500) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1103490772168654896) (lf 121510330785989) (lf 121510330785989)) (lf 3318163) (lf 8486457122796149047324))))))
set_option maxRecDepth 524288 in
private def p25817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fb41d78bea9ddb018c76d4ee9835e029c4308edb81ba2cda430c04904223a02395ced50092309c1088e790b1a161476d8ecf153e06bc7748b87075e14ac5c285190e5622e445e8eeb0aa62dcc4308e389dd301241088065012e18642fe864b1dd22dcc775c5c703b6057473b4ee9809208447214ee782c63b9628c81a09dc70124721819f0a322faa770c6fd0c953b7e0d381af15453b760f281e117353b6e02a8ed98b96005401b80391c5639ac56d813716da2c245aa812b03ca069c3d646078dfa181a76bcac3075e2afa76ac2631cf23b4e59a8b7101aa2c42748c047012e3a440674ed18156025a33ac70f0ce939ee1d38e7a9d9f029c0518a9e9d9b04fc0a28b549d97077c56e4ec997a614646264ec78e16183a762c5c70b8a29a44d381c3021238e671c82269d8731441da8c668baf175c5324ec1807a01fa75fc0970c3217f4325819e9d371c2c3294e8f9d1e192a6ffc0491d3d29f62e38e9b14f923ee5e98ac31d3e028c6ff48f791ee23ec2a988f89d7b04f40948ebb812e01c475cc6150e12183275bc03700fd3ad62e3899f0aa6266a412c5c70b8a29744ce810510493a7602b8e878b9600dc09c46478c8e3a7c32685f50bfe2b0c34a8e9c8c8f171c2e28b5717a614f416c899b14b60c7c08486018d2e025c300861e8beb191c32685f50bfe180c34a8e869d6739ec10885c70b8a39f45ac8beb17de2aac2b48a5d133a0424758c0970c2a18642fa85fd0c061a44743ce8700a53abe16a8ead812e0c7c30c8eab8dfa1a42754c1f503ad3a9e32686d30d293a96024804b179d3a8e03182110b8e1714751856914fa29744ce81c3044e19842fa86150c8e025c74f810916ad3a8e5eb8c511d3e19342ff8695063e0b641d88c5c9d4305740ed4e9f82c6066a74ec2d9063d3a6e0e1899c9d330b6420a83249207006c0ed48fd8092171c0cc8e4302ba076c5f148f991f223f42ac89029d2f02b40598e2b16b137ce01c8df29d1b02ac7464e8b9d16025a74ac83b1082154c41e4e93939a271c2ac89c29d23188c747c6fd0c313a3604b85691d17187411486658bfe1992744c14502922d42743c007063d39f6030806316b139ee05580a3158d39e62e382bd04c20b42730c415019d18c6378863090c3171c0e188670ab22182613cc7104c2309c1368b5301be2e5272ec03700b139160c08a3698e339745de8e6117be31c40d58e7a98e339146384dfd9bfa0892638ce5d177a2f7c0af80491cc231c473c8c1103e22fcc03182131cfa39ca742c6fd1d07186404b4e81812e39fe30c85fd0c96390a73ece61172a028473dce5315a139e672e8bbd17be057c63885c90b8e087c10181db003638ac5b480611cee029c5ca4e77841a39d60248e739cae025a727ce4f0c8d397672e8b949ce308946fe81989cdf1c243234e5d9cc231c40fd803d0b8e0af41688e5d00aa2b42730cc711cd62e542e382bd05923982736c70b0c5939ae2e485c7040a39a61048e6582ce076a1c8c37b075e0e4c1c88c59189631ac16a83331cca0ec46394e678e121a32732c04b0292025c30a86190bea17f43548691078e129c18e4e638e16185a638cc71172a398661380eb1651395e72b861c9c7f025c71f863c98e3171c6388c111cbf0b2415e4c71832e2fcc63881df177a078457f8b951cb62b4472ec26301ba2d4a72dc03d00a9393e384860298e3396472d828f1cb2396c1648c111c9e31c40c78bbd034e09845ef4e5b9c9e31c46138e5b031e2ef40d9822f1821396e2c8857d04a939662e382bc9caf066472ac5ff0c99393e4208e4f0bca20d2729c03700a91b9e38686e69c9f393c728c22f05a1393e15f883b0b8e20cc0cb8bf3038a1c8c3928e4505922e546088e4d814e38ea725c64d012e17fc30e4e498b8e171472041978b8e075a0c7c18f002e065a723c35b00b539165ca85c70b8a04f409f8b691c822d4a048c0950122390e0b181989c8302d40914e3f8e12185271ec0ab1c77089471cc6611c6f17d430a80969c6b049c5944e3398b20ebc6324c7198e238cc5688e2f1c0138ce7168c710b8214b46138e33107a17844204e33836206dc5ef8bbd1c6305940d24e2f8b9216342be803900761442638ce2d18e216142be85c304c62d4c0708b949c5b389c716435780760d5a716c9050bc22402715c5c71c5317140914e278bbe179c4814e258b1e1614197842b876a10aa17ec59f05fa127c2014e179c2e19d20b8c59f08b6170a0b7c16f02e21662711c105025d3886380866b8e1a19aa70ec5a11c39387e2d6831b082d387611b82549c3716cc2cd82930b8538662cd83e308b6101270bc70f0cd138561ed83f49c2718d435ac7030d69384635886c38e1e1b0a35ec70f0d79383e31a866d8e0619b2706c3dd08fd382e00d801d09e9382621b8e0787b20fca702c015003a0c3a0b4c16902ce0aa2701c2a902ce0752700c36500b537fe1138dfd8c8e1c2433042a98b8e0aa2312c6f10c49149628e85250b3105ae0b4816b0b3110a61d784289bf70ec45664df986c2015a6fbc5870b2610aa367c7090d9d37d62e389a89be70d8c02c4df186ba01626f7c3c70d1a1c24354442f885e16242144ded958611ec566435786ae015a6f5c4a30ba51b6638686d89bd3126c2e94de786d6120a6f2c0bb023d378e1f383e90041378625383dd08f928061e083c51401) (q (ReplayFast.packedGroup 6 0x39de0718c1a95b3042c08281091cee2b6461b826304da2f6c1d68c250362011463380a51ef20ecc6304f7980c23de45f882131d013de6633836700c204042e585c91dd630347868afb074204dc1bf87b095b301842e3829b17e21c341d981db17b631840ae816704322ee40148ad91ee30eb46334ad9808a029404b86170e160edc2fb8ad918a939de1d68109020a11ec7b88e7700c20ecc7bbc0451862317413180a5183609b45e982131eeb058c0d88e729cef0eb41d980610202172c2e485c717da30c462e870d04c602940ed8bd3183605740d88e77180a3c3409b83a10f7613743db83c30f613dc623d8f7107663dce1db8c4c9ee30a6c08483ad08f601841d98f6f808a171c5c38bed18ba028438681db06762f4c0b3821917623db604b81ab00523dae30c860700a53da6639841516a53d9e1d38c669ecb0e9c6354f43986e30d423d8f429ec72fc45f7847b074e2fb27b0cc370bae30c27afc61f012d3d2614d85c71e913d765a8847b16913d567948f549e373c6c5a84ef39de62e1a778cef117093d6e6178c37075e11ec6184f599dde11ec5f84f578aa6263a7aacbe7042e30e259fcf5501ba03d459f4f5596f62cbe0718b2e9dd339f42e285c71eaa264408980b31dd13d56789829b166e2fc42ee8415096d3d4e0ee822e96272dcc0938b129ea30dec1e34f1983923c641594f4f802e06924c3c58f094a161418c84310b8a171c4c8898708f63d3620a8b4886eb14f41ba4f4b8b8a177423d88189e5308547944f498a7a17644d1436d842a0a6c007801102260db40e74f478bba0ae2758c0451d613d1620a8e909e870e9c61848d185820a6c4684f419e56083c5f34f3f8252132c3db4f3d9e7a086c10e8bc89e7b2f7c10c8c389e7706ac0cc4f39858226e279bc5c517ce2fb42ee847b14bd0b162ee829b058a0ad279ac53d1319392e725819a8baf14f42eb4f3382c60a6c0ee81c89e630a6c1594f2f881a130c2604f2d97e63c0c5de4f2b842a082c5fc4f29843a2fca793c2c104553c9606e8b869e47144c0d24f2189960f3278fc2b71e3b0afc1184f1b81ba2e425b6cb731e062db278cc2bf045b07741164f179e2e2dea731c013012e398c2fb46558da6195278bc0e916312e7e2e38b9f1cca2f8a789cf1316d13c0e0b38f029e2b10840694f1385362fca345c6fd0d153c460b382049e1f1a1434b4f0d8b8e07c40eb47f18bbe1fc275cceb9012d3c2e01e81f51e13059c0c64f078c2e025a782cbe305362fe2781c5c703de0762780c5df14f13bfe30386109dfb0a6c0e44b05894e29b2581c063039108861108223138d1c362e38eec8cef1c3433b4723925e39245818e490e462cba581c0e901ba2c0a497c92f16093bee13282ca9df31abc77bc6850c2527262f089c89d8307ec7604b658076016a497c92f15362d5402e80ed06ca2d9277ac26105993bb60b681da925f03a45aa4801900224bc06187d29003030406288009dd32d442ee8b528ca319bc37a86509c7f38fc0ad4ee58de2186a76dc1a7174d3b660fd813a8d8b1c3436249578bc2255a584cb0915153b4e30e80968d671c343594e95846a093214fc235053d2e8e2f78a889613179c54448f9846a092a391c0d71611022e3918c271d2a087c3918e79184e16342c2808b035a06cc0dc8b99154e00e46f9805911f22f5a045c21f0e4639e4613808b178e069c0d78ba3156600e42c685851be6016460f88f986a615a429588f88e47022c74b87231da62f1c0d381af174620e45594ed3835a06cc0dc8b99154e20e601c8054906737b454d4723832e16142c885c701163a5c13c8e491cfa37f415e82bf0b8a210441988390e460ecc1d683b9095e38ec0558c6718ba11ec5b144af821212bc5b34e978a46158a730c0b31d2137f6105820d17812c360238bf117d63a5c0a68e6095b30b64009408b8116098c1308ed2812302445868ad5024e2b62586c12d02522c12048cb0916aa04ac56d408b8122022c0cb821f0b9615f42c78055002a00dc01c803b1db238ac13181370812029c5868e7d034e37f2586cb0d01aa2cca6fec1971bfa1eb441b80c31625024604581971d9e024400a8e2b1cfa098c76d409184c6065c0488e2b1cfa3b3c0458edb9db637f40d78edd953e2a6406a8a949db72aac766cedb16e537f60b18e768123006c767808b041a01242e382bd057e0a3c0c68edf0e4a38ea045c20d032e171c0458e6b057a098c15f828f165638ac00d8015031a015476f8dfd01213b2e715801500a92cae7668b2b027a2cba735cb73027a04fc5ac8e49166d157610f855c94fb072c47bc0971cc6194a2fecedd1d962b8a2aec55d0bfa1cae1a9805c8bfb39e42c685850a5617f22ffc0391c0117f62e38055057a38bc14985348bf30d8c02e455d984e3b54131872b1dd22a640538049042239e47358aab00c6025c43086170c3218742fc85fd0bfe194c32586f31dca084447b8221044629f4561853d0aba144c28c8abf1d260a4c070853906a22b2a53ec58d0b0a0d9c1d78ed70a56146453e48f782c6018c2c68585039614f45618ed7075e146429588f69dcb058c0318049042207740e5853d1dca3b5a735c5c703ae076c73581f50036057476f8e2b1cee018454d4ee9814e171c0d78ee903b6006c7158eeb00c203745954ee99dda3ba2779c0dd16913bc606e8b469ddf) (ReplayFast.packedGroup 6 0x3b142a88ecc9d8b0cec02285c51d893a161d380610292085c0828e851e8f30d41308e571e7f03d460f4e85808a025c30a87090c7a0ebc7428045012e185438486a90c321bf434885c506761594766c3cd0792129c1bd831d05a60de2412c14900c20a6c41280a51eca17742e3804f10cd209610a88249d8b1ebc19182d3094e3d441bc4825808a025c30d86f10d023d1c412499f858a267c73bc0a1014a395e1d38b8a933f01d40838e77104e085c16283af0292018402280970c2a186438486fd0d52192c4cf8e571e7e3b340308149104e085c02280970c321bf434886150e121aa476285190aca3df2762c827042e01840228bc517923b542b48bc7151206e47624f3f8c961a4428a8ecd874e3b3272bc827179e3e04600499f820e01840a480751cee209c10b8045012e186437e864b0d22185438486a90b0a0b141d7858d0a56172c2e383a71e7e3de472b899f134615447c28f5d970a13747ae4f85867614647908b709caf01840a48217008a025c0828e571e513de61d785c70a2a3d8e61782bd05922e147acc0f518313cfe7668c509caf1854384863d1cae3a1674284cb17093ca62e38bc9057a0b2478ecb711dc703d45e34e578c3a1b4c37982170a32395a766c217008a3b9c5eb4e858b8e30bc15e82bf02b62e1273bc1070b0a0b141d7858d0a5601d40a480610b8e0a6c73b85dd1f0939de73b80a51ec939de10a8825808a025c30a86190c361c2437e86f10d521a4434083af18b20ae47b28515808a0cec2e284ad09520c741e382d306f60de203ac0750a2a1be63868be704da3b3228ac6f9020e01d441382c50202172c2e3839103b6059c1d385151e7a084410d82bd178a2e645eb82c91e1a2f1c57084dd026e2dc40db8f3e8a2b17142e381db003e0de41bd83a702ce075c0ee8585075e1634295814900c2011404b86150e1218343548f831cee0e4c03e8515095230e441283cb17ae14646284c398aa6155475a81051045209e6138c388df301d416283af020e0524030804517e62f045f3821b07223a1428bc64b0c46086c7718b0d03622cdc1318be48a2b172c2e485c7074a01f47c3882688f301145ef8c591822312c0d7802b066e014a03ac2c5020e0e4403a870d1eb20e9c23c847b05331c345f780610292011479480970c361bc43408bf30bba171c14c82b51ef22f8a15ac70d1e523c7415a42998e1a2fbc0308149008a3ca404b861d0da61bcc30d86f10d022fcc2ee82991cae145428b85790df21bd43758f1f17c615a42a28a889caf15942b04391814602640528f63074e30247868af880eb041c1568f3d0b0a171416283af0b1a14ac0a48061008a171c04b86150e1218341c885dd1cae075c0ed801f02ce0de41d380751f0f04147c2c9a3133e15444d34f83804a01ca03ac37b03ba011404b86150e1218342c2858d0a5601d473b807d104f20bc4158551104d39de57c8ae115e62b7419d851903563ac272bc5dd020e01840a482ad1e7a011404b861d0da61bcc7ac8bc10a3215842b28f62872301842e285c717e6075c0ed81dd003e059c1bc8bbd06f60e44014807315fd0b16083847b18ca395c5f682170292018402282c5012e02845c342c5820e11ec6328e5717da085c2e386190dfa192c1628e7718610b1630d86f10d02319410b814905893dee632858d0b0a171c7bd4e5788f6395c0518099180a3c3457a4f81835e21827bdc52b1d92267a7bbcc65053617747bb4f798ad2269a7bbcc5d0b96171c26e8b871ebb132c4ca4e77857a3db45e9826d04c239dc7ae4f6d808a390c0d881af18360b2460242c5858a2e1a72bc10708f631940a48061008a171c38681db17a605740b3821b1762025c0d58e56820f0ecc1d681068587198416145f3808a0b642f947af808a17ce19d831e820f1ebc6308c67014a01141db8c5505b20cec7b68c37020e2fc42f980951d12098c1368c2517b606c47b5ce431e4a17d22f9c33b0f5e318416c80451ed6029403080450d221bf430c809704262f6c1368b9101ba3d72083c5c718ce029403080450e1a076c5ed815d02ce2ee40d5802900a6180c38485f30026041c0818f789edb1ebc1db8c5506760b640528061008a051c78d8bf1042a025c30c86fd0d223dae18f8f258a26158a78dc0450b8e1c340ed8bdb02ce08647b68bb895b33dac04b49878d520f224c1c1af1c950b0e161822a8f5f0eb456c8f1b0f5e11ec0a480610b9616142e3858f076e0ecc6268f7708623d744c38415095213744c147af88f6052403081010b96171c1d98c5d17da029438681db17a6059c5d881ab1dd630147868af5170e04dc09487ae9e370eb41d98f1b042a3dec23d814915b201840228f5d18ba02cc05280970c2a185c30c87090e161bf4354862d0ca61a440868c5d014a0edc626833b1e463c940e44f7b875a3dea7bfcaf5040a23460f088d09ef72b6478d821507663dea7bec0a5008a0cec1e684a706453dee030847b18ba02940a48045012e186437e86910c2e1c2c329862d0c2a1c2435483b7189a0cec79181c91e4a0434056800f063a3dce20680d29e4701140ae801102c60c7c7918bd29e4b04942e585c903ba3c9403f8085007e0e7a792cc5d0b9617242e383a115ea01b44bd84a9078d3c6e23d814900c20ecc7b78f7295b32b6478d83b31e49022e0ef808a9e4b11ec56c8f251eb9))) (q (ReplayFast.packedGroup 6 0xb2460d499d80ea0ee42c283b50b1a14ac4c188270b8e14f44d1897b9cee266a4bbc98300ea0ee44138103042e01840228109012e186437e864b1dce3ca2081c983020625dc3868e7917cd25de03a83b90756040c19d8983104e0ec41da81010b1a16142e3852b0c1e075c0ee82c502121be428c8bb917891be62e3899c858b1aac0308045058a30145e981af0ad238e2355c21104362f12307c045009a2f8c5e081af0a323aca081c9830df2260c03a83b9104e0ec41da83ab00c201142c685850a56183c4ba86ab02063c345e0821b1d5239ac3004103820604f456d46ab8b961724033837f07421aaa4bac5c71d691aae2e3897712f615644ba460f930601d403085c702120414355860f02063c345f382bd05923d765b980f517c9040e4c180750772209c1d88ae302062b82355c98300ea0ee441383b117da2f4c081c21b0205183e01282d906fe01c4308860f0dfa1c2c34886ab16213d461d583b518a1260e03a83b11305267e62e8c6b0a7a267a7a7cb731e1a2b6a7a3caf91e1a2fba4c1c983014a0264051807507563a1462e8c0915f23c347a48bee933f0c642c685850b8e267c5eb498380ea0ec44c14f4386820f1a78fc2c112cd260e4c180751e3e3d0c7a483b518993d0e78f8f2300e939860a380611cc13c8e1da83b918b13c7e4c1821500c2051c02280970c2e1c2c3298f1f1e92186437e8691053601d42e383ab18ba0cec79181c903ba08bc60285690bb2269a797c4c307993ad6764899d9d6a267278fc0751e3e3cbc4c1821500c2051c02280970c321bf434886170e16194c31686150e121aa414d807506da3a142f98b110a260dec1b5837f1e9e07340ee83b901062bfa78fc0751e3e3cbe1dc8c649e3f260c10a8061028e011404b86190dfa1a4430b870b0ca618b430a87090d520a6c03a836d1d0a2c441b581cf02c60ee45ef4e8587560ee46354b11808a171419d831d1e5e0f1a4c1c07507623a1410e814700ea018402280970c2a186430d87090dfa1bc435486910d02260c3868bed1d8a2b7638680450b8a0b641d58add17de2f8c2b4833b079a3cbc18e4add85b21c3410e80450b8a0eac5f7833b0be60c7420684c109860f342aa8f1e93073a1410e814700ea3b34081898300ea051c0308add076a2f3a56ec21d008a025c1da86190dfa192c30a87090cc2087402285c7180206bc56e81dd03b205740cc4add843a08941608b84930708740308147008a025c30c86fd0c960c641628bd31d9230140d7819e858b0184022809705b20b142fbc6170e1617dc03080450b8e076c0ae8167173200a400980b116210b1602280970c321bf434885c70a3217cc1d581db181205744c1410380c2011404b80750b8e3c0c78681d703b607740ae8103076a313430b870b0bee1854384860d00c201145d68af300520b12081c061008a025c30b870b0bee1854384860d15ba00a47968bd315c20b640814f2d808a14640d58e4a95bb185c38585f70c2a1c243068061008a2ec456e82d9004a040e081806e9d9b08740308147008a025c30c86fd0d222fb45e08ea91d8b0ed45f54ea98a3217cc1d58bee9d0b01d41dc8bf30e1a2f7c1568f3d028e018402280970c2a1c243018391182206bc62383b518b1311e623833b075631aa623c0450b8e014c012802915fe3aa45de43918c321bf43258bf30e1a2f7c1568f3d008a3cb40d5815f03310b0e107821917890ae602285c7179e2fac60081db035e05740cd4107875a3dba03ac10700ea0b0c1d78c5507220ae415a8c3706d221866398861042e018402281630abe14647628e4a856b0ae4030814705360ad215cc0a51ecd0ad663982171d0a0ebc62a8045012e186437e864b1d9a0ad460682b91ece2ee62e38569134e15644d042b9808a025c30c86fd0d22185c38586531d620c7c0da801105aa2ee40e48c4702ca143402081dd03210ad61d78e8518e6315410b8045012e185438486190dfa1a443258ecd0c361bc434086170e16194c35483a718ce0ad43d78513034a05740e7855905710ad610b85c505a600441bc81cf06f60ad42a983c89d9b31cc10b8c55008a3b9c5ed4391820e01d46398bf10a2a0e441614ec5835e3032742c3af18aa0e9c19d8c66858701d416180a1172139de2aa89a0933f14ac257c51913350b0e083807518e631841618c370a2a2fc429e84af10c32f6c1308825984a03d45c844af820e01d4639851517e2085c03081010b8e157c60681af1182218425788628abf018402285c7057a2e44164813d1eea309228ac061008a171c3868bdb03b6086c0ae8167177206ac0cc864d0da6187404b8369827a2e42161c10700ea31cc161870d1e922fc2161c10700ea31cc0308147008a087404b86170e16194c5ed82c317e214f414d8163039d0b0e03a8bdb020e31cc0308147008a087404b8369181a06bc2b3821d012e185438482c286d3185c38585f70c2a1c24306807500c201142e38f0d03ae076c57d81dd02ba0094162cf8300de0da4081c103002501d61628e7700ea041c162899f104a209c10b814900c2011404b86150c32187438486fd0da61aa434886f31d0a39e45fc8f5b1e8614542b48ec50abd3a160838061029201d4162899f104a209c10b8045012e186437e86910c2a1c2435483a71d0a3d1c1d383af0b96171c7bc89a31eba3b1602285c50676) (q (ReplayFast.packedGroup 6 0x6ac0c2806f01822c8a579c14700c2011404b861b0de21b4403a85c50b1a161418c852b15e62f6c5eb8bdf0bba30f452f840f06362f641af89e895e7051c0308045012e186437e864b00ea17142e38af30a32262c52f829b0bba2fc475081a095e7051c0308045012e01d42e285c718e60e444d0c29b0bb6264245ec147000e01d4030804507660eb41db8c5d18ce2f5c62882d90432025c30b86190e161bf431686911e4a3a641928b4d020f103445e4007800e2f24083807500c20ed41dc83b1185e209c618851905b217cc4ff868f12f71c2c34d4007828e041c03a8061008a0ed41dc83b11e7a025c30a86170c321c2438586fd0d521a6c3488007179e2f4c5ef82d912f62c42003c061028e011404b86170e161a6c32986150e1218341d883b500ea171c4d0833b1e463134589837306de14f40038af2934301840a38045012e185c385869b0ca618b430a87090c0616141dc858d076a14ac1d880751656313458989a106dd2cae0308147008a025c30c86fd0d22185c385862d00ea17142e38b2b0536044c4c580ad001e02cc28c831d1ee62d4a595c061028e011404b86190dfa1a441c88ecd0a323c0c75885f303562ec234bca650aa229a22ebc045012e1854384860300a600147254107820e01d403080450b8a1a5c61b8c2f02920ebc1db8c311e7a209c04b86150c2e1c24385860d0d3627fc0038b2b0bae2f9a595c5c71e1a075c57781dd06fe01ca4ffc37506de2f9c1bf8f0d15dd1a5e083807500c201142e285c7028e2cac79e80970c2e186c38586f10d361b4459983af18962eb4088869713fe0a6c1ba89910bba31824ffc3bd0b9617142e48c6d0bba12cc1df836f13fe3bbc78683a098db31845f8836f1e1a0dfc57d4697820e011403a8b2b00c2051c79e809702222ccc30b870b0c5a186c37886d118962eb41a283310c321bf432582d3001e0044089829b0d2e1034197851303411a5e0a385c71cc230f45a88bf118da076c21186968223185c38586530c5a051c0308e3307220db40884c4b828e2f6c7358bde975b0ebc30d86f10da2185c385869b028e01d45d68111189639ae2ee84c90965312e0a3807500c239aa088c6170e161a6c316814700ea0184719839106de0a6c1bd837d06fe04446258aff024a39de01f80809cd73c6c630837517e130f62ee84b6975b185c385862d0c2a1c243548603028e01d40308045000e003c0298113021e06ac14d8391077a172c2e284dd16da05445298a4f0aa60f32599c0750b8a171c62a8bcf18b217744c8829b17d63c0c5d681ab11592cae0a380610b8e0ecc1db8c4d179e086404b86150c2e1c24385860d0c5a194c34d8b1306de001c1b68af397d63c340eb8af303ba01ca589c21900c20dec1be837f187a2bcc786803f17d63ccc04149a1828e0184022800706da014c5f581ab1e062eb24bdc37506fe2f047868ae0820f0cec18c807500c201142e2858d0b0a041c61b8bc9029225ec4138f3d0a56146404b8a5f14b6185430c85530e121bf43548691079a12ac191497b80ea018402283b318620b644bd89839e4a17ca4bdc68f0d221c2c37e869b0c320dbc04b837f04262bbc7868be6820f0cec18c83bd00c201140a381071e7a0eec04b86170e1618b44bd840d130601d445e498380c2051c02280970c361bc436886170e1618b403a81010b8e3ba47b48f1b1e06076c20a8b3302ba3cb459a497b8c321bf434886170e1618b430a87090d52051c19d807500c201142e2831d06460b4c00783790226043c1bd829b078e0e440a8851916e1041e0a38061008a171c083840d12f6025c10a821917b62f0420a81db166a1a5e00d80d2820f0ecc0a3833b00c201142e38983012e085410c810717820b6478681d7063a2b840ee869706fe3bdc7c14983808a185c30c870b0dfa18b43488103063925ee1d986170c321c2c37e862d0d22040c79287ae917b034c0a380610b8e006c05681db0226043c14d8b128207051c03a8061001e0b64089829b020d01d603a81030142029445dc3ab171522e62c68585179e300429581af0ad222e20e6c101027a2cac1368b7e8207260c03a858d0b0a0ed41dc8827020630bc7a881cd180239e42b48bcf0a5606bc45cc8bb117e156446241cd8b8e260c03a83b51ec6040e4c180750772209c1da83ab0b1a16140818c35039a302473c8bd70a5614640d788b91176154c45e41cd8b8e260c03a83ab020630d415e82c91e7e2e2a081c98300ea0ee441383b100c201142e3833b0206085c0e6897b1cf230c45fc853d0ad226845448109012e185438486a9133b178c1e6497b80ea0ee41d581cd1306209c081821706760ec41da8061020201142c685850b8e14ac4bb853d0c8e025c08486f98df239dc4d14977808a30145e98ec9035e3a8a323c6190dfa1a4430a87090d520cec02285c505b217cc18e8519081a2f1426085691e5d07364c180750762191c4ce8977130601d41dc88270206085c03085c70a7a268c4bd85130be61a3c117870b03ba194c0e649778c8e01d41d8898312ee2676618826d1de525de030898300ea0ee44138103042e011408480970c321bf434886150e121aa419d85c505b20c7420684c1098615941e64647930601d41dc88270206085c19d83b1076a01840808045009a16342c285c70a5625dc4ce8bd31d9230c432382bd0362) (ReplayFast.packedGroup 6 0x2540a488bb17b6303415e81af057e06147b58bf0830b171c0ed81d702ba077473841118772001c0308045030a04445ed8c0d035e083404b8e7f169104460038111037a260c6fe82131789260e08885c7030a0af41d98061008a025c30c86fd0c961a347b68bd28d1b018402280970c321bf434889828223171c0c283b30676001c03080450222076c00d816716922d4c1068bd3173200a40da80530c061c24346898296a7001c0228bc5180a2e7c16c80290356014c30187090d1a0c74206841501a62cea5a4c5c706760af415f811103ae07741d98045012e186437e86910c9623f42b18e3b0a2606bc2f98bd291fb2f145cf81ab11f904465f18bc1041a04425a3c29b10bd06161d9833b000e018402285c7168e06140ed816716922f245fc8ba7041a06bc0148ad89693001c03080450586040a5a3c3b3000e018402281cd9e56040e04b8f2502050616003806117c62f9c5e0820f022306bc79285d6800f001c0e68111000e06145a3826d16920ea47784b49971603745a64b47830a0444003870d00ea20967a88299072220945a08add16352d0661a83a9185d2b762e285c7053617744c84825853231ac1d48c5887232fbc1d48bea85330eb41db8c50830b0614003826d02221c3403a8061008a0a646138b41072220941d583b117de317410b8adc8ab7156c04b4391863216142c784a508620e425a0c185000e09b4088870d00ea01840228b4d166e0e9c10b8b4915bb025c579855b92f6185a1c8c0610b8a02cc20a8a2f146a156c7484299863201842e585c50b0a163c1dc83ad166613742188bef169a0a640598415145e071474841858222001c3868061008a0e445998f55012e2b740c28c3495bb185c385869b02222ccc003870d00ea018456e82b507560ec47428af318b92cce1dc8f7087230444003870d00ea01840228b331eaa025c30b870b0d360e445f38b3f986a209c1d38af318610e460308045012e01d42e285c71342186c37886d100ea17141c885dd096617b45344b338b8a171c1d68c3513422fba58dc5c50b8e31545f88c73075e0a6c79a8c60856b01d40308c7317e20ad45798c608223001c088826104da2cfa588c3b7168e038c60c4af385b20dd2430c31d001e0b640678b48904b21845f842998b8a171c4c8898909562602088c2990222051c45d83b5185d044614c80070e1a209403a85c502222f9c6178827075e0ed47b04111800e1c344128f5500c2011404b861b0de21b4414c80750b8a171c0888e6b13fe0a6c4c689910a7a15644c5852918aa0ec462649ff9d8a2fc214cc007053207360a381cc8533001c38688251eaa01d40308045012e0a6430b870b0d362bcc61b8827076230c416c89fe95e7001c38688251eaa018402280970c361bc434086170e16194c316829900ea2b7414d8113001a3c6256ec70d17e20ec430d86f10d02186437e86910c2a1c24354870d07222b745f6429986762094003807500c2011404b86190dfa1a4414c882715e6099460980ef16352bce25283190b8a16142c784311682105451783230ab228d214cc061008a025c30b870b0c5a0ef418c84a5077601d42e285c705320a6c4c881130bba104e0588b288533186c37886d106ce0ef40038075072230f42098298917b30bc5f589a118a922ee0a38149186d209674b80068abf0ef42e584cb09ba17142e3898914a6293c0e282b117cd040e30c86fd0d22185c385862d0be61ebc0818c30800f157c003813d11760da2003c55f000e209461385c7057a0b2403088bd15e62c44595cbd707522f3a588c0450436025c30c86fd0c9603d45894af398320ea460f48bd95e61614412858d063214ac0038c2700ea1714306455f917a157c09e8369076a2e122afc8bd000e209461385c7057a0b2478e85c7057a0b2403080450436025c30c86fd0c962c4c2af83b51eb1157e10d8061008a025c30c86fd0c962c4c1de85cb09ba2c442af85158a2a2fc2589c5c7057a0b240228b7b03620664721815f16d92c4603080450436025c30a87090d5201d42e284cb14a6293c2ac85531d7e014479048bd800e209461385c7057a0b24022833b117a025409e8b7116f614640d885f5033d22f64128007184e171c15e82c9117a3c72579c00716e2171c15e82c91dc522f600385c7057a0b2403080450436146475f81b11e2d209600385c7057a0b2403a8061020201142e585c507720eb41b48825183e2f5c5c581b11e4a3afc1098f4700ce04a409b87b4904b001c1dc8369075a172c26e83b70b8e0af416480750b8a209462a8bcf170a2bcc60c436982920da2412c0070b8e0af41648f1d0772001c2e382bd059222f44124aeb8426390a45ec3ad000e172c1dc84dd0766171c15e82c900ea01842e288bd04263c945758b8718362bce26581b111492bae16c85f30b8e0af4164807500c21a3c385869b06de0dfc7ae8f0d15b603d457548bd808a025c30c86fd0d22192c79287af002206820c2c3ab186d001e0038185186a2f2403a85c50b1a16141d483ad185e14ac3068826830b061400380750b8a16342c283ab076a0ee47428f5117ae14ac306464582523d2a306c51914b6297c2a98a5c830b051c003807500c201142e285c7117a3cf404b86150e1218343228af316660ea46338bd718d617744c8829b17de3d1c78181db03ae00945da815d03ba)))) (q (q (ReplayFast.packedGroup 6 0x1a6c31680750536044c05884790b8e171403a829b13220eac15a85dd165111e62e385c5132226347ab8c6a86e7000c04a870d00ea209404a870d00062fbc5f382b917e60db403080450222001c7a080970c361bc436886810c2e1c2c34d807507560ad42ee84b30be20ada15cc00306da01840228111000e02543868f41012e185c385862d05720dcc1d68c3486e7000c03a80610536044c05883ad16450ae638683ad17dd02561b9809500ea000c0de8824812b0dcc0018b4106e6000c595836d012a3cf415c8373012a044400380750b8a2fcc77783671d9a2c6c2ee82cd1e722dca15cc1110b8e0ae21b9c36d00c2011404a8f3d012e186437e864b0c2e1c2c316811106320dcc23c829b1792209c0d785191d3d11e62c2858d0a5601d403085c50b8e26344c88113131602c42ac8b2886e7161404a858d063214ac79e836d022201d403080450b8a171c1b98bc917ce209c0d7851914b6392c52f815d0aa607640ee8e3886e701d4001809506e60db403080451e7a025c23c8bc10baf0e9c2fb82d917a511e603a8003012a0dcc2c2858d063214ac1b68061008a3cf404b86170e161a6c08885c707560e9c23c82b98572076a23ccbf3056a146479b43738b0a163418c852b0b8a2f5c3068c6a86db051c09e8b7e812b0db41d68111000601d42e285c717ae025461a436d875a044400185c717ae2fbc61a821903b6051c15cc15d0c8d0446001800700ea302408882b906da39e45e28c110b8a16342c283190a3214ac52d88a703562e7c29e83a7180904460018007181204441b6c3a9180104460038bf9028e018402282b91822087404b86170e161a6c0018c0900ea04443868be308f20eac15a411198120eac08842b9800e000c1d68c08812b06bc5a34003800e01d42e282b9000639e463880950ad222ac0e6c1b9035e3b545e34095812a001c15c80031cf231c445c82c500c201145e281cd012e05241da8c0c839b01142e386170c321c2c37e869b0c9607345f181db173e057479d41cd8b8a0ebc602807500c214f41ba837314c20b5c1e08bfd0692279a001c1cd0572025403a836d0e1a3d542eb81470005175e2e28827185e2f9c2b483af0bad000e0308045012e186c37886d10c2e1c2c34d86530c5a185438486030e1a0ae404a8075020217142e38623076a2c6c73580028c4717142e38c5917d615a414d898e86db073415c809500ea188c1da88bb0b8a01d404a82b9039a188c1d78f3d00c201142e3836d104e2f246188569035e298471c853d03ba075c5f3436d80ea025415c8623076a171c1b681db02ba191c5ef862717b5191e0308045012e186437e864b035e06621b6c061008a025c30b870b0d36194c31686150e12180c15c809500ea04042e285c71636189c001ce3317e63c4c1b68003131e0f041b746278b8a15a42ee8a688c4716342c28c590a56188a0e6c0070572025403a8bf9180230440e680070e1a2f140de821d028e01d403080450b8a171c1da81db173e30340ae81ab0bba1a5c72542b9812a0ae4313826104da2c42313c0070c4e018402283b9076e2f3c62a81af041a052477580971cfe2faa15cc09500ea17142e382b90e1a0ee41db88bc85730254323800700c201141dc83b711762f3c6178219035e025c30c86fd0c963c945e780451d3e0ae2323c0070c4f0edc60046238ad2183a088c3190b0a163429585c517f22f146088c0d0207177428c8a5e812b001c03a85c5012a1c340818e79039a04440a388bb104e2f9c1d885690baf30c429e8a60822301d400380950e1a040c73c81cd1eaa0cec03080450b8a025c30a86170c321c2438586fd0c061aa431686530d220444001829b104e15a44ce8a68800701d403080450b8a171c089898f000600340298223039107362e285c71e0a30444c68f57132104462e28be717c62fcc2b48a6914c217742ac8bf10be60ec45f64103812a0ee408188bb04da3a22081c3b307720254386833b0632001c03a80450b8a16142e3858f0206098413684310222175c10581cd145e07144c045d78676018402280970c321bf4348862310c2175c61280e316a1175e3468f4c839b303420a8b3a82230c645f88bed166e0b6458684150c4e3c3c18e41038766001c0308045039a0ecc04a870d000e01840228be717c6083c081409586760c641de800700ea04042e2858d0b0a025429582c50222051c0a488270c1e15a45e28c0d0bae14641d88a5b0a7a25da307c5c514d229842ac8a5c8baf01145e28b9f11fa14640d585f48223001c04a82c500ea018402285c5012e044430c86fd0c96175c6388ee7178a3b542b48bc7037222aa2ebc007012a0b1408881bd00c2011404b83190b0a1634295833b00ea183c35585d717b62f245ef83b10536191c4ba46ab863216142c6852b0b8a171c5e28f05182214644c5460f837a001c162807508f2175c5e48add17bd175e0308045012e185c385862d0c2a1c243018075020206bc2eb80530a32000c4138f13022511e65fc8add18210b1679e86ab18e104462e480070b8e04041de833b012a183c0eb81db02ce08240ee801f0632018402280970c2a1c2430186a9022211e41dd82c517be06bc623447986760c642e2837906f60e4c1e4856908f1183e18c85850b1a14ac3078bf282232f145cf8c1102be3cb204ac33b000e01142e383b90222) (q (ReplayFast.packedGroup 6 0x318425684a912c2259402b84da8c1b2fb460285c90b8e3dfa0aac3ad02a917de0018e53155d175e10180828a2f051c0308be315c62dcc094809d058238fa25bc61b012d12be04a82cd000e394c1b9c5cb0b92171c102813706e60a6c25784b708f62e444688afa896f17142e3896311ae0b040f08ada895f17142e38b7715ce3034094847b0fb90dce2e28be315c62dcc5f88129058211ec3f34007800617142e38aab155e2a7c419829b000d05560aa8bc1053602545e285c50b8e0b345b882c112c611ec1dc8bda82ab025425782c3059a05541dc837280af117402b43738092051c03083730536058c28b86170e16194c0e481dd096d145e28a8c091716029c04b4515812e02ac0548b76896f172c09a8eb686e7172c26e85c517c62dcc5f88bef058211ec26589b482ab025416685cb0b920e8409b83b90b9208142e585c50b8e137425b829b06e611ec3ee89731312258c46b806d02aa2b6a25bc5cb09ba2f8c5718b7317e22fbc1bf82c1099626ba257c2c3028e01840018aa7158e2aac55780490156025c30d86f10d02051c0018a9f05823cc2209cc351862172c2e48aef074204dc1bf81290ff10e4600185cb15a220cc5668a9f15ba2aac78681370c8a2a421b9c5c715f62e44633812906fe1f6a081c5cb09ba000c2e285c710662b345638a9f0996262204ac09500060e4454d4095812a000c1c88ab6812b01842e3809503ae07747868f03028e040c1d4839100060dcc561439188f202521b9c003154e01241b9410380c2051c081434f8bce29a2081cea50b8e02540ed81d703ba3c34781810307560e442094103869e171c04a81db072216142c6852b000617145538ad1157e20cc0818acc869f171c04a81db00060d3c1c88a9a869f02541db85c703b6000c1a78391156d0d3e030834f075a02542e381d703ba3c347818ea5082611e62e3839103b5104e001837315850e4600b805486e7000c5538ac715462a4410c802f06fe027c059ceb900e502562c685850b8e02cc1a7892f028e22ec6188bc917ce209c1da853d0a5630bc04a85190212266a1a7c34f16ba0ee403a434f877222ea14cc003156e0c642e28f5b05320d3c02c80371d0e024440a42b99e922f7a059c5910b0a09f4059892e853330dc5bf85cb0b8a137461a81078996293a059c10705320ae41b983b5016630c4632829b0bb23dea059c5850532163473e810705720dcc1da852b1d4a0eac25280b30b8e0e445e48c2f06da209c16c8519012e14f430c809513361bf4082869110460c7c1988e9c87230a6c1c8899f1d850e4614d8ea51e922e5405480970c2e1c2c3168e35082604321b9c37306320ea41c88c311eee31821c8c5cb09ba0e4461b8f4918e50e462e2847b104a0e445bf8827099614f452743918b8a171c14d8add1312132c5ca43738b1a161429583bb06c614dc71780588573000c2e2858d0b0a171c5538ab715862b4414d853d131a20cc1da852b095e2afa14cc3ad01660ae45b18b5501520a6215cc3ad020e02cc1dc829906da0dcc15c8b9101522cca1b9cc5d01522e1a1b6cc3501522dfa15cc47b0b8a171c4d0411180062a7c0548ac6820f0ae45ac8e7d16e62fb45f98bc1009202cc2c68585020e025c0548bef07220eac1d4811117e214ac79b410797e62f0402480031556186437e8691020e2fc44ff83ab05b204445f7831f06620ccc5b28be8820f186c37886d10c2e1c2c3168be70bba11ec08384b685730eb45f78bc10092000c55580b31cfa0ee41db82b9012e027c7298ae285732fb45f582d916b22fc423d8003155639f430b870b0d360dbc1be8be9056b00ec02a40b3816608541098bc8816702cc5f34299876e3a941dc83ad1cfa025c30c861b0dfa1bc43258681053208c415f83b71d4a0ae479882b516ad0ae61db8ea517920ad60b18f2503410a6630d86f10da2185c385862d17ce2fb45ac8bef17e22dcc23d84cb020e12c20e6ce59059209e20c2c5690791051629181a482232fcc28c8bc08007000c39140b384322f0204cce670c050236481812280eb052c0a78b511c922d9a026c04500ca18042f94003800602840518b77009a000c05280990142023403a80610b8e395c15e8b8b170e2b6c1648f0d16f62dcc1d483ad170a309c579869d0dfa192c5898b7104da2cba026c003014201345bf40959792209c2e2858d0b0a14ac617804f8a32296a026c5c70b8a01d40268003014602845bb8003013202847a7404d8536217c0278002800f0b044b14003800e01d408880950166309c73c82c500060734022804d0b8a16342c285c710be22b44548559038614f42a988a711f60ebc29540038006044404a82b5000e02cc73c82c5184e018402283ab028a025c0a48514828b02542e382bd057e000c08882b507520eac00380b31cf20b1461386190dfa05140c285d7179d061602281af0309051628b8bc08167025408880030572082c1b683ad00c22f5c1368b4d05322ccc05981451e890db608882b90416000c0308045035e390c32686d30c3a025c0a48b32857302540888003075a0ad62e382bd057e01145f7870d032e076c5eb81dd02ba06bc1068e70812b000c03a80950e1a20941b982b900060db403080450222001c04a870d1e82025c30b870b0d3601d459f83730572000c1b68061008a044400380950e1a3d0404b86170e16) (ReplayFast.packedGroup 6 0xed41dc852b184e24bc29e8bc116e62b8c5f581290a32204c1d5836b07421fda027c92f000e0da4032804f16e22e445b98adb0092084c23d853d18e20eb41db81d917162e1404b837f05b2187c1b780958d0a1a82027c039009e056401c85cb026e17142e485c7012a02443ee81c302061efa04ac5cb0b8a17245e08be515c604a43da81a9173637cc5f783a106fe1fd2027c06508f60dac5ed8bf115f60124109809b1d7a008c02a403982b2000c2e585c515362acc54f8aa700723c0c7868aa3026e2a440aa81a902521ef43da87bb1066154c1dc8ad08073000c55380491536001c54f813d00ca2aac10980950072309c02783ab076a044455f80971d1e3b9a027c007184e000c55385c50b1a1614419810707522afc295804e820f000c5668a9f0b96171456384dd020d05560018a9f1536172c2e4813715220554094883307562b1c1d0837f0ff102560018a9b153e04f404a4159800e171c72f415580062a7c49785cb0b8a04dc54881291029040e41c8206812b000c5538aab042614f401c8ad0800f001c76580031c923b7202bc04700922cd201cc0650092000c2e383ad0222025c30c86fd0c963c940d0815d02c6076c5554007925e025438680030b92040c0038ab718622fe45f38159104e14f402b815500b200e401b8e87040617f404887c082ab000c1b18ab680af001c61880950e1a2f9c0818159104e14f45bf8003156e394c209400782060b3404a870d0006171c0038ac3180a2e1c5f6860d05820a6c01b896b12ce015c1dc81c918c9001e04a8103059a001c0aa82c304420b343868bf30e1a2f8c5b982c105720eac5f842b98b8a11ec15c42c3812a040c16680070e1a055416182218536088402a42c397c62fcc5b98bef058215a42ec89cc82ab0eb40aa42218b9617142e485c7006e3a1c01d809107461f743f0836b0fb5055604a8103059a001c38685cb0b920ee41b980370a4601640d2835d02ca0e7c2eb40078e1a000c557800707721872081c0950006040c0aa8ab68207040c0018ac302aa0252081c095020605541104299865210b2110c70d00062b447a48aaa82070ee408141d983b22e2c04f8ada83b302a404d8af8820702543868e7d0006171445d8103156e30c45f38b7f186e11ec0ec88271eaa14f43c38299185e2bcc34d870b0c2e025c04d8e5315dd076661b8003156e2dfc38683ad076e30d41b68c2f0abe012c16c80970c2e1c2c34d836f06fa0ad46154103812a1c340818c6117da0a6c0ec8c650bba02543868bed170e000c56185cb0b92394c41c8af5026e081c5d8812903c61f120ecc003158631845c385cb0b8e0eb426e8c5d0996015401b8e8701221f7a081c095020605541c84103812a1c341d6810302ab20e438685c9045e394c103410380062aac14d8102812b24bc0aa8095186201845bf813d02b22fe45bf80a71792012410680970c2e1c2c329882700062adc11082c303b22f9a161c20d00062adc0b1853d0396077c0f08ba71cb62bba110cbf916fe029c5e48049041a209c16685c7186a15a411081d703b607740b38edb1c7108860538049041a025c30b870b0ca62f9c0b1853d0396088445f41d98b92171c1b18df300b2005c01b820903b105661dc8158855f00e402c4159875a2dfc5fc8c3708f60b342e585c5186a137426582c71369055e1da852a82ab025416681550586051c030815717a630146328b8700920b0405382af095e318428a8158895f000c5618b8718ca051c03085c50b8e177404b89b912d6185408287090fd218f4743815b0996131c62e8df918bd0abe6028b870582319416685c717da0a6c4b3896b0393154c4b44157812a0b340aa81c9055e055c0ac84af0006394c54f44af85860b042578bdf0b1a16141d583b517ae14ac28b44af814e0b040a38061095e145602485c70756075c0ee81f51d1a38ec0d38bb4895f0b040a380610092171c74281d703ba07d471e81a71779055e04a82cd02aa055c72980030b8a2b4454f8833159a0b0415cc5dd1371055e16685cb026e12bc1608157057201243aa85dd17b512be2e58137172a2e440488f4a82af0b0415c815715f604a42ec87e8857317146398aff08f604a43f342af8bee05662e485c71cd2075a0abc2c3028e01842e2847b0bba26e40ac81570966025c77286d08393025416681550586051c030858d0b0a0abc257861d0a2a0eac1da8ea50a56186c14d86271da2185c38586530392058c15c41c9806e172c2e481c903ba020c6f8839e8c372fcc5b98bef0582145e2b48e928a2b02540aa82cd055e172c2e485c7040a04dc28b861b095e0eac04a8155059a0abc2e581370a2e12bc0b1804905360b0c0a38061076a188c38586170a2a189e4cf8c508c470a6c03086531e9207240f08afe8a2f0b0c5e08b7315c6012416081290a2e178c3f4461d8006171c5688aab153e14f414d8f1e855f2f8c7a48c1082ab05542e381db02ce075c0ee80950586051c03082af17a630145d88b870092069c1608e4c855f02540aa85c703ae076c0b3801703ba0ee416682c3028e0184157805500062a9c54f8ecf1dbe01241608e3a855f172c2e285c716ee303423d83ad09ba302426589b513120abc529461b96e223445704155812a05545f6829b00062b0c60282cd170e0b0430680370772015e2e285c712c625ac0018ac30b96))) (q (ReplayFast.packedGroup 6 0x1baa5a3c33b068236fa5a0c54b0ba52cfe06283f8966f16cc28a4b35990a037c63d4b3381aa326a597cb2f01ea03740748d4c965f2cbc6b180e31a912cbe06b80ef1b092cae65280d519152ca624b8b23823204d258dc0dd01d2353a589c4970ba52c460628e950ce218644cf4b0d931a3a5257fc1af035636ba57dc36500b92be6106865e8beb17d40cd4ac7958e076a57ac42301a52bce16a833506392bbe0af8aeb8436066a573c03b1c8d2b8e0f9822e95c311ec0894add808e05347694adb84260682568c28905022152566c60f0d912b2e069827c958f08ec15347fd958e030406287fc958f1f3c061892a9587171c2e94abf87c62aee2dc859889ff0bbc1fc86b70d7617ec31384ff0aea093a55bc2ef1567139427c499d8ade15c44ce4aaf893a1372555c563184d2a9e30b86de954716e42134a9f8aa213a429f479d89ca13ec3ce86e09537030c4cf4a9982fe14022d8c4610b612a5622f85b095230f4c2704a5b8c320fca2bcc6190af1293e6b18d570252342a517c463080527fe27d89e78bf619ba14cc5b50531235e24c88d6939f15842eb8ed29397087c15682cc8e0b0fd430c87050b7926d61b5853e935f0dac23e49a1889238524cfc3d908760fd24cec3f5133709344c6c6270d75262e30786789313139427d45b18b6214524c3c12d024e34924c1c16d0349260601f808292ef225444482ed10fd05ce0b981750b3125d6031820b1da525ce16c8519064925a628c832292cf019471b49658432053c7414963898a12d24b0cd77068235ca497c5e70bbe27ca47ec8fb11fa17842f289ca91fb2a342f789ce91f7179c2ef85eb13991efe1f587be91af115c3ee48d189ca13fa45ec37f06fa343a45dcd1701ca33f2372c33b0dca0c8a45cc47b06dd13c627888a78b6e1662043c5110a92152c0434861802e0162419c2bb04760a92414c4a300fa04ea412c3ab09c1208e27184fa902b12642e948138932100a3fcc3eb09110bf61f282fc862f11943fb430d861a006418b479d8c4e092a3cdc79d0bc21e6a3fbc49307ca10123fac6b30db213e42b983f28fd30f9420442578472095a218c5b908611f9e18087e187c6101a3efc30108151f761f184048fb70c1428847d39c2e3a523e0c5530a851efe08c84888f7312a4240478780c2019437a83db0d8e1ad41fa475589de13b4010472387ca121a387c3bd09b91c2e06381328e13188c0f547038c1a1b2237ec23505411be6032805f0df11bee03280630ded1be61e183888def13942a246f587b6120a004c0490d2a3aac72a8e830012066a379c01503191bc6763868e8dd70c7c372c09900a51b762d0859d03251b6e24e813a8dab02d408e46d38a9a0e8a242c4851bc91b461f584910972121a039c09f00620e0c03946cb823a048405d84868d8301840248219028e39ca1b0c36100b91ae601480528d5f13d42cc46ab893e167c2e946a78942174a352c2e505c61662350c27b061d1a7608181e68d37084c0b180631ce91a6622c83e305f91a5e26783c68d230b5418e468d84de09ac2cc429d846a0a72343c49f08091a1600f81928d07166c2e940cf882a033a340ce37130d05a60b4818c8cfb0b5418f42e18732020a13dc2e105be1662100c2010ba509ce139858b04f519ce753831e8167017c059465f8092392a2fac04b0be9196e0318efc8ca702947a1464d841e3c9a1bac06506e9192e0328af28c8f012c7734645800620ca31dc0031bd9014e0228052833301240cc407380be01ca0e5c0630395043e030810e82270184089432180960c8218fc04b063d01be02f806e86e301941b8431d80960c72192c04b06490c8e0258322833b01240ce41a1809206820cdc0490335067e024819e819f011c067436f80ca0dba038c05f00e1073e03181ce8c731c0c360462d8e061b6a009c6fd0025188637e86208c571a1c33e46278d0e19ca311c6870cbd187e343863a8c3b1a1c315461b8daa1b2a30cc6d50d71185e36a86a68c2b1b5431c460f8dea1baa306c6f50d4917f637a86988bf71bd436e455f8e1e157a2fbc70f0dc9176634286ae8baf1b4c37945c38de21b422bcc6fb0af1157e37b8578802717ec00942b38536051c10a82b28a2f0124575410d827a04320b8c5b102e1095e2d08256854f171c15344058b3e1012244c5c50911122e2e2848a891b171424644878b8a121a288c59d0a21102e2cf840a880f167c20344038b3e100a204c59f081109562d0825484b3168412c45158b36170a155c5c705550a962e382a4891f1714247403986ce00e203ac14700e9131e0018ed6895f000c568447980062b32209c00315950e860018ac68723000c561437380062afa1b6c00315750da60018ab2858f000c55742c380062aaa160c003154d0ae60018aa28443000c54f41d980062a620e6c003152907260018a9082b3000c54d415580062ada086c0610162049c08641078cde040e37a865a812f153410140918da61a0a01cc0070b22161401c8e490399013e081892e807300e423c8039000e16140ac858d1ca6013c04b83b5077214ac0488c26820717140818155020a041a0aac5c70df1024649785cb026e17140488815020f20ac61c882882072994307855514b5025e49785cb026e15f42e2859104aa02443e988150f7211ec1418c24809f001c2c285cb0b8a16342e48137009e) (q (ReplayFast.packedGroup 6 0x289a3bbca290bce28aa3b3c7670ed717842f18a1a8ecf28a42f68a1e8ebb1d743af85e10bbe29ba3afc75d14e2179c539475d8bc617b42f48a8c8eaf1d5c4a485e112951d5e2f185ed12b9006600c81928ea317ac4e3473b89361a0a39cc5b5084d1cde70b829c8e6b186436f473184ee1cbe05a811e8e5b1c0433586b3049a15dc1fa472992c23212393c3ef0b311c961ed86f51c220fca340c0ab0d011c7637e8e1711f118de31b89b30bc226c231bc5e50bde28a22a3c4e90ab2151a2f8c71d0bde17c431b471d8e3a178c2f089ba8e3b27342f689bc8e130bbc70446ef8dde17945d146ef9392271a376c3d308d21362372c3090d47062c2884667961217842ef8a868cb7196c2f085ef122d196e4ae85e5122519362ef85e712b9191e22285e10bce257a31bca710bca26ea303c34d0b1314ac29a444592ba177c4ad4435888a111c21a89e28ad701244b24567814a1b92026c0a50099138e0d88afe89a30524570428b85162b42266c59f157d131610a865a891702a47904481814e193218bc2170c8d0b9e0258e98844f126451741f9892e122a0fbc02d171507ae24b87be8007000c6fd41e980c201945b083af16be018c5ac870d16ae0ecc5b4858d0b0a15aa0bac5c50b8e0482098c51f1769022632b8082800307a43a2806100ca017c03185670f3e07e40988d431a6e348c000873903d619e43118751054634fc2ed87a68003017c03180651a6e0c5c0448001011e07742a581f703e61e5c6978d3d0df6060411386ed0cc6199c30b86070bb20e2c1c482ed0ebe014c1e68c79098a0d946a0413183f21d140f48567062e0dec2e8806100ca017c03184810e7207ac31b86790d92188c3a881310e3a05d4271878b075e0de424186f51a6a0e9c16e82e707ba1ddc69c8d3308061dfc19984590ebd04c6030805f02620e9c26e878f099a13446a2417580c2017c0b683b3075e07540eb801f02ea0de408c84891a3a349c69085890ad5195e00b81d48beb14642fa41f98e8a07a42b3865703f119663c785e30f4d07e63cf81f9062e0dec2e8806100ca2604042873903d619e436486230ea2122c3c584830dea0f5c20487768917046424541f9862e17442e685c901120004047806500be018c0ee854b040207fc0fc87971b7a36b46db86fb03021bb411386170cc6199c1c583890c0e17641768053079a1d7c66a84c506ca36ea32bc74503d2159c18b837b00c2018c24080850106005c00c837903aa138c39c875103d608d433c82a089c7174408c84890b2e0aa2240c79f062e019402f854b0f2e1bec376861707160e2417882ed077a1ddc3af84e30f1e019402f854b0f2e1bec376861707121324240462380c2018c37e44e38ba2138a2b3c1e90f3e1d140f485668ad71464295879a8acf0c5c252848106f617442b3854e83d7017c031810303d605f4396456780ca018c2b387a50ad61a8c2fb854509d2186e296879a8ad7159c3d2806500be0e2c1c483bd0ad6186c270878e8c370efc30d456b8ad61ddc175861b8a661d7a2b5c46708ca1d7c1df878e8acf177c3d344818ba20184032805f0a961e5c37d86ed0c2e186c1c5848105d20bc4176878b0eee1d7c1f2840308c6119c3c785e90f4907a63a281e90bc21e8a2b2c5e10bde1d5a2a1c18303d5138e23184d883d30c5c0f4806500c6138c37d87c10e76152c3cc44e3862e07a4374862d0bc21cec2a5879909ca1cdc39741e980ca017c03184e30a861bbc37686230c2e15ac0f444e380be018c271856703d1138e032805f0cba185c2b28388862f019403183170a9615243b4876b0e62138c3e0876c89c7017c03186ef0c4607a41118726862f0c5c02f80630ece153439a87970f2a138c0f482230e51138e03280630cae17dc3e08798862f017c031831709c61e7c39c86fb03061c2437744e38a9a1daa18bc725062e017c031818303d6195c2fb86fb0cb2138c3cd85e70f4214c43ae465980c6017c0c181eb17be19625f2c23b04e92f8e062899e8e6f060427d4317862e1c96392854d0ed21bec27286e90c5a13ec0c087268e4b1cdc37d84e50dd218b427d81810e490c5e030806500be018c0c181eb0cb2195c31686c30bee13ec28086fb0ae60bbc24185e70bda1e843ba8789062e1e325ebc5890a291d165eb874497bf18b427d456b8ad60e225edc5ed0e892f6622c840297af17843a34bd3803600540c946eb814617d2190c2d5064117d637585f495b7058c56d4bcf85e223425e4c49908092f1e2d685a70b562a12079c0f318f52f0615481ef1c0521f617882ef10f92ef6248837d87ca1222059c09f01650dbe16b837d06dd05b60b681d4976b161c2bf858d0b2605be0b781a4976332340718d50887b10ec21e844314391806030804b081e05243008af2975b0b541c1803100e602cc30880cd1d560c72575c51915d52e9e0748d8c973f03b464a4b9b894604ea5ccc47b19452e5624f840897230f6c1f94af982be2be2581c5090a7525d6581865512e92e2e096809b00e12e1e2c98408970b0cc429d4b7f8c4e094a5bdc1630cbd2dce0c1825313ce14025b8c2131bfd2be60d38af88117022c1614b6d80720e425b3cd9101ba36925b1c59d0a9237aa5aec5930b0e10b25aac53b0a7213ac2884b53866e370a5a8c487023d2d36284831096932d1c66e4249849213f2375c011000a) (ReplayFast.packedGroup 6 0x2f1c4ed428b90f20a2c50d4c2b80b6104a0f3c1c303cd309625c87f896672cbc65e8b331909211e424884505d6211a1f3c2fb07ce1022609cdb51b5607946984beb8b8a287455d408b858e001c04582b895770fac55d4bb18bbe2faa11cc23904a903be5d880ef01b2329a606c1c30e391bce00d86f297d70a1c1468856974f0de427682dd0a212d865b08d69191a2e6e06e8d5096c3298c5d38ca694c7035406b8cc48117075c04541cb8a7a072a522c01b1c51290e069827894370a1c1468842891b0ec42464a159822286c50a49158b6e28742cc44e3922a33342718da88487114c1214a3382fa23e2518c279143f02e42cc47278b721c9a50ec23d14390b8601f82e0940b106c2cc49e387d6278a48aca051229287611f802093af113c22989d68adf15bc1f949df93be2fac50e4a05836a069c66947a189421e824fec28110ad24566d884e319b121e648a828b050621e24fdc49d0d05278e24b848693b7169452148e18bbe269a2a7c49d0ba5022604484330a9d10ee4ed844d0876278a46eca270876291a46dc8db089610e446e48db91c210fc46d49e593c217844f249db942211044ed408992ae02222a7c54f0ebd27e62d185a714911d462f387508113022447e454f893a30ba044c75f093a171c341854f185e02243af846511f927d60c18181107d26f624e84da93630b6c197408992ae02224acc3db07b228c24abc2bb03a9251638085bc811323ec04448d98bd6179c46c408984760222392c45d152113fe062899c897f060441b438592ae2562154c0c509fd07e62f08934822b27cc2f289aa8113045460986670ebe022408a8c1303d607e41548c310e4a178450341f981120454609875f03d628944fc8a1506d607e41de83d113b60bb44d8838483f312f455741eb897207aa08ac08903f2199c47e84bf0ebe1dfc08a83d30dde0f6c51688ee883f24040c1895a822b1d7c08a849d155e138420f8f1510660aec60648ef93ea17844f846ef986229aa34ec49d09c107e63af845f093a171c34184e107362e6a044c1f9182623f437780890d3a29145028a8b14c60f6417884ad07e61ac43618aff08fd1a761548b61185604044de872505e223bc519869d128926f64fe89fb1242304425689bc855329ac3928a0a81131d7c0fc849d02320aa404481368ddf07e460988fd144a27e4615810102322854608836b1bce1b2430786f7037a20ca34ec3d90306287a0fcc6ef0cce23f40fc8c25186a304434e85e1148d1a7625685e112022d8432381831066260415d81bd02020b3423f821f0d3a1b2261ac1f9186317845334c258ebe292c5158a6b07b228b44fa83d3155e12945b0898112be04044decc2517c51bbe4de86ee985f0f3c2704c2b8ebe306624e81348ddf30643774c259c2211fa60ccc190ebe18dc1ed8c25185630bc2f28a2d135530be51689f2985717bc2f08a2d1359309624e8c24983326f460c4c2588d22a4260ccc1906ef0ddc60fc5e5183717bc5344377937217844db41f98ebe0ddc25d81f898331d7c591c49d1645304e3af849d0b8e153c3414c1187b60f7450848d191a2092a48ac28b122930360b6827c897f12fc0f54b618472045441982bb051e05b435f85b916c11cd639a8b908f1f1e3c5f94975841625d25f3c0ab0ad2084471c4be5931a0fda5e7cbe70cd121060c1884095c30bc417789d091a3279c46847038e060e1250fca1f179d15e62bc83f68d7f08ec5708be4822b006c08a407980f22e6a20cc6bf083130160808134908321044674bf9895212ac5184bf389ca1502566c10704a518a633586288a7f2b3429f49c787ee1cd4559472586d60bc45c887250d6e040430789c705512fc639a850097df294c5f6c5e114a12fae22889da97d30fb42cc4be78d8611fa5efc16d054b09841524a9f86d62a7a4cdc0c513352ed61758e0893431b1c35a80c513412e8e1ed8de69717005c00f830e914f167427588a696d3128c2a4807906120e8a4efc449089a27b221ac9df086a114c21e8a1093bf2e2c4ef8b689717283450e843f13ad277e21c844b13bd2da64f6843714752d8615d80d304e52d7e5af8947094e24fa5afc4ab095224da0eac22f0599045608a81d48487110c22a89de84830904121802087471e7c1d1475f8be22d7c4de875e96bf17842f185df137a29ba565c2bb04762b2a5acc17d04952d5e2ce8549139126ce41982bb13652c2616e837895ff04044c0412f82a204ba568c5c715a11e5e254879695f316dc279859881ff014407f4ae182da0a920eac1d505512b4611d84cc946f12b451b4abf8b6a1662553c9ff04a529ce0538af894b7124c1f28041081128be2cd85c7047616cc2cc4895830605f444a4a2d85de2adc50fca5b0dbd286e1ec8a32906b060c0c088349393171c6f547f585e21fd22fdc5fb0d6e0fca4e3c1bd0ded25264a486de9083060442049bd847620cc15d85b3052605b413a49bb8b660a4c13a44f985e213e24d9c16d17c9266e4cd8be2884f16d419484268bf717ec55949b1954e2aca1c5c06d0715206e2f1881a930308ec15d82a692cb0ecc2954961807a02024a4c61907f1208e0c088228f7f171c11d84f08f4716d429547a19bc610123cfc3a707491e5e2558a2c860f127c18384088f1f1ba43168ab28f171e2c2f685e714391e2e50d85e9144d1dfe3bb85e10bbe))))) (q (q (q (ReplayFast.packedGroup 6 0xc723e8c7ff018a1f423ecc0c501861f62402c843106a21c206ccb2f16662cd463f80d919290c4e00b801f06251fc627489b48fdf0f8c55f47ed87b6030c1fa412d860204b23efc49908c61f7a29fc463179111f61b5853f08f91fae2a68dea820f041c0f347d7893e0c145c387da8d47152c18586a28f8f0204103472789de061c3ed471f8b3a30f2320c59d0b421902353c6a712651b3e2ce859b0a751a9e17889208d1302940518c06833b057c0d5819c8d0b010434283128c87391444f464183f6063a31ec575049518ee31e859d0b3e18ec41b463d8b3a167c44a463b8302238a1bfc4330b9e03b4078837f089e114c54e883916d6017431d836309c118ee2ce859f0b422864449818112510dfe07880ed06fe173c31e813a86ff18ec1bf463d9ca62a7231dc59b0b42113c06280c30fad18860af819b841a066a287ce670d110fc61c9831487970e6473b437f8b36167c2d0893301822012159c805018a1f5a158c0c70f6d0a862db827c84df08d40e182a083ef0ca429d41d38b3e1a9a0e0c49f060a100a0dfc7270041065602280470096328208fc491093a047a0bdc037010504361ee89ae817f043405f812b1b2504b61f18bd8824b04f40a181411b39043609680be81d705040548f5e8193343c6828d1102be0b5419a8c46817f34a40938d1e816322d442a8183107d026e0be817f129d01be2ef85e7105d00ee1aa84e0805b00ec24c826f01da00b42708c6d09b500b613780eb013600ec09280670db600b426182bf01aa1b3c63988d700be02c426a83b5017e319c78a89810036032409e815b0c7e190c31e8ec7012201c403781dd07620434670837f19bd043602f826304ca05ec0868ce882f7017c1bf8ce7021b0acc0868e37056e177c38f410d8432074c66740c9996e32cc025826304ca32d46578141043238fa05fc0eb01360afc2618ca5166602fc0a08c9d05922fa41d88ca306fe07dc30985d9079615a41dc8caa817f00b404d815b0c7e3b1c038837f0762328a058c26f01d6026c01d812500ce1b6c01684c3057e0354367805f093213741d480bf1952328459981430096056c31f863d1cda3b1c71b806f0162324c1d380c9192e043464e821d075a32aa086c2a30d95032610a81e1193a0b2462f40b1995202c41d38b98817f126426e83a907fa09bc075809b0076049401684c3057e1b3c02f859f074e02fc09e815b0c7e18f47368ec701620434037817b009638dc0648cdf08f6338a0bdccf908f633ca064c1dd052e18ec0e080c919ae11ec66a40c983a6099c0b940bf813600ec46b8c6704de03ac367802d00ce1b6c092805f057e1264261859f07e232ec65b8cb31972050c02582d902b6190431f863d0c423b1c4b3806f03ba02fc00980c902ba06fc0bd8245196232b40e981950a1e2b0a05fcc67017e098c4c0828f196a1f1c15887d88d9f03a41374485887e169c14285bd1c422d62137c59f093200ec13784e108c61194571426f8076049403386db04de121424c86cf09b6118c23287f10fdd1b3e06e84d518e203dc6a844859912235c24c84db191e118c1d487eb190e105463d8c6718fa2ef41d38c790fd909be01d80670db612642cf826f090a11941988ae284df235c1d4809b0076019c36d8125057e1264261859f04de04f40ad863d0d9e2e6c6438c9909b62ef46c08465074e205c6be4c9989aa03dc6bf4c8989aa31c464c4c6d98e22d825cdc03b0662322463684d519320cf45cd4c99991a322e0708c7a99130cc46388c6c98f311ec6444c7191ae126426a840507d2034a636c03b039a12642cf84db08ca31c2571c1cd18e1205e23d88170bbe12ca137c3310752073404d805f057e130c63e8d5b008a0cf46af84d51ac2050c0ad863d1c6e31b41378ae31ab109be069826304da09ac1378015003a28c41e7850306212d4623b811e890b126424248df8a1a0652242c4db090a1012092c49916a2136c2cf803b11be11940928129169a0cc4638cb030ba52b8e10782151aaa354c57185d296a30eac6384b4d82ea05624e8c2d9063d237e096803b0932167c0e685d318e2322c5e484d508c600ec46b849918f22d3446f812d0252049463683a716a1237e1cb8015003a0c442a585e713a201b446f4b4d872e034c00a801d1699322e01d812d0252049424c83fd09b6121463e80f71abd31e64778c7388ca386a638c03b093213842cf846308ca2c0c09681cd0ba531ae00a8c6a966b03ac59a4c5f98be2fa46414c6d9a8e037463e4b35965e2cd2635c01d06210d6e06a80df1a1500ee24c803b06ae01641ad84e098cf02d4069400b8016004432f469786721a5a0cac041032931961478e1c84b30a3c12c46eb841a1baa0c2c0ab03092b660228ad8882310445794c6185b20c72058c0b1027a043a067c14d019d317e07480dd1a950df6249837c98bb028c0294c598302234220bc3d9082d315611a855e98a3152c5c385108ddb126c37646e58a9a1b923edc5490fb530962488c24948b171c5224c4d98b2309c1d78006975b011c5d64c4b8a3225cc753819e988f14643398aea987b152c5614c3981823a5223fc10508fd30de7118e0f1d2930d61ed80c307ea384c7114c3183b6081a617c833057607bc166442b81a210ac2164727943a1c9a5f4c0e901aa32625e3c3db07ed286e1f283e90245276e2dc8be890f3) (q (ReplayFast.packedGroup 6 0x344a056c0111879001602980050331025620e88ba80270ed41d78d1908f6344a008c0b71a1a05146828049016a33fc0308013015a004408780951a22054c68d83ad07720ecc68a8d191a26052423d809312ce12dc35485c309920f342f084b282a7341c1a98152812b043c0a28d05015a004468380b71a1a012405a8cff00c2004c1da83af076e34646898d1b029211ec7af809506ea0b5c0a9cc75036210ba087c0ad0022341c05a8cff0172043c68883b5075e0edc68c848f1a26346c23d853d1151043e0a98d15028a341405680111a0e012405a8cff00c2004c0878d1b077234640a48e80821f058c05a8cff0026005457585190c9e2afc7878149021e346416c83b11a25054e05680111a0e051468280b519fe004c1d483ad0756344468d8d190a32052455f40ad815a31d40508d00815b311c047c5f91a29004605a8cff0ce602dc68681451a0a012405a8cff00c2004c00a84b71da63a0c3188e551d56023c68d80ad075e0e9c6888d150a32043c00882d515d6343c5278d09056a08c462f8c74821f0c7c3d7810e815b02d467f8061002605146828049096e18c40478d1b1d063aac05680150036344c0ed829709a234641da83ab1a22345428c82d90be60c7c087c9d718e9023e056801b07720ecc68c8d13011e134205bc0b519fe02dc056801b055a043c0c8863107720ecc68c8d1309a20a6c0a94191821e064405a8cff028e0514682804900c2004c25b4191988e0eb468a410f816a33fc0a382ad016e02b400d8d1b0322311c68a83a907560e9c6888d191a26177423d810f0d3e192c0a9c2411a0d043e6238d15075634641d38d1308f618c42e1810f0966054c68041919a3602d467f8147028a341402480610026064425b8e830b863aac0e7840d04e2344428c892912d20c9468783310022197c5b2805118e909c620680b519fe051c21284231a32345c2ee8963075234520e7c0b519fe01840098147028a34140248f5f012a3b4c72a801d039e346413885191a220ebc19783a91a260d2468a847b06de343a138c2ad028a341405b80b50036090456d8d06839f0ed468881451a0a146402480b519fe018400981471da63954156801b15b62b1c68341918b6e144c68d80b519fe051c15681451a0a012405c80b70026005400d8ad515a6166427582411a0e0aac0b1829b04e213140e781dd0a7a344c55f81911a060ec40bf8d190bba2662138c061002623da120c2a703b5051605c80b715aa2b4c13881310b31023e14b81da8027004c0478d1b043a34341ad8d0081270cec5608c74811f004c00d8144802734141098d070036076c10d8d1b0766344c1db8d1105b20ee468c85171a2a084c683820d1a1208646868093011e02b400e8015052e09041518cff08f613443178633012a0dbc6878bc11a06057c0098029056a31d228bc21b096b0eb468d44b1829e098c686448b81f610be1318d0a862f34340a08d00834301240b18063188e06c4360851719fe3b842b58b351a32052c67e80b50d2d03e60d78c5c819f132c0a18d110662033c28c8d0506ca345c25a8b9b0aaa122a067c4cb0286129468882d50662311c1de831f0d263aac2e186ad09160d9468b84df081e12d425885570bba11dc63086011a1a018c3be8cff1a0e10bc1518e40801f2e1c19d8c470096085c03184b71c6e3d7c31286031e1e068418b85191a0a38c4681802900a603e467e8415001e033a18bc063042e06840258c471da639547af8f0f06763ac45de8cfd01f20c5c68241a18096311c7698e551ebe3c3c19d8ad50a263ac43d78bbd0646004467e840d01a608fc05c8b33114e06846818bd31a0a099470e4c61988e012c15a8d011a1e050c1998eae98bf0b2468080f51a15072e10b81ca988f02a4680469186661a4261ecaf31a012fa60b981da97b3029c6804af381ba33f225ac40f15e612d42e18692979312642044bbd882a0c8a1aec1ef045d03e67188b331a050326680831906ca0d7468b80c901f2038467e40f99a02099407c8d0a97370b54054804b0d5a1764755831f0a26260c6838063042e2e6c7af46818ad21a025cdc13f028233f41368d0c943f02dc50f4b999c9e014a5c3c1431a012dee2128d1886b70984136835b19f92cd603182151d05067e727819e966706dc0d58d0b04ca341234bc0fb0d2d10465608410917b108463346979e2a345a208c2b5117a343c0548afb00aa345c00a86970d5a3aac6308411165f1034571c0d319f90f1e106804b01560ee41d98d191a2601946808143099638dc35483c715830ccc15a8d0e878f0f1c15a88bc8697029402942d785b20b5c6888d0f06962d9255fc06316f5293e0d381af1a0631d41f88df31a290fc628c80ab0ad226d463a85ff1a2e34041f883390d5a3aac18f832305b2103c50ccd1313bf0ec468c49d78662016a4dac0ab043606bc2fac33b0be919ce09e8d0086a7017419882b51a1e0d4c688851905aa19cc18b49298a320b5419248e38fa60a7a44fc52f0a962d5244ac89519de0cec6ee489586660cdc67d489393be11544eb40bf817e293a421c0e501e203dc6a444758b9e166c2cf84dd08e920fe55c82dd1581133e2ce85a102ca064a1f8c4cf06720f3216ec03f0b3a167c16e83f0906f0c5c28c8672902f166c2d0829505162c5a1e4cef907911ffe2cd85a1052a0a2c558400f801e) (ReplayFast.packedGroup 6 0x13162628df689f30d1442b817f0302233a268c8310bc220b218eca470bc2292a18bc31d062d06ee32881ba88a30bc44a484f881ff054414180c11d2a18a422880fe89931f6440380c1126902f606880bc898b0ed45ae44b787c6204a25acc1f137112ce5868e1485670acc06180c1126509d62ca8274822708d408944b184be10b2224c449121e0a0c438448f891e21dc1418912891f0a241408852891725f43f180c7120d12061a4851088ff1b4425c83eb0ff210a636a842888a72634128444985120a04427443d8b16160c2c8859717d110ee2cf87ee811313dc044436f89320dba217c4590fcd0cfe2dd833e883b124c39144158c0e14ea208c3331759103e11f8a30868b091442040db81b6298a045c5c701150d0e2e28aba867f168c43c42bd857a10ea19ec49b0e490ce611e8af8801b07ec0064335829e17744e740cf819e225419e8339066a33b2067c0cf068a0d0c19f8cf4868b37641a28cea819f033c6ed43f19692372a17fc2ff073d0f1e3af83938a9a272217ec46705f9068e0d1817686eb2bec06c436f88ca10121adc49d10490d4e2a68ac2819f033c6ef434b818e0fe2192ca69020a20ba18ec31d15021564543431d8aa6155453f4317950a2a342a88a8a85cf16d421642d7889e284a15ec4550886113c4ea42ab80c629f2151c45709721b441d384de84eb05bc13c42718a1214da12ac4ad08fd09060c186d90cd608de31e84fa845b2b844ec82ed13ed08ae2ef88c483df179c0f0c5e1118d073e2dd875c83830d7c1ea41a18342070444541cb80ce078460941c192ee06841758882834321f44bb419d8fa2030c060892c833300f409c41918d4a0cba0afc181154d04c60c0813104a505361788c588263279c27e411383021e72087c16d054103ee07d80c3018a1f5207dc803018224c207ac0f50ff6030449340f5818603143e640ef887a03bc2278453141903ce41680c112b503be21e8a3b087a112450840e7894e2922071ca5117f229a2070c59d1681033e44a834119ed03362cd85b31c3626ec13b8131140a319a064c36b0e06043205bc3e3038102b60638b0d07f102562a58510811f040437e40138b8e074a008c5950b0e09d2007c0ef01ce03ec079400d807a020c6f58ec080130e4c5844005801200140088cfc800b043c00480051a22023c63a800d19fa053404a8d18801b003468680051a22023c63a8423015a345a006c009000a34440a5814f019d00260028d11001e0644682820d011e31d45ec80450012032474140099dc2023c63a8045001e2f640c88d05041a001468883af1a2601947838e6d035e259c33080091a2a0edc68d856904560afc05b8d07019a343415e82970546066467f800d0026044a066c00f032234141068bd9011e31d402280051a220ebc68981af12ce19840048d15076e346c2b484811a0102de00781911a0a023c63a81af17b21a6a005c02b06820d2a004c19d000b00240028d15011e31d400781911a0a08340d783ad1a36002c62583a71a25002e005840d019a2b8a004c00b016e3dcc0028d15001e0644682820d17b2002425a40b7800a345425a800f0322341467e80051a2a08345ec8009082a0eac68c40058632003c0c88d05011e31d40d78004812308dc1488254801f023c63a80e101c6341c0b18213011e31d404881b11a1602dc68a8c471a12003c02283b5075e0edc68c8d131a3603d4258814d19f903d60318ed30caa3d4c0e540e3811e31d404881ab01ea340a048c0b71a2a311c684800f0122038c68581cf01ea0ed41d783b71a0634646898d1b02be0194577821b1caa068432f41cf81c6342c05b8d15188e34240078091011e31d40228d0700c6084c5b88e55076a3b4c68c81a189622b7467e40e39a1202440718d0301ea341c5b886491d36058c05b8d151a12003c0478c75075e0edc0d08d131a3634340e58c5f045903d61ae8d0881c702dc68a8d09001e024407186031cde2bbc12040e3811e31d4014800b06960d1407181cf1a2d02de68483a9001f3444118822f0122023c63a81911a0a340405082ab1a2a003c68d83b9076602dc68c8d131d5601942b580f51a1a0b24685400f811e31d410d8271035606c46818d0b03de0b246838317001e013450c42ab811e31d468080a1008a002c1d683ab074e145c68d8d191a26050c0328e831d5625cc1738b2e84e3023c63a8c470be902de0478c75075a0ecc05b8d1481c3038468241cf95ea33f2048c2310322341428980911a2214642b18d1a8123064468281cf1a2a0ebc1da809104830edc68d40919a32344c0328c47057e023c63a80450436317c68685dd029e3b4c04882b6839f0eb468d8519033b0ea46884191811e038463a4153833a05160148b98819f2dec67e40c980ca0ebc689408f811e032406789de8193340468984110191033e1d98d1b0e560ad46878d01019e0172087c00b01a503263958d1081270ccc33e40059a2234140028d03021e346c4da8c7501920172002c20d0096311c1f88d1b07660ee46898d1900ca0b640498b871da638dc7418e550c063aac18e840f1a2e00142ff8c74821f08341d98d13077234640498065188e0f1c63a8029170e2b62070cd0101ea342c1328af2815b10cc24588ba802304fc680400b802233f400a80ad18ea34040708e011a2d002628c8a4f0012002c19240b78be6))) (q (ReplayFast.packedGroup 6 0xffe2a5820709d602542db859d0d460bec3038a1d18623bb43918ba716da05cc1ff85d2821f16ec3ae8443137e13ac2ce810f03ae068c4dd859d09d6043c02e8485096e115c209875e888726ec152cbb1133905b62e3823b05761afc0b68587099905b611d82bb106605b446e42738e5e09ca12dc59d137e13ac2db847304b6152c1018209012a01dc72e82a50e3e0bec7768a1d0e462c24187c4a10a26174c16382b9072208841608065124e29ca16fc4a1102a076c5228134854b2e2c18782df0f7e076a12dc473137e0a940bd81ce81172d9418582fb0b6e13ac50e87231612022c3af81d7034505ee25082d1059a096c15d86db02f6110c2e488a70caf286c09a4473937e13ac239854b041239dc04a46078b8e074438144738b761d742ce89bf09d6043c15289bb08e6075c30384b7090b16ec2ef85e70c8e389c34b822b1492269c11a84848c0f13ac0d185c90ebd11ce24c84eb0a222d94221c59d0ba61cc45d3808a854b26ec2dd8bb10c9a1dfc0628442834708f40d1410f8b6e08ec15d88331302043c0b683430c0e0a8208dc23b057620cc4c082a50d26046c32b84730fed195e56886570ea9276e5d38006933b16ec2f386470efe03ec221403b86b200ea26cc35506b213624a0c4a118a1223e2a584ef0eaa01dc61844478bce111a43fc9430bda250221fc87f087e223a396c0c70887267439685bc8437179c22a844313c102ce10d80b293af16e42cc842d04c6001a4eac693054d216e2ef844f10b5274e4de835f155d273e63288fc937716ec4dd469d88ba1a72152c983054927262ef8455089e27724dfc5bb0a7126ee12c88fc90b7179c514485990b6216442f89b588962e424d7c5df0efe113c2f38a290cc215aa387c5e7134d1c16252870e85af177c3bf82d70e0926662218a48821b28fc52b8a75021a280a4c6c51d16b925e628284cc82ef16640bb8de28d5f07cc16645f78bee262217cc2f9104905ae0b586ae900f319447d403d807a201a4bbc5e7112d25ce1ed83d9101125b62f385e9132525a62f3897c8a1716842858730903b20b42f6881c92cf17bc53c49639c262a6a499c933140d243e58d8b2a91bb243c15347f98ff223721b7c46517ae0dba071c5e101c5252e513855314551f662f087d8878728041e149498bde17944f947318b8a1cc2223ca29088e29c24a2cb0514b124e618b8aaa92670bc45134929952a14e2493c13d027e056472481d88807100c2e88510878727c44e983c313d9244e1da84dc921f319c13948f78bc2283a477c22b03c3078446148ed9c0e23b2352c6a5004106c60dc81b70362369a135c26b01b1235611080df03b123262f085ed13dd009601380250009221e44285e1110d22ee1d584da91530e841b6833306e522562f08a0a911728fc52b84ad14f521e65238a67095a2a32355c6ab19ca0d046e343f187e221e45a98ce08d57375c6e8853d1b71039e2a486aa819f0f5406740e381ce038a441c0c305de252455b44df87720eb426f487d877e281a071ca3914e212b407140e797f2039c0714879968e0ccc66d484187b22922384c2ef17e21c22393c5c510810e8e3aa8a1d099901fe3eb8305093e15241d1803d0b861c9c03f4871818e094a427c57307ed21062a5859d162520d62e28b12904b15245aa448d87ca12341be481f935617844d6443b89d610ea409ce5d0275201641a880502fe232238fc4a10e3d0f3605583cc8d0304f45ad813f1c922cea01bc5cb006e04ea066c29301990a16142815e88230844340421f813e10420e5c21f0395054e0d581529023381c46a480b88661384077442788ba109a08bc1171849201e0fd8082900729241ee8a68884f0fac25c84268ff3110c2278a0e8feb02644e8479788b21f82146c79705191fbe1ed89ae8fd3153435547e78d3a0b8436d47d98bca26fa3e8c03d02751d7e17d875e8f9b040413747af8b761dfa115c5e704551d7e275830b0e0510ae2dc842a8e6312442e944fd802a020a146c4fd1499043e11d82bb130220cc397810e850f16ec14682868e4b167c2cc85cb08091c8e2cf85c507ca1662381c59f1bc6245213bc23b04ee0a9a378c2030326081216bc44305ad1bae1e884e08daf08ec15d8731130119ce3398e948da3179c78046c18976121c1d38aae8d53319c13e469f87b62f9474a469b89321a6a25bc457096d1a6e22b84da8d2f24bc477435b86b626f20c9c03d03251a4e397827c8d233a541ee8673820a2f3a2fbc6d70bee2fca13bcc6704ed19863fa89448cbf15343414655855a0a7a328c54d00fa081a085c1090216398a325c10500da04ca143c8b5050e213a324ca1f01a518f60d38aa485ff152417f463388d2386a318c06d03d918be24987e88c53152c0e946258a9627ea0d6c1ad1995181e36a80b5159518062f385e9115d0f161e2896d078625ba1e2c3bf078a25e2094c4a10815049e093812b0252359a093c005024e34aa284c811101612b440f445396be14244a041df83be34b21a5c34b018e114a2ffc5df13e117d619985a28a1f0e0c018833305aa024c28782f28ac308442b485608bbb118c24c840a8b87378c20445a385aa168a0dfc9db037d16d653d85e114ed168e0258eac8b17179c4bc456b8bbe15662f38a08879b15a41e645578d221bc4039451786761baa284c94b095a24e227eca3714d9) (q (ReplayFast.packedGroup 6 0x178445b40b788ae02da228c895140d112e2f08950886f231c141895e883322d4141894e836f06dc2b9404f839a2aac26480fb0aa6013a13bce41026906c6410827712a106b60d681b084ef031c51140df81be273c13b428989ee14d2140c9330bc2112a04ac2bb012a16dc36b427781be191c14180df091a078212ac23b04ee20cc15d85b7130623720dcc28312b5037e13f8e1d04921abc13f85b30a2a11a40dc80df092217142328433152a166c12a85d30cbe0a0416881ff02750a061408283070a0a243e584370f910a2627280c31106114448c425584fe3942116c8c50bca21da0dcc6af04fe16cc28a846908ca2a540dc8887045a17844518437118108b64508437117d06e63758896836f0a240dc40df84fe387435780df0a2e09fc2d9851508ca11a42198a950b3613dc20c81b7091e033412a82d10db6053457d807d061a08b41b642558c0e03ec1fa86b10d860a0c4a1893b12ba241c12a87d4836f1abc13f8a9501be10640db860787b60f641418936836f09fc2d9851508d210cc2f081b7050624720dbc5e104fe2a540db8a2d03020e1220cc6af04fe16cc28a846505030a0420c451784fe387427ec27f1ca2092220cc28312610a062f082831269037e13f8e1d0d5e09fc2d9851508ca11a421984f70a2e037c20c86bf0d5215cc1ed8a2d070a0a0443a44198b66145423284690b360b4436d814d15f601f40d0830d06d9037e06f8249891e178434340df8d5e09fc2d9851508ca11a42198a95019a181c429889711561eec43284fd114223144ac8c35049216ac25680df0831181e37585e1115a1ef442b88670fda041435886750caa0b2a28bc27f0b6614542328469152a394424786a90bc217bc4d685170c0d1bae2f0889a8d7f1afc141828912191afe437828110991aa635488488d5f09fc70e85708cc3198443946a9850221aa066c5c70199185e14486168d1b1a3442546938512242a346c28110d91a1e34382830512245a343c9fd10f515ce4348281108915c62b984f38ae213ca330c28110a1185e14189108c0f1c2443641b3870a06040d942738c0e09cc41e460782fe060c42941b9850624220dbc2ef0e12140439a8a3483670e140c1883a836335ac0dc8c80835b06cc0db8c82835306a40d881ad199106a60d981a9036e33422b9c2830ead106e20d868c8ae317b42f088b08adf26a42f089a48adb1d5c06287668ad7192470580d2819b08ec15d80cd1301101e2c68b6d075e0ecc3d143118d0e0c44203443787b210dc516444b94160bc451543c3878629bc43e89f082e705cc3e342498db21acc1f983f90ae6092221fc43f0872112c440451789ee20121f7c4c90bc203ea05ec3ef017913f644282ef112d13ce21588c4891b2ec423fc27f1c3909de15d8276803f01f436d4019803e0062239cc05053d043e60c810f0245110e24a847e88770f4c24d846309c110ae2f188ae8807185409943ff895620221d1c2ef13690e2e17883f686d716ec47e834584b22ec4094433f8bbe179c4cc433588c61264375430f89261232142c1af0a2d068e27981a2809f05d4027410b80c2042a13ac21d06690036320800c829b1b6c0ff854e825308ac142814d02520b7c16b82750bbe0cfa0a6c5df029a179c462414d84ea0b7c2dd856b0efe199c187814c850b0b7c2ef828504e90cfe2dd81810e1e08d43ce8666850b08ac2dd85e70cce20bc27280c105090b7e632864c85af004c153c2bb0d5e20ca094c56b0b761d742ef827505ae0d1412c82a7067e389c12087010bce0b7c3708627049615c42de84330fce04a219fc25904ea177c153849905ae0d1471382410e02179c16f86df0dc2185c313824b0ae216f4219840b0fee0ba44178a6907160dac54442df8a0213ec174856d096e26642de42d784b21932153c56b05ae0d142dd82a705be1b84313824b061f15c44d742a791d20bc4153850085bf140416f82f111350b7e54c82f10f5d0b5e42b8935119e248c1788a99054f1b7c30c844f05e215bc330427580ee1b42139c1811195096e2f380fa848708ec35482a6843722ec270408b87ba315203bc8fb00ee14bc03b821b011616ec3ae84a108c61baa10dc08b00ee26ec1218bb10435090e2dd875d07a21a7210dc33f0b76086c32380c50efd086e2dd85df05ae179c420877e82f7164c2c68274812b20cc4c0898304e5022e0e780770fbe022a008c511034a0042045c85b00ee1f7c2214077812a10cc2dd807702f60d6c045854b16aa224c38f830b05f6096c0f887a100360ffa0bdc077011616ec2a58b551cee096c239416d87c610ac08dc30b05f60e8a045c22f00ef0254219859d0b7611cc045811b0a96080c104871f1dda01dc4a082fb0f4228742778e5d02da090c1a18ba7061e14e20b6c54b04061c7c2ce82de8237128404a84330b76046c3ee8242823705ec29c408b8b76022c2a582090a7239dc44f408b88e6025421985bb0436090c08d83e30a7213ac0458402823716e42e3823b02da10ec08d421b812a11cc46b821a88e7272404a43ff911e00840d1853884b7152c5aa8b6507fe14e2087c4fd0db5025612d809508e612842ce805d021e152c2e98727174e12160038b6d059209b406c44738b760254087854b16aa38143ae854b0b3a12742a78e2b0269043e117825a812b096c4df84eb021e025473b8b650886) (ReplayFast.packedGroup 6 0xd7433841e78006039a0eac7fd05da0bbc3f980c1123d071e24e80e0838b17840a0c8c5028210aa027c301009d023e2c3808e835b1244360417b8b4a06b2047c57f02f500c6018808e82830504116414785760b5c0ea4141828204aa097c0c1025d05060078c73052603346328897152a21944298b11114104ae11588c280d70a4c0b84069820a30dc4718e95028219a433886c30cea18546f386fd02660f7c1f081c5038e01ac0348e628067060c2728235038623e438e88d10cde19a401981030c1e19d42a181e70a82151414e809d02560e0410e81471d750b662f682c48377088c0be81bb16b1093e0c0850113ce093a162c9950bc2264a159c8cd018a239a155c7db00ed0a6e24d8352840f267c59f82eb13c9076e11d89d48393000c07041ad8b5216b452541a789f222dc47a817d12a10526549837f159104e62d583d90af1042603686310266185432e410785660012059c5e11275011e251807d008e1942053c3491361027e0d68d6d1ae206d46424097830612fa047c3830666023a03dc07b1b3d023e04f83c900e101ee03d8cd31ade03b457d8db2810f3bfc039407b81d235ba02ac10711f1011e09c81bd011d00be00783688007171c0238003030e076a001c5c7008e3bb4414817503d216442c685850b1e0dec2a581dd07da0ad45a682b90582012402a820903922db4017838d0766000c1d084af029202ca02ac5c71dda0b0402485c506f60774004839903e20e441d082c70156069c1068055095e0edc1dc837308f20b6445c81490ab501562b48be71156042443240478b1a1b942e288290a96077402a8207010e025c0048399056a001c5b682c307220ae4088813d055a09b474b8161104e076429e8217008e0aaa02ac5cb0a96143402a879f0da501562c686e500aa20a42a5858d0dca077403d80a70b9614341cf829b076620e4257429b9d82172c286839f075e0d9c162883906da2d34161815511520e8408884c705362ee417942c590720b1a053c5cb0a1a0e7c1d78ec102ea07a41d98c271cf20b140538c0118122ddc3408bfd178a146405485f4814f309c053805580aa04f64938220814f172c286839f075e3a940ba81e906f601544548411074101ee76083a71be6001c5a682c3058e08841c883ad027a029c2578e790a7a01ec160435d8c32213a167c28f04b20d7416744079502178454243ed8b3a14442e48598873b110470f434588ee1302058c59d0a69026e04d80b0831b1f440c6409b868a026c4fa88cc868b22d404d88f285f316ec17c8076822b27cc08a85fe865b1cdc74a4115865a25bc0668114865b27cc00786971292178c4d589eb18ca0a4c6398a951236276458889e4865706244dd42f380c6085c2d142bd87060a2619986110d163aac16a809305e6144c14441a98352138a146c041007e30c2143ccdf19c611ec659424984920a345204277875e0ea44d8839e833b16740ce4255870637bc049417f81261a3c763807302fe143a124c28d1289036e5b088430492036c5cf42499086322c63f42278bc2228a0f0c39d027507461d48912837f21ec2f788c4836f31940d1c949103d06762a48de882af394c09d40df9ace330c06b8d8a817b0ea429540958772055a037c06f09a102066bb8d73066635d203fc0fb099215540ce407b8092084a007c47f001d013e2778593044d00460e881a2801f003c00880df089214cc14540118ae2003c3198bb103c1003e27e800f04fe15c454a828b01be0a1c2ce854b0022013c1ad82d10596153c57d84070b1e12f4294826d0861013e00880df04fe15c40078a95050e0a2c27e859d0a961cc4275809511ae01ec0db84ef16aa062c15780bd07da0cb402784bd1545013e13f8a950516037c143854b0b3a013c2e984d30596106c218407b8a96167424d807b0ba6016c027c4a90399003e008857109fa037c13f804f050e0a2c2ce854b04aa1cc4007849d0a9e017413b88d4801f0044027828b09fa09fc06f82870b3a15c42a5825509d616dc03f82bd08e202040db84ef16aa062c1578413001e103c010832b09be14aa007cb55055e0a2c13f82cb04da003a0dbc28b0a1a0d140f040818a96167424d807b1856174a03fc28b01be0a1c2ce854b04fe09542db8499102a181c2c7807f01021f1c28684088103164438681db0036290a027c0df0a5a19242f08418802315c413f89290a7213f429b857104fe16cc1b780110c4a158c2c68591009e145c21b848f036e1a1c18d85551899013e2ce854b093a2b0c39382d10db609dc41481fb04f214445c581a48023092413f857106de16cc29b84fd0b3a033432a84ef034a0b2c00880810a0a0abc0278514810313bc2a58511037e16540408015148500461b7849b0cbe004402d804e8cab09fc1b785b316ca19545c58e05034a0b2c330c26b148519561b7849b0cbe013c16541b98372230a109c16304260aaa324c8b30506253230bc4671c35049e0938d95024e261c6ae41bf8a9630c205eca1d004206fc0ba80bc8023062c03d82bb002112a612d82b2802313bc2a5801087ff12a41ff407b8a96005c0c5807b1861181e2a5818b06162d52277c54b09de061c28845938b261a8c6f14419916e0a0c4a84287850e10622b9c5c5092a197a28bc68d05061a4a21bc6170cc102f611f80bc83c310dc0f085e10371145632480d889ef)))) (q (q (ReplayFast.packedGroup 6 0xe2a5800313b504ce0be83e0825f178c04841278bc20242072c5c107e103262e08e1a8187049c70d40918122251c1a78a6b018627a40078c1b1372386c066861708c2264450b8b11146902461a7809114d5030e061834f14d5030e072852d096a296453488ad0186319470d8947001e060415480c9142d0396198805d096a386c2e088ad001e01445348a5f0ac629942a88ce4819311942f68a52818710cc22a8a6b1c3612d203ccc130396078c6d7406186fe2c5a02cc059134a31942228061137a115c03c405980b201840324059893a04d44de8457052e016450d81ac80b30a5c091801b002a2abc43c8a67148e0ef424e8059140e018c2e18a8705d2032203cc14700c726f44e9847080b326f4557849d07a611c403c805902760e9c1cd841d03a621e423c4061944e031403180611349018e5138063148e26f42198b2314ce385435a86c7130221e40808e0c80cb319422240638d36289c4de8433155e018c4d281eb14ce385435886c3130204045438ba3079e281a031cc65088a01864de8433155e003c030869b144e12cc53383a713c501860078e950ce21864334867500c2018c24e82ad08e5018e55782cd0b3e08bc1d3800702990186523899f144d017e5928a9301ca2c02000c0010bbe179c3d3401382fa0502000c013000215943d340138bca00043a985650003004c0328e1b08d23194000849d1026018c0b985c703d20b0c4818e2a8003004c0328c65025e1d140ba80c31c3611a4632845f0866017c0d98001032d017e030805f0e2204cc399417582ea07a2000c59b00021cc4030805f018a1e1c103871b0d76187c38541b38936197a0cbc06100be1c543b1813392c61c2a097c01300ca386c2328c650e7a1c5c00781328187386c632846501861cf4007812f0e2e04ce060823f051904be70d846918ca077409740c398ca1d1470d843308be11a463280c303ba003c062823f026604be24e8813025e05ce00089fa82670334389412f80c6065c16140c3818618d433686b5025e031c1fa8577001e0932097ca9b0e7d030e030805f018501963d585e10f49004e09981b302e602440ed823d17b600040328061002637843dc87811c36116c3bc40139c36166c030806500be1b1c36486cd0c72183430f862b025e188c13d879b059e0b64009845b0e2e1d2c3ac83c70ec20efc1c442d987ba129c1ce80cd0e910b3e70d8467051b03343a5427b851a14c470d875904f6116c4f2428d9c36166c032805f066209ec009845b0e2e1d2c1e38761077e0e1c176852d0ee5004e3b7874d00261c6213dce1b081a11b406687130942074c409822c847b018403280630dea1b24307823d070a1bec3a387430a8e186a11ec06500c2268437a41db9c361d04007823d0ef6116c3b880c503b608fe3e98622847b003c3a08e1b00c2018c11e877108ce1d6c066874f0c461c7433c867b02f218343078615025e1c6c11f87d70f121bec3c2423f8942019402f8765077e0e1c00082e903a6163c204423d9622076e066874e836704cc3c8878303661df41ee806100ca024424187570d9a18ac31180cd058906ce70d843318ca116c3ab8767018a1e1a099c133019a024432c82d90cb2166c0d98001106a1d5c030805f0c4619ec30a870b0bc21c820d9c65903b62f6c007806100ca018c311871d0cf205e4306860f0df206cc3e086fb0eda1de43eb8798836705e43ba87690ae61f5c0d9879483b7019403187570f261e34311898b0f8105ce2f187aa82671eac2f187908187030c09941718bc2270a0b6c83305760b3a0b5cb21162a15a4593412d88be1d5a093c4690ead046e1b9875681bf243c06f40d19c3202be46b875c80433c441044017804200e400b8534804302bc22c81270b720f8c010858d0e490086057845907c60a6406881270b3e13c419c879706060082057c039002e14ea01cc039085e02bc2a5816b01a2046c096416b824e00e426684c502d61004070416b885e02bc2a5812d802e2d52057c12712f200e62e5812d0b1a1a8c00185c5081a016c01c83e706f100e60078369000e0984160839100720b1c106826303b201940e680af027a3b3c7484017824e0f8c2cf845b047a005c18282fb060205ac2c685c502e214b4584800713ae098c712416b802e08f422d816c802f386411e845b024e16e41f1859f0ba2172c24f84a1092605c4266827b002e0ce429881db051a0c4200bc4f502d6005c0b941db8b72147c4c6826303b5049e093823d024e12dc3ae423d88b61f82093c23f047a1644093802102360bd416d806b0a750b6e093823d047e008416d844111f9049e11f823d0476235c1838041060600fc14684490ba2116c1cb813b06d604741e1812710390c1e1f1830688930f8c20285d1051a1f82220c5b907c6116c258817085230a444e744379dea0b4215ecb171632174a0c9c2bd00e505960b2819286bb103428484ab06b910ae299805c883312740ab441380ba07321c5c2630599093e1c58577049d0e060c08380838b071442b43ed83021b84313828304a50e5e1cb83d487c3088c318438b85e22fc41c543df92aa17844a943c991ee284a059c0b3127d0e7e2a98dc6870305f447543739d2a0b121aec4a710310d266c78cf101ba368a179cd87197e035c6b242d793120e1214ec1ff1ca108b6007829306d104c60c082530262) (q (ReplayFast.packedGroup 6 0x2ffc33e8bfa81ef0cc40da8621021a19f45e540ef81de052413080f7001e2de20cfc00d01ee2dd45b5818d836a317209fc331175619f45d441258a2602c2086c00d17fe18845e640ef801a166c16688fc81d7003407b8b7481470cc4289800d1592302c6298355005206d40518c4300a60b543018e67063d02a62ce859b069a14ea02fc94b144900860548ab9006a2a8200cc01900421b3c1af80eb0196035c02f40eb8b36167407585350a261b3c19880ef163a2c04015800d162a09940678b0e81df166c07585a10d9e0d7c0068295071603c45a740218d9e0d7c0a44019808200342ce859f0b9a16840c780190dba0c541cc802081d716742cd800f156214ec1af81b6819f06bc106819f01f102f644c82f11119003600686ce815300ac0148ba880c3033c04d400d8b9e02f40ab80bd01d600340308aa0801b02f42cd85a10b3a02a404d88290b4202f42cd800d01de191c2cd818111dd03be007859d0b36167c2d08a3f1442253c5f18b110d62265c3618b2911160432054c0eb0b3616840548295001e16740948829019d02a600780a881d7173c320813a817b02f42cf85a10b3612a400685cf0b36167c5498afb0bf2202c59240bd817a003c2e785cd01d62c1c15e80dd04ca2c02075c00f01ae03a40c68b78817b167c006859b017a11bc0778b8d01d22c9205ec5cf017a13841a884dd077216742bf857b0b36162205ec59d0afe15ec2cd83ad082902a65bc85cf0b9a2ac407482bc80c32dac0748b0a801b003c0588513081a16742cd80a9027e018407581df0846108429d833106b20d7c05e80a1001a054c0fb40bd808a2dbc5c18b7d171e2e245c08219029e02941908f0f03c500360ef859d038e02a4030859b016204fc211853b06be0d64198842101d60114289840d0b9e15f42e685a1017a00340c78c2f0276077436a812503ca076c0fbc0e9161d07966198c29185a155c57641db8142011410c81db1d560c8c0748b1e817b2e5c5d58ba517522ecc10c80bd0641077e054857b016215fc2c081df016216742cd81f681d704fc05885cf0b36167c07581e50652109402e84db11262b220f2c0eb015215ec058857f0b02077e04a873881d702a4030813f0162144c206859d0b36108c57d8aa5153a2af455a8049043214ec198835f06462b1405ecf0f01d501860e382c9017a2ac457d8060817b071c16480bd036f2de407b8c20817b04fc05480b1084206dc05e8474836f071c164813f0842308c2118c1716f20284054807b0162144c2be85cd06620d641af8153182a30745d084cb001a0954574413f8152071c058857b0b0609e416482a08153071c05885130b02148c29481df05ce2bec0db82c9015207945c18b93165a2df410e814b0d9e0cc41ac835f17022e240528206815302c42c082e715f6144c2ce859b152e2a745678abd156a04fc10e853b06620d641af8ab9158a02a410341e581d2037458041b7836e2cf20efc26d1df6071e2cd88fc817b15fc2bd83ad017902c62cd80b0836f2ac406e8b78834f166c2d08445030205020d1c09b161506361328b2c822b045446486970346386c0db81150bc2003c22f846513ca03344b8891d162227720c5c0110a7100f60e48727038e0b3401e8002813b02740f2822480f3304c03c81df1a750476379811d061d061e5b38cf8823f0d7428483ff101d033e2ef81a6802306342db801103ba047c47d4011831a171c2ce84eb0b6e08ec2cc80cf030e00442c940cf819e061e2db818d11b2047e11f89b2819f06342e380cf033a073a008c1870021033e297892f0b6e13ac0c5818d0b3a08ec03b81870b8e14bc350854b0b3216ec47d8981055e02ec35280cf023e2b0a067c46b019d063619f82750a9213ac121800f047a1c04335824b11f205e428882e9049e20a40c686b304f6179c47688e484f716ec0be85e70255092e121824f04ea20a42a4818d09d608f438086b3049605e428882e9051a05f413d8600851b2044469427b84ea1524275824b02f21444174852f0486093c0c6859d047a1c04359817d10b217142a7424b831a25a411e87010cd6003c12186b30a5e093c13a8829049615dc2a4859d0b760fcc174882512da128c122803284eb090c11e87010cd6003c13a807702f223e42c542758486003c11e87010cd601dc0bc88f9031a14bc35985e712fa26145da8114849f06341218245047a1c04335800f04ea01dc0bc824e84eb063429782430b7609d413d8435087e05f40e488da84f7090c0c6827504f60a342f3889702fa23940e4c49b03910a362dd827b031a1e2a13dc54909d609d40bc851106120ba429782f9048608f438086b3001e1cb4275859d07e60f5c4b985c5122909d60c68243048a003c11e87010cd6093e47c82530bce122a0c6c24309d60aac007823d0e0219ac0bc88f9031908fe11d82bb047d090e0ba864c847f2f7c121418b83161b9403b423d91f616ec3ae85e7001e093c2ef85e7047e003c2ef85e70b7a319432684ff0479093e4fc833f0b7908fe227823d91ae28a20c6c5e711c100ce2a78135148a0632000c001006501a60008068840f00042d141eb800209d20f4c001082103ae00080ea83c700047af41db80023a0a0e5c0011d1506ce0008e3a80c3018461041ad878a0b120cbc58d12ca001a0bac2911c3905ce1788181001e093a0a6c17d1819) (ReplayFast.packedGroup 6 0x2c41c86cf00160d9400c837f0042002c006859d0b3617342d08bb70136394c10440198b9a003400c8209004216742cd85a1034500862cf85a10046177c01084c880471b3c2cf800b0b9e008c59285df06c61384223402386ca002a010c00b0b9e055a00cce530017008400c800d0b3a166c05885130016008c0148aad17c22f0c3448b711cde180c5c2800d00a6009c58a40298b36008c00580b10a26008400c800d0b3a17342d08029031e0774378815d00561a240208bd5041a066c7708e6f0cc6180c11282bf170a00c2020c00d0d1216842e6859d031e1bc40ae81dd0b3604ac289804500820afc0268053004e2c3c0b582850a422c7a026c6030c1239bc332819b044a082c5df4041808a166c2d085cd001a16740c786f102ba144c14580310c0639bc0cd829500f500c60298027102d00ae2d0800b0b9a00342ce8029031e1bc40ae82050b36008c09580b10a26008400c8ac5154a15a40cd8acf0c9e14ec2908f0f06620262011c00b0162008400c800d0b3a166c2e685a10062063c102802300562b145528aa90a760cc410680ab0b3a16840c781dd0a261ffc15f8adb0c9e3b847878663045215a45678521013100ae0d78b0f01d22dba011c00b001a167401080b10032166c6038aad17c22f0c29d802317f60d6407540238a2600340118bff01261a5472a8ada804700341a880ea80170064006859d0b361684015818f02ce3c2c0ee86dd004601040058c07155a2b945fd8b1500e60e0c1a08289022a2ffc07883511815002e005802b02ce1b7402080230b3a16840c781dd1e1602c401080190b3601340d78bd515be2f2c587807307060d0429d8613051217645e680f1030a14841a88c6e809b00642d0802b1e16059c36e8041004616740c781dd0162166c5628a8f157201cc1c18613051214ec2ec8abd066206142908ace801716840158f0b0032059c36e8041004616740c781dd016200842cd812b009a002c5628a8f157215a40398383159e0a242908abc801717342e783a50a2616742cf800b17aa31040d08331019d002e289856900162f2c62482850a4230ea005c5130016180c3028e671d8e024c0398afd0a422bc2026c00d180e2ab45728bfb010e002a015c00d00522e740108bc3155a0064344859b0162144c2ce853b0662054a014c59b004200c409580b10a260064006859d0b9a01340148ac5154a15a43108acf0c9e14ec01585211e1e0cc41048099957a2744049883e805302c42cd8021006204ac0268513003200342ce85cd0d1200a45ea856917ba14ec0158521066208245e686b90c06399c2f9809317a20b745e540298162166c01080310256013401485130c4239bc301804501f10136289802100322a845cb8bb3050a15a45d58521177500c6018804d154206bc5cb404d836a18f2018c00d155a2e740d58bc2805702c4289859d0b3614ec198802b004200342d0812b00622e742f3809a8063144c2b4803115422e5c5dd82850a422eaa018c59d0b361684030402b804200640068ac517aa301c5d98689035e051431040218b3a166c29a80a5003216742cd85a10a5200ac0c78021158a2a842918acf0ad211140a0827302fa23c2010c529008a00ac052801900620082022c59d0b362e12018c523022a166c2ce85a111fa0afc0c7851306b200c40228569177631bc0da80290136013462b84390acd01362cf85a10c762122022c57b0b02050400781b517422edc0228265085901162cd859f0ff100c66348c4f176608440da8029031a180c3048e670cca274404e8c5b05ba2bda010c59b0b3a1684294802b031e029428980190a4614ec010833101de313a010c0210a2616742cd853b066200c462b8c491776024c04c818c806315a40a081b517562ea404986951d56175c35685610bc60f32015c1dd014a144c00c859d0b3616040158ac50a4614ec5678569001e2ac401880a306b22a8456481a714ee099414c833e80632b142b48211157a02ac55c80930d2a19942eb82290bca1582015c0a5003216742cd85a1008a00ac62785230a76315c19885690282003c0da8c171756028c0b2826104ca30ec5788c2d168a0e0c0a581e88057148c0ee80a50a2600642ce859b0b4214ec19880a901de00c4624802b01261a3c7878ec70c1601cc0c68afd02ca2eea018c00d00321a2405285130b9e16742cd85cd0b4215a42228141001e06d40268ba1182a05945748031057901360ee85690b3a16841308265009a2cc45a1816515ae2c04018c0c100610136108859d0b4201345d28c2902ca087c576404d8ad20844022814b03d6081c0268c45076230fa077c00d0d1231a46208211040e003c60e826104ca30cc0a58b4a815300342e680a304120b740548bb318b600a43fa818c815302a45dd8c630052063404c85f28153003c1088569028206d45d78ba1009a09841328ba502962cc2052c513003200346038aad0a52148c0528bff181e0cec0778ae5001e2fd4130826517ee2ce410e814b040e01340548bfa81d703ac60540ef801a301c0778b9d0b3a166c2e685a100ce082403040ef801a16742cd85a10146133c0b2818f17f6008c57281dd032502a616e8c028147010426740198d9e0d7c36780190b3a166c0548bb7069a028c29a40a982921b3c00c812501520d5401080ef0662067c3018e671cde04fc198800d01ee))) (q (q (ReplayFast.packedGroup 6 0x1f4195800d00ee05e42ef85bb047a1c043738039002215640518445070a2a7c4aa40a3801a08f438086c50cd6123447c85eb0bce27345448803134e2bfc6f34039802e01dc03e8179002e00e411e87010cd60cac2ef848d0b76028c2f386470efe21c441740a38b76024600188fc80fb16ec716822b0bbe08f4380866b091a16ec2f388fd12ae269c5198064802f005c368405f8012028a025c4970232012a029c5bb0315012e0cc8168809316ec023c053016e062a00bc00f008e08f438086d9002e0dac0bc89890ea1011e632823d0e021b6400b836b02f219ac02440338c5e0032011c0030eb9005e00b85c700f9005e00b805f092a17140234017848608f438086c50cee19ac37f837b00be00340488033002e012c1ee84e509ce177c2f5882b020a383437e829f0906053c10a82b706e225ec33f4017848608f4380866b012223e40c0867700be00cc01180170f66090c11e87010cd630e2011c23d0e0219ac121809111f206043598023022a00341d18976812308f438082430db203240c080a9048603240c08091172a218c27282430302017c00b885d0b1e0f5c1218245047a1c0433586ff00be169c2af82470bd203dc08d40c9847a1c0436c89890bbe268a054c2e91566218a048c23d0e021acc0118115001a0e8c4b4408d9cba2184618407d80be03dc0e7402380be008c121823d0e0219dc33580330bbe17ac05480a3001225aa011c243047a1c04335805f039e01f474a85e70bbe008c4d3408b884e003203ec0530486091412d405f80be389a03ac4870019017e47d800f047a1c0412082de80af0df4006404b8b4e022a024c23705ad006670d81150ba2172400c8813079e033a01ec3fd014900ee1758114801300ec2e480090412394c01d85c90012080c38681dd057e0b1c1608049041a3b7c09e8ecf0365002601d803d0076000c03e8e5303e20b0c729811f057208840048e49039a00d606a81d88013088423c81610b8a00342e381590c8a11ec1d3800907660de426383a102220db425782d30096132c01a821702160b1201ec5cb0b92171c6188a45026d00ee01d85cb02ad00ee01782bf00760554003803d0b963b6201ec367098e012c0ee82c7041e39ec1d383b107420ecc03a81cb0ad212ba01dc03b0b96000c0ee813b05920984131813d03ea0b1c1608dfd0586157476783b908f2058c02b827f0b8a163c15f83b7051e10c40d9821312ea09240898452807705e44148189007600f400382c9027a0b1c2ae852f0ac500f619885c50b8e0d9c1bc83b3098e14bc16984af1cca38c41618837058100ee13f85c700060f541d08757035a23e43138707052608f41e14003893a00ec07080030db600f472e8221124e017c0fd812505a1017e24e803b01c2152c001804d0e4e1b6c72e803d001e0da41648203011a04d2001c03b0e4e20a424e80e10c66017c29780771272000a02fc03b093a038409d8e5303f6049a01dc419021e0324168827f003e017c09483d10075017e0878127093a024436d403b825612ec064869d0c66127408782cd05a20cd4405803b0772007c13185b5142a0a041a4805f0bf6199a095c9d30191049e16882cd0442249c092c2c70aba0ee41d68aae821f032408789d3023f0ec4242410f893a021c0ff86da8193127429d8813001e1b6c064849d05a20da40ff8086817b05e409485b50d4e060405e40ff818e238a07cc4611c3503de2a6849b010d039628f8527010101460288114819f033c00780e4819f170407b84dd0936172c55785bf08be119407c817506620edc1d780ff0a5a033c0078729087a200403f86aa81ff0edc07f410d9b8a370423d8d9681f3117c19880f709ba126c557846501f20cbc1db852d0b8208e407fc00f0e52132440081d5073e03ea07cc2e305ca28ba07bc00f076a039207ac18304a5011e2a68086806723e40bc80468017002c01940f18016106a077c00b0ad503ae005816e81c7002c0bb40cf80160642058c00b0a4902ae00583528153002c1c940a580162452051c00b0fd50276005840e8137002c1a1409980162faa049c00b0a9d02460058200810f002c2e9408180161662029c05308ce386c04086ed0be10206029846705fa127c34c8a91098101ae70d85f080a710ec3ae404d80162b0a022c93d01822032020c0d307d2102201bc00b106900ae24a800c8033002c0f0854e801b0064006802b06ee00dc02080cd008a2d8c312810e808b04bc5f740418082144c0158536808300341bb80cd02ea003c093804114c229544a1898f02260502020c00d0a5a297201bc22d006e016a015c091001a0ddc70d84690bc62fb2014c5530709009e1e0811480430bbc08a401981220064010800d801a1bba011c00b05350086011802b004e0a4c00780210122130401480e31af1008614985b1081a00ac01380cd001e00a402081210041010608a87b500a200c602e8c8480430454007802100a2321472e80be804305042f680208057008c03584c10c2e0454149800f0056047c3da805100ba338a015c0cd0c2e0454013802317de17b44c780ff0281009e0ba887f004718cc08a8e1b08be11940668293001e008c0ba805101ea009a014c0c1018a1fea013cc850e560ad42fc8080804705d444e884d11222c4442f40198bc20062010c89d152a229200cc5e5136d00362ef80908017) (ReplayFast.packedGroup 6 0x1fa46358660807b386c2e085af0a6200bc02e800f010614a428e8e5105960b4404984090d0600f42cb81fd03e6010c071409387f609ac058409184d2039202bc057021a05ac143408380c2020a017c5310122017401740918b96163c2e0840480ef37346cc847b1b9101860308cdb02de36fa030c17902d6337201ac0351ae500de0668077019a0774030803713022d4404885b713020aec11d85c7016a02ec072827c81230334025875c80ef30bc47e403791fa171c3ae815d01c2095c00786670022139400080f70c8e20cc0de8163012200dc0af840508c60d9c37b86e90c5a2acc27d814d030201da048c01109ca052c05e855302aa0502026c04d054e02264ab88fc80c7018c06740839b8633840bb8dca81030344057849908b601aa039c26f0ccd018e2f180c880c338b4048875c80af062c6e84045808a041a029c15702ba021a027c14900ad012e29a800100a6012c29c83d11072013c00181890392258408381dd098604ac2b18d83192201842868d7a80c30e0c0398ef90ca5014e09f866709d214d429c804f0392129425e8163025204ac23e813c809704fc33384e90a720f4429a81c90a9604ac2b1804b0b1a13b4043815d02ca0eec18c832702f6146c37186e70fe204f2025c3d10a96144424084d905ee0eec0b2815c808f00dc29f4045808a01ba014c0291302046403740298cce003c000816d13020404014804711de191c0be8e2c808f011c08e804b00a611141118108808f094c3388045080500a641981bd02ae00040ce801100c213942fb804700c600a2036c77f0ce218643f64063830627fc07a4057822e026c348811e808b38b4036813c808305a401d83f8807f33946e381771b9d00d664281771ae900b625280078fde199a000c00718ca00041f7400b98ca08b42544001893a1b6c0018135000213740058e2b002a0f3c041400b8002127436d89bd006a1704000800b000e018a005c003093a04d436d84dd05c226f422e845f074e255c00580930736020c00a812302b201d2005cc65000612742e4800b16a9000624e813506b6001c36d802d007e22f472983b10006003c26a8163076a06546328957028a048c00a808305fe004433386470002031404c403f897a11c2016c6db093a18cc409800f005a00f61b48034805b17041ad400798e6001c075802d18ca030201ac2d1053a021a016c8d709321b6c72e813518ce0362003c499005a137463980db01d6017401e803f07fa0ea429d8539006a16dc1d383ad0a56098412e8007114d00fe24c84dd01d6319463988d7179200dc1d4803f0082051c32b4041808a12b4044403f830e00fc65480d5198d00fe0bb80e905e500f624c802d09ba03ac02e88d704be319c1338057030a235c24c80eb18e6036c02083fd006a0202016cc7301d6235c24c802d01a6098c00d826500820ed429d853902a61d7a01ac5030a7500b606d84d501d6126401681d1006a037c01e82f302d605e4660403d81d2035464f8179194100d6075805c805b03ac5b280eb076a036c26a80df005a00f401a8220807b31cc58181d2805b31cc07580db18ca235c022802d044200fc06b8cc102ce04fc29d84eb061600f201fcc9502de3622016cc7311ae319402280eb01b603a406a802d1942076463b8167007e04fc07984eb007903ce63980eb0a7500f624c83e70079036e24c840b09c2136c1ab8c7101b503ae2ee846301d6319463980c181e61784044c089018201f20c5cdd508f6366a0c2c3a70c89057e0af8074822b0d1c08a4179866604520bbc337022905be19d811482d70d0408a4169889a04520b3c31b0229059623b8378824311dc090412388ee048a006c4890019058e25d800c82c312e40064119823200320afc49300190576248800c82b30fac00641578b8a00320aac00f02bd044e007811282a716140cb40eb80061f9a052c0a501d5053e14181ba80c305e412c8060829b0bb408a414b822202dc04481730eed02f600885f7017a1e3a008c0110b690116008804480b3004402c4149802206e20a2c0110565041e0088106827f0044203413d8022114209bc0110add04be008841e81e70044079412b80220c5a094c0111821049e0088df4824b00443d4411f8022291a08ec0111241046e0088a06822f004441641118022231a087c0111201042e0088904819f004453740c980222a3205bc011141502a600889a881470044525409b8022269204cc01112fd0226008895e80fb0044418407780222232029c0111199012e0088854809300440448b570b69011e008890111fe154c482403980220c72014c01112be00a4222403787ca003200bc49b009900460e78807002e004401b849b00720f4c17f83b1155d00de008801700722da408a8011002e00e402485bb008e08f438086b3006e209417c82e9009600344da877e8097045c3aa8098806f004400b8039006e152424d800a808f014c00b40398022005c2dd8047006e004424d80170a92177c115848d0b76179c7138667009a269c4038647133a0534219833f08860c9201bc0110392005a008c017002212442e280e10022005c03b850b0b76389c47e85bb0c8e08f4380866b0022005c03b81790bbe08ac24688f916b2094c1198037067e00e4025870e8073004400b8077054a296c08e8f09106500de151809b0992141c01b4011802e)) (q (ReplayFast.packedGroup 6 0x35dc0138029111200dc0058766806f001c0ba800f003e14b400b818f012e35b2016c007002e386c2198021015a1784433402b819a001a014c007001214b427b4009800e14b4001801702ea007c0048181005200040d8802b018e206a015c01f0ed500a60038025801e14c40184009800e008c00785311ada0abc004402382ea007c000856c803300040018017003e0ac43b34011800e000c70d80110002003c1b083a9006a006436a80d88033001c001801f001e000470d8361190a0f2c01280051ac6028426a8d7902862a5426182bf017e03740ad8d4d0c7e3b1c038837b1c0a034a008c00700060f540088395004608b432f800f071a0e641d581d70d9608bc00180290a1a0062014c00302ea007c18988df003302fc03c801880230044011c2d1055e0f54117854d0119004600383d505a208bc1d4854d002208b4341401187aa000c1c7802b02420eac00780108033008c3e1400980a23212001c007005a0064165801f1c363944001800908da00dc186850301e200a201bce51000600b401b8019000e007c70d846d07aa003c0418423005100de02e802d9ca2001c2998e1b0b7e002429880f901de00a200cc05f1ca1005e00381750186001c70d85c1000e007c0168e1b08da000400780191ae6005c018c0510061005e00b8175003e211a00cc00702ea007c0168e1b08da0004007801716ca0c34642852d00a221444d8884b02ce35d200bc007005a007c70d8037007211b42e080070946005c00c873a806f00dc01cc00702ea030a01bc03702ea00e4009894d000e00e401b852d02ea112a005c49b001500e60038037005a05d400f8039124a24ac496854902ce1d5c000849b085609dc4248051190d00e60ba81c502ea00b4059805107be001c016801f1c3611b424d800102ea00dc0b3803915361f3c215854904ee321a01cc00702ce16b470d84330d6e1ac42fe86bd022a1c1420b4037800e05d4061801f02ea00dc01c802103f1002e003865f00ba002a01cc007005a007c70d846d000205d4219838515661b7c30c83f903f100de003802d003e386c236800102ea24ec49883d90042271c1c24033990a05bc6ba402f88be13ca016c00702ea04b470d4029800e0dd470d400b803e002c0e6401f800e386c2e080071c36119c007801f16ca00bc1b4840104e2021a011c5e10f89007e0038e1b15f6001c019802f1c36170400f846718e6020400783450046020c1d7832f003a2d4402b4023800e386c2e08467001e0da40178c730a6e039c1ea401f800e386c23385c1003e00bc168822f0c5214da008c0110219007e00384a11c36119c00bc00f10260da2009c52d000d0046143817700ed003624c806b000f23f4003801102ae1d7424c800d01c214ec0088007008e1d72008c75d000231940038081002600343238003002e004425685e1009d004600b875d001a000c003866718ca191c000812500fa0444054800f022601a400881e7016d005e01b800d800e1d7424c821b08c614ec003875d0932086c2318017045e00342db84eb086e025200bc0070eba08bc00685b70932137429d83a9075a13ac21b852a8027001c0408038801b14e400385350fbe1d72003c9cf0c8e1d7400980070bc2049c47e8001001a02dc0ce80110cce13940aa8110801b003c00385e1002e38b4006806f11fa0004088817d159a04ca00bc01300ea04da009c235001a091400388fd0952003c3bf824d0eba17844cd867101461864009810b0096005c09e814b008214bc008401781ee0cf42094013801a0914254800f000e1d744778235049a19bc08185e10efe266c051806f026602dc19e8051029d003647e802311fa001c3ae81ef1c5a000424e800f02fa088c129866f020607b4033813a800f018c003877f11fa273c22280130a92005c04d800d00b2052458884bd023d003647e89cf088a1dfc08b800f0a92005c04d81c9021e126c0008e950cd219d4588811f003e05640b086670f9a003200fc675020a01ca009c007139e111424d88fd00021dfc0088013003e045c016809b0156043c00787f9005201b407a402d823e11140a48b10803f00442228001003e0124007810f025e026c33381c300aa272c19640138022273c222849b11fa00043bf804d0136004c02c800f02c21a7c19e80208027273c22288fd0efe126c026809b046a14d400881170026055c045816101ee0084021812f08660d2a009c11711fa1dfc24d804d0136273c22283db020a004c00780c90bb603fa009c117088a00040a48672800f23f4632806511fa1d74000877f02361114003804b0a960524029852f007a01d404d4007888a23f43ae80010efe046c08780070aea003c4cd824d023e19a433880890d86185430c809b00820114325806f005a0162003c10f088a004c22288fd000e08d44ab809a800f046c3bf80850076111447e875d0002032412886690d86024408f8089008a026c1ed8c550baa001a048c3d90b56157a022c45d02c226f40224085888a23f43ae800101921dfc0488251027219c408f8619178e058402c8045810a0112048c57707ee1aec0078b7e80cb23f43ae811b000200443bf88ef02e6019203ac03711f9010e0ac800d085201d201ec03b0d3d00be0178e1b18e6170401e81c1093e197c728403d9c3600f41fe85310a5a00bc02e85c1010216bc16580911ca2) (ReplayFast.packedGroup 5 0x40048003000a00942f280058066000e0ba8004800305d400280010026000c017803a8007000400980050bde011a000c0010032000c00880c500150016002800700010016002800d005a009a002c019000a00b4008805100ba32340628002800f000c00880c500220064411801107da0062001c00d000500060038001006d003600783ab000a003426d8016801f005c24c803109c1001601c8004800f17944b34005808a2bec002801701b2010c0694005800a006400b800700860114020800f02ea005400e805b06d2007c009832f0036023c014802118ce008c03f84d70269006e00d803d034a0272010c01d008a005c02080430032007c009832f002a016c28185630069007e0228041002a016c0ba8bd3003e00ac0d4401f808a010429b800f002a016c1b4801d007a147c05280b901b1001600b80190042011402085370a26001c007801f1ada00fc72e872b15ce0d840028d751ae605fc011403f8056027a010c021003100d6007803e8053003c29b850300c100860168020803f05d400782af005200d400f8c84806700cc2f78a82808f1784019400786de001a022cb37000d000600087d880872a54003404188d2001a01ec5b3000d00ee00089c280731704003403780022702019c001138900c62328006805f1794541402d8a66001a015c001046100a62868684804f05a40014025800205c200cc1410bc20062011c00f004633846d080e91aed008e0078da115f6374c0768d76803300040df4017800217c2008c0010cb500262988006800718dc000c0071c361704011800700060004206800f0012033400b805d002232146bb80250065005e003863309e5000e0038001001e000c00b8e1b086600641ec80310c660fd458886bb0c3a009c07e80cd058a05443f285e10fc5009e003800f1c3600c4065836501b10096053801f875235cc0b58d768033001c00f800f006218cc3b34001803e00041e480070002007c70d845f0ecd000600b80c5000e00042998007002e000407c86330032003c70d802503ba0d7c1b2835106b235dc6428d751ae6155c00280271ada060432185ed1479009e0078003001238c4760807b035e35c2012c007000203e400c8175001e005c0c783811ad900060038019001e007c70d802508da00040184025800e00640ba801f1c36117c2b68021801e00c200cc141000e386c01782268013001c0ba801f0006002407d80250281002e0078021026100262f680070006005c004802b0a62004400c8029001e35dc0138037004200b45b987ad0f6e002c3d84037800e14c4015801100120064001801f001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25817 : (runProg 6 (evenMask 217) (s25817,get4 s25817 0) p25817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h91 h94 h103 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5017 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1121,Z5736,Z1121,Z1121⟩,⟨Z2173,Z6508,Z2173,Z2173⟩,Z3328⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5129 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u12 Z1406 12),(R Z5866 u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6734 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z599,(R Z5310 u120 120),Z599,Z599⟩,⟨Z1752,(R Z6102 u74 74),Z1752,Z1752⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6886 u74 74) u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z879,Z5551,Z879,Z879⟩,⟨Z1931,(R Z6318 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z7155 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5046 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1193,Z5777,Z1193,Z1193⟩,⟨Z2222,Z6554,Z2222,Z2222⟩,Z3415⟩,⟨⟨(R u7 Z339 7),(R (R Z5162 u84 84) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5974,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3670⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5371,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1789,(R Z6150 u74 74),Z1789,Z1789⟩,⟨(R u116 Z2645 116),Z6925,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z943 u27 27),(R (R Z5581 u117 117) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7448 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5072 u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R Z5806 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2251 12),Z6610,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3471⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1614,Z6006,Z1614,Z1614⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6786 u80 80),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3719⟩,⟨⟨(R u7 Z713 7),Z5390,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),Z7023,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4283⟩,⟨⟨Z1025,(R Z5642 u127 127),Z1025,Z1025⟩,⟨Z2042,Z6404,Z2042,Z2042⟩,⟨(R u116 Z3117 116),Z7742,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5110 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1372 91),(R (R Z5832 u117 117) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2276,Z6664,Z2276,Z2276⟩,Z3545⟩,⟨⟨(R u12 Z553 12),Z5268,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1695 65),Z6052,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6843,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3783⟩,⟨⟨(R u1 Z817 1),Z5512,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1862,Z6272,Z1862,Z1862⟩,⟨(R Z2850 u39 39),(R Z7065 u74 74),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4515⟩,⟨⟨Z1079,(R Z5677 u120 120),Z1079,Z1079⟩,⟨(R u57 Z2102 57),Z6450,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u64 (R u62 Z3266 62) 64),(R Z4975 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5021,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1128 u94 94),(R (R Z5751 u120 120) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2187 u74 74),Z6516,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3357⟩,⟨⟨(R u7 Z302 7),(R Z5138 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u12 Z1411 12),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2344,(R Z6742 u74 74),Z2344,Z2344⟩,Z3632⟩,⟨⟨Z615,Z5340,Z615,Z615⟩,⟨Z1757,(R (R Z6112 u74 74) u80 80),Z1757,Z1757⟩,⟨(R u116 Z2598 116),(R Z6890 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3866⟩,⟨⟨Z908,Z5559,Z908,Z908⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6330 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7195 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5051 u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,(R (R Z5787 u120 120) u127 127),Z1206,Z1206⟩,⟨Z2237,Z6570,Z2237,Z2237⟩,Z3433⟩,⟨⟨(R u7 Z343 7),(R (R Z5168 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1498 u94 94),Z5982,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,Z6761,Z2404,Z2404⟩,Z3689⟩,⟨⟨Z654,Z5375,Z654,Z654⟩,⟨Z1799,(R Z6168 u74 74),Z1799,Z1799⟩,⟨(R u116 Z2649 116),(R Z6936 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4167 u84 84)⟩,⟨⟨Z972,(R Z5586 u127 127),Z972,Z972⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6370,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z3029 57),Z7491,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5078 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1302,(R (R Z5815 u120 120) u127 127),Z1302,Z1302⟩,⟨(R u12 Z2255 12),Z6626,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3500⟩,⟨⟨Z465,Z5195,Z465,Z465⟩,⟨Z1637,Z6014,Z1637,Z1637⟩,⟨(R u64 Z2462 64),Z6793,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3738⟩,⟨⟨(R u7 Z720 7),(R Z5400 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1847 116),Z6212,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2815 126),(R (R Z7038 u74 74) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4375⟩,⟨⟨Z1044,(R (R Z5649 u117 117) u127 127),Z1044,Z1044⟩,⟨(R Z2053 u39 39),Z6416,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 Z3197 126),Z7748,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4940⟩⟩,⟨⟨⟨Z262,(R Z5115 u84 84),Z262,Z262⟩,⟨(R u91 Z1378 91),(R (R Z5836 u120 120) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2285,Z6686,Z2285,Z2285⟩,Z3563⟩,⟨⟨(R u12 Z557 12),(R Z5276 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),(R Z5518 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,Z6292,Z1876,Z1876⟩,⟨Z2888,(R (R Z7078 u74 74) u80 80),Z2888,Z2888⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5686 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6464,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3276 62) 64),(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5029,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),Z5759,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6532,Z2198,Z2198⟩,Z3375⟩,⟨⟨(R u7 Z311 7),(R Z5149 u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u91 Z1424 91),Z5956,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u126 Z2377 126),(R Z6747 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨Z623,Z5347,Z623,Z623⟩,⟨Z1761,(R Z6120 u74 74),Z1761,Z1761⟩,⟨Z2611,(R Z6894 u74 74),Z2611,Z2611⟩,Z4055⟩,⟨⟨(R Z913 u84 84),(R Z5565 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,(R Z6340 u80 80),Z1954,Z1954⟩,⟨(R u121 Z2960 121),Z7275,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5056 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5793 u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R Z5177 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1568,Z5990,Z1568,Z1568⟩,⟨(R Z2423 u39 39),Z6767,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3707⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5379 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,⟨(R u116 Z2700 116),Z6972,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4211⟩,⟨⟨Z978,(R Z5614 u120 120),Z978,Z978⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6380,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z3047 121),Z7578,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5083 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5820 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z6636,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3512⟩,⟨⟨(R u91 Z535 91),Z5222,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6028,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u64 Z2474 64),Z6807,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3754⟩,⟨⟨(R u12 Z771 12),(R Z5407 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 Z1852 116),Z6224,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2826,(R Z7049 u74 74),Z2826,Z2826⟩,(R Z4411 u120 120)⟩,⟨⟨Z1054,(R Z5660 u120 120),Z1054,Z1054⟩,⟨(R u103 Z2061 103),Z6426,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 Z3207 126),Z7754,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4947⟩⟩,⟨⟨⟨Z269,(R Z5121 u84 84),Z269,Z269⟩,⟨(R u91 Z1387 91),(R (R Z5851 u120 120) u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2292 u76 76),Z6700,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3569⟩,⟨⟨(R u12 Z561 12),(R Z5300 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1729,Z6074,Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6862,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u65 Z853 65),(R Z5531 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u39 39),(R Z6300 u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u57 Z2941 57),(R Z7118 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4559⟩,⟨⟨Z1105,(R Z5705 u120 120),Z1105,Z1105⟩,⟨Z2136,Z6484,Z2136,Z2136⟩,(R u64 (R u62 Z3280 62) 64),(R Z5001 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5035 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z5768,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u7 Z335 7),(R Z5155 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1459,Z5964,Z1459,Z1459⟩,⟨(R u126 Z2386 126),Z6753,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3656⟩,⟨⟨Z635,Z5352,Z635,Z635⟩,⟨Z1765,(R Z6132 u74 74),Z1765,Z1765⟩,⟨Z2632,(R Z6898 u74 74),Z2632,Z2632⟩,Z4087⟩,⟨⟨(R Z938 u27 27),(R Z5576 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1963,Z6352,Z1963,Z1963⟩,⟨(R u121 Z2964 121),Z7355,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5065 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),(R Z5799 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6600,Z2245,Z2245⟩,Z3456⟩,⟨⟨(R u65 Z428 65),(R (R Z5183 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u27 27),Z5998,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2428,Z6773,Z2428,Z2428⟩,Z3713⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5383,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1823,Z6190,Z1823,Z1823⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6977,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R Z4243 u120 120)⟩,⟨⟨Z987,(R Z5631 u127 127),Z987,Z987⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6392,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7647,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5103 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5827 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2270,Z6652,Z2270,Z2270⟩,Z3530⟩,⟨⟨(R u12 Z549 12),(R Z5244 u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u1 Z1672 1),Z6040,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u128 128),Z6829,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3776⟩,⟨⟨(R u12 Z777 12),(R (R Z5414 u117 117) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u116 Z1858 116),Z6248,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2836,(R Z7059 u74 74),Z2836,Z2836⟩,Z4475⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5669 u120 120),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u57 Z2086 57),Z6436,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3220 64),Z7798,(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5125 u84 84),Z291,Z291⟩,⟨(R u91 Z1391 91),(R (R Z5861 u120 120) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2308,Z6725,Z2308,Z2308⟩,Z3594⟩,⟨⟨(R u12 Z565 12),(R Z5304 u120 120),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1744,Z6084,Z1744,Z1744⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3839⟩,⟨⟨Z864,(R Z5539 u120 120),Z864,Z864⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6310 u80 80),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7134 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4587 u127 127)⟩,⟨⟨Z1112,Z5715,Z1112,Z1112⟩,⟨(R (R Z2162 u46 46) u58 58),Z6500,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3320,(R Z5008 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5018 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1124 u94 94),Z5741,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2183,Z6510,Z2183,Z2183⟩,Z3351⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5132 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u12 Z1408 12),(R (R Z5867 u120 120) u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6737 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩,⟨⟨Z606,(R (R Z5311 u120 120) u127 127),Z606,Z606⟩,⟨Z1753,(R Z6104 u74 74),Z1753,Z1753⟩,⟨(R u116 Z2589 116),(R Z6887 u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3861⟩,⟨⟨Z882,Z5552,Z882,Z882⟩,⟨Z1937,(R Z6322 u80 80),Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R Z7166 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4623⟩⟩,⟨⟨⟨Z35,(R Z5047 u117 117),Z35,Z35⟩,⟨Z1195,(R Z5778 u127 127),Z1195,Z1195⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R (R Z5164 u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z5976,Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z6758,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3671⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5372 u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1790 u39 39),(R Z6152 u74 74),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u116 Z2646 116),Z6926,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u91 Z958 91),(R (R Z5583 u117 117) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨(R u57 Z3019 57),(R Z7467 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5075 u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u121 Z1280 121),(R Z5810 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2252 12),Z6614,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3473⟩,⟨⟨(R u12 Z453 12),(R (R Z5190 u84 84) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u64 Z1615 64),Z6008,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2454,(R Z6788 u80 80),Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u7 Z714 7),(R Z5394 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,Z6202,Z1833,Z1833⟩,⟨(R (R Z2743 u54 54) u61 61),Z7024,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4291⟩,⟨⟨Z1032,(R Z5644 u120 120),Z1032,Z1032⟩,⟨Z2044,Z6406,Z2044,Z2044⟩,⟨(R Z3120 u128 128),Z7743,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1373 91),(R Z5833 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2279,Z6670,Z2279,Z2279⟩,Z3547⟩,⟨⟨(R u12 Z554 12),Z5271,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1700 65),Z6056,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R u1 Z823 1),Z5513,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1863 116),Z6276,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z7072 u74 74) u80 80),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4519⟩,⟨⟨Z1082,Z5678,Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6452,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3267 62) 64),(R Z4976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5022,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z5752 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u74 74),Z6518,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3359⟩,⟨⟨(R u7 Z304 7),(R Z5142 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u12 Z1413 12),(R (R Z5871 u117 117) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2345,(R Z6743 u74 74),Z2345,Z2345⟩,Z3635⟩,⟨⟨Z618,Z5343,Z618,Z618⟩,⟨Z1758,(R Z6114 u74 74),Z1758,Z1758⟩,⟨(R u116 Z2599 116),(R Z6891 u74 74),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3868⟩,⟨⟨Z909,Z5561,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6332 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7197 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5053 u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1207,(R Z5788 u127 127),Z1207,Z1207⟩,⟨Z2238,Z6572,Z2238,Z2238⟩,Z3439⟩,⟨⟨(R u7 Z344 7),(R (R Z5169 u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1499,Z5984,Z1499,Z1499⟩,⟨Z2407,Z6763,Z2407,Z2407⟩,Z3690⟩,⟨⟨Z657,Z5376,Z657,Z657⟩,⟨(R u103 Z1803 103),Z6172,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2665,(R Z6941 u80 80),Z2665,Z2665⟩,(R Z4171 u84 84)⟩,⟨⟨Z973,(R Z5595 u120 120),Z973,Z973⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6374,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z3030 57),Z7502,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5079 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5816 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2256,Z6628,Z2256,Z2256⟩,Z3501⟩,⟨⟨Z493,(R Z5205 u120 120),Z493,Z493⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6016,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2463,Z6795,Z2463,Z2463⟩,Z3739⟩,⟨⟨(R u7 Z722 7),(R Z5402 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1848,Z6214,Z1848,Z1848⟩,⟨(R u126 Z2816 126),(R Z7042 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4383⟩,⟨⟨Z1046,(R Z5650 u120 120),Z1046,Z1046⟩,⟨(R Z2054 u39 39),Z6418,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u126 Z3198 126),Z7749,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4943⟩⟩,⟨⟨⟨Z265,(R Z5117 u84 84),Z265,Z265⟩,⟨(R u91 Z1379 91),(R Z5837 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2289,Z6688,Z2289,Z2289⟩,Z3564⟩,⟨⟨(R u12 Z558 12),Z5279,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1723,Z6064,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R Z5520 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z6294 u80 80),Z1879,Z1879⟩,⟨(R u64 Z2898 64),(R Z7084 u74 74),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4543 u120 120)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5690 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6468,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 (R u62 Z3277 62) 64),Z4993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5031,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R Z5760 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,Z6536,Z2200,Z2200⟩,Z3380⟩,⟨⟨(R u7 Z312 7),(R Z5150 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z1427 91),(R Z5958 u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2380 126),Z6748,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩,⟨⟨Z625,(R Z5349 u120 120),Z625,Z625⟩,⟨Z1762,(R Z6124 u74 74),Z1762,Z1762⟩,⟨Z2613,(R Z6895 u74 74),Z2613,Z2613⟩,Z4067⟩,⟨⟨(R Z914 u84 84),(R Z5569 u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1957,(R Z6346 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7297 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5059 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z5794,Z1235,Z1235⟩,⟨Z2242,Z6582,Z2242,Z2242⟩,Z3449⟩,⟨⟨(R u1 Z398 1),(R (R Z5180 u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u27 27),Z5992,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2425 u39 39),Z6769,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5380,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1819,Z6180,Z1819,Z1819⟩,⟨(R u116 Z2706 116),Z6974,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4219⟩,⟨⟨Z981,(R Z5616 u127 127),Z981,Z981⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6382,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7593,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4912 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5085 u84 84) u120 120),Z164,Z164⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5822 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z6638,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3519⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5225,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1659,(R Z6030 u74 74),Z1659,Z1659⟩,⟨Z2481,Z6808,Z2481,Z2481⟩,Z3756⟩,⟨⟨Z773,(R Z5409 u120 120),Z773,Z773⟩,⟨(R u116 Z1854 116),Z6232,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2827,(R Z7056 u74 74),Z2827,Z2827⟩,(R Z4459 u120 120)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5661,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2067,Z6428,Z2067,Z2067⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7759,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5122 u84 84),Z270,Z270⟩,⟨(R u91 Z1388 91),(R Z5852 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2293 u76 76),Z6708,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3570⟩,⟨⟨(R u12 Z562 12),Z5301,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1735,Z6076,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6863,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u65 Z854 65),Z5534,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u39 39),(R Z6304 u80 80),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z2945 57),(R Z7129 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4567⟩,⟨⟨Z1106,(R (R Z5706 u120 120) u127 127),Z1106,Z1106⟩,⟨(R (R Z2157 u46 46) u58 58),Z6492,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3317,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z5771 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z6548,Z2219,Z2219⟩,Z3386⟩,⟨⟨(R u7 Z336 7),(R (R Z5156 u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,Z5968,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6754,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3663⟩,⟨⟨Z644,(R Z5360 u120 120),Z644,Z644⟩,⟨Z1773,(R Z6136 u74 74),Z1773,Z1773⟩,⟨(R Z2634 u52 52),(R Z6900 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4091⟩,⟨⟨Z940,(R Z5577 u117 117),Z940,Z940⟩,⟨Z1966,Z6356,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7357,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5069 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5800,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u12 Z2246 12),Z6602,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3458⟩,⟨⟨(R u65 Z431 65),(R (R Z5184 u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1580 91),Z6000,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u103 Z2429 103),Z6776,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3715⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5387 u120 120),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1825,Z6192,Z1825,Z1825⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6982,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z996 u52 52),(R Z5635 u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u103 Z2024 103),Z6398,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3071,Z7674,Z3071,Z3071⟩,(R (R Z4918 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5105 u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1368 91),(R Z5828 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2271,Z6654,Z2271,Z2271⟩,Z3531⟩,⟨⟨(R u12 Z550 12),Z5248,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1689 65),(R Z6044 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6840,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3778⟩,⟨⟨Z782,(R Z5415 u120 120),Z782,Z782⟩,⟨Z1859,Z6252,Z1859,Z1859⟩,⟨Z2840,(R Z7061 u74 74),Z2840,Z2840⟩,Z4483⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5670,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2089 57),Z6440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3221 64),Z7799,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4968⟩⟩,⟨⟨⟨Z292,(R (R Z5126 u84 84) u127 127),Z292,Z292⟩,⟨(R u91 Z1392 91),(R Z5862 u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2310,(R Z6731 u74 74),Z2310,Z2310⟩,Z3595⟩,⟨⟨(R u12 Z566 12),(R Z5306 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1746,Z6092,Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6874,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3840⟩,⟨⟨Z869,(R Z5541 u127 127),Z869,Z869⟩,⟨Z1924,(R Z6312 u80 80),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z7151 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4591⟩,⟨⟨Z1114,Z5723,Z1114,Z1114⟩,⟨Z2163,Z6502,Z2163,Z2163⟩,Z3321,Z5013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5019,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1126 u94 94),(R Z5748 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2185 u74 74),Z6512,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3352⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5135 u84 84) u120 120),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1409,(R Z5868 u127 127),Z1409,Z1409⟩,⟨Z2334,(R Z6738 u74 74),Z2334,Z2334⟩,Z3613⟩,⟨⟨Z609,(R Z5312 u127 127),Z609,Z609⟩,⟨Z1755,(R Z6108 u74 74),Z1755,Z1755⟩,⟨(R u116 Z2590 116),(R Z6888 u74 74),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3863⟩,⟨⟨Z885,(R Z5556 u120 120),Z885,Z885⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6324 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z7192 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5048 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,(R Z5784 u117 117),Z1203,Z1203⟩,⟨Z2233,Z6560,Z2233,Z2233⟩,Z3427⟩,⟨⟨(R u7 Z341 7),(R Z5165 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1495 u94 94),Z5978,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,Z6759,Z2401,Z2401⟩,Z3675⟩,⟨⟨Z652,Z5373,Z652,Z652⟩,⟨(R Z1791 u39 39),(R Z6154 u74 74),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2647 116),Z6927,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5584 u120 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1976,Z6366,Z1976,Z1976⟩,⟨(R u57 Z3020 57),(R Z7471 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5076 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1288,(R Z5812 u117 117),Z1288,Z1288⟩,⟨Z2253,Z6618,Z2253,Z2253⟩,Z3488⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u64 Z1616 64),Z6010,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,(R Z6789 u80 80),Z2459,Z2459⟩,Z3735⟩,⟨⟨(R u7 Z716 7),Z5395,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z6206,Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),Z7028,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4303 u120 120)⟩,⟨⟨Z1038,(R Z5646 u127 127),Z1038,Z1038⟩,⟨Z2047,Z6408,Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7745,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5112 u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1375 91),(R (R Z5834 u117 117) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2280,Z6672,Z2280,Z2280⟩,Z3550⟩,⟨⟨(R u12 Z555 12),(R Z5274 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1701 65),Z6058,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z6847,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),Z5514,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1864 116),Z6280,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u64 Z2886 64),(R (R Z7074 u74 74) u80 80),(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4523⟩,⟨⟨Z1088,(R Z5679 u127 127),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6456,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3268 62) 64),(R Z4978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5027,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z5754,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,Z3372⟩,⟨⟨(R u7 Z305 7),(R Z5146 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u12 Z1414 12),(R (R Z5872 u120 120) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2346,(R Z6744 u74 74),Z2346,Z2346⟩,Z3642⟩,⟨⟨Z620,Z5344,Z620,Z620⟩,⟨Z1759,(R Z6116 u74 74),Z1759,Z1759⟩,⟨(R u116 Z2602 116),(R Z6892 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3875⟩,⟨⟨(R Z911 u84 84),(R Z5562 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1951,(R Z6334 u80 80),Z1951,Z1951⟩,⟨(R u121 Z2958 121),(R Z7198 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5054 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5790,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2239,Z6574,Z2239,Z2239⟩,Z3443⟩,⟨⟨Z387,(R (R Z5171 u84 84) u127 127),Z387,Z387⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨Z2413,Z6765,Z2413,Z2413⟩,Z3691⟩,⟨⟨Z663,Z5377,Z663,Z663⟩,⟨Z1805,(R Z6174 u80 80),Z1805,Z1805⟩,⟨(R u116 Z2694 116),Z6949,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨Z975,(R Z5597 u127 127),Z975,Z975⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6376,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3032 57),Z7506,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5080 u84 84),Z141,Z141⟩,⟨(R (R Z1311 u30 30) u58 58),Z5817,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2257 12),Z6632,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3505⟩,⟨⟨(R u12 Z500 12),Z5206,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6020,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u64 Z2464 64),Z6796,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3741⟩,⟨⟨(R u7 Z723 7),(R Z5405 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1850 116),Z6216,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2818 126),(R Z7043 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4387⟩,⟨⟨Z1047,(R (R Z5651 u120 120) u127 127),Z1047,Z1047⟩,⟨(R Z2055 u39 39),Z6422,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z3204 126),Z7751,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4944⟩⟩,⟨⟨⟨Z267,(R Z5118 u84 84),Z267,Z267⟩,⟨(R u91 Z1384 91),(R Z5842 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2290 u76 76),Z6692,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3566⟩,⟨⟨(R u12 Z559 12),(R Z5282 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1724,Z6066,Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3808⟩,⟨⟨(R u65 Z849 65),Z5521,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z6296 u80 80),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z7085 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4551 u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5691,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6472,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 (R u62 Z3278 62) 64),Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5032 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),Z5766,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6538,Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u7 Z314 7),(R Z5151 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5960 u74 74),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2382 126),(R Z6749 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨Z631,Z5350,Z631,Z631⟩,⟨Z1763,(R Z6126 u74 74),Z1763,Z1763⟩,⟨Z2625,(R Z6896 u74 74),Z2625,Z2625⟩,Z4079⟩,⟨⟨Z915,(R Z5571 u127 127),Z915,Z915⟩,⟨Z1961,(R Z6348 u80 80),Z1961,Z1961⟩,⟨(R u121 Z2962 121),(R Z7302 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5060 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),(R Z5795 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6584,Z2243,Z2243⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R Z5181 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1577,Z5994,Z1577,Z1577⟩,⟨(R Z2426 u39 39),Z6770,(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3710⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z5381 u127 127),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1820,Z6184,Z1820,Z1820⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6975,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4231⟩,⟨⟨Z982,Z5625,Z982,Z982⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6384,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u121 Z3058 121),Z7633,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5086 u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5825 u120 120),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u12 Z2262 12),Z6644,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3524⟩,⟨⟨(R u12 Z547 12),Z5226,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1663 1),(R Z6032 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6823,Z2485,Z2485⟩,Z3763⟩,⟨⟨Z774,(R Z5411 u127 127),Z774,Z774⟩,⟨(R u116 Z1856 116),(R Z6236 u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2830,(R Z7057 u74 74),Z2830,Z2830⟩,(R Z4465 u127 127)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5663,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6430,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u64 Z3217 64),Z7760,(R u64 Z3217 64),(R u64 Z3217 64)⟩,(R Z4949 u120 120)⟩⟩,⟨⟨⟨Z271,(R (R Z5123 u84 84) u117 117),Z271,Z271⟩,⟨(R u91 Z1389 91),(R Z5858 u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2294 u76 76),(R Z6713 u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3589⟩,⟨⟨(R u12 Z563 12),(R Z5302 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1740,Z6080,Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z6864,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3830⟩,⟨⟨(R u65 Z856 65),Z5537,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u39 39),(R Z6306 u80 80),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z2946 57),(R Z7130 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1108,(R Z5707 u127 127),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),Z6494,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3318,Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),Z5772,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6550,Z2220,Z2220⟩,Z3388⟩,⟨⟨(R u7 Z337 7),(R Z5157 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5970 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6755,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3665⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5362 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1787 u39 39),(R Z6138 u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2642 116),Z6919,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4111 u120 120)⟩,⟨⟨(R Z941 u27 27),(R Z5578 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7367,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5070 u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5804 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u12 Z2249 12),Z6604,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3469⟩,⟨⟨(R Z436 u74 74),(R (R Z5186 u84 84) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6002,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u103 Z2432 103),(R Z6783 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3716⟩,⟨⟨(R u7 Z707 7),Z5388,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,Z6194,Z1827,Z1827⟩,⟨Z2735,Z6986,Z2735,Z2735⟩,Z4275⟩,⟨⟨Z1023,(R Z5637 u127 127),Z1023,Z1023⟩,⟨Z2030,Z6400,Z2030,Z2030⟩,⟨(R (R Z3095 u52 52) u58 58),Z7675,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5106 u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u91 Z1369 91),(R Z5829 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2273,Z6656,Z2273,Z2273⟩,Z3533⟩,⟨⟨(R u12 Z551 12),Z5249,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1692 65),Z6048,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6841,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3780⟩,⟨⟨Z811,(R (R Z5416 u120 120) u127 127),Z811,Z811⟩,⟨(R u116 Z1860 116),Z6260,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2848 u39 39),(R Z7063 u74 74),(R Z2848 u39 39),(R Z2848 u39 39)⟩,(R Z4499 u117 117)⟩,⟨⟨Z1076,(R Z5671 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6446,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z7808,Z3231,Z3231⟩,Z4971⟩⟩,⟨⟨⟨Z293,(R Z5127 u84 84),Z293,Z293⟩,⟨(R u91 Z1393 91),(R (R Z5863 u117 117) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6732 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R u12 Z569 12),(R (R Z5307 u117 117) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1749,Z6098,Z1749,Z1749⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6884 u74 74),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3854⟩,⟨⟨Z875,(R Z5548 u120 120),Z875,Z875⟩,⟨Z1925,(R Z6314 u80 80),Z1925,Z1925⟩,⟨(R u121 Z2950 121),(R Z7152 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4595⟩,⟨⟨Z1115,Z5730,Z1115,Z1115⟩,⟨Z2164,Z6504,Z2164,Z2164⟩,Z3322,Z5015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5020 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1127 u94 94),(R Z5750 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2186 u74 74),Z6514,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3353⟩,⟨⟨(R Z298 u69 69),(R (R Z5137 u84 84) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u12 Z1410 12),(R (R Z5869 u117 117) u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2342,(R Z6741 u74 74),Z2342,Z2342⟩,Z3620⟩,⟨⟨Z612,(R Z5337 u120 120),Z612,Z612⟩,⟨Z1756,(R (R Z6110 u74 74) u80 80),Z1756,Z1756⟩,⟨Z2593,(R Z6889 u74 74),Z2593,Z2593⟩,Z3864⟩,⟨⟨Z897,(R Z5558 u127 127),Z897,Z897⟩,⟨(R Z1946 u46 46),(R Z6328 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2955 121),(R Z7194 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5050 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1205,(R Z5786 u120 120),Z1205,Z1205⟩,⟨Z2236,Z6568,Z2236,Z2236⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R Z5167 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1496 u94 94),Z5980,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,Z6760,Z2402,Z2402⟩,Z3677⟩,⟨⟨Z653,Z5374,Z653,Z653⟩,⟨(R u103 Z1796 103),(R Z6166 u74 74),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u116 Z2648 116),Z6931,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4147 u84 84)⟩,⟨⟨Z971,(R (R Z5585 u120 120) u127 127),Z971,Z971⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6368,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u57 Z3021 57),Z7490,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5077 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1296,(R Z5814 u120 120),Z1296,Z1296⟩,⟨Z2254,Z6620,Z2254,Z2254⟩,Z3498⟩,⟨⟨Z459,(R (R Z5192 u84 84) u127 127),Z459,Z459⟩,⟨(R u64 Z1626 64),Z6012,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2461,(R Z6790 u80 80),Z2461,Z2461⟩,Z3737⟩,⟨⟨(R u7 Z719 7),(R Z5396 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1843 u52 52),Z6208,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2745 u61 61),(R Z7037 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4311 u127 127)⟩,⟨⟨Z1041,(R (R Z5647 u117 117) u120 120),Z1041,Z1041⟩,⟨(R Z2052 u39 39),Z6412,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7747,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4938⟩⟩,⟨⟨⟨Z247,(R (R Z5114 u84 84) u127 127),Z247,Z247⟩,⟨(R u91 Z1377 91),(R Z5835 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2282,Z6680,Z2282,Z2282⟩,Z3551⟩,⟨⟨(R u12 Z556 12),Z5275,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1703 65),Z6060,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R Z5517 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,⟨(R u64 Z2887 64),(R (R Z7077 u74 74) u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4531⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5683 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6460,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3275 62) 64),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5028 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R Z5758 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6530,Z2194,Z2194⟩,Z3373⟩,⟨⟨(R u7 Z309 7),(R Z5148 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1421 91),Z5954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2347,(R Z6745 u74 74),Z2347,Z2347⟩,Z3644⟩,⟨⟨Z621,Z5346,Z621,Z621⟩,⟨Z1760,(R Z6118 u74 74),Z1760,Z1760⟩,⟨Z2605,(R Z6893 u74 74),Z2605,Z2605⟩,Z3881⟩,⟨⟨(R Z912 u84 84),(R Z5563 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1952,(R Z6338 u80 80),Z1952,Z1952⟩,⟨(R u121 Z2959 121),Z7271,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5055 u120 120) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5792 u117 117),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2240,Z6576,Z2240,Z2240⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R Z5175 u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,Z5988,Z1557,Z1557⟩,⟨Z2417,Z6766,Z2417,Z2417⟩,Z3696⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5378 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1815 u67 67),(R Z6176 u80 80),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2695 116),Z6953,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z976,Z5601,Z976,Z976⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6378,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z3046 121),Z7512,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5082 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1312 u58 58),(R Z5819 u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2258 12),Z6634,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3506⟩,⟨⟨(R Z519 u27 27),(R Z5207 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6026,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2472,Z6806,Z2472,Z2472⟩,Z3750⟩,⟨⟨(R u7 Z725 7),Z5406,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1851,Z6218,Z1851,Z1851⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7048 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4391⟩,⟨⟨Z1049,(R Z5652 u127 127),Z1049,Z1049⟩,⟨(R u103 Z2058 103),Z6424,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 Z3205 126),Z7753,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4946⟩⟩,⟨⟨⟨Z268,(R Z5119 u84 84),Z268,Z268⟩,⟨(R u91 Z1386 91),(R Z5850 u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2291 u76 76),Z6698,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3568⟩,⟨⟨(R u12 Z560 12),Z5290,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1726,Z6068,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6859,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3809⟩,⟨⟨(R u65 Z851 65),(R Z5529 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u39 39),(R Z6298 u80 80),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2940 57),(R Z7097 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4555⟩,⟨⟨Z1103,(R Z5692 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6476,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3279 62) 64),Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5034,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R Z5767 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6542,Z2210,Z2210⟩,Z3384⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5154 u84 84) u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6752,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨Z632,(R Z5351 u127 127),Z632,Z632⟩,⟨Z1764,(R Z6130 u74 74),Z1764,Z1764⟩,⟨Z2630,(R Z6897 u74 74),Z2630,Z2630⟩,Z4083⟩,⟨⟨(R Z916 u84 84),Z5575,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1962,Z6350,Z1962,Z1962⟩,⟨(R u121 Z2963 121),Z7354,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5063 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5796,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2244,Z6592,Z2244,Z2244⟩,Z3455⟩,⟨⟨(R u65 Z427 65),(R (R Z5182 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u27 27),Z5996,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2427 u39 39),Z6772,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3712⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5382,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1822,Z6188,Z1822,Z1822⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6976,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R Z4239 u117 117)⟩,⟨⟨Z984,(R Z5629 u120 120),Z984,Z984⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6386,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7637,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5087 u84 84) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5826,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2269,Z6650,Z2269,Z2269⟩,Z3527⟩,⟨⟨(R u12 Z548 12),Z5227,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),Z6034,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,Z6826,Z2491,Z2491⟩,Z3775⟩,⟨⟨(R u12 Z775 12),(R (R Z5412 u117 117) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1857,Z6244,Z1857,Z1857⟩,⟨Z2834,(R Z7058 u74 74),Z2834,Z2834⟩,(R Z4467 u127 127)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5665,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,⟨(R u64 Z3219 64),Z7762,(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4950⟩⟩,⟨⟨⟨Z290,(R (R Z5124 u84 84) u120 120),Z290,Z290⟩,⟨(R u91 Z1390 91),(R Z5860 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,Z6714,Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u12 Z564 12),(R Z5303 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1741,Z6082,Z1741,Z1741⟩,⟨Z2560,Z6865,Z2560,Z2560⟩,Z3833⟩,⟨⟨Z859,(R Z5538 u117 117),Z859,Z859⟩,⟨(R u103 Z1899 103),(R Z6308 u80 80),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u57 Z2947 57),(R Z7132 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4579 u120 120)⟩,⟨⟨Z1109,(R Z5714 u120 120),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),Z6498,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5041 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5773 u127 127),Z1182,Z1182⟩,⟨Z2221,Z6552,Z2221,Z2221⟩,Z3390⟩,⟨⟨(R u7 Z338 7),(R Z5158 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5972 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6756,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3666⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5363,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1788 u39 39),(R Z6142 u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2643 116),Z6922,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4113⟩,⟨⟨(R Z942 u27 27),(R Z5580 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1971,Z6360,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7413 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5071 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5805,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2250,Z6606,Z2250,Z2250⟩,Z3470⟩,⟨⟨(R u12 Z443 12),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1606,Z6004,Z1606,Z1606⟩,⟨(R u103 Z2438 103),(R Z6785 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3718⟩,⟨⟨(R u7 Z710 7),(R Z5389 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1829,Z6196,Z1829,Z1829⟩,⟨(R (R Z2740 u54 54) u61 61),Z7003,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4279⟩,⟨⟨Z1024,(R Z5640 u120 120),Z1024,Z1024⟩,⟨Z2041,Z6402,Z2041,Z2041⟩,⟨(R u116 Z3105 116),Z7741,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5107 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1370 91),(R Z5831 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2274,Z6660,Z2274,Z2274⟩,Z3534⟩,⟨⟨(R u12 Z552 12),(R Z5255 u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1694 65),Z6050,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6842,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5417 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1861 116),Z6268,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2849 u39 39),(R Z7064 u74 74),(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R Z4503 u120 120)⟩,⟨⟨Z1077,Z5673,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z6448,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7823,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4972⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5128 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1394,(R Z5864 u117 117),Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6733 u74 74) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3608⟩,⟨⟨(R u12 Z572 12),(R Z5308 u117 117),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1750,Z6100,Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6885 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z877,Z5549,Z877,Z877⟩,⟨Z1928,(R Z6316 u80 80),Z1928,Z1928⟩,⟨(R u121 Z2951 121),(R Z7154 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4611 u120 120)⟩,⟨⟨Z1118,(R Z5731 u127 127),Z1118,Z1118⟩,⟨Z2167,Z6506,Z2167,Z2167⟩,Z3326,Z5016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25817 ok25817)
