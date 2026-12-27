import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s25856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562444922920) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 101166210785318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058031) (lf 7969885260326791331908) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881943) (lf 828743704423596040) (lf 122610110881943) (lf 122610110881943)) (lf 2056429)) (node (node (lf 1745045) (lf 15033524320) (lf 1745045) (lf 1745045)) (node (lf 34638576115739) (lf 981896876067078220) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 8191264170624869285896) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 10537361549) (lf 918834384642424872) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 1130484879457419272) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 7969885235038023893014) (lf 127008828350631) (lf 127008828350631)) (lf 3473755))) (node (node (node (lf 1138823) (lf 1138728) (lf 1138823) (lf 1138823)) (node (lf 783720904639398026) (lf 1116987273641803820) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1130514568553513002) (lf 6375989323) (lf 6375989323)) (lf 958515)) (node (node (lf 112711552835717) (lf 136348770959432) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405331) (lf 981890278997311552) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 6493947543058389352456) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 868363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 6125012663782550487052) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 1564831) (lf 7114129448) (lf 1564831) (lf 1564831)) (node (lf 125908377182341) (lf 747674511809495052) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121016393) (lf 972878684917268506) (lf 8121016393) (lf 8121016393)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 837769595577647158) (lf 4630618117) (lf 4630618117)) (node (lf 11611234445) (lf 12214403126) (lf 11611234445) (lf 11611234445)) (node (lf 14698586323) (lf 138002266783818) (lf 14698586323) (lf 14698586323)) (lf 1859763)) (node (node (lf 1302663) (lf 116557561544788) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 963886874261880904) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 8191102041038283653128) (lf 15101272277) (lf 15101272277)) (lf 3293449)) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 9150593986731289870426) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321437) (lf 855785093665898508) (lf 15101321437) (lf 15101321437)) (lf 3473729)) (node (node (lf 123158188507292) (lf 1117015860944044072) (lf 123158188507292) (lf 123158188507292)) (node (lf 126457193447558) (lf 1130488178797658132) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076801099) (lf 972878685722574886) (lf 61030076801099) (lf 61030076801099)) (lf 3539321))) (node (node (node (lf 1122439) (lf 981886982677020730) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 102261695512634) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 1130534361642156102) (lf 121510599237829) (lf 121510599237829)) (lf 16577650871)) (node (node (lf 14161207443) (lf 1008926172627337306) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1117018059967332424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350227) (lf 972878683709308936) (lf 122610379350227) (lf 122610379350227)) (lf 3211543)) (node (node (lf 120409073901723) (lf 117658213859356) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 15301689444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 7305793440084505690132) (lf 15504007331) (lf 15504007331)) (lf 3260747)) (node (node (lf 1417349) (lf 8043618180232095678508) (lf 1417349) (lf 1417349)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 909828291610361904) (lf 7315693613) (lf 7315693613)) (lf 85771235688476)))) (node (node (node (node (lf 155659) (lf 117657073008680) (lf 155659) (lf 155659)) (node (lf 3288670217) (lf 116559775957036) (lf 3288670217) (lf 3288670217)) (node (lf 15906480331) (lf 1130511269750145062) (lf 15906480331) (lf 15906480331)) (lf 1974385)) (node (node (lf 1663115) (lf 112159514787912) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 1116994970223198266) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976533143) (lf 8191020976244990836744) (lf 122609976533143) (lf 122609976533143)) (lf 1941725)) (node (node (lf 10256632915856606773254) (lf 1117018061242564708) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178115550791936065562) (lf 123158993305676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 5682263784414951669772) (lf 14832853197) (lf 14832853197)) (lf 3162411)) (node (node (lf 10537312397) (lf 102259413696552) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 1130496974085505032) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 7010510430214329516058) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163))) (node (node (node (lf 1204363) (lf 94567328710700) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8043618185729653817398) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 101166881873968) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 918828891447050372) (lf 981896878281670732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466515) (lf 126456722931776) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 7305604282303086018568) (lf 66526426865737) (lf 66526426865737)) (lf 3285391)) (node (node (lf 1777815) (lf 16107266160) (lf 1777815) (lf 1777815)) (node (lf 34638576148511) (lf 125358553464916) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195735) (lf 6272640659568023879692) (lf 123710025195735) (lf 123710025195735)) (lf 3359035)) (node (node (lf 14966579355) (lf 13690830888) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 792710508083281932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584129097) (lf 8191210137324945391642) (lf 7584129097) (lf 7584129097)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 963870385144250422) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1130512370872401982) (lf 14430134467) (lf 14430134467)) (lf 958565)) (node (node (lf 1140957193) (lf 14227767307) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 14227767368) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 7231889363602151653384) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 50031738724379) (lf 9150449837458353291292) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356260913) (lf 126458467762266) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843423) (lf 8191264172823892541452) (lf 1843423) (lf 1843423)) (lf 3178821)) (node (node (lf 1368227) (lf 1117018059967332392) (lf 1368227) (lf 1368227)) (node (lf 4899528773) (lf 1130507970007253012) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261609034) (lf 7453340380972290916390) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391869))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 8855392020763685584954) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217476) (lf 1130525566756962392) (lf 990910679573217476) (lf 990910679573217476)) (lf 140754200477880)) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 131948912394312) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 7969849198544423469064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326231)) (node (node (lf 8043618172539944263818) (lf 10469851164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 131956831289446) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 8781541973183208931348) (lf 15906676933) (lf 15906676933)) (lf 3440973)) (node (node (lf 56628540153895) (lf 9150449846254446313516) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 1130496975293464602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 891817192172601406) (lf 16175177901) (lf 16175177901)) (lf 963856091224653852)))) (node (node (node (node (lf 548883) (lf 126452897726504) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 8412697176895033917484) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480325) (lf 1130525563401519142) (lf 15906480325) (lf 15906480325)) (lf 17248952559)) (node (node (lf 42333143965709) (lf 119856096297032) (lf 42333143965709) (lf 42333143965709)) (node (lf 132504104607917) (lf 1116998268757803072) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076770979996205891734) (lf 7010438362724686807048) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249018049)) (node (node (lf 84023517546408279781031942) (lf 1080990363735162982) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 13691076684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 2080595991) (lf 1116998268757737512) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 1130512367248523272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 8781397861293667696666) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473761))) (node (node (node (lf 1597587) (lf 94567328989228) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 864791188845625398) (lf 59926403964941) (lf 59926403964941)) (node (lf 1966284) (lf 1130511270421233712) (lf 1966284) (lf 1966284)) (lf 2056439)) (node (node (lf 385041) (lf 1117004867103031372) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 131954281152576) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987481672) (lf 8781343808202534502408) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3482023)) (node (node (lf 1777813) (lf 16644137080) (lf 1777813) (lf 1777813)) (node (lf 11732412989545260630046) (lf 136353669906516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708973726) (lf 7305658327697637818380) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522875)) (node (node (lf 1302685) (lf 1117009263874179112) (lf 1302685) (lf 1302685)) (node (lf 56630687899719) (lf 1130507969470382092) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778593321) (lf 7305676356389798494246) (lf 6778593321) (lf 6778593321)) (lf 3482023))) (node (node (node (lf 1220741) (lf 1026920779927552054) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1130534361105285182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479)) (node (node (lf 1543675923) (lf 1026938372113596502) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1008926169741606984) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 828759097586614280) (lf 52232909905995) (lf 52232909905995)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 1008892084880998428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223011888) (lf 136354072559706) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843417) (lf 828753600833699860) (lf 1843417) (lf 1843417)) (lf 3211591)) (node (node (lf 11476983971) (lf 131948912394280) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 1130494776001740822) (lf 4899528713) (lf 4899528713)) (node (lf 7584194667) (lf 7453277332776530870314) (lf 7584194667) (lf 7584194667)) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 105562444988480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 963872581952913466) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 5682227753418909384712) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 1220755) (lf 1026943869403299936) (lf 1220755) (lf 1220755)) (node (lf 136902151184567) (lf 16107044936) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 7453367386077380771848) (lf 6510321755) (lf 6510321755)) (lf 3277083)) (node (node (lf 15944730714125) (lf 94562832187432) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 136355548954736) (lf 13624713411) (lf 13624713411)) (node (lf 7449927751) (lf 7010510428015306260502) (lf 7449927751) (lf 7449927751)) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 1080958476085690412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860459298954) (lf 1130511268944838682) (lf 119860459298954) (lf 119860459298954)) (node (lf 1957999) (lf 972885284000301124) (lf 1957999) (lf 1957999)) (lf 1080949681804935196)))) (node (node (node (node (lf 1138821) (lf 131950724382760) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 123156845821996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 138001058709546) (lf 121509793800333) (lf 121509793800333)) (lf 17248952497)) (node (node (lf 81000833945388945089052676) (lf 9060565064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281685166) (lf 8412679173491640680512) (lf 131954281685166) (lf 131954281685166)) (node (lf 53332287348821) (lf 7969669054559328321544) (lf 53332287348821) (lf 53332287348821)) (lf 1157561459784024256)) (node (node (lf 14429708439) (lf 15435874315) (lf 14429708439) (lf 14429708439)) (node (lf 4094124061) (lf 9150548947436481200212) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3506477)) (node (node (lf 6375596055) (lf 117653516124200) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1130534357481406472) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040457) (lf 7969759136447480545306) (lf 6913040457) (lf 6913040457)) (lf 3424613))) (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059404) (lf 981884780365283382) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839167571) (lf 1130525564072607792) (lf 5839167571) (lf 5839167571)) (lf 2056419)) (node (node (lf 647215) (lf 963886877550231636) (lf 647215) (lf 647215)) (node (lf 12349489300) (lf 112157300195400) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930391) (lf 7231871349203642138632) (lf 136904298930391) (lf 136904298930391)) (lf 3178761)) (node (node (lf 1777801) (lf 85766739132444) (lf 1777801) (lf 1777801)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 1581213) (lf 1008926169741606952) (lf 1581213) (lf 1581213)) (node (lf 98531217821735768226848774) (lf 972854493581082636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8120770601) (lf 855785095410728998) (lf 8120770601) (lf 8120770601)) (lf 3408249))) (node (node (node (lf 73735) (lf 12214255627) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 864793387868880954) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 1130525565414785092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130775)) (node (node (lf 10403094675) (lf 1117010364392734806) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1117015860944044104) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 855785093397463048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178773)) (node (node (lf 102815008792731) (lf 112160655638556) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248559295) (lf 131956428636256) (lf 17248559295) (lf 17248559295)) (node (lf 15504023779) (lf 7969759133148945661972) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 15235113123) (lf 16643981352) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1130507970141470742) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 8781541985277836836906) (lf 7584194661) (lf 7584194661)) (lf 774704907143184412))) (node (node (node (lf 1138699) (lf 1008911878976176192) (lf 1138699) (lf 1138699)) (node (lf 26941055115281) (lf 119859250413626) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232641470487) (lf 7969624018563054534664) (lf 52232641470487) (lf 52232641470487)) (lf 2056411)) (node (node (lf 1286293) (lf 1117015861950873696) (lf 1286293) (lf 1286293)) (node (lf 2039993) (lf 954875278302806092) (lf 2039993) (lf 2039993)) (node (lf 6510321749) (lf 7969885227341442498568) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 10478164998020038606860) (lf 1116987273641295912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161600707) (lf 138001460928574) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 891813891356016662) (lf 61029808365607) (lf 61029808365607)) (lf 3277145)) (node (node (lf 819750800901554310) (lf 8043699245025388494892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 1130525562596212762) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143666995246) (lf 999917876880851032) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 94567328481320))))) (node (node (node (node (node (lf 286725) (lf 9328721960) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 8043735273822407524396) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601103884) (lf 101166210834470) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16108085478) (lf 8191327254005001420868) (lf 16108085478) (lf 16108085478))) (node (node (lf 1155211) (lf 12885426187) (lf 1155211) (lf 1155211)) (node (lf 62125695639569) (lf 125356808634426) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 7305577260705321746440) (lf 119311441649815) (lf 119311441649815)) (lf 2056413)) (node (node (lf 10537312389) (lf 1035953267949748324) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 8855419052257054507084) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 8191327221019652587528) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 86322065875085) (lf 981884780365135912) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 1130485978969063432) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 6272640667264605274138) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 1204359) (lf 1204359)) (node (lf 837765199746654346) (lf 11543593004) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 1130522265135022122) (lf 7449731147) (lf 7449731147)) (lf 974931)) (node (node (lf 112711552966797) (lf 1105992) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499315) (lf 119859653066816) (lf 1499315) (lf 1499315)) (node (lf 66526426882121) (lf 828747002958528520) (lf 66526426882121) (lf 66526426882121)) (lf 3227907)) (node (node (lf 1237141) (lf 1138794) (lf 1237141) (lf 1237141)) (node (lf 35738356244535) (lf 9150593983432754987092) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 6272586616372495335436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359031)) (node (node (lf 1826975) (lf 131948912115752) (lf 1826975) (lf 1826975)) (node (lf 1026937276964839618) (lf 1130494775330652172) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121016361) (lf 999900282681540634) (lf 8121016361) (lf 8121016361)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 100064886849590) (lf 4630683653) (lf 4630683653)) (node (lf 11879686285) (lf 116560447045686) (lf 11879686285) (lf 11879686285)) (node (lf 14295916739) (lf 138003608961118) (lf 14295916739) (lf 14295916739)) (lf 1728691)) (node (node (lf 1433735) (lf 1080980468130512980) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 981901273039798344) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 8781397851398063046664) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 32437673631771) (lf 819740898920677404) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144030826654) (lf 123159932829786) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321433) (lf 891813890684928012) (lf 15101321433) (lf 15101321433)) (lf 3506497)) (node (node (lf 1335331) (lf 15033172008) (lf 1335331) (lf 1335331)) (node (lf 126458200121478) (lf 1130494775867523092) (lf 126458200121478) (lf 126458200121478)) (node (lf 61030076801067) (lf 999900283486847014) (lf 61030076801067) (lf 61030076801067)) (lf 3187075))) (node (node (node (lf 1237127) (lf 102263910383674) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 12482838586) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 1130522267282505802) (lf 121510599237781) (lf 121510599237781)) (lf 2039929)) (node (node (lf 12013756563) (lf 1035947770391609434) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 15301640264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 999900281473581064) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 120409073868947) (lf 8265123215508996046876) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 9150666049822886068324) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7969876226739257507860) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 1876141) (lf 9150422824656682041388) (lf 1876141) (lf 1876141)) (node (lf 58829979607107) (lf 1130534358420930582) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 972878686393663536) (lf 7315497005) (lf 7315497005)) (lf 918820095219302428)))) (node (node (node (node (lf 286731) (lf 119856096297000) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1130512369261789222) (lf 13758980237) (lf 13758980237)) (lf 62129856946225)) (node (node (lf 1155085) (lf 116557561364552) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 12483117114) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571270) (lf 5682272789415183171592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754267504860)) (node (node (lf 10256777031044682629126) (lf 15301640203) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 125358016593996) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 6124985642184786214924) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 14832345229) (lf 981886979388424232) (lf 14832345229) (lf 14832345229)) (node (lf 55531042021381) (lf 1130500272620437512) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 7231871359099246788634) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687))) (node (node (node (lf 1335435) (lf 954857688331354156) (lf 1335435) (lf 1335435)) (node (lf 33538393350187) (lf 8486340043499488362550) (lf 33538393350187) (lf 33538393350187)) (node (lf 16175079629) (lf 138001058758704) (lf 16175079629) (lf 16175079629)) (lf 811059)) (node (node (lf 918828892453707914) (lf 1008918476045942860) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12550856883) (lf 1116998268758081600) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 7453178234893030866952) (lf 66526963769417) (lf 66526963769417)) (lf 3293443)) (node (node (lf 14564139159) (lf 16643981319) (lf 14564139159) (lf 14564139159)) (node (lf 96111964126363120197550110) (lf 1117009263874359380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162911) (lf 6494001588452941152268) (lf 123710025162911) (lf 123710025162911)) (lf 3391803)) (node (node (lf 12819095703) (lf 981901273039798312) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1130500272888872972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584129065) (lf 7969903251635556663322) (lf 7584129065) (lf 7584129065)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1130514569895690302) (lf 14430134419) (lf 14430134419)) (lf 958549)) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 1008923970718318664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 7305676339897124077576) (lf 52233044189259) (lf 52233044189259)) (lf 3260685)) (node (node (lf 50031738740763) (lf 918820090991411228) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047702576) (lf 1117012562409242714) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821471) (lf 7305586274501646270484) (lf 17248821471) (lf 17248821471)) (lf 3195205)) (node (node (lf 1400995) (lf 15301640232) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1130514567077117972) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 7969885243834116915238) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 9150539925943575281722) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217428) (lf 1130534363252768862) (lf 990910679573217428) (lf 990910679573217428)) (lf 1153058410315055288)) (node (node (lf 1243008891726479364) (lf 14630838362) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515703) (lf 136347495776328) (lf 1515703) (lf 1515703)) (node (lf 9224362949183415074970) (lf 8191210127429340741640) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162395)) (node (node (lf 8043618171440365453450) (lf 136349911810076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5570650179) (lf 136354877866086) (lf 5570650179) (lf 5570650179)) (node (lf 129757741859012) (lf 7010456384819777716246) (lf 129757741859012) (lf 129757741859012)) (lf 3457357)) (node (node (lf 56628540137507) (lf 105564659515436) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 1130500273828397082) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 909831590682116158) (lf 15906676941) (lf 15906676941)) (lf 1008892087766876188)))) (node (node (node (node (lf 548899) (lf 126450682626059) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 981879283881033772) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758931085) (lf 1130534359494672422) (lf 13758931085) (lf 13758931085)) (lf 141303419363505)) (node (node (lf 42334217707533) (lf 123154362794056) (lf 42334217707533) (lf 42334217707533)) (node (lf 105564995961004) (lf 12885491776) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798002144061472918) (lf 7231799291609604079624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952545)) (node (node (lf 12282159251) (lf 1117019160485757030) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 131955086458956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 7010429357724455305228) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 4228112411) (lf 12885426216) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 1130514566271811592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 6494019610548032061466) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145))) (node (node (node (lf 1597603) (lf 1080958477897957420) (lf 1597603) (lf 1597603)) (node (lf 11068316686594672508940) (lf 105565330604086) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16107962572) (lf 1130512369932877872) (lf 16107962572) (lf 16107962572)) (lf 2023651)) (node (node (lf 647185) (lf 13691314252) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 136352327729216) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 6272640657369000624136) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 14563844233) (lf 774704900767809564) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405495) (lf 981902373625217110) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269373598) (lf 7453232280287582666764) (lf 123160269373598) (lf 123160269373598)) (lf 3162431)) (node (node (lf 12953313437) (lf 14227767336) (lf 12953313437) (lf 12953313437)) (node (lf 98530627489893313900199942) (lf 1130512367516958732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098313) (lf 8781415882289246978086) (lf 8121098313) (lf 8121098313)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 100064887128118) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 12214681654) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1130512371275055172) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 1812111379) (lf 1035945568885194763) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 119853881704520) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 7010555456314998652936) (lf 52232909905947) (lf 52232909905947)) (lf 3260687)) (node (node (lf 85232590957989897477251082) (lf 1080949679992668188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (node (lf 2105569) (lf 7305658332095684329492) (lf 2105569) (lf 2105569)) (lf 3227975)) (node (node (lf 12013854883) (lf 868392) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1130496975025029142) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 909828291207708714) (lf 7315742821) (lf 7315742821)) (lf 3539325))) (node (node (node (lf 9740205152082650513412) (lf 918839886428602432) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 828739306377019400) (lf 52232775721031) (lf 52232775721031)) (lf 1007723)) (node (node (lf 14295408787) (lf 1035951068658057312) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 16643981384) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 7969876220142187741192) (lf 6241869909) (lf 6241869909)) (lf 3293467)) (node (node (lf 33537051025421) (lf 963864884028997672) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161584323) (lf 137998105485324) (lf 14161584323) (lf 14161584323)) (node (lf 7449927719) (lf 7305658333195195957270) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 1116987273641525292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 1130512368456482842) (lf 119860392116362) (lf 119860392116362)) (node (lf 62129856929895) (lf 972886383511928902) (lf 62129856929895) (lf 62129856929895)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204357) (lf 136348502523944) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 1130507971483648042) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011731837104)) (node (node (lf 81000834017446539126980612) (lf 9329000520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 9150548936441364922432) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106603593) (lf 8191029983444245594120) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 14429905047) (lf 15436177510) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 8265123246295321624660) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034775) (lf 7969660049559096819724) (lf 53332690034775) (lf 53332690034775)) (lf 3522861)) (node (node (lf 6375858207) (lf 119852807815208) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1130484879725854732) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040425) (lf 828759098794573850) (lf 6913040425) (lf 6913040425)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865974057410572) (lf 1008906378532159542) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107603027) (lf 1130534360165761072) (lf 6107603027) (lf 6107603027)) (lf 2056403)) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1080976068271767624) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 7305658325498614562824) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 1777849) (lf 1080949679992406044) (lf 1777849) (lf 1777849)) (node (lf 7084410014100092207262) (lf 126458199326806) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457348696) (lf 7969759128750899150860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)) (node (node (lf 1843357) (lf 1080983764853276712) (lf 1843357) (lf 1843357)) (node (lf 98531217821735768159698950) (lf 1130525561656688652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084363) (lf 882806693175001126) (lf 61030211084363) (lf 61030211084363)) (lf 3424633))) (node (node (node (lf 188423) (lf 12214951990) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 864793390150582330) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 1130534361507938372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130743)) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 15033172040) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 882806691161735176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195157)) (node (node (lf 102814874558611) (lf 8043735265026314502172) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526449) (lf 136354475212896) (lf 12953526449) (lf 12953526449)) (node (lf 15369789635) (lf 855785094202769428) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 1417379) (lf 819749695013699628) (lf 1417379) (lf 1417379)) (node (lf 58829174317131) (lf 1130511268676403222) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194637) (lf 7969903260431649685546) (lf 7584194637) (lf 7584194637)) (lf 819740903416971292))) (node (node (node (lf 106507) (lf 105562445267008) (lf 106507) (lf 106507)) (node (lf 62125695672361) (lf 1008908578226700346) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 8190984947447971807240) (lf 52232641372183) (lf 52232641372183)) (lf 2056379)) (node (node (lf 14295474325) (lf 1117015862219309152) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 9150539935839179931724) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 8191246156226359771144) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 85837127663780156267462668) (lf 11543085096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 138002266234954) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780391) (lf 972878684648833046) (lf 65428391780391) (lf 65428391780391)) (lf 3359067)) (node (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 1130534358689366042) (lf 59928551661581) (lf 59928551661581)) (node (lf 110620845065368920025317422) (lf 7969885257028256448574) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 100064886702120))))) (node (node (node (node (node (lf 548869) (lf 116557561364520) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 8265096202707324796972) (lf 3288670247) (lf 3288670247)) (node (lf 13758980293) (lf 138001058676774) (lf 13758980293) (lf 13758980293)) (node (lf 16108085422) (lf 7969903275824812474438) (lf 16108085422) (lf 16108085422))) (node (node (lf 1269899) (lf 12886040640) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 1035930175990972474) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631447) (lf 7453151213295266594824) (lf 122609976631447) (lf 122609976631447)) (lf 2105581)) (node (node (lf 14295474325) (lf 125353654567012) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665770) (lf 1008918473831350348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 8781650052977196253192) (lf 15101305051) (lf 15101305051)) (lf 3309863)) (node (node (lf 121506572230805) (lf 100062672109608) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505183301) (lf 1130488177992351752) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 6494001596149522546714) (lf 131407143297191) (lf 131407143297191)) (lf 3244383))) (node (node (node (lf 1335431) (lf 837764098019508268) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 9150666019036560490540) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 1130525563669954602) (lf 6375989319) (lf 6375989319)) (lf 1007715)) (node (node (lf 774704907278172292) (lf 1138760) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1532083) (lf 123158187999296) (lf 1532083) (lf 1532083)) (node (lf 53332287332425) (lf 7010456377123196321800) (lf 53332287332425) (lf 53332287332425)) (lf 3252619)) (node (node (lf 1237129) (lf 1117024658312331376) (lf 1237129) (lf 1237129)) (node (lf 35738356244527) (lf 123159530176596) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 828747003226963980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424567)) (node (node (lf 10671579287) (lf 136347495497768) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 765688910721662988) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912811049) (lf 1071957876719599642) (lf 6912811049) (lf 6912811049)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 918834388870463542) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 8265105215404137693238) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 138004682702958) (lf 14295916691) (lf 14295916691)) (lf 1126035161941164210)) (node (node (lf 1433759) (lf 1117009264881107028) (lf 1433759) (lf 1433759)) (node (lf 65425170161703) (lf 1008922871206674504) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 6494019600652427411464) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 32437539397651) (lf 9150422815860589019164) (lf 32437539397651) (lf 32437539397651)) (node (lf 860289795624386718) (lf 125358956118106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321433) (lf 972878683977744396) (lf 15101321433) (lf 15101321433)) (lf 3522881)) (node (node (lf 2886000675) (lf 1035953265466703912) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1130496974890811412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076604459) (lf 1071957877524906022) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 1368199) (lf 1080966172666970123) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 8043735281518988918842) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 1130525565817438282) (lf 119311307415701) (lf 119311307415701)) (lf 1693419988264583256)) (node (node (lf 14161240211) (lf 119856096428122) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1117019159478976584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 7305766411889671651336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 6862900449933387776138) (lf 119857237147676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 7969885233938512265236) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342667)) (node (node (lf 1876101) (lf 102266124582956) (lf 1876101) (lf 1876101)) (node (lf 99739700883462732043010058) (lf 1130494776270176282) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 7969885249331675054128) (lf 16175177957) (lf 16175177957)) (lf 954848891969896476)))) (node (node (node (node (lf 548875) (lf 125353386082344) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 117659287601196) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1130514568285077542) (lf 112713566560397) (lf 112713566560397)) (lf 7584210993)) (node (node (lf 24740152582149) (lf 117656804573256) (lf 24740152582149) (lf 24740152582149)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 6272568599774962565128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018097)) (node (node (lf 10256777044238822162438) (lf 15301959780) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004372998078634) (lf 126457528238156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 990878240020267148) (lf 12482723880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 138001058430984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 7305658335394219212826) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375457))) (node (node (node (lf 1597579) (lf 981879286095626284) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 837769593363054646) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107962572) (lf 855780694075883568) (lf 16107962572) (lf 16107962572)) (lf 679987)) (node (node (lf 7527046286980775231620) (lf 112159515033676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 12885770304) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565960) (lf 7969687068957837836296) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3318163)) (node (node (lf 1220745) (lf 16644104312) (lf 1220745) (lf 1220745)) (node (lf 11732417495893935505438) (lf 14227947604) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245099679) (lf 828753600296828940) (lf 122610245099679) (lf 122610245099679)) (lf 3440955)) (node (node (lf 14966579351) (lf 1008922871206674472) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 101164466003980) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121000009) (lf 828755801064947750) (lf 8121000009) (lf 8121000009)) (lf 3342703))) (node (node (node (lf 1155205) (lf 1008906378532012043) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1130522266477199422) (lf 14698569923) (lf 14698569923)) (lf 2023543)) (node (node (lf 3288473609) (lf 981902375571374166) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1117010363385823304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 7453250292487068925960) (lf 52233044189211) (lf 52233044189211)) (lf 3162383)) (node (node (lf 50031738707987) (lf 954848888547246108) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441187619047702576) (lf 14630600794) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843421) (lf 7969669061156398088212) (lf 1843421) (lf 1843421)) (lf 3342661)) (node (node (lf 1466531) (lf 1117019159478976552) (lf 1466531) (lf 1466531)) (node (lf 5973286983) (lf 1130534358286712852) (lf 5973286983) (lf 5973286983)) (node (lf 109412288167125515646877738) (lf 828759099868315690) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 12482723851) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 5460866824533992112136) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905708208312)) (node (node (lf 10182981046450943836164) (lf 14630469643) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 868424) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 8781505937789120135176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195163)) (node (node (lf 8043618172539877081226) (lf 819749693805658152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644392003) (lf 16107044970) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 8191048005539336503318) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 88858040197222780681601030) (lf 918828887084433452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 138001058578458) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 972881985465417790) (lf 15906676909) (lf 15906676909)) (lf 85771235967004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 1130500274902138922) (lf 14832738445) (lf 14832738445)) (lf 16175194289)) (node (node (lf 42334217805837) (lf 123154631229512) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953275027628) (lf 112163071557696) (lf 131953275027628) (lf 131953275027628)) (node (lf 9076798001593970114710) (lf 7305586267904576503816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248952513)) (node (node (lf 14429642899) (lf 1117019160754192486) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 136353133035596) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 7231790286609372577804) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 6375596059) (lf 112155286896680) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1130522262853320712) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584145509) (lf 828755800259641370) (lf 7584145509) (lf 7584145509)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865974057410602) (lf 918834384642572342) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1966304) (lf 1130514568956166192) (lf 1966304) (lf 1966304)) (lf 2023635)) (node (node (lf 385055) (lf 13690830859) (lf 385055) (lf 385055)) (node (lf 1515699) (lf 981896874993221704) (lf 1515699) (lf 1515699)) (node (lf 136903762043093) (lf 828753600028393480) (lf 136903762043093) (lf 136903762043093)) (lf 3547567)) (node (node (lf 14564139157) (lf 819740897712603164) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372703) (lf 119861129461846) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269340830) (lf 6494019602851450667020) (lf 123160269340830) (lf 123160269340830)) (lf 3244351)) (node (node (lf 1581215) (lf 117654858416168) (lf 1581215) (lf 1581215)) (node (lf 98531217785703672605851654) (lf 909804098797781004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098281) (lf 828759099599880230) (lf 8121098281) (lf 8121098281)) (lf 3391859))) (node (node (node (lf 1613957) (lf 1080963975456096310) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130514570298343492) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647)) (node (node (lf 1812127763) (lf 117657073172566) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 1117012562409111624) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 1116978477548503068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575609) (lf 1117015860944126048) (lf 12953575609) (lf 12953575609)) (node (lf 1859683) (lf 7453232284685629177876) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 15235080355) (lf 1117024657037197352) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 1130500273559961622) (lf 4899512329) (lf 4899512329)) (node (lf 7315742797) (lf 972878685991010346) (lf 7315742797) (lf 7315742797)) (lf 3383707))) (node (node (node (lf 9740205152083120300038) (lf 954868683447631936) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1450033) (lf 8265123232001670463546) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7305541231908302716936) (lf 52232775720983) (lf 52232775720983)) (lf 1007707)) (node (node (lf 10537312403) (lf 123154631311456) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 8043735291414593568844) (lf 1581241) (lf 1581241)) (node (lf 6241869901) (lf 8191237149027105013768) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 33537050976269) (lf 1035922479140667432) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235326147) (lf 137999045009434) (lf 15235326147) (lf 15235326147)) (node (lf 7986798631) (lf 6494019608349008805910) (lf 7986798631) (lf 7986798631)) (lf 3473749)) (node (node (lf 127005875298467) (lf 11543314476) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1130514567479771162) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 999907981276201030) (lf 62129856929871) (lf 62129856929871)) (lf 10469212171)))) (node (node (node (node (lf 1335429) (lf 136348770959400) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 125355869110316) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 1130511270018580522) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958563)) (node (node (lf 81000834017453136398098442) (lf 131950724382792) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 117660629778496) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 6125012661583527231496) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 118209782145171) (lf 131950724382826) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 8412697198885266473044) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034767) (lf 8191020978444014092300) (lf 53332690034767) (lf 53332690034767)) (lf 3178801)) (node (node (lf 1302683) (lf 125351037042728) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1130485979237498892) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121098343) (lf 855785094605422618) (lf 8121098343) (lf 8121098343)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 4630585349) (lf 4630585349)) (node (lf 11879686315) (lf 100062672257078) (lf 11879686315) (lf 11879686315)) (node (lf 6107619411) (lf 138001461477438) (lf 6107619411) (lf 6107619411)) (lf 2056371)) (node (node (lf 1302667) (lf 1008922873824018516) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 1117004865827602504) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 7453232278088559411208) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 14564139145) (lf 10469310492) (lf 14564139145) (lf 14564139145)) (node (lf 864796144299327662) (lf 1117010363385987158) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 193520556818524) (lf 8191120057635816423436) (lf 193520556818524) (lf 193520556818524)) (lf 3375425)) (node (node (lf 15101075613) (lf 14630469672) (lf 15101075613) (lf 15101075613)) (node (lf 127008023044291) (lf 1130534357749841932) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030211084331) (lf 891813892429758502) (lf 61030211084331) (lf 61030211084331)) (lf 3449251))) (node (node (node (lf 319495) (lf 864793392365174842) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 9150449853951027707962) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785941) (lf 1130514570432561222) (lf 121510330785941) (lf 121510330785941)) (lf 16577781975)) (node (node (lf 14161191059) (lf 14362001419) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1035953265466703944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 891813890416492552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227925)) (node (node (lf 120407060603027) (lf 8265096193911231774748) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559289) (lf 9150621013826612281444) (lf 17248559289) (lf 17248559289)) (node (lf 15369789603) (lf 891813891221798932) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 15369347235) (lf 100067101294636) (lf 15369347235) (lf 15369347235)) (node (lf 50032947060803) (lf 1130512368188047382) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194605) (lf 855785096081817648) (lf 7584194605) (lf 7584194605)) (lf 837755301926486044))) (node (node (node (lf 221195) (lf 1080969471201902603) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 8855446063959214129210) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907479) (lf 5534689829625983565832) (lf 65427317907479) (lf 65427317907479)) (lf 14020074998952721350716)) (node (node (lf 1220741) (lf 15033491552) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 8781541966586139164680) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 10478164998020038557708) (lf 837769590141796392) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14161633475) (lf 138003608412254) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 999900282413105174) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 1035927981061849222) (lf 918828889097732140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153092) (lf 1130496976098770982) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503521126143666798638) (lf 8781541996272953114686) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 102263641554984))))) (node (node (node (node (node (lf 286727) (lf 117656804573224) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 954857686116761644) (lf 2751782921) (lf 2751782921)) (node (lf 14832738507) (lf 1130507971215212582) (lf 14832738507) (lf 14832738507)) (node (lf 16040902830) (lf 8191327255104513048646) (lf 16040902830) (lf 16040902830))) (node (node (lf 1400971) (lf 112159246352456) (lf 1400971) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 7969660047360073564168) (lf 118211661586583) (lf 118211661586583)) (lf 2105565)) (node (node (lf 1237015) (lf 1080989264223535204) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9150593979034708475980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853205) (lf 5534689831825006821388) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 121506572230797) (lf 12214255656) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042054213) (lf 1130494775062216712) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 828753601236353050) (lf 135805189808295) (lf 135805189808295)) (lf 3277151))) (node (node (node (lf 1597575) (lf 864785695783780396) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 136350985551916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 1130534359763107882) (lf 7449731143) (lf 7449731143)) (lf 1007699)) (node (node (lf 918820095354028164) (lf 954875280517398604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466531) (lf 125357211287616) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 7231817306008113594376) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 1515671) (lf 16107044875) (lf 1515671) (lf 1515671)) (node (lf 34638576148527) (lf 9150611997831264501844) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 7010456379322219577356) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522871)) (node (node (lf 12819095707) (lf 589864) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 1130496974353940492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121098341) (lf 7453340374375221149722) (lf 8121098341) (lf 8121098341)) (lf 3211631))) (node (node (node (lf 1122437) (lf 954863185889493046) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907596) (lf 9150548930943806783542) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 1130511271360757822) (lf 14698602707) (lf 14698602707)) (lf 991349)) (node (node (lf 95668115947654) (lf 1117009265149542484) (lf 95668115947654) (lf 95668115947654)) (node (lf 65425170161687) (lf 1117009263874179144) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867454570708) (lf 828755799051681800) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195149)) (node (node (lf 50029725442067) (lf 864776895194464284) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581121) (lf 1035947768177016922) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 7969885229540465754124) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 6644097059) (lf 1080989262411497512) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 1130500273425743892) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 7305766428382346068006) (lf 58830516477995) (lf 58830516477995)) (lf 3375485))) (node (node (node (lf 1630343) (lf 1080966174479351866) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 8265096210403906191418) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1130534361910591562) (lf 121510330671253) (lf 121510330671253)) (lf 140754200477912)) (node (node (lf 7748434236364146507923) (lf 1080983766665396314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 15435874376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 7453340364479616499720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 8043492070650799079562) (lf 123155772080156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 15435907174) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 8191246162823429537812) (lf 15369789637) (lf 15369789637)) (lf 3375437)) (node (node (lf 125355869618308) (lf 864785691287486508) (lf 125355869618308) (lf 125355869618308)) (node (lf 99740291233317385855918090) (lf 765696606900404250) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 882809992917844030) (lf 16175177933) (lf 16175177933)) (lf 954848892238331932)))) (node (node (node (node (lf 286739) (lf 125353654517800) (lf 286739) (lf 286739)) (node (lf 32438747488291) (lf 8265123224305089069100) (lf 32438747488291) (lf 32438747488291)) (node (lf 14832738501) (lf 1130522264866586662) (lf 14832738501) (lf 14832738501)) (lf 1657386792662171696)) (node (node (lf 24740957921293) (lf 119855827861576) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 828744803935240200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018081)) (node (node (lf 10256777044239291965446) (lf 126453166194790) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126004372998078618) (lf 1080976068272013388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 1302559) (lf 981890277923356712) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1130507969201946632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 7453232287984164061210) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408225))) (node (node (node (lf 1335443) (lf 1008900883859898412) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 102266795671606) (lf 59926672416811) (lf 59926672416811)) (node (lf 1835212) (lf 1130507971886301232) (lf 1835212) (lf 1835212)) (lf 111830139851395718072385586)) (node (node (lf 253969) (lf 1080976070084001868) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 9150666030031676768320) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495457864) (lf 8191047997842755108872) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3350935)) (node (node (lf 1515669) (lf 16643981323) (lf 1515669) (lf 1515669)) (node (lf 11732417495893667069982) (lf 131955623329876) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373654) (lf 7010510422517748121612) (lf 123160269373654) (lf 123160269373654)) (lf 3506491)) (node (node (lf 14966841503) (lf 1080980466318344232) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 138001058463756) (lf 1630279) (lf 1630279)) (node (lf 8120999977) (lf 7010528451209908797478) (lf 8120999977) (lf 8120999977)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 1008906381418037302) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1130525565012131902) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 14362001480) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 8191120055436793167880) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 981870486714122268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028284) (lf 131956025983066) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821465) (lf 6272640663966070390804) (lf 17248821465) (lf 17248821465)) (lf 3162439)) (node (node (lf 1859747) (lf 15435874344) (lf 1859747) (lf 1859747)) (node (lf 48933166964745) (lf 1130488178931875862) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 7010555475006696325162) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 12483387450) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 8043744288718243676218) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573102740) (lf 5534653800828964536328) (lf 990910679573102740) (lf 990910679573102740)) (lf 140754200232120)) (node (node (lf 1243039678052057092) (lf 14630871130) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 1117024657037197384) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7305793433487435923464) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 1286173) (lf 837764092583575592) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 16643981418) (lf 13356277955) (lf 13356277955)) (node (lf 6913024039) (lf 828753600967917590) (lf 6913024039) (lf 6913024039)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 94565114118188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163810721930) (lf 1130507970409906202) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 891820490707484740) (lf 15906480301) (lf 15906480301)) (lf 1080949679992307723)))) (node (node (node (node (lf 1106053) (lf 9329000488) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1008900881645305900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 101166479220778) (lf 15906480269) (lf 15906480269)) (lf 16175177905)) (node (node (lf 80999653353768227677749252) (lf 126452897726536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880044) (lf 116561118134336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777753) (lf 7453160220494521352200) (lf 1777753) (lf 1777753)) (lf 17248821441)) (node (node (lf 12282224791) (lf 15436144742) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 8265105231896812109908) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 4228112407) (lf 116553870278696) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1130525561388253192) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121016421) (lf 7453250302382673575962) (lf 8121016421) (lf 8121016421)) (lf 3375461))) (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 963870381587365942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1130522265537675312) (lf 1728595) (lf 1728595)) (lf 2023603)) (node (node (lf 647199) (lf 13691347020) (lf 647199) (lf 647199)) (node (lf 1515669) (lf 1008918473160097864) (lf 1515669) (lf 1515669)) (node (lf 14564384981) (lf 7010510420318724866056) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 1515657) (lf 837755296490520604) (lf 1515657) (lf 1515657)) (node (lf 105015911309487) (lf 9150593984532266614870) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610177982622) (lf 828755799320117260) (lf 122610177982622) (lf 122610177982622)) (lf 3277119)) (node (node (lf 1843359) (lf 14362001448) (lf 1843359) (lf 1843359)) (node (lf 98531217821732469624815622) (lf 1130514566540247052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7583899689) (lf 7010555472807673069606) (lf 7583899689) (lf 7583899689)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 1130522266879852612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130791)) (node (node (lf 10134659219) (lf 1080981567642140758) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 14630469704) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 7969786148149640167432) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 87421711769747) (lf 10469572636) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575601) (lf 15033253984) (lf 12953575601) (lf 12953575601)) (node (lf 7181475939) (lf 6494019607249497178132) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 12013887651) (lf 16107044904) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 138001058545686) (lf 5973286921) (lf 5973286921)) (node (lf 7315742765) (lf 7453340383171314171946) (lf 7315742765) (lf 7315742765)) (lf 85771235426332))) (node (node (node (lf 9195012228) (lf 981890281211904064) (lf 9195012228) (lf 9195012228)) (node (lf 35737416605737) (lf 981886980462428218) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 7453115184498247565320) (lf 48934106488855) (lf 48934106488855)) (lf 1007675)) (node (node (lf 117108525670547) (lf 1080987063388209163) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 8265096220299510841420) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 7453376393276635529224) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 1080958476085461032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13624729795) (lf 138000118751274) (lf 13624729795) (lf 13624729795)) (node (lf 6912794663) (lf 828755799991205910) (lf 6912794663) (lf 6912794663)) (lf 3490133)) (node (node (lf 127005875364007) (lf 7822338316140471222316) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1130522264061280282) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1071965575314260038) (lf 61030076833871) (lf 61030076833871)) (lf 10470121500)))) (node (node (node (node (lf 1597573) (lf 327691) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 1080958476085968940) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 1130512369530224682) (lf 5302214727) (lf 5302214727)) (lf 958547)) (node (node (lf 81000834017453136196747268) (lf 136348502523976) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3691405347) (lf 8412697187890150195264) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 6272586614173472079880) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 118209782210711) (lf 136348770959466) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9150566961834990714964) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034719) (lf 8781316788803793485836) (lf 53332690034719) (lf 53332690034719)) (lf 3244337)) (node (node (lf 1302679) (lf 126450682888232) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 1130488178260787212) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584145449) (lf 891813891624452122) (lf 7584145449) (lf 7584145449)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 837769590141796359) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1080963973643829302) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 138001998348358) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 1433739) (lf 1008922874092453972) (lf 1433739) (lf 1433739)) (node (lf 34638307680279) (lf 13690830920) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930389) (lf 7969741112153366380552) (lf 136904298930389) (lf 136904298930389)) (lf 3260681)) (node (node (lf 972878684649324680) (lf 774704902646890524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144299327646) (lf 136353804124246) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 193520556802136) (lf 828759097855049740) (lf 193520556802136) (lf 193520556802136)) (lf 3408193)) (node (node (lf 1843393) (lf 1080987063388209192) (lf 1843393) (lf 1843393)) (node (lf 117661100425350) (lf 1130485979774369812) (lf 117661100425350) (lf 117661100425350)) (node (lf 59930564976683) (lf 909828290939273254) (lf 59930564976683) (lf 59930564976683)) (lf 3506553))) (node (node (node (lf 581639) (lf 102263910105146) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 1130525565549002822) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 10403111059) (lf 14362435670) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1080989262411497544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 909828288926007304) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162391)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559281) (lf 1117018059967381604) (lf 17248559281) (lf 17248559281)) (node (lf 15504007363) (lf 972878684514615316) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 1876131) (lf 837764093523214380) (lf 1876131) (lf 1876131)) (node (lf 58829979623499) (lf 1130514567211335702) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 891813893100847152) (lf 7315693645) (lf 7315693645)) (lf 864776899690758172))) (node (node (node (lf 352267) (lf 1080969473014235200) (lf 352267) (lf 352267)) (node (lf 62125695672337) (lf 9150593969139103825978) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 6124985639985762959368) (lf 122610110881991) (lf 122610110881991)) (lf 2105595)) (node (node (lf 14295408773) (lf 15033171979) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399003) (lf 8265123241897275113548) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 7969903241739952013320) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 10537361557) (lf 100060390408232) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8191210135125922136086) (lf 131407143526567) (lf 131407143526567)) (lf 3440987)) (node (node (lf 1035927981531652230) (lf 8855355984270085161004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285601153036) (lf 1130500274633703462) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503521126143398363182) (lf 7969903271426765963326) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 102263909990440))))))
set_option maxRecDepth 524288 in
private def p25856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d3633d8e8d85d63a327a5c54309213d1633c8c211c9e307a766c1c51d9a3b4c4e94f3f810e09a433d8223044e08a40e18ecc9e7319e41f88bb307ea00e404c4f35838a15f40f94f0b8f6e1c02747c0cd01962dfa35ec7b70d791a9602e82031e6909467478ee30d4a3cfc33c8bd104a206647a246a58cf601e403e807f17ca2ff40d38f0a84a33b8c5e88f3900b63a747a482510cf602ec36886a50dc60d5419e82bb02113aee33d8eba9e9319e421184271e8f30347278c0a9e8b38ac6084f43837614ca7a0c05b01763ba40884f3f819a04dc5c34f39819e035479c4f3d8cf211c423d853718213cee3ea87289e733a9c5f24bb38cf2022472783f108162eca79bc47516653cd601d806c9e6719ec31e863103423aa417183449e6330342be8c5c9e5f1f143634e839d060a1a796ce9917453cae15d8e889e5319e45f28bf50afa393c5f94e1f8c5e19f470f87b29e4f013405246a181023c9c02e81ab1e0a309433d81950d4202ec74286d1068e1a9419e8701057607c2350c1ab1e0a309426a81950102017435080bb1e4f0334792c12517111a86114808100ba19ec36786d10d421a94376875d0e0207c40f782bb001e004c1a2815107ca02fc0b783f5012a02ac5d34f2380fe01740e28f0f042e1bfc790c7c50e153b9e77387009e3f01747874e4d981a2e4c78780cd1c993c7636687c30d893b6e33d8a868d5f108c2138c5c8d5b1d6405d86af0dad1a7637e87050d3a1ab435c87571db53c6e3528f198da202ea78bc0bb0d9a1b4434e86a50d721d4c76dcedb00e13c563db87529e27070c1134f119d1e310a787c1c503dd3a6604186791d313c361b4847b07753c1633c8f049e171ad41348f09805e089a783c269044d3c1624485369e0719e421184271e0330d47278c329dff17141b484d507d13a1e0428e86850b01fc11680cb05093bc67278c5e9dc73b8c75e8e931dda3bc460c4efd8cf210a47158c249df7033c06a8ea717d13bce5f98e4f17e93bc67788e9d1dc63bb475e826d03423bcc5d74ef980da00040844ef7808e38b2779c065045a3bcc0634ef588f630fa779c089106217146204ef19dda30aa777c089018d3bb6136806505a239d2771c1a11dc51aa635480ba9dd71edc3714ee98dc63b9e3db86d08d531aa43694ee584122e32771c26d010601940634ee18d5a1c8276fcedd17f206645e74edd832206545f04edb800a0ed2142c2510cf20a14742871d000e016c02f869d17a62f743848e4f042e17145ef4ed980fa01fc5f44ed78f861b7a73fc06d017639fc35c4ed588f60442378c7a90de13b4e33d820d13193b462b683ba9d9f19ec1a982d106793b0e15d83471d851aa635486e502113b36126805d0cf602ec74286d1068e1a9419e8701057607b2750cea10df93b2e33c8e851cfa3a42764c19102113b1e13682e29d8b06047574ec3850a392c0f64ec18f861bf275fc7c50dd93af6340867b048e3aee04382691d73072c1134eb78f861d3a75ac7c50d9d3ace0d0867b04c63ac61ab83409d5f19ec33c8ead810a05a273cc63d0c62018c03282e31cf13aae34e86b900d93aa633d81a106aa0d02753c1a70d693a9637287a90e053a8e084806d0dbe3a863e186b89d3f1f1436d4e9d9d3a0bd46224e9d8cf60cf41758c449d370fd41f24e938cf6021c7494e9988160fc274bc6ad0e091e863e587a09d2b1c1405d86ad0da93a1e33d86791d0d3a4e13482229d2338ac6354e8f8cf60b4c746c35506793a2e0428e869d1307140f64e8781be05b2742c2851d0702ec740c71d1cff1f0c3664e7d8cf210942108e7b98c2393c6334e798cf6030406183449cef01941368e75839207e23d7c2ed0cd11ac635887ae8e4f012471646b58cf619e419fc08502d90cf619f80c50679075635a872683a7074c0ea86448d671acc3df4e7382360b8a738c2a30571399e33e853d1cce1f22737c65b05da19aa736c68d0ccd073e0e780348d6f1adc39e4e63887e12d47314e6b81f239aa391c34f059a1cf43ea87229cd70a94734c2f90571399e3e5878e9ccb10fc25b85151cc703ec2354e5f85ea397a730c2a51cbf040415c46658c8e199272ec5090d15396e32c84bd0d220bde17b866a8ee71ef43b9477b8ef61f5437a476f8ede39663ea877a851f0a3c0634e578ad61a242344e55803600c41d241cd839a072c1894e53861e0c4c04381cb04d20882728c37707d9393e044837707e519be347866e9c9b0a1c725c6fd0f861c72189c67b06251cce3e187329c93019c1e0865d077d391e3aa8e458f521b92721c67d0f321ef43e641cf839a073c3224e4180ce0efa71fc1a30a6138f6348866e9c7703040e04e398a9210d271bc0c5038129c633d8a8a87db02241f644938c62123c538448d892618d42464e358aa615343454e33972613545cb4a718cf629c2718c48f091a19747174e2781120dc47134e2f80ce0dbc1e04e2d80c201da715c1a31c5315242994e27880a0fb2712c67d069a1f243e5873e9c4707940ef80349c43145c3454e1f8faa1f1a70ec2351c3719f438b87b10f9d38662f78e178a1e1a2a70ac67509ea0f7c26f4e138d1e0bcc708c4c50cd5383e32386530cc9383622184450069274670685d713a138360f189769c1719dc14e8323062a0c12704c4f10cea146c21e84d8948b382451b84ab1489382625084a31475) (q (ReplayFast.packedGroup 6 0x1e2436a80bb1467033430a8bd486d70a145e881a317c23eb40ce8bcf0cf20dac5ef86ab89aa0db62e28b4c86d70b040ce8bcf00fa02f402c86791c9e0fcc5ee836306e215f45ed803d07960ed43a887c50d3e00540698bbf025e2f5a160c0c5017a19ec0e181c5044e2f4a142c63d0c62041c7e982c1050a0c8416182e7040e0db43558aa101920b0c12c80c5017a016433d8fd706060dac0f681c3044e3e9c5d38f7b036628ca1b5c18f06d52a860c782c304b2081c75146ab9fa60b0414282c3020e18f4318832105ce081c1b6825900b203343558aa1034631ac03e82590cf63b2c612830312f93b2e0c780c5017a19e433d8227044600cc11483f31d0a108c6324aa180b209641618207019a1aac1b6807d033a063c06280bd1fae2a842148fb096f33ebc05d4aa18cf63b2c7d0822904451aae06286070c0a15b430482c9859207c21b6c259033a063c06280bd1e260dae38087b70e6a0cba1a5c303145d0a167e98207033a3f845f78fd3020e03140d18fdd05823f7c61e82850696314406286070cf218e4318836b0b1d0d2e0ce8bef00fa3d8c083818f018a016433c825b08520d2c7d586ab03de1c143c486d50eae02ec1b680c918962ec426a823f1542263e2e28c1a8d5719e42be8c4906d7393c62584d5131d0d2e12d8059019a02ec36686d10f861edc38e8701051207bc2f98aac850b06745f7807d1ec6063c06280bd00b219ec0d9835b1f560334126834b18a210a474282290446306c1428f2717610d2e12680c50c0e18142b6860903de0b2672582888583041c0ce80c51fb6068c1608f3317dd0b067e98207018a041c7ed8fdd1fa63f847ef82c1049a096c7e28faa85833f7c61e82c905823d8c06a805906d607bc38287890eae0db4625842109aa0d2a1b6c0bd0cf2393c1f98c4906c611ec21283ba86d70314060856d0c0e31442be8c491ee60f0a1a5cb7900fa063c02c86710daa1aac37980bb02a203340b7831d1fa20d2c00a873f06d60db43dac7cb0f6a18ba7efcf63031e01647f18fdf03d93f8e062824d04b63f146174fe1820e03147994fdf8e0a1e243738f909fbb3ccc6274fdb9fa6041c31e863106420b0c1738207130d3f660d18bf89faf19ec5174fd3820e067406280bd0cf218f4318867b0c762f9479981a305ce301c6088fd31f6613546068e4f07e6302c24a803308f6089c5fe830314e53ece33c867b1f660c8c53c4fd58cf22a8a7e9c0c5020e3ccc603819d17ca19ec7e98bfd060606d452f4fd3818a02f433d8eb89fa302f401b8039007a2ec47e88c469ec7031405e867b038607147b14fd18826029a7e7c56d0c0d3f367ca8c269f9701fc03d8081174e3f2674c8c209f8f09541258c2e9f8b1df46284fc385d60b827e0c0c5083e108c62f8c6b178716143034183807200ec5d1818317853efe02c803d07aa01ba7a3c6791e8d3ef612e8c269da3031406080bd0cf2312c72783f3189200cc1b1847b1da208027ddc47b14e539d615d80c5018239d27dcc3cb07693ede2b681fa9d47016477c87890e0a07b400780031d453be602c86c10dce3be27dac4291cf93b9e77381f09f6719e45254fb181760cbc7d7c6d30f521cda7d6c679084210945ef8e4f17b93eae61782c317a93ea633d82631eb53ad600a80bb1d6a1a7a388c7890e213e9e33d8c151f4b021c75c4fa384ca181a7d0cfa117f53e560e58f949f430c0c6134f9f84be2ff23acc73b0eb108fe041867b047e088a78ecf1d01753e7636780ba9f371b6c0754f99982a0c0c6174f97810e3dda7cac67b010e3e027c9c6bd0d913e4606a81089f1f0c0c10a4f8d89e210f428d84da9f1319ec7c44f8b80ca1cb27c4c1a71f0f098c1a04f8580fe08527c1c31b04ee0d420b4cf7d010a0b2c33c863d0cf606740b4817f05d60ae27c0c25f044d3dde33d8f768e571f2c3954f7f8cf214da121c24305253df616582eb17d93dee04182431e4d3de67598bea9eef074413382269eeb0f2c5f84f6f84c207e27b0c67d0f721f2c3e44f559dd6042a165c2cb12463d747b086790cf63dbc7aa4f738c6218ec093813b091d3d9624a812909153d561658f5d1ec20bd45f6477d8c2a181239ec2f505711ace35987768e5b098473a42cb859629c2394c63d1ea909461288bfe8e4b1f2c3be42cb85962ab417a863d1eca30f2165c9d30ce219ec1a38315067a30f4529829d060e1ca439687d50f7a1cf439282cb05f22dba165c653059608141a64f719dd61c327b7c19d037205a23ddc7bd0f753db636a80ba9ed72fbc7438bd89ed33a1c5f647718f961dc27b3c0f905713d9615c8f4f17d93d8e1138c1a9ebb0d1c7ae8a709ec319ec7ae8a5a9e27017433d8e8903da3c4c5f44f5f86a62fb27aeca5306462ab235bc34d0d6e1ca27acc0850cf63d627adc1a706893d661128223005e031435a4f5787aa00f40384e87834a3a1a0c1c0850cf219ec06c818302d51b6e36d87c50d752836506897a9eab3d3c15c4ef597d217145fa4a0d84ea28347718f4d180a080c77b8b8c941b3d3431e86310cf609c40d08345141a0b8c4bd8c05040604945c64e339c662e12506c67b04e206841a28f4d05b2181c318863b0b0a3d4c24a8bd718863bd45064f538cf238aa77dc24b049a2ff276ac05b184a307c77d81991da93d1e21284211e8d3d4633d81ab05a60d127a7c0d91d4d) (ReplayFast.packedGroup 6 0x2ec36786d30f8a1ea437687371dfa0cbc7278e7b1fc63f9c06a814e9fcf0c0c33884f71fca31945bd84d314e20cb419885bd0b860c7415f4fe5860619ec3564fe397c213545ef4e7b98d6135473d432f9f2e3bfc181867918be135462e833107e60aec1974fd79fae095412b8c49178631427ebcf971836307c5e18f629f83031433c877d1f6a317c7e08fda9cf719e473d4f178cf231246278e4f09aa312a77fcf4509aa30920d5c19d050a3e5c76c818f00b23bf478b81ab17f62fa47f18257017539d62e28c4a97b703545e941ab83562f6c77e83af050a3e5c33c86310c7606840d18e75183631447f28bd9092a11ec62585c509aa2cca0d5cbdb1e2e3bf40ce82851f2e3b640c78059020e06ac7eb8c1b18a2095c05d86cf0f8a1d747f28eff18953f960ce82851f2e3b6478b818f00b22f6c77e8c511836095c05d80c5018202f433c83f31f420dc46234b3597a6309423d8b349fc73c5c77e8285033a031406080bd0cf23f741f98fa106e22fc27f0c3f507e13ede02c810a97b706741428f971db23c5c0c780591dfa3d8c05d86d30f521e1c5ed8fdd1fc23edc6104fe19dfa2f6c7ee819d050a3e5c76c8f17031e01647b180bb0d9e1f1438583031fc608541148fe09fc73bf414283af018a03040e186390c6216240fd4fe19dfa2f6c7ee8303033a0a147cb8ed91e2e063c02c8f6301761b4c3d48737075e06b406280c10c7218c42c481ff05260aec1a3832a9fbf18ec28c8631075e125433c867b14f229cc26a847b17bd3f761428f97033a3f660b48ef517f53ef62e283e89f6f063c0cf81a317a6309423d8fb189aa149a7b1c2551f792f6e78b8efd033a0a147cb8ed9031e031406080bd00b219e41ec83f107e610145ed8c27183a09747d080ba97b700cc78b819d050a3e5c76c818f018a030402c825501763d8c7d08bf10606067c28c83af0c6219ec31d84951f762f6a7d0c6d10f6e1d4c1b1803300b20f2c7db83b49ec706741428f971db23c5c0c7805904aa02ec36887b70ea6031406081a31f6e3d8a7becbf1007a0f2c0374f75857607e278bcefd084e10940d18c6a9dfb3ec40d64ed188e203540854ecf87e6308273ac1a30342313a163cecf188506b6142819d031e031402c82c717d606b461781ab035e3b8c5ea8c390c0e2f0c06a856d18660f44212847b0216391c1dc41ad850a0b1c06281ad1e0630ec5e18c33084a068c61c46ad8b8a2a2a355c25506060044009815507c608620d6c19d050a3e5c76c82c7182a09540c7805901761b4c3d487370da21edc371819d058e2fac142818f018a030405e80590d5630e40d68bd501aa39d408446ab9f2e305412a83030cf219ec53c833109aa0aec61a83f3065f00cc0fc42c7833a0a147cb8ed9031e031416386070c0a15b42c28609065e093c0cf81a30d561ab473ec20907a211f2356c19d050a3e5c76c824f031e016405d86cf0f8a1bb45f98c5f183e2f7418180d50412055474184d5045a2ecc62e46ab8d020a147cb819d0cf219ec3558bf318be307c210830318ba2ecc74c8e27045a091c62983d513bd1aae34082851f2e067433d8425083e3f646128c6506060f4474c8bbb048e08b44ef447d80b23c5a197c1a3058e0a1406286070b0a15b40ce8f971db2063c02c819f03422f647e28c49189e0f4423d84250d5a0ee2163c19d050a3e5c76c80590cf23b8c7e286ab058e0a147cb8ee31f8a11f419784231df90cbe0ce82851f2e3b647718fc5031e016405d86d30f521cdc1638e75065d11f60ce82851f2e3b640c780591f42068c6358e7d01761b4c3d487371cea0caa163c2851f2e3b8c7e2819d1db2063c05e80590cf23b441638bfb1f42067c0d18be318d6035473e80bb0d9e1b443e287b70dda1d4c0aa84d518ce393c1f98c6106c60dc423d83b30796316a163c059033a0a147718f971f8a3b441a48ed9031e02f433c8f7d08fa171477e80bb0da21edc3a982c71fb22fd40cf8e4f07e62f3c5f9836306e211ec7ba83b29ec702f402c867918ca393c1f98c5f06c60dc47b14efd8cf210a47ee42c7860606741428f971db2063c02c80bb0da61ea439b8e7506610afe16382bf1c3d11f676c818f0cf218c4338867b0c762fa45bb8efd033e068c05d8bd3184a1b3c36886d301aa1f143db87a90dda1b8c3c3847918423d14727847b092a04441918a7288f3035426a85c10b7605540a885250a4e0c0427e847d08f2387a7beced9031e19e47be8f5d05763f7c77e819f03462f4c61280d51e8211ec5a684d51e893f7e1818a709fbb109c0d18ef09fb7393c6324ed19f2e3b6433c86ab83462fbc6288c1b189e067c5ec80d50d56063c7d780bb0da21edc3a9867918963b4472782bb189211ec7a046af8d5e318420f8c669faf313c0d68bd89fa71b3405d4fd19d32312a7e2cfc7049e306a740ce8101750a160cf82849f733b645f481c506d53bce33c8421084a3bca740ce8105113ec6062877c9f5f19e421084251896393c6244fad9f5a096c12e8c069f5b304c12c8c509f4f3ae46134f739d322ef2778cef118c93d8e7dc8c589e27135461a4ecb8b160f0a74ac57d1f712a8616282bd1c3d0b062e28a76850b0a1406280bd0cf60b0475c8bd286d73a540f742c1850a068c5f08fad17a20b040ce8bcf00fa063c062805904a60dac5f186070c0a15b410381ef0e0a))) (q (ReplayFast.packedGroup 6 0x80c10a80710d7a1c32537c22f041e01f402c8c6514de0924132826f04e209ac61c8c11189e309406681c50406064c53d8c5f15120f845384a8980b202ec1b586cd0ada1f0c71786b91eae316253dc41f0aee0daa537c22f18ca083c03e81ab0cf6181430a8c39050a08246128a6f1dba018c3ff80c694df092c10480cd0c0e15b402c8a5b18be2f0c60881c51e1e0dac38083e10f6e1c3410c4a5b819a107c73e47fd84060a247258e888e130d4c62142c985b23e447f1422f80fa0654164824904ca09bc138822f1e2e30bc5308c06845f0b2405f84cd09a613540ca820f00fa19e41178e4f07e210143fe83d107aa314a2b7c059084a3c6c2b74575819a03245d5456f80b21d4c38083b50796302461881c5040607ba0d9c4d5032a01f402c8a33182a3d145fe8c1d019200e42128203036508be135826f04ca092402c867116f6308461a8c0d019a07141018a5b0c02298462e8e2f18aa00f41ea80710d721f0c37e87091e1e07b410a85750ade0af4117822b1c3d298606684250aee39f252dc1c50cf6180c2b681ef0e021edc546870d0e6a085413e832c83670f2c0d980ba8e430f2c23e471f84060daa164c4d5032a01f40d580590cf60b2430286070c1218542b68285065e312c6108c35068203341258209068e0a2438f87210f6e1e2438086d51e1e02ec606842517863172197c679065d1ff633d8a628d473acc61a42c989aa083c0d586790c0a181c2b682850d460cbc0d586050c2a0a1433d8c3504120b243fe80c6859330d4340867b05911a8e26a819500fa3d1451981ad084a03241278e7c8593020c5db8247045a2092142c67b1f49083e107828504e20b2462742858592313c7548c42841f05240a5807d00b20a14107824904ca09c41358b7718363ebc61780c9007208b478e8096841f06ac33c820f065f02241f98027018d083e303856d0c0a185414284d5041e052c03e8c4b186a03347998f971786308462e824b084a39f2142c4d50cf219ec1818285004a008401380c3044e3b3a107c20f0592313c1388f5118850b2633d8303065e3092107c0630356016433c867b09aa0a141078f1704e20d141a082bb05b20d1c53086050c0e393c30486150ada30341038c35019a0934164420f80c60a1426a814d0292052c03e81ab00b219e41d7842514b629845bb8c4b019200e404483f107e60fd41b180990d921b1c3db87c50d461b3c00a820f0175298631c86310cf609c41a2860705b2163a52dc0630356090c6108c1b0f0b022423cc271018d0a1633d8303050a3bfc197c08704d63ae2160c67b010e09ac11380330cf20fca142c30309aa05240a5807d0356016433c83af084a090c6108a3301120fc40648039018e0fd404c82491e39090e31c8631010e3ddc13581b78b1e181a0d9c6d10d7a01c20d5c0c5033a06ac06680c903662fac5cf8e990efa3f720d9c1ab0192033414280c50cf219ec0d081a303662ecc0db8243065e11e46278c6518d60c0c1604479836e19e433d847914f1124e238810a88f30cbc0628285035603340d98243036e03245d981a30342067c33c86310c760c0c5ec8c511896171423c848f1e6e313223cc1a1018a0a140d580cd0366090c197830318a203245d98c4b0b8a2ec40db86790aa22b4c217841307aa311a197c285036606dc7cb80c10cf2307c1978ad7077e0dbc1ea8c1c865f0a140d58f97034630940cf8bd301aa06dc059818f00b211c42938f550f09090e3028bc30c2a30ca0dbc1ab019206cc5d981a30342067c1428f970c6219ec31d8f171dfe29bc18181b718ca090c2478c6308ea29ca121c1b303460a140d580c903423c5c5d981b7176e3e5c77f83030cf61544531842f08260f5462a41b78366068c06282850356033406482431cf63e5c77f81a11e2e0c0c0cf863d0c6219ec31d84d50b8a0cbc6348493036a06dc52d8a7b1eba128417082f315110cbe0d581a301922eec33d855114c210bc20983d518b1090e19786048367068c0d0819f035603241428f970cf219ec23c81b304863bf45994b3598d611ec5f14b338c7618c41d784950cf2313c5ec8c51176211ec74c8e751665090e31d8631075e125433c8b34836718ec0d18631033e0ebc24a81a10356032406682851f2e28cc5378b7706062f6c12184d5036630e25edcbdb1e273a645dd4bdb8cf63eea121cfdf18c906ce0d580c90346031426a8bbb1ef606cc1214b77989e2ec426a8fd094df3f8c74c8b9c946730945d384d51f9111e631d81a30c62067c1d78495034206ac06682851f2e031433c867b0c0a28cc23c86151f3230e423d8a6e88f306ac06680c50c0a068c064832f8c2a2eac61c8e991e2506b630a8c1483570a140ce80c50cf206ac0d68bf31c9e2f0c7ee41ad835606b40ce82851f2e3b640c780c500b20cbc0cf81a103463f5c7e080bb0d9e1b4c3e287a90dda1c2c3ae87871fe22f0c23c81511fda2f6a23cc6791fe2393c23c8b771fd203540aa830306da312a5bbcbe31fde314223cc6790ce22ddc60d8f4517a6309461380d502aa2d3418c84789fe32f7460f8c491fdf035418181549fdb05440a980d506062f627f5c00500dd3fa65ec8bdf0d571aac7de4fe78cf219ec77ec30314f11b5e36b80ba865f06ac0d6819d050a3e5c76c818f018a030405e80590cf2067c0d081a31e2e3f5c77f8fc10606) (q (ReplayFast.packedGroup 6 0x393c0e38c6b18be109c12b805901761b343e186b90da21edc3a984cd18d6317c2138059182215f47f583b4829b083c04e8c6b0cf2051c7278c5f084e022403e8c251eee304412d857d058a3aec627819302990b1604e8c25028e0334351825f187105360448f771822071c33c8e4f18be053423e82bf840630e20e3c6791c9e317c1e58e2718b105360d5825f065d051e107809d18d631940a380cd019230e45dd8eb3189e071c0a6423f8afa2a120e3c25f047d051e107809d18d631940a38c4f1d7630942e281c7044730441638ee2838f02740d98c390406274a0d9c1ab0cf6098c3848340828f083c04e8c6b028e3e5c0a6cfe51849051e107809d18d6108c03e819300b2097405d86cf0f8a1c2c6088147184a171418181c50431051e04e8c11041e31ac211807d0326016412e80bb0da61ea439b84cf09ae2df433881471872080c0a6860b03660cc41968a71058a0af41a485c11c3d06ce305807d0326097418082ff038e15ec2bc8e1e829b021c12e867b1d0608a40e58224828f021c36787c50d3e1b343e186c5013a01f402c867b04be08fc1118227177608a40e180390592025c1ee81470029027610781ab029a02740d982bf09a603245bb826d065d134e04e820f029a06cc15f81eb04ae02247da819500fa016433c80bb0d9a1f0c36284d31dc630bc1c78b7689a705340d984cd8356098419742bf832a01f418182bf04c213340448679057e0fcc1b883630066098412a820b1c9e3ed402c86810cf602ec26986d10da61b543db87a90f121d4c39b87ab06620cb474c824713ca15bc2ff856304fa30ca2b7c2bb00ca15b40fe456380b217fc1da827d079630c2269cfb504aa016405d86cd0f861b1461d80890cf23dcc1c7c22d1fc20b220d9c09d029a083c1c781b309a603245bb82630999134e107814d013a0e3c0d981eb011219e41f9837106c609247278fb5032a01f402c80bb0da21edc3a9856304c6134c2b7857d04a1158e10781eb00b23c5c6038e95188d06ce33c82490c62393c31c85931f6a065403e80590cf60c0c0d980bb01922ecc7b98a870afa3cb20d9c2490c6218e42c981950cf61b4c3d4873703660cc4543898d03d215c460541b38da61ea439b86310c72164c0d98c1284a3094460244d39892302c53d8c32871f053415fc1ab065d06ce33d8a87066207a44c6409d841e02740d98f9718363acc77141b3841e02740f5814d01123ed40ca807d0cf206cc15f824904d2097c1f98f17180e30bc1b8857d019a080c3908c46857f06cc0a68679011219ec2e141eb9d3a31420d9c09d0cf20534727820f1f6a065403e8059184e2ff460d825b03661a8c78d81ea8367083c6138bfd04b6027460d814d011219e413183f306e206ca0f5c6e3035619ec1a282bb1daa2f4c7a88c18813b0534044820f1f6a065403e80590cf21a040f5824907e20fcc1fa8033003e0d8c1b8809d1f2e098477f8c1d182a00f41e580cd146602ec04586cd048e1f0c3a4838f0ac6079a04ec14d011219e40f583f30066092433d82bf04be089404e84cd9d3215d204ec229041e18c433c814d1c9e18e42c9808907e60dc41f884cd09a63ed40ca807d00b219ec31d80bb0d9a1f0c35c886b1d3202745458a870be62a342158a810a363d94539409d80fa016405d86cd0f861b14044867907e20fd4338814906020bfc04e8f3917462dcc5d5857d0406071a435c0591826318461d8c5b040600f41e58070857f083c61382bf019228ca0f5c14d0112083c7da819500fa016433c86a303d601947cb8eff1ec602ec7138c1d1f420fca351c089035619ec0648a33044e009406341eb841e19e40a680890cf607ac15f85c3844e00cc1f942c98072026a15fc20f1f6a01f40ca83211f5a016405d86cd0f861b143188679029a393c31c8593011219ec77f8bfd0afa2a1c0a48a3300723f8404c41eb811219ec7d3414d89aa083c7da819500fa0b240a68c2103d6312c13682630d462a220f5c4d5029a30841648249041e319c5bd84cd09a63ed40ca807d00b219c433d8303151616f42e181eb04c230d406680bb0da61ea439b8331065a0d2462082bf024e3f8a0f5c4d5029a30841818c0d03d60c8431e86310cf628bc386c2e7024e0b7a0a6c2c9049202fc10784d51f6a065403e805904d23ddc12f8c4b181a30d406680bb0da61ea439b814d066207ae161870c829b083c7da807d032a0b24124805909aa097c61a80cd01761b3c3e2869f0d9a1f0c35c80bf1eee30341018c6704d2312c0618b7b099a134c338814d06020bfc0e3856d1e6238bc62a803d07860f04038847106c60f4c00a8c6303d6120c7a08fe2838f02ec36a87890f561b443db870106d607c42ff81c7058a182c70f42c9841e135463384cd09a63ed40ca807d0356016433d82851842095c4358c4b068a0aec35180bb0d9e1b4436987c50f6e1ea438586e30e021cdc1648a6e8d470334351486b984219ec181886f10d6031a544cc0d186a29ee1018ecc94df095c0d5867b181a29ec625834506820aec5374a7b981a071412b8b7b032a01f43388303042a086419683310bae0c6c2e18aa094df0164744820318820d4c61a470d9fc608be0938c40841f01f40d580590cf2083c1178a6f0112393c16083f318be30941b88c59007a0f2c74c8bbb01920cbc124826504de30e4608822d038a) (ReplayFast.packedGroup 6 0x2ec2386c8e30dab0c04111836d036e3e5c04e86790cfe1a04613861b0c1a2d3a180c6ab00fa088c1b681b71f2e3f1413783010daa181c269856d1cfa312236ac26f00ca149604e81ab0cf219ec1818861018d0c061378f970c0e134c2b68e7d183d083e7178c46836f083c355807d00b206dc7d680bb0daa1e243d586d30f521e1c36887b70dc602743868c1318160c04033852518211c36111809d0a4f19e410189bc841f1aac03e8059036e3eb405d86d10f6e1c04111820f0a4e0c0c60381eb040615f47874527813a2dda107c631036e18e41d78593013a19e41078a6e844b08941148e82841f02740db86310c720ebc2c986ab00fa01647d680bb0da61ea43c386d10f6e1d4c33c85271826083c5b98c108a4f02740db86310c720ebc2c986ab00fa01647d680bb0da21edc38086cd0f861c74111867b04061c3404385270c123a0c14482291f66089415d81c303d9149e3188639075e164c04e86790e6e02741b683af00fa016405d86cf0f8a1d7436687c30d7219e44358e2718ce0da4293470d8cf21cdc61341b78d56088c1b6807d00b206dc3868fc701761b343e186b911c631246038203038a11f47178f57188d1c3638682bf18351c3635581b70446027403e80590c7a18c412780bb0d9a1f0c38e82bf1e8a2ff41018bdb0c120a243868fb297b701f402c80bb0d9e1f143ae809d0c0611f421880131d351aae7a98a32836f06dc1b68fc70446027403e80590cf219ec05d86cf0f8a1bb438586ab180e0c0c430815502a6003c0b78215045208b47938ba28d571b443db870100b2080c121c5771e1d06de1d78223048606dc60d819307a23022293c3e507ea10c2111c36d04463d34615422386da027403e8059185e064c5d98c3b04ba02ec36786d10da61b543e287b70f521e24376870b0eba1b8c3c387ab17b630cc60e82231f2e1aac60a422380ce30bc61d825d032602745ff82231872149629384710a4a14e421a86090bfe15b41e14bdb86da2ecc04e8c0f1f2e2f6a5d9c36d013a19e433d8bb2983b19e4780425184060942111c1ab0cf214dc244847104452ece15f8bb2981f0ebc31886390b2619e45ff87371875302603e805901761b443db87010d9e1f1437686cd0f861c7435c809d17fa306c1018a8900e215b400080030c0605540f6860906460a225edc6790cf62ece7cc8a78975730e423d8bd496fb0ebc6128c2117a60da476a847b0dd21d641d9436d86da0984032809d035619e447780c696f70da47de4b778cf219ec53c4a8d88f6042a519c193032a313a471c09d1fcd0db61b6867b04c606ac1a083531cf2027433c88e3065e06cc0638c0d1d3a021c47285c517f9238e1b6809d03663a7433d826303560d041a98e790cf2238c61f8e4f1882031c04388e50b8a3062471c36d0cf6098c0d5834106a639e404e86790c7218c41d783491d3a164c2be88e3018d23ae77380ba86db23ac04e81ab0cf206cc0f58a331892019c7278c4b131e031c12f836c931f19e4043898f11c928ce0f58a33180d23ae04e81ab11d63d4c5464b338586292a546c67903663ed4635842708463f6c54648eb9ea602740d586790cf62ccc53c88eb11de031c1818f9e9667064c03e805903663eb405d86d30f521e1c04e86790cf62ccc77e806703562ddc5388c2496ef019c0c981b3013a18e4318852708e23b2a599c09d035619e431c86310b262ccc5464b738a4e2d241d88ad696671cdc04e86790cf63bf47e64a338cf218e431883af14652b4e3a88aa18f8a1d721f8c08907e12a3633c867b14f223ac1818c1f14e3097c5384a8980b202ec36687c30d7201c4001836a94e3021c063436d86da306a537cc070e6e07aa519c5930e6f15f45a4472181763ba40854709875e1c220dbc6390c6209240db47098c7218c40db46a39f2e19e429985370c6219ec31d8c1b0a860d1416c84908773098c197420f884e0ebc33c81ab0a6e11c42998059041e0d8c1b4860b1e620f741dc460b8cf2170604483f2841f109c33c81ab0a6e11c4299805907660eec1e7857d041d15ee10189ce8af30b0c2e28a2c8adf019413080c6869318e431883488ac709bc19744d7879e0f2c62b44d384de2f0a267c2c3145d133613280c688fb01642b6820706d505360c9807d02990f761e7854318c50d2613281b6860306ac02c867918163c145e88ed10a6d088e02c8fab021e2f52107c543181d02767a9809c838f11c429b41ad832601f402c82231f2e09bc5e18605183e071c10787530f6e1b4405d824f0359088e0d5819303660b1411181c71e0a0afc5fe8c1517a60bfe10182c785863a8a0e3c1c70486307a0e3c3af083e071a162c24f04b22ffa111c1ab0366064c03e805901761b443db87530e02083c1628c1f044609ac7e742c58cf214dc238819300fa3c1415f8bfd029a2f4a15fc26b0509088e02c867b1816307c619808704d6089c10181c303dd083e33c81ab0a6e11c42998059041e0da41dd83b30ada0f3c303826b0a86308a107c3af038f090c61041b384ca1df20a6c0d5028f0b0c7a0409d8cf2083c04e81471c9e317c0a682c5038e313c0d98f111db906ce635822304ae109c03e8059038a06cc2be82bf06d5071e162807d0326071a162c0c91e25071e63582570cf2393c62f84270112016405d86cd0f861b140e38c391d320e3c5dd41c78cf2)))) (q (q (ReplayFast.packedGroup 6 0xaf60cb82c6845701ac15f8be9038a05a42df85c701022fac10180cd16ea016433c86710cf6083c5fc8ef306d602ec23e86d10c061edc30487011d063a24115820d0caa0af453c84d10996387a384c1ab0cf219ec3a7808502da008c3848bb184de031a384c3af0e9e3a1c5be82510aea0b14384826b14b630d45cfcc0d05fe2f7a5bec06b035619e4318863b0976083a2bac1ab1d8a15d252dc369083e020416286790cf602140d5816d019e3a1c02c80bb0d9a1b3c36887c30f8a1edc35c869f0dc61c0452a8a5b14c32f4479e810a94b719e433d8085035605b406c80cf1d0e01640e2801500762f1c5df820305863a2252ac6790cf602140d5816d01b230545e286a517f912ee29b84bb0a651d3e128806b0cf22fac5fa824f01021d3c13786070ada296c4c7ce2b041d1d3e1b4841f04a201ac5f580cd035619e45f28203131e14cc3a7854317ed1d3e33c81ab0a6e11c402c83cf07661d3c3e186b900e9263e0358be50102093c1078a6117f10cbe7e38fc5182909460358169035619e433d81b3065e2fbc0f5808502da00c412885c511c70fcc6254251865e094412f8c1a865f06cc0d588e31f2e0984293832e91c701ac0d586790cf6263c47180891c9e28be1f98bf3006205b2471c98f03663eb403581690356016433c863d0c6219ec47180851d0e05b429382e7004600c4067825f145e14dc2388b7316fa17146068c5d17be07141618a5502192df67438c2117a6065c59d4b7380b22f8c6138c1318c2065c16181c510c2295637287a90e0607cc2b683c0945f097c33c867b010a06ac0b680cf1d0e01ac0b48059041e1c3459d8f45181a2f7c0e282c3145e042410686e513ba1ea4146870314aa17cc0f94b3b8cf219ec04281ab02da033c743806b02d2016404084230b8a2ff45e982c302121b943d486d3017603247628ba68e1b01ac10786790cf602140d5816d019e3a1c02c8c2718d6218403f8fb50dca1ea4369870d0175263e0d98fad00d606ac02c86790cf6263c29b847116760f6404483f3006600c41b186b517f62f94794842707761d5c3c487051f0201ac02c8be9040e3c3a59dc6790356263c29b8533075e06cc318863b11c63a1c25dc4bb0921263e31881b30c720ebc2c98fad00d606ac02c8679041e263c1ec808907e600c41b183710d6a2fc45fd8f290796109c1da89190ea61edc36880bb01923a645cf498f8c6206cc31c83af0b263eb40358169035618f431d86af16763a1c29382e7092a097c376807f168e17147988c65131e2f7a5a3c6790cf602140d5816d019e3a1c035820f17c62cd460982c31e821c36064870c967718c431c83af0b2601ac0d58bfb17ca29bc2be808704be245c06345278cf219ec2934a6f80d63f624f0c07f1e810cbe035816903562fec1978ef4931f11ec59d46ed8c6218e41d785930e161bb2471c06b10d705a45fd8f951de9218602c8be30e6e304a3fec19717c62f7c3aec5c517a51cde16181088dab1b545ef470d9d8a2ef2385cc270afa2ff2376cbfd17a61b561618a508d4709645fe4527810a05b401180c68a4b0ecc1b6ceb70d71094603581ab0cf219ec5f78c1b010a3c240b6420f832e066c5f08e8717f106de7ca8c208173301c0f586790c7218c42c98c490afa2d1a04ec12705cd01ae04e8679137a02e404e867900d62b5a0d6cebf0ea102e604e836d036e06b405c8e9d1dc609442938f48817306b40db836d013a06ac03486790cf609c41a083450c0a0d1c15d8609041e0cbc05c806505a238ac06382231dca202a05cc0b91ea6088c2928f471821149602c87fc844730d42108c38841f09c40d582bf065e30842108222835b027433c867b035a3bf40db820f1f6a1aaa107c1ad036e06ac107806509a609bc19785251892107c625420f976606b40db80b7017206ac02c86790d461b547d78c07189e31241018537091211c45ec80d51f6e1b7c37287c30f521ae4381806d1e1e00f42b6820e8dab19e471586d50cf619e404e81ad06062ecc608820313151b560db8bb31e8e080c0d683030cf6027433c898a8d472ecc0d681b7084a1a8c355cf53189d1a8e0db8425083e0db404e83031ea6082c33c86810cf6319474c8247177608b44f046a19f663f520d6c1b70cf206b47da8301084e108c71586791de10c0633c8e9084a33c0c61d41ad836e0afc60d82511e8a0f6421081ad1849094621282239ea630920dbc36d013a088c0db83011dc6094433c89bc860306dc111809d035601a433c867b04e20d14180806505a23b9440580c6860306dc13881ab0cf6088c180824b0d4218143048341068e01f402c8f53182208240ca8e808d43088c180824b035606dc1f3c67b071f09c41a282bb06820d1c02c82031d121bf43e1871d051218243024301835606dc33d8271068a0aec1908059065e3aec1808bc305b21a8c60f83d116f90c0611181ab036e09c475d82090c0e15b41978c210cf60d1415d807d0282016431c863117fa3d4c2c78efb11d61a8476f41b784460db404e807d00b219e435581b71f2e3f1405d86cf0f8a1bb4385875d06021b541c78fe703d631247278c4b131e17147de83e70022004c1fa8151042e05bc114822d01562ec21c7c6d506021aac03e805904460db40db8f971f8a02ec36787c50eba1b343e186c5013a19e438681eb16f6312c0448e99071e) (q (ReplayFast.packedGroup 6 0x18f4318824304a23a1c2ba8f891f520d4c1714251819a060c0358f788487060c121824904a23a1c79942518cf6060c0d58249068201ac5f2824d1ebe2faa121c183035619e433d8243010a05b40178f0704a208940c1806b02d20164034867b057e3a7423e842708463d242fb85f51e8a080c4c6820d1c990afe33c867b048602140d5816d004611e40c142518486060c1288269057e01fc0408c20857f01ac0b482250306090c128826904e211f474e805901761b343e186b914aa171453d8c0c84a33a1c7998182848708940358beb17ea2f9412184211ea62fe2121c20300d62fd404081830356016433d80bb1e7e1b445378be90f6e09c43808f2b068908960c1806b035618f4318867b04c60d041a283531ed20b8a0c1c06b035619e433d818317de02140b6803111c601ac0c18f6b17de19e433d8085035605b40678023005e09442ba8169010208946038f9718360cbc2e281eb04de0afc12181991c56313a121c059048602ea15fc41f09a63122121c0590da21edc3718f750211089603581831ed608940cc86aa844b09440c18c2f00d63dac5f786790cf602140d5816d01b22f242ba86a50d721f0c36f86cd049a020406780590176042c21084710a6e313a0c1c25100d606ac33c8183044a3e5c1978563048638a410742438cf2393c044806b035619ec5178679011206ac33d8243048201ac0d580590cf22fac5e78ed917f6033421380bb0da21edc3a9860b06c60dc45f883cb076611c423d853717f1090e03580591d0e2fac76c8bfb019a109c05d86cd0f861ae430583711ef9089633c81831c9e094403581ab00b2089405780b7041e14dc3058b7d08e20d8c1b88e8709022fc45f58bf317ca135c01e82030a4a01c2112c251058a19e40c18e4f07b201ac1128c1d17e6302c0668e8705fd089612881830cf202240d5867b044a09060b6803107e50896162822307b201ac02c8bfb17d62f947948427019a080c305837117e20f2c544869d001607ba111c6791c9e01ac0d580590582182c01883710d6a2fc45f58bf317ca2fa401e83cb019a080c03886b90f861bf4121418380d605a411181831f2e29bc74387fd0446060c7cb8a6f0cf219ec04281ab02da033c01882510aea3a1c7b182bf00b2089462e8bdf184201fc12080bb1f6a38ac632424180ca016436887b70dc60902112c22303063e5c53786790cf602140d5816d01b2033c01882510aea3a1c035816908fa3d8c15f80590102089405d842108463a42112c06b02d23e5c268806500b21b443db86e3044a171460f8241821611c41df42258d9a1f0c35c8059179a00ec104806c83070afc111825100d606ac33c8fad044a3abc0c18f43041d060e1288223057e3eb411285751d0e060c5cf8c1c8307088c7d68251057e0894743863d0c620b9c1ee81830842108c18041839eb208a404086790cf602140d5816d019e3abc0b785751d0e016405d86cd0da21f0c3db86c50dc6218424984cb0306025c1208ba28997020402c80bb0da21edc38086cd0f861c74362822900d605a410182871d0a17cc7d9836b03e20f7c00182c3013609045ce449380b22f5439b8bfe87bb19e433d8085035605b4067803100463a1c59d8b72844b01ac0d58bfb14de2fac5fa8bf317ca02042118225032e083c7828bce844b080c066808700d605a402c867b01761b3436887c30f6e1ae438083dd179e0b0c47581ed0be6070c11243dd8406033403583dd01ae1a945e043dd80ce021c035805900da00dc01e81cb006a0dbc5f842bf844609440358169057e3e5c5378e870aea1ff453786790cf602140d5816d01b23d8c1d786af00b2132c2498c21179601fc01d80bb0d9a1f0c35c806f07ba14ca249c6790cf602140d5816d019e3a1c7b1806b02d2016404084d101761b443db86e3092614da265ca6f0cf219ec04281ab02da033c74383af0d5e01ac0b480590996020405d86d10f6e1b8c268857b0b8a2cd4085457b80b22a3461244d18eba2f8a265c05918422f7c632807f08f61c8223ecc35182a171461d42bf875e088c12882bf1d0e2df41288223057e19e40d586311d0e0ebc31d84bb04463eb412882bf010a3a1c2ba86790cf606ac0b680cf075e1abc02c857b01761b443db86e314c2088c1288fad057e3a1c2bd86790cf602140d5816d019e18f431882e70aea0ebc357847d09963d6411484d08af718ec31883af092a18e42c9808118ce2f7c6328f3108f6234a268c203075e18c431c859300b22d1c742857d1db60c8c47544cb986a3eac5ea8bab01023d0223ec2bf1d0e15d41d786af00b2296c376870d186a01fc0e28f310e3d0afe1d786310c72164c0358bfb17ca15f4035857b17d5088e03581ab0e12088c032826f09a62fcc115c085018d088e0358679131e3d4c1288709045602140d585750cf219ec0b6802309a209ac162805904462ffc5fe8183182201fc7a380bb0d9a0824755422384a21c2411580851d0e06ac2ba86790cf605b401184d104d6033c01882c50446080c265847d07820afc1638bde88fb0b1c5ee42bf838a01fc02c856d08fa3c3c210870517c21e241618ef88447094461a8c331f562f5411180811e820afc23883c489a306ac06342ff85fe2f72265c2c717a50afe60a8223038a11f2115c2c500d606ac33c8beb17ea2fcc5f280cd040608ac29b8489179e) (ReplayFast.packedGroup 6 0x5aa1c7c67909d90d8e03383c280ef0f6403b434b8cae39b21a4c3771c810cbe0358b96860301ac5ca42ff80d62e4a165c06b17210b160358b8a857f01ac5c4425180d62e1a127c06b1705090e0358b7e848332140b88c76847f1a64345422f8f621c5a112c0cd0d49088e20b8e34842b1a5c70b420f8cb2199a0f5c19300ba0b0c7c841b3836604440dbc6e701760cc20d9c52116f20cc20c1c171025e35520b6c067078905360d18536826f14cc29a844709d502ee3c48738816b1a1c1b0409d8e761d92046c7c30dd501de7598047826e310402381371879011e0238e87026e06740a0863d0c620b8416580771f2e19e433d808502da008c01781f904de02d203bc047028218f43188e87026e0b84165867f00ee0d8435083e1029a19e433d8085033a05b40678eaf1d8a020431d808d013a0b147158139041e19ac24781bb17ae042437287a90da602ec0c180cb175d060e61c8c3708ea2914523413780ee011c035813717262e3c0a6c081033a3abc0bf816f1d8a3a1c035867917162e0c7478b7f1702093c02d8197007e053404b86c70f8a1b3c05d84211c562e5a0a6c06b045208b47ac8b8880ef060c03280471d0e18f4318807705c21cb203bc18300ca011c0a082eb05963dbc00e807703063e5c0a64183808e021433c867b033a05b401781830cf63e020c1c0471d0e18f431882e7033a3abc0bf8141059618f40c182b8813b02745eb41ab80d62e320c1c137029b01ac5c98b890b8a06cc5cc40b598321714622409d85863012046c05b00ba2f42023c09d008e30f40468047808e053409b81250c7a18c417086a11ea602d20a6c04703060532023c0471f2e19e471581b68307011c0d98183035601ac5c98fe5173106ae09b81aa8387067c06341ab80ca18f4318872d024a0b820c1c04700d63e5c5c481371831044e08980e682d307240f34047808e02760358ef7170902360358137171d011e023806b1dee2e3a023c6791c56011c0358182808f06ac023806b011a05a45cb408d8c7a18c426a808d013a1a820dbc06b171238cc7f341ab8cfe011c1b0813705d2049c0d54183972604dc6204169826e310a0a6c67f026e0d8205cc6d30175023631e86310cfe0b7c1b086a0808f011c0d9886a808f011c04680c100d605a2023c63d0c62011c606814d05ce2f7c16180b9036d05361178047811a068c31e8631042a0b9c0d98047075e023406280bd0cf605341138183035701ac33c8b87170638cc599414d83860c0c0a681aa83872ff45e982c3044506ae33c867b145a28a42e28e7a817319ec1a54047811a0d240238c4b03d602e42e28f95183502e61a480b909aa068c62740478c6202341a486390b2618f40238c0d18ce3cc40cf81c2808f02341a48631018218f410a82e71f2a011c0d54215833e02320e1c2e70da906ae0358b8906060892046cf950119060e012801d00ed052e78e809a811b18e4318867b011a060c7ec8193032228cc6258c07183607ac5ec8f050b8a164c62480b90afa052c542418383562fbc0cb820f03062f3a0d5c193032228cc5ec81839e0a0d22046ced900d6060c0d98fd9038606ac033808d02d3011c5c7408d8c7a18c4173867b0606023460684cf17bd023631e863105ce05a4046823f05863f945f1414d9fce13547f182c31821023618186790cf620fc4208a29145a0f8426a84d10b8a0f8c06a8c1318d6071429b8471029a044437286e30f521edc353870f0dde005410a814f006e0234114816f014a2ef20d5c1c303663f64318818300d618ec0d58b8f189607ac2e280b909aa313c61e813d09223dfa0d5c631036618e42c981c31fb218f40c182e70cf60c0c0d58c0d17be319c79882c3145506ae0e181b31fb2060c0d586790c6218ec25d423f9fca304a112c06b0cf62e1c5c185791731070e0d98fd90c7a18c40c182e70cf2306c5fe8bd30586070c1d78e2b044719e477f8a4a838718e43188c1f0b261c2c5284183830606cc7ec81c300c6011a0d5c3030cf61ab40d58c6a808f011c03b41c380d619e431c86310cf62e1c5c78b9317320c0c2e28a771c663c142c9823f172106ae18184d516ed060e0358f2482d305a412a8253180d05a63518c1a816b310426a8c4280d7060c03581ab0cf609b41a282d10e52060c17f806b835619e433d81c3011209040e18089030601ac33c867b016a2fa413485c2816b08940358beb17ca080c33c81c31c9e0f640c181690c7218c405a8e9d0b263ca476989751d323af205ac223015e02d40c181ab07cd070e0c181ab0cf219ec0e1808502da00bc78381c3035608940c1806b02d2090c74e847d1d8a3af450682510b8a08b45db42518cf219ec04281ab02da033c757816f03063d3c1128223015e2f1452a803b1f35090e0c18e8704e23cca0e1c225044602bc05a818300d606ac02c867b17ca2fac1018243010e3a4c134822704520d041a281c31d85090e0358223015e02d40c181ab0cf629bc1c78be88447090c1288223065e06ac121818304a20afc1114251830606ac12883b90ae9088e1218089035619e433d82410486089433c8e4f030601ac02c86390c622f945f98beb040609341118e9d0b26109c2be8fb910263cfa121c183048606ac136806504560c02197c1ab030609b429343018306090c17fc1ab057f19ec136834505a201ac5f642438306))) (q (q (ReplayFast.packedGroup 6 0x376c6ff83031b551c8e43a84a710f11b9604380851b4237541818dec87f3194c14e83230e450d3e01480bd02520484732886f0cee02fc0448083010a06e409181270676063434384ef0a2e2e744588857118e22043258315064635046f5834f07f21b925cec6590cd51f463e884ca945728ac22b4b95810602145ca4b998cb212f4348866a972f36746a081711ab52e566af8da102e235125c9c26703a207ea5c8cb8f03920fcc32f826105260d5c15182b902460b825c7c26117150c1602780a883b3175c10684d11e760c120ebc1d703b219123fece090942146c392c7250ff92e3603f824b1ed92e2e0e481fa87d3107c1b483bb15a60fa25c4c5450a692e1e1ad8292970b108c1b4857d07752e0e06a872097030204210869e96ff363c1fb8d8a96fb09640cd8f1896eb018c5ba47d3888e1f4a5bdc5570ac92de6707831b1ec12dde18d827d1c492dd6033848c96e713541f24b478b0a08020a7c19101aa053a59dc26305252cd613183428e8f17dc26b4737819200e439b8549085e05bc3a346f980861be22fec5c50bf92cce0438269018d2a36285818c8db70f4c22a806f0db603b2390c05b0e412a2602a8034950b157c53dc65f0c8929e623f836294ef069c1858269067529be262866e94c30be47b34a5b8d1a19a252ac4470789291e31b8e68948b09a41a14a33888211a2517c37707710eb6346868a87470e8c00f83ac945b0dc41d24a2b8be6135a17bc65905ed28a6283844108d5263e220846c92eb046c330849491d7198417048e3899e15ec2e648d38c7e15ac02a8373074921ae21f846a90c3198408d82e090831a4c345483f8a161f4a409c5c309ad1ff63c7853a8fab198408d84b7091d1f4e0af83c48fa31dcc22c47cf84d20d023e6c6950d151f2e2ed83fe8f6713f43d947c988820efa3d2c4f30f491f1e3dd8e0e8f8b09f411b47c38af21e023dec2a506191ede040807b07fd1ece03e807b0f630c740bc47ad87de1eae3bf87a98f7619923d2c43b09bd1e8e134830b1eb51e7e02e87571e2a3a5c78c800b03dd1e6e28483c08f330dbc7204795809e029a3c9c79503221e4a3cac7951ad606646d44795832e064c0cd8d6c8f2706540c98d7e8f170ed41b680708f13068c063478780b611ec3568e4702211e0e01e80cd04120f540384779834a037c0b247779c7a19bc0e0476d832e0b0c084476b888e141429483be8ecb079c15382b88a9f153c345475d810606323adc5150d1507ae16181eb1d4a07b230cc37507490d7e0c5861906be1a2a30cc18b0d1638d430c829b0ea7028c219474f8342031a10ccf7104311d367c980988e97099414941c380c6070a3a3c3f50131185e30c86170d151d1630a82988e7710bc21886171c691ce671a842e8e6f15240e0473185760d0a396c2ab06251c6e131871a8e53179c710471f835e11e238ec36507651c6e0d780c68e2f01541d246fd89fe1392075c6fd01d51c3e06980ea8e1b042c75281f28e1715442174245848a1a2a384cf3b09a11c161b783a48e03042c37eced70db11bee23d81108df3115407646ed854a0c4a375c4710ada05b2111c0a704460702372c67d09c91b8e72185648dbf1b6407546dd86de0e9a36ac41301511b4e1b783a88da3139433e834e8d9f143c0e0437586ea0dcc322441b809a091420d80a885cb135c2fb853a84830adc12042dd85ba18dc17241b3833606ca0a5c07b02950dae02e836a8d3b017c34e46cd80fe3e3a363c08116f51abe02f8f348d5b108478646ab8cf6394a353c067018d0b2603d82c88d4b094c791407180b201c2036c05900d901ce02c807280df0164037407580b201d22e6c6730b99172e33985ca8b9319cc2e444dd8cea137226cc67509b115963248564829f01f40a741ed80ba07b204dc07b0135027e03d809e842f01fc10b415180fa05420aac07d02a90ede02f83b6876b017c1da409780f6025a1d9c05f07650eee02f83ba82a701f40a941f380ba07ca0f7c05d03dd07c602e81f08223016c088410b80b6042a086c05b0219043e02d810e8213016c08443e581020f9204cc07b0131116e325845a88b3192c22c421980fe08621f4c08107d10c1633b830489bf19d426f44db8cea136a184c67706110c1e33b830688af192c22b46a38f7a1e62269c7cb09a51a863db86dc8d3f1f0c7e944938f86124a34dc7c30f4919fe3e1875a8cfb1d1c3a246718e8e1cc232ac7470e3518be3a386fa8bef1e543c945f58f2a1e0a2f9c7950eed171e3ca876c8b871e5437c457b8f621e8a2bcc7b10ed515d63d8879a89771f5425d45638faa1e7a293c73b0f59149639d878a8a431cec3a644ed8f121eaa275c7a90f0d13a63d48778802b1f1400a44e78f8a1d2a272c7d30cf9135e3e8867c89a71f2433e44d18f8e19f2267c7cf0cf9132e3e6867c89771ecc31740158d3e0052249c69b00290cae181819304aa0caa23ec0d500b63b221f9c0651edd0fbe33a8f8c87cf145473140ad810602b2054c083015107e603281f887bb02241f7420180ca08020fec06503f907ee03281fa83ff01940ff4227810e089a110c08704410c3e33d830e878b19e427343c38cf213a21e0c67909d50efe33c84e48773019c1e0412180c60482053c083014d029604180a48157020c05543118cf60c42186c67b0619059e042816682cb02140b2416b810a) (ReplayFast.packedGroup 6 0x19c0328d530be215cc408858d8b2218cc2c64be18a2621aa5eec06717ba2f7e1e88d5c97bb04c45edc06707ae0f446f94bd987aa0f446f74bd780ce01941038dbc978719745e14bd5804e005c2f385e5074d2b4e56983e4970706445c14bd38a0e1a2a5e8c0c100c219e4299832e8f17004c001878a865317942b542f18cb60bc41944bcf8bda1a2a5e6c43908ad2f2e140835097932f2424c84a511192f26449849b119d2f1e3028590922f0be448b8061178e338c48b8bc700c6019c2468df91bea35f41e7847711192f1e060806700c614d42998659088e12425e2c4350bce10ba48bc2f9178e030425e8535122e2f125e3c0c300ce019432b86690b221a3430249179146245c1d888da978b019c6fa474581861d125e1c06700ca2f062ac858e9733019c0308cdd0406377a516c24d06d51a7634e81ee92030d941e383b291df1034456c37107d91c4e069817102a1074e0e981f88d4b13540aa437f83220354088428386fe191213fc25303e509e60cb8110842f02042e281c5042e0dac0f786a50e0e09fc29385fa842f09e410b87131e42149c7ce82830bf509e613d8279115a17ea2bdc57b0f011dee3bd817891ab19ec34548c18cc2191245dc2eb1ce121e60d08b3288070c7c20148758ad6214e02a8a2c8807178c04a84cf0af2100a424c5ef0146091a423c5e1063609dc11d4843898228a2056c04f01591fee65a8dbb079636f23f6cdad1b7e17146e2459f922a167c40e476b8b56078c48446918d22130c335470983b21a5e5df83f9837e10d20ecc86f07f2076441e81bd0fee0bd434b81490fb6021c0428d948d2f0bd434b88ef0a0a022404283c10c6a38421fcc3f903b3076449843f987f20bd45cc88de87f306e41fc45bb8cae19a21fcc47105ea02f404283f90a62173c2dd8da28ce30da475a45cf9202146c477453d817e12ee01581f887f311c417a832706531a443344327817a022404286350a6a0e3a17bc64305710b3625c8b9c83b307640df8900846f179434541d983b206e43fb42318bc61c220ecc83d062e191c33b8087010a13f411881d910ea211c26885f51cb2212c0a483ef109208dc25b8d99041a214a11bc4ab108507660ea82f5107a08c432384fd062e19dc19385e109a239642728671053a194c0b781d90bea08dc472876b07de0c1c46a84b7059a12ac44d4237862e178414e820d05ee0fe20ecc3170cee1784272865509a2022404288c1041a155c0ec83f909760c840a4843711761e6c1e088a7016a025413a8236864f194c27e83170c8e19dc044808300f2021c04285cf09ae134c2fb87b90cca12ac250889b053a13f410681d91b2a35dc69b8dd306520c9c0478b83084214f22e7c0890106173c2f185d70e122434460851307361072118c83d05ea1fb404384a709fa05bc18b86470cee020c04287fb1782383c3dc84d30b9e175c5d186950d1621e46ca82311a492f062dc88428ff713f425383170c8e19dc5e084d30f72383c3fd4bc18bae205a418c5d510612efe041808705220d3a5dec689048d2eee04180850a2a04140c64bb38a1a12cc4354bab88462e5e2ff88ad89da3db243cc4ef062e19dc32388530ed6194c28385050a1221e445685e311971ea4265484f8106021c69a81711aad211605e8089010a213c29a83c28fdb02fc05e8089068a011a3b5cbab0fd91c262eb88ac89b30f7c26c45f58112021428385f48d630f7c2e645f588820f020eac1d50be916ee3fb82f7829223ba0eac1d5005202f409085bb05ee12f449845bb8d2224c217bc0bd005204840ea82f687f319dc043808506122f9c384434f8bd2091a17bc2f7126107562dd886f069e075435887f702460fe441e876b0fb70834491476b810e02143b543f9817a00a40908089010a05241fc476b824e36522fac86f0bea1ac2372c57b0b9516ee35881d510de16ec5cb85f58fb6216a2dec323108916ee0ea808710de0d3c3fb831909de191c33b80bf0112021430286e50ed623bc4918bb30b76365c2de84d70bea1e94465850d0a2610ca5d9c085024e36922ddc6770b761714272867106120a7442d476b811202f401481210ed6142421946e5817a00a4090886f069e075435887f7011202140a4812307f323bc37283f9088e12041c746e581121dac28386e512011ac61a786b10fed2e5e3448083010e0a4412341d98cee0c5c0ec46b1817a02fc1a28b968c1f133c358860e975f05241068d94975705244724ba3974624742ee8830974717442eb8832972f048c0938083010a2e5a5cfc5af0b4e20625cac67703b1075609481d487f3020c04383031a7605c46ac41d590de07541fc885a8fb70c8c44243f9820e0fe444241d5837e048c1a7886f0052041c05e812110d6049c0ea87db117e2e5425488948fb700a409380bd024221ac5ca86e5894e232a0eac7db0fd61f9c25381d5059b0c8437241d58ca60a74166866503aa1f0243ac5d710a5213e04480850e47111c1e042c980de3e4c164434f90de00a405e8121020e020c0428129069e21d45cf87230d0e213a5cfc0bd017e06e419d48f59176129c47048799182129c47a472383721c8a43ac083010a1a24427c12303191c8e04480471cca021c042868b0376145c285884f07f21c8c439887710ea21ea1fcc31507f1213e0448087010a211c42788451096214c253887587be)) (q (ReplayFast.packedGroup 6 0x11ec085402780ce03b40138bd9025e03b40358067004e01946de803b0182008c10384110aa210bc21a83f5081e104c6a180c900da1aec797809902de05c471d8d9f0d2a23540b2412f80d6018c013806101d204fa013c0ed00ce0d6c09d802707ae3792013c13b026a01ac076802700ce0184165812f06ba1ce2013c41b01d2019c308802707ae0334060806700ca015c6e582bd1c0a093411283550d721aec79787370a96381a013c027002e1a862028e2714520e92308c3d71a8d152e0cc8b808837019c03183d71b0104d60768067027604d220ac27d06360d4215ec0cd00ce01940318d811b9637ec101824d05790d6e1ad861106bb019c208813486b7019c03082cb0e760d6c1ae806700c20b2c71a861708690d7606085170d9d04be209813481db019c030806b19ba201c076401580fe071400a40ed80ce0184076813b19f103b603080670182009c00b849701da114c2528455095233bc1d2812f06ba143c0e082fb11f10d765e1806100ce0b2c345835d1c76152c3478b7511b104be0768453004e005c033806108aa33bc1d28bc30952129428b849700c2019c165868b025e14645ba81bb179104be033806119f6152c09740ed80c2019c07480c1004623143508c7501da32a40c5c18102cd03b6030806700c6325407488c50d4231d424b80d10596005c0c8810b0dc23afc07680a7014a17bc0c58415083622e4466846f029223bc67b86a50d1633ec2a58e3e883717bc0338063091a1a2c1ae854b1c75062e3f48be10fc903b6030806700c63254068819102161b8474f8ebf0d4231d40b780ed02a2010c67788ef19ee135467d841b00c2019c16580c103161a2c2a585328d4301840338063192a03443508ca903221c0448946a1807e01840338063192a03440328cbb018603040118167067e05bc07686d90d423b5c364876d02163394057830b012e332c114822d170e3352462c49700ce018c51488b9091a14642948917117b22f425588c4922700fc0b880ec90371a84377480d804e005c2868bf0900f201c030806700c632542a4855119f611d467c4807978a10d4217806100ce33740318c95100e33e423882f9098e244c40d85ad0b422034408839b0a9d244e033806100ca32ec2dc85a5040a244c66a86150b19201e23a849f094604be48b88f880d704bc09d880700d6019c03088f319b923f603380650cba163a403c12f02762f72308c5511789153e2ac856a80d701ac09d812e80d704bc033806500c206ac403841100d633742a7843517ae1a2c3468611103616345f7454f80c206ac2a7406b91fa018403583d1190201840138017074a101466f83f506d201840318c8f00ca32d421280c100ae008c2bb86ad0ea22a841f284c909aa328c0bf816691fb0184097806708ca2f7c6404807825e009c00b8461081e0e922c8c6430c6e1252097c027002e1644097880711fa103c1d2850d085d23f6033806111b7236c66e83d31bdd236e1e783c719b5201e097859100ce01846af8ce11be623f41e58df0825f01ac28c8b750b2204bc287850d004e005c1d28807056e236a478c6510cc9201e17c8bfd117212a446c412f8b2201ac28c8b75085e103c2898517025e236c40382fb1c75236e0338061190e35941e58d62900f2f245fe88b88b23018c47888070b220f3c46d82b71a99236e035859108f614645ed459180d614645ba806700ca018c2c88dcb11b635ca2c8c80700ce018c2c882b71a95164603585910a322dd40338be31bca236e23a88da97c723c4101806b100e14645ba8be300ce0adc6b24b99825e354a403c8f100ce1644035851916ea01940318b991be635ec6e08de308f6080c4034b9980ce01ac28c8b7500ca018c1e78d791b7a2e645f1c475100d23c6033806111e233741e68ce097b72dd446d48f1825e019c0308bda8b23019c030859111e22f6e64183cd190d23c62c883d100ce0f5c6b2459197c6019c030812f17b6337467083c70c2e336c21a84111c6904d61ea83d71c0101ae4788591026a2fac5fc83cb079e01ac5fb85411c0501ae5f58bf90b2204d40354547838a0daa035c547079e0f2c035868b082215247014bd584a63c7a208c41117aa10c25fccbeb0b2204d42a48bf897fb128c24d88c497f3019c5fc454780ce0f442a38bf987ae381a5fbc027002e119c5f8c50f07492fae47885910a922faa5f7c5a110212fb62f4868a97d7018415b8ce291fb009c00b840f08ce0e9209ac59111e2018447e8543026a338a5f1c061004e182c03bc07705fd23f62c888f10a8623f25e1c027002e0ea42f583a491fb019c1e881351be923ce1e48cda8b23164447e48f18b222f8c03080671906359c06083d71aca150c48b88f90b4216b447988f1178614d25f1c3d117c62fac48b84b98cb212e4347866697d72f8c030806518fe32242c8854911f215dc2d688f3178623c25f1c0611912018c63e8c810b2204ec64384770a92233a2c8c0610a7216445f58be3190204ec6434be38a722f8a5f5c539122e03040338063092e12ac252849f118a2364246853314522f8e48b8be30b220184097813119c12f9e31f8633092116462c882b717b92f8e25584a5020223122c8c3d10b212f461b4841f018215b429a853308e2132456983ba8b232f4403380651aa610d42178bc507aa081c6b0840f0b2235a4308868a8b23) (ReplayFast.packedGroup 6 0x236618d855d11b22c3a589c2a50d56050453d8a1316262d4456b85b3169d2c4e4fe8ad915f22c542d98b1295b3192c57f8ad9157d2c161768e7089b7396426d4aff95260c6c4fa4ad995b2134472c8ac495f310ec32583f50706129422b84a30be62c041ef84d7155a0c6c5114af795460c6c50a4ad995b22bb2179c2f30cd929161898a45061d2bd63398b6e94f72bfc53d477588760f7c252838308ae0ff42bc877495b312941c18b0e940f2b642f185d5140d2b6657c85d713ed2b2e054818c958b10ec70a4a7b94f613ec2788af494f72bdc27a8b1a942f156453d4a138ce62d3244fcaff15b62d0c44f84a9161d27e650985d50bae27e245ec8bd0baa175c4fd48bd960a178c50b489f96120e0c56d455d8aba156c5ef488f964a12ac56447fd89f213cc5a047d384ee0d323b7cb6f0bae289a24dc49b0fa622f43fe44a389e61dba24dc4a3111e126a44cc4f1163d128e58b8b2309462b12447c49d09522b2a443c0850056088224dcad909362cda3fecb19093e2b1a3c6ce6b17d21e341d0839907361454152810505721d740ef8bdf002a221c09d88991126227c44784fb10d60f7c3fe888c8f1b1454220815f17ae0f0229dc64711951376278853b0f1a13725f4c51501f611bc09d8e6097cb0c3c188808717b92f8e042808706212f7e5ee803502b608825eec2b1056600d23aec0850eb92f6e33a867316952f661ef872497af0e6c588c37107b92c0658085d50bae2802580ca230bc62c424ffc6750a360b92392c51b0e4a38224fec9fd0baa175c2e889fe9427284c2f18b0097a339042c74bc98bd62dd25e2c26f0c092d3633a8b4c961f19d45b54a1f89a61cfc1a849fd93fa2c3c2f18a1e93fb176c2ee89fc896b10fc25a4bc38096029246aca230bc22d8230fc5e911a905de27e8176896b12d430f45618cbe1584322422186260c3c1348220891712dc2454b878bca153a5bec2ab066e0c32501c5af1325257650184f11409256e4ad84f109ee25724adcb1b09fa256a4b1c50109e613e44b14b7b83f2163a5bac67b1c412dae21d869c95ff13cc27f84f915fd2d1e27984f916852b3621583f082fb02540be4a2b8b5e26ca351c65f05c5083e25e820e8d3b192c515435b86b6132a1bec50b0d390a0e1be828286b71a8c1ad433385560ccc1874ac19c3608e24e2c04d014d0f1622781630789245e33d82ab1509244e1bb83dc91f316e42d089c49147005445148f3802a227a3c5c6510f1523be01885c091c703144714629889200d20d8c1b1018d187e32c848a8c3b18a430e861f0b9a15ec26f462989a2201c72c862891c7089c01985c091b30e042b548cf834a037c0b348c58ab22312466c1f90b19231632b8588917b12842558ac0917300d41598831889619123b7c43b0f4a1dbc22b480d96a22dac5798b3f0762146c703478d9cb21e32403c67311c51fa62ec84e48f5719243d547e583a2099c11347d3894a129c24c8acc8f6f06740e047ab8ce6174c2ab88e28f17128446544038a06100a02ec05d16f91e1e0cc878683d709640f5435b8ba60d6a3b6c0d312251a960ca86a48e8f098c3a7473b83462e2239cc5db0f6d1b3612a86cc8d8f107c36346af84ae1aba356c05f0d590c9e32c83268d23174c5bd42fb85f61a4231cc26f168d164e28587d2858301f433c808117ea393c5f9807f17d23e5c5f282c117f618e431885928e6f19e433d816b00623ab42e081a7008d0b3634782cc8e63178c418470181f222ea367c67710dd1b262be835c8c5318a426f469d82be0f1432183128b2715f42c989188c2311fc3cc454b839207e2298c6510f563822292c26103fd148e0e481fc883719042c74411854a0c3a1dbc365076d0d763c5869c84ff071413f435b87122dea15ec50d08d504be2d4812e847b198432f816c844b197c2ac8588826b04bc57085b5133904be2db85b31391043e752810e81df158401a40ed86260d12075c68d05f219a2013c26103f5005e03e80d503223ad200ac027002e00541e8806300c20f3464c40c182161b8474f80ee813f13cc21d845681371d1c29f406b8a861324298402586a60d0a00bc017002b04ec00a4017804e0f440358017004e11dc00a80e9004a15245ed4025885e009446784ab05f22362012c06700c612345f08519122e22f425284a911f1005e00a82f500d6009c00b842f07ea018406880c3018207040b7802518f200fc04d847101d61b84797809f013208a4065829319ad03ae0308065197e030c060876d021a1cc4674409b80c2009c060806b002e07040128c7902de026c29a8d02813701ac01f80d1004e03ac076405786a214fc2fb8742804b01841808135079233ca00bc0d10182018401180170a7215245ba8d030332109423d80ed0dd206ec29287e90a4613240b38cad02e2135463c8cff0816029a00ac02700c2005409788f2802b01ac0308063025e323c0688065196a06ac013813518e600fc15e83f5080a103c66f8369044a10d400a86e106b60664671861717a233442bb8205102100560328061196a030c02b80251e5e00546638221045208f404d80cb19a10d6e097806100d6018c647802701a20304085847108ee11ec6708b8919c5089603580e900c6018411242bd80d603a40318061085e08962a8813e826b1044209842f08621a4c406868a825f0f4401340ed8332))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9427f8b08944302245104a9f835e0c3a54dc13b1ecd230633c82ad118121d643a8a9b0ab60e5c2b54a9b8112170471180f581ea05740c6487587ba156c43a4a998b7216844e748c1888e2302288c5170a2210ba53dc2a51ecd297e2dc89bc94a703141494a4b862a2792506ce93141a08b415f4a2b854a0ae2511c20d1c3928861b88034943b03440854a0b84d2089a36ac033005e3a9c305c60b008d055e04186d502ae280e28a810508da110c4ffc4451357228c711488793561eb444347d386361f4a44fcce11bc6080c6e0415783c6055c0f2889e931b18fc1e0489f885602a23bfc11b0e7a23ac319c26d03f5055e0ab898d0daa2e1c041804d0c66388c3cb80f502ba113c3bf82b88c67005444f4157809a263436a8b87010617944518e230f2e03d415c856b0c7e18cc1dc889f02ae1dfe09380e682af164c0a080df02ae14cc24a84c7071616e43bf47b58f6a289a4dbca8f0646295a4d5c2a3118126362f286d50ab615aa4c3c701067924b622580e68eff14bc3bf48d9862e0c6c52f48cb9c461e5c46548d58cbe0ab432248cb81ea0ae244fcae7134e168c579488f807601ba420cae70b46269a41bc987131a0c8c4c9480d949629ea3dacb6f041a2a3a36ac1e30da91eb633088308f5303d401a4797854e0aa401a42ad855a1e5a36ac04f0da91e5e15780348717270c4db89d9071626f210bc25b042d1e2e27c84fb15f903de28a8e0d006a03dc23546918a2221022c9c6910b26223a3bfc80d16b51cf63308e728dbf25d4263469195e62cc42528b5a8b2712a42538ada8aeb0c54184456181b60374322452d834614d226dc1a10681132e2658db5040e3342265c205041232d2251c4090d150d6e2d685af0b4e268a14fc1bb013d08862e984ff06b5061626d84d0813f027c0c28b53030a027c5b082a509460a94296829f1cca027c0c2822112590a7e14f8e650a590a7e265809f030a19cc50e85d70e02158452786530c8e232c2538b28844319ec0af8447053e0884189866103ad1586553831b143914b604f8185113e14b42788b448a5b227c2658673013e061435581410a5a15d42b08b388aeb175c50e45618c8e1e2a296c8d907162a6418d8a0a89972a7c04fc2a5013d12ae32e864501df157c07744938ac200d21f1c15f061d027e1f1809f0b5e270a237c39508d9116601981e687c7027c25542a189f226aa14fc15f0b2614b4522409f813e0a7c355814105420e2c73285af136d0e2e25087ac85430a7c355815f0b5e26f214fc10505720bd473586ab02be2f6c54a81410c920a7c5a58aab144213c418d84d11cb20fbc7328b3c853f39ac355815f053e13c45a8429f9cd60414355815f02820a7c2ab8bdb152a14543248e6507160a8424b846f070215943cb85751cb2133c1f7831b15350e2e4bc85b113e50a86732864915662cfc18d89fe853f39ac355815f16a1027e2518691030a2b145158a4b0e02129c5098647013e288c5568a5311aa2de204fc4a71426191c2e9809f099616b439e409f8d5605042ab84a71426191c0b78af70876280c18d8837107627743298e0f0f521ee43bf87710f6a1e9422c809f053e0a841f1838b09261b7a56cc34304e209b42c64ac58e02057c551c30f03422912348c691153f39ac0c28b648d2339ac5ad82a5094639ac3488a958bc2174c51046919cd6289c7358a9516de2bd427c864915660c6c26785750d220e1c5794a959cd62cc21adc6490ce60d6a53dcb471649292e27c84f1164128461598220940f145c4bf49f98d1a1ebe32d87ae935313e44ae40fb81f6130c235497f8bce0eb23cec6550f3924b627c84f116391b9626785570dc9236654f831b142122f6074849708b122ce299848e83a709bc0e9489f82be1aaa0c2c18502be0a9435547ad8ca21eb23c6c27709ca389432a83210f1a08d2443c4491c4520e62da897e8f8f0c843c6c20b0f79193e14089e68abb1cfc7c144ab9cd62d6a251c2f51ecd0616251818515da16e44e944a3830a39ac5b741858956061425182a5137a19ec2da864f169d128e0c28e6b16a1061673584ab0aba128c0c247758b7226ca251cbc90d2a0e0c25185b313ad17ce224864489472f2434a85b90707269c2da8af0830b39ac255855d0f1a06145848adb164a0f7c1c184a9013e128c2f981410f7e0ccc3b7ce0f14990616580878d14f639ac255855d054a19ec0c2864f0ede1dd44d985b5165d1dbe2dc89a8830b0a9433d8ac9157e269c25385b515e21a542f2868b0d5606140a082b9158a0ba43bf873d8f8e29022aec78d16b62bcc4968b310ede13c43ba855d1629193e34a85e50d161aac0c2873c8957193c25588b315b5193e32784ab0f1a22cc564464f8956193c4598aec8c9f39ac2558bc90d32284c32788b315ad193e32785d710721572327c4f9054a0794443889f094e193c459c0150abb0a942f586ab02b60794443855d0ad60e5c711464f8c962bfc2658b0f0f520e043278b8715cd227e27c85eb15662bcc513892d094a2362255c78d09562c9425588bd1cd62d6c50c8aa50636227a255c78d14f639ac50988b3140e2cc45048ac9152e191c2558b790e02290a459c64b0f1a29ec7358a13116627e45a88aa315ae28542558b790e02292a459c78d1cd60a940f286ab162617940a08a7b110e284c5808ad9094a2be454a8a011166) (q (ReplayFast.packedGroup 6 0x2f40148085032a04840a987070eb20ed41e48ca709aa33d20cac369083e15b405f80bd010e00ac04284710cba0eec3ab8e9702a603b43208b7a829f200c02f856d029e132402f856d100602fc05e802d005200640438085074e0ea40ca87571d2e054c07681210c8618dc245419586d2107c2b680bf017a00a41dd847102420b4c16c858d0c0a10ac2e78ce282a70aec16c827f193a1354660414f86d2107c05e802d005200641f2875f1e2a3c2c1dd83b508e20f3409083a905760b642fa827f197e130c474408f8ada200c0448083005a00640428c8b18de326c64b84d5084a06541b4808f07ca1d7c3b08f150de20eec1da871308e60f2463e8c99192611941d4408f8112325c0418c6f005a00640a9405f9006017c044808300f200b400c8087010a24c45fa831117ee199c3c9814f191631bc6468c9b192e13542128369011e0f940a9c3f507ee0e9c649408f84aa135418187630ec2027438886f10dae1a940a9808f001e1b32120c0bd0a6612e429b414f97ea23341888bf70ada020c0438085048231ec6578ccf060612d43a88ebf029e05c415b8c88896b02246808369083e00b400c83bb076a11dc1e4888d19ea130c1d442418ada02240168019010e0214212847b09d632ac666830304820eec1b28cf1075212d446f4241810a022465580830ea23afc120814e89d715b404180850d5a1d4475f84eb0a7a31c418180d50d4913ae356875509d611ec2128197010e02147d88c9e8a7b15b43568f15084a065c02f80bf00f2021412a8aad1e32032c650853d0efa16325fbc56d011202146738ca50cce32445568cea8623021c042831103a9199e32b8bf70d1e150c3334bf7811200b430580bd010a04dc2998509085d2ab60c880d508f62ab435648cd8cae02fc01586690d1a18144664bf58cae02fc0418019010e00ac17882ed0cd21a143468299048e079a5f4cbe317d12fce00c8bbf02d12fc634282468ddb021c04286ec835b1ab40d686a497df03543c38cce964320cc48e820d10cd21464638909011200b400c88b107560e241ef8cf09007200c428893091cb02fc05e8087010a0b440764851810a32a40438ccb011233dc16580bf017a195c17c88e49007246c5f788510b3616644014851964202fc015880f03f632ec0f482ed10a12fbe484859b10392fae016801911620eac1ef85f511d12c860428ca9010e332c0448cf7059602fc05e8beb11cb19a4343868f0d1a181409b83c319fa2c842e288e497d702fc015865b0c0e080467e857319752f962f5856a875b17a41d6479d806a058c5f245e1863e13f426945658bc208ec3ce856497d32efc0ec4bdf81a206640854bdb89c638fa1b6c36d15ed01b635c806c97af104c3ca4bd3832e2872562c6010c3514960218ac483ff07fc292861a979319dc18a8e24975711fc1a44235862e08d216ac2d503f12e0e0f1829a96c7144c1cd846890eb21d401a4a9f83522a7a5a7c67917a52d363058371008d1f5621f87d489b310f426c4b4b8a2a11b25a3c08704d6031a0f8c25903e11b2621386c88d6f382c19186b69687192c28084d2968316c45b144bb8976031a59ec20900e92cee1018a8a812f00e404b4b3981aa042a59bc0d502a12c8667d84d519ed2c7e23b84ac963b00e40374a378ca6194451b4307853a0c1a144c07f00fa348a125c24b051107460e8826703f12c6e15182e900a20ae2478c00d00260daa0ffc26f03fd1ace35988f096331e5c01a80f105711dfe1768a5a8abf157c1de858e81ef0bac15180f70efd142e33c850b07592c5e1748e7096270a7427e831902f20c8c37a8f3b060d2c3e33c8e5c96130154510477f85d61dfa372c6490dc92c1e03484ca9603086c04f422b833a08aa57fc1a11d612bf60cc847514392bee212890095f3021c13380c695ef107c1b483b28db700ec36d435986b21a2a37dc1990df52b161b283c708aa0e32038c0cd00e12ab63aa8e450215258e2f486950522186a0bbc31d02ed03ee28a80fa92b7258c4ad473989f61ce20abc50502ad28ce2838a329557196c70941b380b606ca158c2b106192a6e0408baa8d53016c3544a8b8e061afc036800303dd295603e8b82941b0a0471249b780a60e92479c12105520ae2465c4c10579224e04180890839047608e82e2911b381c1e88d0290eb0ab43d648318c6a18dc073480d8ab60e642b547c189e62c3a2c1c5830c891efe0d783408c9b197c2c7401583c6005231dc9b7156517de1f880468be719842f9451183ca232a07bc1c90e79037e1518a84802b037c24b85110bca17dc082886b08d618ec34880f711e6005444984a1111917de0dd859301bd08d6106823482af14a452a40df81be10ac2f280df0372055c348867907e2011c59d8ef704870b14506824281bf228c07b80de888b19dc3398a8a81ef1444082875d088a110c1d081df119604ec07b4445888611b42228e2288870e64221846c81bf06e406f8ab316622d6c4ec864b09f2289c13b831b013e2bd45b78a8f0bae3894191870114ad0e2e32e8830831b0214043831281eb03d459184fb15f503d627c84ff160d037e0dc851102ae17940f288a310ea03e43ae818d085e0504716841d072e159c3cb8e23153603d407280df060220347158e310c8a0e2c32686650f7e1f042fb867d0a7e2a947c18a1890eb179443a478b8f16) (ReplayFast.packedGroup 6 0x16d44834137973e005a090c4b702022f8200bc931002e00b41dc8017005a195c72084bd05f219b202fc6790a0a1a2a015c6370c821622010c5dd16ed00660418087069d005e02f8017026e008400c865b017e020c043877f05da0a645f8866880332084010865b026e02fc00c802b05261dfc1768b0703ce07ec302822481db1bb43ff402185f2008405e80bf097604dc0448029010a050c0a286690cb203b409085370c0e20841038dc31ade36fc6c38dbd1b8a15c45564145817e1a3414c8b071041050e32b8a5b031904de1788152802f02fc05e8021010e021409b8145037a005c434809f052a0c4c5df84bb020e0c4200bc145103a005c5df876b1249005e01580bf029e07ec02f881d040e247c0a28017026e06f447d82090032021c41a85d7041a0c5c1748b1702d2305c0828225118e13e40a1414f80be2074103891f028a005c043814f177e20d410682e91b59053e40e8311124a197c2d58bc11211005e17e8059017e02f401080890106021c04284bb03aa0bd46df8d2d1b0e36f46d68d6f019200e420f83690426084400b4145903a247c02f820700b202fc05e80210112020c03c8087010a22040a284bb10ae1bb443481d506760c8c6d78d891a5e37246b88dc70426084406480390322035420f8670828b1c0409b408f817e02f40474137829e1fcc40e891f00be082410380bf010e00ac09b81fb03f209041128145030620d410682e9172237320c1c0bf177e18120a2c1e3017e021c0428293106a08346e68d93056e213a0a1c5f10cee247c0a1860f1249050e33b8bbf144620d209bc2fd0fe6017c02c80bf017a020c03c8085026e06540c1841f06d20afc1088213028a215c17a833b11020c8c6978d89019200e40a142bf8106021c0428d831a5205c415b8d4e8307022404180851a66060c6c74195810602146988d8d02e22e620a2c5bf00be04dc041808507a205146958d2117420c0c0a48d2f11d20d4c2fa8881118e14045e4414586d2107c2e28213041a084402c8079010a032401c81431b2236141648089010a0fd45bf8beb0ace19347d141438286051475a413780b202240418079010e02146df8d2d1b0e36f46d680c90072050c0a2841f06d208441098eb480bf02fc043802b00be04dc0ca81fb064e0a544fc891f122a21a40f18835041a181c15f4327832a04dc188865b1c2610d216ac7db10dd0afe15f85730ae236c215fcdd90aee36ca14ac087010a1cb20cac13700be02fc1128195052a017c09b8225032a09d416a80bf010e02142f28b870c260e04193829305e20ccc17482a3123e20d443482b90bae083411a80e9057e1c543458a170ee613bc22e843708b6231a0cac2d5032a078c04389f90dda247c40e8869106a0834662827711020ba466342d5817e18143938b86852b078c14a4137826e0b54193c1e300bd0c462cf892485ab02fc14981538dda1c2209bc1370dda02fc05e87090675053e3768868826f017c09b814f10b6054c169c1e31079054e1918923010e08346e782771041053e5f1886e826f2214041808717c607642f68246820f18dc20d40ed8112021431a83270a0a0f0202fc05f003238b2047c6ed0681017e047805f01da240c48a89f9122216ac40a40ed811e24342cd8595103a196c3bf8928811f017c40180ed017e181c05f802b0402022465e8087011e330c2b8890e81db15dc48d408f99661714661405f817e02f4043808500be023c31b865f01d9023e09b8153011e041c02f856d100602fc05e8089010e02140a782d30b1218fc320849501da0aec16a83111a0211ec46b88090b562342188c085062217146828aad19610c46043808517de327a16ac817120a16ac48e42d3829e06520c6c0bf178d053e02f80bf017a021c042814f0c8203b43bf8930829f017c05f802b0b1e0b542c7805f11ca296c498413780be02fc05e8089010a04dc1c786350c7e190c2c4858f031a18145f98340826f017c169814f0bea19e405e8089010a04dc29a84e10a12197421980bf017a021c04283110c8203b40c6834105e22efc48488c71162247c4348835071208346644311817e00ac2c782d50c890b4e04480850a0a0f0431a863f0c8616242c788e5032a1a4c3348241921220742d888a0832b02fc302414f8bea00b400c83a8811f15b44018089010600b400c808f029e31bc64b8153099217d40ca83a9192506561b4841f07920fdc56983b482a7053c05e85330a6e090432e81530a86242418882d282a710fc2598490829f017c05e802d0032053c242848102a614cc120890911d2065418882d3074e11a2188c42b124a16a445042d3918e2424401802d00320eac458838911420f3467941958a1e1434428891e82a7022404281570f3610ba0a7c0bd011200a404281210a6a14dc16c8505131a1932047c05f0112021c042808f193e33346468ccf09aa054a047c08f00be02f4014814f032a2b640908e5b1261065604482d319bd053e02f8153100602fc05e8029029e0f7c0ca81210cbe0b4c16c858d0c0a296c48f4195832a054e05f80bd011200a4043808502a62b6407681211cb6190c1c788e882a702fc04480850cbe0b4c16c858d0c9a181431f838f14b623a20a7c80306d2107c02f856d017a00a40a7815307ca1d7c78a8f0b07760ed423883c902420aec16c827f1971054e1b4841f0ada))) (q (q (ReplayFast.packedGroup 6 0x65c03f805b002600c437880b90176342c11883b904de00c4100c2971c8107b6100816d057611c41bf40bb8de602ec38886ef1e16071416186cd03da09dc195424187ae346a030c003040e01846364231804600a400180c6835b393c68c40e18b02161c32240138482092401781f90482004c68f825d0461004e1208249005e03841138d0d04aa004c68940e18052092401182410062006c0178b9b17ba03840fd857f0b05038601882fd04820924067800301c2113c072844b1a0e17046848d190c0e15b42c28d17035a14dc68e42418046342c00182408533096c23d857d05310b4e21384231a2e346404486a680e3080c03842c980060092109ce35086900163838ec10eb21ae41da800500e5043e161810f03e107ae74b827e8007069c1648d0b040e067c0ce81a11a0e342468982c3042607ac3738e4500063a5c35f82d30ada07c2174c3150d6d0b5e0eb822685ab03340d342d380e60f541e88d151c5e345a109c19f033a084c68342318462344a168c4270852108c68b8d1d17563462006c00d1a1a0eec2b68b928593031445d854a831f0aec0fc406d86d61a7c001806c801f019c00b80c7166609b41318d0d1a16343c03f81c5001e03340c78a2c858f019416b864506ea03847068450857f0f540f9c3b906de3452007c0170ae611e468f400b8ada099c68682611a1e09bc68f805b04922e34276860d0bfd00260cb805b0586002478c8f411e16003c0f940098012002c38642b780fe07140ea8a2c853b092413082631a16344c0e282c3053307cc752837e852f347c21384290846345c68e8d1908fe346c23f89131c9e2f8429484350696164a10bc423042d004e7768d1080230044009810b1d4a07ba14ac7550eae391474b810b001e07ba030c061018d094e03f82551e31049e0938d10848309341298d0f14e2343211ccea100e908d61ba8a8884630b44688421388fa3422108c07f0a8d075610181a6837b1014588418f8ae608145ea87070a4e06f42e2818f1a3106f63068573049a17e20c7c18f00ce15cc1028b331a1a2f5476086b91226101468a8783034f3bdc636419580ce005c3c486011c7106362a4853483070b1c683417d8afa0d9421383ba82a72aa4543832314a1053e5278aa706462a0a0a2c9eb13ba0c8c4f24143855a23aa08cc119027d047e08f8661091d04de12b85fc80af0c7427e805681f30c4c0d3830c81db153421740bd948629b41918a96812729cc52483231539021e18d831d127d020e01983a8802f005c376886e802f021c00b8083100216e44384083817a005c04180930c8e20842dc82770422248c18b86750bae288a05ec2d301f1021e0418017177e021c3fc85b91051021e0418bbf0dda076438082ef0126021c04280bd102e1f5c5d787fe817b1bb400b85b91136217c00b85b9041a020c5df86ed03b21c041778093010e02146ca81490fc1020e00b8137002e050c0418195002d020e0f18ba30106024c00b85b3017a0514076814f0dda217a0a7c0170b66024c33a8647062e083426884cf1e76158c11782350c1a172c3158309029206e43f040ed8126020c00b85b3028a078c05e85b5174619d4323887104fa0c6c26780ed045e08d20a2c4f3111502f600b85b31051020e0de8093099202fc05e8089010a1bb40f18101052a0a6414b833b03aa051415b814f02a6020c50088230fb20f7c19181491b4d054e1208826829f14543ae4145802e050e48e85b5102d020e0448087041a020c457885507be0c8c6eb4093812617d440580930bea005c2dc88908127024c0f180f9802e20842d7890c8127050c00b818d0dda1b3c0a280f90462024a07cc64701f21c040dd82e91096053c41688f516f221da049c83d0fee024c109818d028a1bb436780170c8e133c11788b7012a0b5411c4143831a051437680930d9e005c0a982950e0203a41098231037e050c109864709ae170c3fb817d116d050e323882b105e129c04d4093831a005c0c186ed002e191c05f80bd0286078c15f829705320cec0ea829d0b6a205c07688010ff2020e1068089010601e4043808504fa024c2de8dce812708346e88d931aea34d46e783db03220354049832506461aa214ec8c3115e21fc4338855123a20cc27f8315053a0c8c5ca4299817e078c14b86ed0106021c1758701053222bc3f88b211066025469b429985d6005c04385b51002205c14c827d01da08346e642bf8286078c4fe86ed0d9e005c0a982950e0203a416482bf04620bc446185b510090bc63238439093a1f4428084ff0fc508c637682310fba0c5c3ec42c9854619e42238a1701ed0afe00b88d70b6a20220c6c2bf0592063215fc2bf002d0b2628482f0857f0b2415f42f1810a02241e0863f0c6a1c8c00b80bf005a39043028589114a16842d9891085d3020c0428a8c859314242158844857f22442dc880a856f005c37688670b6a1ffa14cc1e30ff106f62f581bc852b2c5c0a942418fbe21ec43b887310ba08340448083010e021404a8d391a460f7c0a4886284631bb418e831f0632217434b88248427084c280850309fa229c21588be84271f9c27f84f90fc610ac3f5421189ea13c4444842b112906f6289839b1125065644e85b91031063600b818391ce16d4405414f829e22ac27888a8829f13d427d88e0828b08c43988a008287005c09bc137101e) (ReplayFast.packedGroup 6 0x3434002826300fe2f546898f0b1d821ae403a8ef718da0f541eb8d151a361844168805d1a3901a600b80030add018601280271a3e005c77b8c6d0006096c53880c71a1a00145ea8ec10d72018468b84270051018677b8c6d057e3bdc03a8c6c80530f441ae4027802e02e2012cb8f1a15008e68381970305004600b800300d200143538d171a0e004423b80139a3604ec68840119a0e005c0018069000a1a9c68b83d1016602bc05880c700ca342c030857700220a541da400598da0b5468780b304ca098412f8d1f1a1634342b9820717aa004c68b83d10009004e63681271a0e0b5468782611a16098c68982c3040e099468f857304be34345ea8ec10d721c0c72280af021e0424238800100e60f543cc8d14801b000c0328af91a1a1ae434d8017018e15bc1378d0f1a3e183421181368017009468b80271a12002c212841f1a3a34642718e2a8017008c0148003018e02740068d0b004a345c0938d07002602ec00580e31a3e15f40048d1304c609a46878d0d03aa2f543838759170a05f468c8e271a29002e04e800d1a16002c68e80251a2e049c68380cf015e0b54687816d04ca097c0888d1f1a1a1b9c2be81ea81c702740068d0b024e341c00980cf04e209ac6898d0d032e0b0c4f040bb813a0034685800b1a3a009c68481271a0e004c06784e31a32020405d80e31a3e09c46898197028d038e05d80271a12002c68e84e31a32132404e800d1a16009468b81271a0e004c2be800907d2344c2e282691a1902ee04e800b1a3a049c68380cf015e0b54687816d04ca097c0888d1f1a1a1b8455080ba813b009468b81271a0e11dc68d847100161cec68e400d801a002c68e82671a1a09bc68f807f0026098468782d5024e341c02d826d1a26065c36b809d0176033c00181c70e4102ee0138d09004a345c26484e30d8e3462006c00b1a3a008c0148788801702ec685800b04da08c2005cd13004a345c06781271a0e002c37d86e90eb23bac05d8d0b033211ec02d801301c63d04129800c81c70b5468782610461002e05d8d0b01ca343c16a82bb024e341c0cc802f03fa002c0fc40bb81c6343c0128d170176347c2be8231004a345c0938d07019e097c1318d0d1a260b0c0c786fa8177038c05d8d0e81c7038c0d3406b8afa075403540e385aa049c6838199004a345c23d80271a12004c018802f040601ac2be8d1f01c601fc0408d0d1a3209ac11381630b81038e0938d07002606640128d1708f6033c390406b8f3e23c41dd402780d6009c687406b80d6347c05dc023005202e600184cc804f08c416a806b1a3e009c6858127028220c46838191004a345c00980cf000609c41358d131a1a0b0c18180bb01c6055421284c91a3a14dc299844b1e9501ae0138d0b024e341c0c880251a2e004c2be8427046201ac68782d51dee02e463682c303a2344a035c231004a345c0138d0b0afa049c6838191019e000c12f82631a1a344c0e2829d06060b0c14c847108ee1abc68e8d1b0dfe3afc0358154817300940ca8d16804f00bc05c81b305aa009c68741b3817206cc017831101c506ce0128d17004600a400184271762347a0cac42701c7049c683807d0322033c00986a8817305040128127004600a40018bb1106200ac2c4863f01cd009677b8c6d032a15b407182bb024e341c0098031004600a405c8d0b0586344c6888025015e06640c88d1d1a120d5453b87471a1a343c0e2820303de3b0435c80751c8211fc1204025824e341c07180b91a1634441618d131dee31b40f681950ada0aec009800303a206cc0128d0e8367049c6838ef718da06542b68013019e00c416a8203151639140d941d184c609a46878d0d05aa080c10840b99dee31b40f6819501c60aec0938d0700b600bc2c283f303a207e468f8d0f1a1a09b430682d50412344c0cb80b9171a0c8c770824a83db07ec0f68d1283f7065407181271a0e00c41618d0b0b0a08020f6c1950062008c0148003018e09c410041b78ade342a0d9c10b035b11c4720416d824e341c0118029000605b20cac031077105b638d8d130ade0b0c68540e38036038c7168c6c81c705b468780311c82112c23883b9024e341c067819508fe34740cc81111c8a0b542b681271a0e004c5cd8b3b1a1603842c280e31a3e34242148a54832b05b468782d50062390468d81951c8a1afc1eb8b3c832b049c68380cf08e204320b6c1271a0e033c018816d04c2098c12f8d0b1a26343472083b908e215b413c818f9d4a09fa0b6c02900061a9a05cc07f024e341c00980cf005e000c0cb80b91a1e0654685826101ca1aa41698d1f0b0a07ea072c261005e063a05cc0b91a1203940718031005e2e6c0ca8d0b01c205b42388311024e341c0cb8013019e06dc13c4195824e341c0cb8013019e00c416181950e6a0cc20caceeb1e160444375827e8173049c6838197019e09540aa84c9035a033c0938d07032e09540aa801300fe132405c8d0b058606cc68e81c500b600c40ca816d08e23d041bf83e1043106562b68217032a347a05cc07f0026049c683819700b6050417880b91c8a2e342768031005e07b468f83250ada393c68c860d0b8a17ea192c1271a0e065c00980cf006200bc0b684711e820c4615d81fc83db09bc2c281ec85e3049c018802f05e218e42c282af125a05b2178cd1f084606b212ac1271a0e)) (q (ReplayFast.packedGroup 6 0x4bc5778b4113a904be09781350b562692120c277156108ee13b8281144908e6324864b164d03fe32880fe84633834236422d8be621d2113c407094508661518fc2842f11540218390842319e43228201889e113401a41fd93aa25e413e899083f710643ca41f38cee2a3a073c44f01cd07c623a8136816b002405a41ef8a362b3a0f6c447091d07ae5158e71067905de0bb84fd1025050e54a8a1b0bae2d7a08fc52b023d02fe05f82ad0cc23b1c0a141d789fa1b420eac323060d07464af84fd1649052e01f80cb0295073e31b863d0c860b5a04dc09b078103fe3298a4881e703cc07f8034800f145400341c789ea13620e2c4fd0f6106de2f78b0e8367144c23741a99d7a090a0d3c0c9163906961318afe832f19742af419588e62bea0c7c5070f91060e03d828882fb069474541738cea18720b6c4fb0f9505ae29c89a882cb16b447c415786de0de423641558e26206c3b6414780a2073a09bc1911671025e1168096824f39441bb8e4102ae10ba088c19b172d00460808010821f17a43ad41098bde2dd2083c4d11e760c1a072c657118a2f04071c26f0a95037e32587d081bb0c7450640238d2a008a061c65d092102ee1758b1901fa39c205cc31f012a140c70d823a81670a8c44340b195e6029656d84a1159d02762d485a715e5026e0b2816b03520efa048c7510d760ecc059806e80eb0c8c549407181a61b6a036c42116e501ae06e862880cf0a8c06f849280cb03640b3404b8096029a003c00700ca130c25b8b3e80cb001c289806509862c52032c065000e141c28684ef092e019c2618bd916a1019e2618b5a80cb001c2618b6e800f001c2308aed0b6616b42d08b6d16c22e1c5b34007800e144c032868908c22afc2d680671615019628383df14be2b5a003c50d00ca001c56d850700ca001c24b8ad7096e14c45674069934e16bc5714007800e144c23080690b5a2c2a034c5130d12019e2d0856b0ab22c32003c6470a0e284c23184ef092e175403380070b5a2d1404d8507063e078c50a40678baa1434277806707fa0ffc1c2809516a6078c50c40678c8e1da42bc87bb099e0c745528b170edd001e2838a1308c213bc34484970b72001c2d685550ad6272a003c5a10b661754323800700ce0ffa003c5d5012a024404d807b063205cc29f84dd0f1e147c28e87a10b92173412b85ff0f4e149c79086d7000e3e12033c5790f2214fa032c9690a1a144c4ac850712ca0f7c4b384ef092e1c9425b896080c71e5c305864480c3179c3498e1680bb174c372405985460bac430403d85460bac39e4037859e07d47768b4d0f5a08d2014c501129d009e3428360804b18d432182e080470a441b040138bd217bc2184011896e21aa007c31f0bc602542818ac0801b1ff444c8b2280171a1c34280a508390026138874e800b102c05540038a8a2f6a000c0110002345c0338005001a342c1268ef718da080c16a80590006002400b80c704d6343403f800b1e32084435e856d0f0607ca005c0090002345c0338003002e031c138800a8013002468c8d1f0002345c0088005001a342c1268ef718da080c16a8059000618342b9800f1536002e6898003032e066c6838d1d09120632004c0011a2e28bc2b6800d0006000468b80671dde001413a801304e6344c1bb80890022342c12682d500162e6c1a48e4908e20024683848703ae00d401b80131a26000468b83490022001416a800d1a16093423880091a0e122468e819b1dee31b41018059103e39fa009c0011a2e0ddc00880671dee31b4002800d1a16080c16a8003166634347208a2f0ada06f45ea82b71a2a3b0401e86b900e20f4c68d84831756341c0cc8d1c8023000468b80110026347c2118a2f1a31004e0008d170022347c2118d19052e0d22008c0111a3a00140068d0b049a0b5477b8c6d0406049c0118d130002345c03380170e3d0046002800d1a16093416a8ef718da080c09380231a26000468b8067000610a42108d1f0f0a3462000c011016e049c00040119dee31b4002800d1a16080c126857705aa0d741e7801280030ebc002800d1a16093477b8c6d04060b540018d071a2200442b680251a3e005c1e88029084a34742a480270002344c38f853502762f9c47e400184060b0c0f887031d82391435c8279000201c2013c4770276346a012cef718da00140068d0b1a0e093410182d500061b24213806b079e11c423d8d1b17123472008c005001a342c1268ef718da080c16a80590022347c2be8427123201b2008c005001a342c77b8c6d04060b54001857707a20044686823917a9004644b8b46801b0014008826f1a3e183477b8c6d041209b41338d0d0492019416a800b039200345848d1507aa1e0c36080251dc20a1c10687bd1311009677b8c6d041206f468a83d5134100360e480051dee31b4104801104ce34341378d1f017e01940058d190b8a00343c18d1500aa00d41b78d1707a22682008c0650006005c06340059a1e00142b68025000a005c00185730aee347c68b82650d4d001677b8c6d000a0194685820710220014033806500c6041c00880270cbe0b8c1a9806700ca1d142c640279a22001400880c30591004677b8c6d00ca342c10380630022344c12c8022800b005c77b8c6d0006001410381b6800b009c68f80171dee31b4001806100d2342c2c68a71018e) (ReplayFast.packedGroup 6 0x77414889630c022f5c2a58247032e3e941428294801f01a45c38023001e19ec32e80550ab2005c0ef802b03530dd414a400f80d2197434a8b8700aa0e0433180150bca008c00781a9005610ac30c83a5169a39dc0cb41a9802e01a4222865d170e01541c08663002a156401181df005608444ad89d30ca606a4100853b0bae25ea100c319062e24ca0d4c96f126e262c2eb831f0f81003e2228647130a25b44be89350bae0c5c10687c1001e260c58789808057005c01583bd050105ae0da8266823f05ac4ae84f3141d044e1cb8be4818715645e0836f17a102ce27d84f1156a16cc581403787362f92014c201077d008e15b80370046047c061402380d2197c1518037002e0bac0ef81e500461a0450b828f06f208945e28bc0804701a42ac856b0702197c0ef82a3002e0794108870103c6008c05981130b6616d40148255132e25c449c899b05e2177418f8b6a822700dc08985b915e102ce2ac801700b200f405981f70cf606fc26d411380d215642b583810cbe077c151801703ca084438081e3006e25dc49d89bb134626bc280831f0cea10ec08989d10d39044e2d984a9135d008e01180370226047e2da85a316d1044e01180370187275c2ce89ce80cf26fc27c89ae804701a401b8559002e10b45f28397004500de03481e3006d018e07988ca806f00dc215866300d200540558067017e179440680170cbe2e1c2ac80550e4e044c06380c31c822f4411281f50c2a099417d81a900c5030e21f84b3023d019e03380ad83c601a2033c66300d2005401b80bf002e2e1c02a80c300620e5c1b98371015a019c77b80478606011a061c5590856030a0d7c93d063a264a08dc11706720b72089c65f0c0207dc2c540c38e2e0ca201bc037017d008e0ef80ba8013258c0048022817f2a6442040378cc601a400a85e5170e00dc05f80550ab2197c00b80c3101a2f4413f81f505f600d413280f30e6e044a061c05505dd02fe0348b8700aa0e5c00b865f0ab200dc5e881f5006a09fc331839b0936131c77b83010ac2084416382eb027d00de32f80690ab22e1c02a85e5002e046c05f880d087e12dc3ea828904fe22cc0d78036817f046c3318069049e02fc5c380550bca0e944698197077a245c0fb80c30dbe1efc02c424f802e2e1c2ac8055072e09fc01b84050e4e104c18180b2806f046c32f8861006e0b9a05fcb8700aa156432f856d0bca0aec00b80bf05860c944068bd104fe07d477b830f05f600d429788ad169a0bfc067832f1c820b641658787049d0c961618b8700aa1794177c01711a63954263849b1dee0c0403342c3970e01542ac865f002e0e6c1cb84c709362f440fa8ef7006a0c042b08b16817f10bc5c38055072e005c13f82ef0236218405f83350649096633d806083cf00cc00f81e682cb059412c816505862672192c017018d026e2208507013603641e043118c8a1a0c235430f8cf21104322430380ee06a217dc26505310aae155816106720c3a178c999093a265a034c0690b720bc217bc4f309f229d2178c5ad1395057634486870c3502e62f180b881cf0574073429d8402019a129c4490539073e0af82a5039e094c0d78a4485af078401a42d58cf21ca2168c6991c4100a601482d112990b4e571809d15e10b4628084f7158501d61678a31059e01d452c42cf94c60c8c52041c78af6071a164c4f5156d0ade17582b68587168c56e42bf8ef6137a15bc1011ce10ab6156850309fa2ada156c95109f6252a154c1e1054f076c01a425784ae296418d89de8423228c108420191460802116c8a3045902d645180b4800f228c00341479146051a079c8a301e502fe45180be8013228c00440bb914602ea01bc8a3006d01ae451806a81df228c077429d914612aa031c8a300c5019e4518066846b228c11a42999146235214bc8a30f390a5645188b88457228c115428f91462c620d8c8a303610a2e4518a208513228c460428791461442059c8a301650a06451879684ff228c156427991462f7213ac8a310f109ce4518b3284e3228c3a3426b91461c7a134c8a30e35099e451828e818f228c0634035914600d2132c8a31c19021e0438947063e279a131c69d0c4614ea130c5e7161d00a6279802884b739bc45e8b0484b316bc2cb899e84af0c5c18a89e684ab19cc576425383c2228c1be883f043a0802081c8a302061ea2126c5e70f99090e283898e84631a4c11b41d5815e01ba09ac49d0d66140409a41d3862a07520e7c2a507c506ce08282f7169504d624e8bcc804f04044214007804e094c72f82a90c8604d408082f5000e11b402a803508861d920d2c1a503662d742d88ae4836716942cd8ae0834b26944e485991399001e003824c804f094c72f82a90c8604d408082f51cc2078401a81b3004e055c28a81d3034a27140e78bbc83a70bd472f81e30c6e0bec011812e804f397c32182530202009c4b182a9026a078401a81b3119610b2013c02702020bd47388e5f1cc2074c0da834483a700ac0118602804f397c32181010552094c09a81e1006a06cc17a828b04e209ac1218027048e08c40dc87948057190431b863d0c86163c0e9802a84a7040417a8e711cc21c22126c1011cbe190c2358513119610ba125c0550ec9090e13280b4839f09a40e74135854e397a022c0451c5904be097835b026a2b7c2dc89c6825f)))) (q (q (ReplayFast.packedGroup 6 0x18ec30b8ef710921f94102426594d613e453f40b38166085207cc70101d902ce07c81e30166099413384f91385099e4d982658b56099427c8b2e84cb16ac5ac411f948613e452640f98d1a047c07c40b185ee02c208fc0ed09de0eb431e8a6081f303b408f82d501f1098e33d88e30d69095e2ee80210f8e3872129c64b09c909466168bc8848f086c123420982c604d2034c101041201a2127c68f1c2109362ac865717a2152c1378e41118908263218e6880030004037420799b2081c6dc4205840a08241038db6840b334c1028cb683eb196433641c38d1e3862012c0c70386068401240fd9b7a10946e140598012016401e81f703ea1efc07e83bd12e9092e3e78f87048d090e55e823b92aa27cc13b80b884732e4c319830c823b198408e4237965613e45aa4235938213e44d84225844a26b427989b8844b13c4150411d855e047210ec28307d907e658a8389166103e60fc80f91409085650c84f91411084633c829c8237087415841178236045c26d82dc8403031430341fd812a211a0bbc31d02ed073e37681ce835f13dc15f403784ba00da04dc08501120f0a014c28b0051024e0d78a2914660dc404d4075812601d41d8815280bf1a4c02f41ef83de07f20ebc31d03ad07be11d8aaf047607ba07ec0f101fa00d20fcc4fb09f227da0f7c27b13d107460e88949063229720eec6490dc505ce1ef817283a30c7418a894481db03b40e840f794fa13e4534402b805627a401580f683b3076418b831b14b907664f1831513d106ce6fe83d119d9065e2b985711b8d05ae5408aa50646293207bc31d128101a6261846b0d0e19aa015c31f06362522004cef7001100660ed81e100d100260df82f503560bd400c8009086900660cb801901ee00640cb8b1b085e10d4126802b081e2e1a015c1690079006621782f5086a09340b5802b0dda00640ec416b886a0a440d9816a82f701540bd41b58716094c01a40c181a203020cbc1b9000e065a0d9c6ed03b1059646d8164834b06942b985771bed06966de85711b89065e77b83f9034a0bd415c863701d606d40df84c7032d069617a83f90d2a06d40918009034a0d845c883f90d2a0bd41b082dd17d2099a0d2c3f905ea04c40da8777037e03c402881a5002e044409a842e834b00241ab849b06021a540d28169099606a600789d8834b2e1c11b840f085d00265df8008832f39c4479813e82f711641d4403995ae07bc56d4001807600e400041659be233841e58df282c3131421a415d950a03bc14c4159898e3702056c5170cf61bb430b80ad04ea212207cc4ff13f5019618980f900c904d607f89aa820b044c082412b91ee1ecc3f7411383662eec1cc8286820b041412581b2822305940d240978192025a081cbbb140503ce5dd80f281ff156c08940e78c8e08e202ec67300b9030e5f18296817f1a4c30f409b87ba026a05acb5709f22cb2059cb2909f22d4a058ca6509e2299a056c4110f7a056458080c6814b058405283c30c862a7a052c1610781021e0b18a1080ef2a9427c8a9680d3040c14082b880c7236452589ea806f10a4088402b816a0572007c0bf015a030c12a800f0cc6005c03182d301fe00dc0d4802b0a2a04140798443092e079414382b513562b2c03b812b01ce056c32984c10166095c29d402b801e030c331806305a600dc058800f0186018c0d4802b002e008c33182d300d2095407f8087146e14ec24b81010a1a0af422189fe80d31434008402b8352030c04380630cc6003c01182d3006e03fc12a8647055a135c2e185c700d2194c29d80a5092e030c011866300c60b4c2ac800f0cba10fc72b83a1005604041884069855a28f44ed8a3f128628d40348a3a816702cc1648ad081e71454082844313fe11aa058c0b10b6a03ca058cabb0a06254a034c095063e09540b6840307b20f7c1c08a390486110428383c101d205040bd40638186003c0118663002e01a42f28015170e00dc40683a1026a077c13281a9010e065c0318a370cc6005412a82ad016214ea0d7c09b145104d609a89ed0baa27ba09ac5d70bc62ae2079c9390a062652061c0c3026900de2ac80368187003c0d7806900461a4c28685e5101a2e1c00b81df0d16077407986311766030a0d7c069001e156401b842e8353001c007c00f0706003c09ac5b30b72275a07fc0ff15d2175c4f84077804601da07fc5d10bba27ba03bc839147d003e03481e3001e26cc2dc8ac8801f003c0348023032e01dc254849d159d01de034800f0cc6005403b80870b7206ba03bc02300d2003c0cb8b870702198c00a80ff0b7201da07fc0ff0cca1ee43b881350a0224f20cbc1df170e015400b85590cba00ac0cb833d169a19142258234826b04d43138456832f19ec5c380550ab219740d4413584c62f344b985d7136903b628084f912cd003e0768ac901da003c24e8acf004601a42f2869503be07745c38055002e065c17a828e801f01a40768b870702198c00a800f00ef2b3c09a8956801f008c03485e50d2a077c0ee8b870e4e01542ac80170cba003c0cb802b042226ac2e0844b0c8a094403b8205058903b63ba85b90952003c34a8069170e198c2f280230e4e077c0ee80c303f218c434a868b042a03b20fcc695098e0c04345840f01d907767c58ac503f1003e0348b8700aa198c00b80150bca1564011865d001e) (q (ReplayFast.packedGroup 6 0x29a022c417002602a2021c3d707a237046de803f89061e6200cc4710f31000e23f8543085e10d47208a790a5e14240ab80f9098d000600c80011a5a102c3854001803204e4001808b007e36ec00c8cb50192000423f8dc3019e391435f8fbe800332d4238803f1b7600640208d511b7a1fec00086b91d6e3b5c38e80b701fa287403b4003807e006409c800306921fea001c041003200fc6a880031b0e05c409c8cb51b76010c044813307ea025a001c07b003201046a881291ade03440018dc3033208ac12483491b7a03f423d80450e4100fe0588019807e34b4205803f1a5a013400c8dbb008235440248d8701a600fc6968dc1014e05bc37c86d9011a0fc42648151015e064436d80db1add006601f80191a59012601f8d2d0816271401f81811a5900fe6e080890082354401f8cb5019201246de83cf034e01bc6c3817100e2016c0298dba80df00fc65a8dc1009236f41e781a70d7e13a435d84e70d723adc1ec806f1b8601046a884e31c4e05346dd847108aa0d941db84af0b2e085a01fc03f00930364727403f808201246de8dc1024a35bc1e38dbd06ca01046a88455007e300460180d108ee03d407b8901016e030207bc455007e1d443aa84e71d3e13a41c686f9095a13ec1fd81751ccd03d657e8e47032903660208d511b82301448984051b76115420483771c9228bc1a480d903da03d4109406f996a032403740f5808235446e08dbb08aa2f841a5800f158e0f4c06dc1251969036626480411aa212242718d6f1b0e06440aa404581920112037cdbf1b8232d406c842f0082354401d8c0507ea102c2038405081234b46dd83d300de04cc35c816f02e21ccc76b8d8715fa08ac3db8d6f04920d1c1ac87791b720bf40cd832c81b337040208d51196a00ec29c80d907ea10142158dbb07a611540378af10d761afc27384e90726169c25840d9996a010406c8e271452214a06ccdc10082354401d8dbb07a601bc35c8eb7032a047a06ac70f1b0d033e0208d5108e2120c5ef8d6e803310343ca808906e2006418240b1880a1c2a04cc07b0082354406881990e420924115405b808235440b880d30d721aec0468f2f00b6054204bc0411aa2361c0b88cb501a6049c3fd81a70d721aec0468f2f00b6054426483f080b701046a88171032636e413a8271012d01266dd837100921a82029c4c91c4d012e26a8712808b04e465a40418162014c6dd80d51b8201041e980448083036c0ac805b1b0e03546e081f11c8a1afc022804101b630140d38d2d0aa62f0c70c804a80b7016c0678dc3033201040968cb501b606fc0ce80991b7a30142a9822b049201441118d2d034e032435c8b811b7e0ddc11383dc819f152406d409981aa37040298dbb078e0ebc06d81231ade11dc56785490919014e06d80530a0a03646de80cf0131036606d80530a1e119c1b789b6819f0114020805303f634b406a8dc101b602d423985411b85014e06a8dc10082036c0678dbd17ae34b40298dbf025a32d405a80d788e60562029c0cf1b7a03546e08727196a0f3c06a8727196a0dc4202808900822f5c69680cf1b7a014c6e081a70d721afc76b84e901ea114c1d589ab01ae03646b78d8708ee04da07ac0d51b82036c29c8b1f0161033e06780d501b61e6416680f708be03d42158b63025d03d602980db180a1b741188430819f01040678bd71a59033e1b780d71ade03646c38191019e03546e081ad0216391435f812d196a0f5c0d340d58aa2036a020c041031234b204bcdad012e36d2020c0411b7605bc06d817f1b0e02c40c885490aa2370c6e081f10dc23afc59b84c909aa02667138dbe8083010406480448083036c02085511b81010605881b908e211dc23a8dbd1b8605fc6c380d5032201040b780f501321b1404681510992053207ac3f701e906e606d804102de073c3aa86cb037202646de83f507ee244c6df41cf9c8a04dc0bf8d86837306540acc5491b8504ce0d380c90e99047e4898dbc80e732d403981a709963dec69640db8262036a076c7b71545036e08080db0b26370206dc0db01da14b206dcdc301b603b65ce868d086901160228cb481b7370406d8dbb025a048c65a8d6f07a611d456740db80a6036c6de811f026637040ac8dc308e603b20acc11f0a5904ce080842f081e047c2638c0512fe10d208fc0db1b7a0404238811f026632d40dc89b707460dc46df84bd085a005402581591a5906e623880db1b7a32d42098d2d080a36fc0acc3d10165047e23880db1b7a370408f8cb5085e104c2028d2d016a36fa08fc0531c5903b656783cf01d9036e0298101180a1b4c07b80db1c5e15641c585610cae126c0ac40f7802e014c369836f135503d61a48dbe81db38b465a40b5879e02ce1b681a68163048c6b74077890235ba033c6490bb21342006c0770162003405a820d016603d4174827701ee03b403340f7801e08d2076c78b0bce003405880f5016a0834174827701da142c11240b1816603b40068229013e003c3c580b101ee09942f3850a816703b40068229013e02cc07a860901da0034114809f05760024007833d00ee09f419182e9041a08dc14d82f91bb901de004807681f31a342dd40f581f2047a059ca8109f229b2006c00d037203b2006c00d0166003c07a400d801e02cc07c800d0cf203b410a85ef09de073c1688235067a) (ReplayFast.packedGroup 6 0x2e02587f50012002c18e88828017002c497807d010201ec47681af087610f446488dd0cb200fa005c063001623fa031c04b0fea0024441831d125e01c4040807f0d1e14140e18bcf116a242c49085030f55002e40f80091106012c3fa831d00c621b449784fd0f6618bc2e187431796249c34685e900162d3c49088b5119219cc2ea825280c7012c3fa82fd125e012c038806700c623fc25f81c30125018e0338063062a01f403d88ff11921404039872f0b8605e2039c92f00c601f40e98aab10b1019e0318315125e01f403d807f09fa1ecc58986f70dea170c3b98f3b0e860c2431680671192216412d881f0d1a2f2c4934067856e2162031c0091105016e32487e8809724bc00481bb1cd6012c380886d1076220c031807d10b20c8c183872b0e7e1f4c40f404b885e012c040807b00b62edc5038e6b124e078c0428d49176a01cc04483e7110621b4476890b001a0c54043806680b7016c03d804b00fe021469e8183174a2e9c7358073011223fc441886d11da020c18a84f1010e078c503890b00ce249a02dce6b00e6022c3e7805b1cd6012c03e807b1a4e220c436832310b20bb4692408b9cd601cc471408991ba23fc28d88ec810b068c2998073809601e403e807b00fe01cc0af8d23043606c2039c07303c6020403f800d110621b44858921062a1eaa039c44101f5012e02582c101461d4c34685e9021e142c006807d010201ec47688b511921e943c08579010a10041c48072810b177c039c1e31215012e025868d010a23fc0af80a3116a01cc43e8865014601f403f8677062a249c45a84fb0e72176c3b385791e76133c3108308810f3cec72c807d010201fc26f886d110618b42ba408580961a3447f80a300fa020403d88b5010a0f9c49388ed119205b43e187a4810b01f4040807b124e23b446e816d0f860fba041c17d1ca219642c8821c80e72484040807b02da1d9c2b18f3b0bb601f403f85cd10da220c31585748097061c025824480b7238c477833e8097020403d807f0cf20b0402d8ba700962eda02dc2c10daa19e40518fcb00b617da025c8ef009501c639b82c080df0404037406d801e18ea034ce2d0355017e22582af023a06ac07040558236027a029c9a715e209ec327404f80122e0a026c2a3061a104451581cb1726058c0288210809719e41314049863617743e24047897a37b2022c2f90225000e2f28045170e09341cc8002808b03fc12640438baa1ac2020c28d048d00ee291803a807f0be40344035803610c2014c55703b9006e21585e500363bdc01480471c6900a62f2805f1599006e00d80151389006e2a882f90cdd00464d28255157a27cc4aa8a91012a09dc5d4823a8017006c1308693013e002c34a82a50d2603b2005c2610d261424422800b003a007c05d400b803609842848693108a027c008800b00860fac01a803f0556031a008c029002206f40c74011805209842848693108a0e741ca8279153e004429a403f843e2df2014c0550082020c00d8261008601042848693108a00a4130801b0d26027c34a868d0a32039c007802b028600fa021c02f010d010628482610d2621141cf839704f2006c10486aa807f2bd40068b5b0b260b9200dc1b70d261a5400d8509108a010405280a30381006e00d83eb007e138c04481cd05ad006e01f83eb09c600bc00d82b301862a7c1398312807f142404d803f0a120efc226809b008202841e282a68083142405285e70cf2185c12380c6807f14241e283eb055100ee0f480008073196c17940198a460002001c54f01ca015438240019dee32d40018dbb07aa00fc6e180190082354477b8cb5007601346028001019e391435f888f034e0334696870b1b6a105c01c4001800636ec0008dbf00860fd41fb8d2d085e0fd40dd89c48087006402080031aa236ec6e084551dee04fc08a8119000236fc01f8dc308420d9c65a803b071a1d24290867f0d860f9403681a70992361c0c58d2c807f006477b804d0082122423f813e803300fc00c8dc30346063201fc0031b763bdc1ea8cb480330134720801f0082354477b8cb50076301400c888f034e03346968db5008a00e61af8072803300046df8421003201347208031000636ec1b386b90cfe0f9403684c91b0e06740b381bb007100660268e41003e000c6dd80011b7e30141fa83f7009234b2001c04d00323bdc65a804d000236fc0208d51180a1e6401f8d6f008634b4064804f07ae37040018dc30842066406780990dc2361c75f804a809f01046a880d1002e3bdc65a81a70d723b5c085810d026e2f4c0cc82bb1b0e36e46e1826900a601c2021c413009e012201fc04d0f323bdc65a803f008607d403bc00f15e501c626589a080df2ecc217404d809a04940268dbd196a01bc1e781291b8101be0208d51007601c40b7806f000236fc6de8369016602446968e9f03020352038c06f009a00046df8dbd06d201046a88125196a04a401d8dc1016a0f3c696809117ae139c6dd852507ea2712037c04d033e36f4238806f1b8211cc6e185351b7a01bc06b8dc080df04a4026405b8616282a026cef70099014e042826b00021e8c3f6404d9ade36f40008dbf0082354465a803b00a6016c0268af680b732d41e88dbc80a735bc6de847108f611dc6e1873b1b8101363aa87591c8a1b0c0ea8a1c8093011421784310d22))) (q (q (ReplayFast.packedGroup 6 0x25401e8277005e0074007806303fa159432a86250015010e01c802f0c9600f413b8059017101060d4801d007200f4011802f09fe09dc32580230092016402d802180a2387200ec01d00aa003a00ec0250bae020a002c089003a001403880be800b010c0468045007a00b40f1800f004a174c02680890042182432480270066139433e862f0f7a104402081a90416050402e81c506a2032c733859b000900760438141004a022401081e3001e1ef4105801d011e00e42e98064803b010c04680890cf601840f1800f0c92021c0a08043004e00942e980210f7a082c2ab880701160f84026805d07ea08a40198027003a1394317851f005a00f40228041038a05dc50f825d0295022e21e843b011600d2043c0870111023e021808d805a0c7401e408580920212045c06f005d0216004806f004a06a404285d700450216015804d005e00b4011803d16861572014c025009a00a2037c12100dd020e0f1802280ff0c5401e40558ba60092025c78d0351012614f80438376078c007867b0092021404180390112008402a80250aae012c208815b054a07843de80ef041606d4021807f038e00d2025c0890096021a044c03b03c60274007408780421042041c0ad010502160f18110810704240048e6b0d3101a60a48068810301ec0d4407f8066146c01a401987a2006203ec3d3003101ee2d8801880f3127c00c4077894a0062039c5b70031012e0af804a80e31414025406b8cf2012a027c003009d0056001801480d319dc0834067802201b2032c4f502e5009e0338065005a13dc0134067805a14040174065806613f40164041806600f40eb802c804300847468064804301940048021034217a415282eb06862a8c0c08040804300840d080090381019603281a10012070453d8009034201944c381c0804319ec01040659dee17a40d58e34804f009c025400f801e2d92031c00f03f1017e00781d08057003c015405b801e076202cc00f03e5014e00781ee80a3003c3da404d801e2bd2024c00f12610116007892a807b003c559403b801e2dc201cc00f162900de0078a8e806b003c59f4033801e2d6a018c00f14ad00be0078b30805b003c4b54025801e2dba011c00f144d004e0098bb8804317a471a401f870e006600c8077003e1a3c17c84c50cd6195c573401f80220024549802300ee195c075801f15c6269c2d58af0803f007c1a3807704aa000c02281e315e2003456489f500a6192c18d802104ae0b3a00fcadb068e008c03b825512ae007c571800303c6013c57889f500a600ec17c8c28803f007c27e89a700ee195c12a8025179619f402d402581d62bc2011c01915cd007e18e801e803315b400889a7148207a4008801900ed007e0048a92803b19d40c2401382762eb2001c00913f2007c0f18a530d1a179459a820f000607fc1b1874b0026097c00e82f90f7a06940a9401d803a007c0f185e50d1a083c0018a53166a3bdc0ff8022803b007c0f185e50d1a083c001874b06c63bdc0ff8a53166a269c012801d03650096346801f0bca078c3a5801304be294c59a87bd106d008e17c8206803f1a342f2861b0f5e083c001801b01d618dc53080090402070200ec197139d004e149861a800b001401b4011803e007401c870105d6004c1518009057203c400b8023025e078c09a829b0156004200fc01f05d60a8c15c80f1056e007401c87010026269c12a8009002e008c0888a91158e078c09a864b0485007e00e80390e020bac00989a704aa0a8c004865f05720adc02880f1002e008c0778a91158e192c00f823b157a04d40b481e7007a2f4200fc0130e02008c4aa82b7158e14040048a91063a0bac15182b901e2014400b80ef01d209540ed81e304222b8c56a8aeb0876174c11080df157a10ac24d806b009a0162009c2eb0026007c77b8165003b04c445d401380260bac15181230571004e151800905d61c04012801d0026023c16d82b9056e03c45eb802d02f601240628116805b04d401a842e80270bac16e80250cbe18c43808009056e2e2c71b8e35002615a40bd401d804a197c17582a3003a00b411c82dc805b0ce419b86ed018d0076019801c804b0bac151800904320b8c04780250cf60dd40e480ba804b086417582a305c609b400484da803b00bc00e86ed05d639844d583a8803f00941bd8379003e00c4016803305460bac034822d02ba0d8a012c2eb0049012600480130495009602f823d0772390477b81ab0092002404782a303ee0094070405f847a0ee47208ef703560124004808f00be0a8c3518487028e00240f54049854623ac02482de807f00fc0808a46809b19ec1528065039606d2025cad70096297c5a8404b8096195c07581610096195c02682f9049d0136025834b0869012e4de85a51691006617c8018807717742f0803a8093121c070403b8e7e1052005c64b0df9001600780091106002c41d881f00c609dc18e807b00fe08cc38c85c30f660124497800505f2012c49380f900762462025ca6f1099001613b892f05f2002c00486090536012c040807b1a7e00146f0404980c60c74005892f0096002403c807d00f601fc32d80670c1209f4024829b045e1d041a6832105da0a8c6cd82e105be1de402688ce80cf018c18e892f009601ec03f806713ae09dc11987190b862aac095406793f224ba031c04b0fe9) (ReplayFast.packedGroup 4 0x1d41b18dde8017003c0f18005001e000c0038837053605140058cd0802703e40068434801f001c41b807b029d00365378004801709ec1204007800a0be400382a5001200445518a6f0f6d001e73580058016078c0058007000a01bc006800f0036008c01e8035035200b4019827700f2015a007c03b00e606a2006c0050016001c28a801501e604140818053053606ec09e8569058a08fa005c081001d001e00380058012001401d803d001600b400e800b005e003401286730c96009c0d4806701b90036017864b003a0094339800b004e0014044802b0096008a005c7010016012401b400b807a002c17e833d00da001400e800d003a004c0f180e680270c5433b86d0801b014c14d8250801706ec00640058016001401b80110026002c0f180e7000a0074036801f004e017c01880690059007e00581e301ce06ec01e800d003a00140368059062a1b42009c00b03c6003c017801f0016004c006801d00fe00a2009c06b0d2601c45f6400b807a002c0098041003609640738023035209dc0178059003a00e401040418046013401e8013001a007401781a90c96134c2ae403989e600340358060802700ac024805a8017010401581a9003a00e401e8023005e00b404a8043010a02ac01a800b003600cc24c8f830e7e004c5a1400b8072)) (q (ReplayFast.packedGroup 2 0x246f3807d008d00260008003000e38bc6f440078006000477b801919b1000e0048007067900060048011000a001c41b800f1dee000432b85bb009e156434281df03ca005c265856b01c60a3c1b7858880030014007800317060014006800702d600fc05e88371dee01dc0058523000a000444f8203097a) (ReplayFast.packedGroup 0 0xa0be400880050026001400180011dee33640038de906c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25856 : (runProg 6 (evenMask 217) (s25856,get4 s25856 0) p25856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h94 h100 h103 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s25856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4140 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5267 u63 63) u127 127),Z969,Z969⟩,⟨Z1949,(R Z6409 u28 28),Z1949,Z1949⟩,⟨Z2858,Z7799,Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R (R Z5571 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2222,(R Z6738 u28 28),Z2222,Z2222⟩,(R u126 Z3197 126)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4672 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1459,(R Z5728 u117 117),Z1459,Z1459⟩,⟨(R u62 Z2367 62),Z6871,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3501⟩,⟨⟨(R u80 Z680 80),(R Z5091 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨Z2655,Z7274,Z2655,Z2655⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u117 117),(R Z5308 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),Z6472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2937 57)⟩,⟨⟨Z292,(R Z4508 u100 100),Z292,Z292⟩,⟨(R u57 Z1251 57),(R Z5628 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,Z6768,Z2248,Z2248⟩,Z3320⟩,⟨⟨Z545,(R (R (R Z4719 u63 63) u117 117) u127 127),Z545,Z545⟩,⟨Z1553,(R (R Z5767 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2412,Z6919,Z2412,Z2412⟩,Z3550⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1758,Z6049,Z1758,Z1758⟩,⟨(R u52 Z2674 52),(R Z7358 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1108 82),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2115 121),(R Z6548 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z327 71),(R Z4576 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R Z5663 u100 100),Z1355,Z1355⟩,⟨(R u76 Z2281 76),Z6815,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3357⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R Z1603 u127 127),Z5821,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u104 Z2482 104),(R Z6992 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3617⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z5176 u84 84),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6108,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2731,(R Z7593 u28 28),Z2731,Z2731⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4392,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5528 u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z6652,Z2173,Z2173⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z428 65),Z4624,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5696 u100 100),Z1390,Z1390⟩,⟨Z2322,(R Z6844 u28 28),Z2322,Z2322⟩,Z3424⟩,⟨⟨Z641,(R (R Z5028 u63 63) u127 127),Z641,Z641⟩,⟨(R Z1654 u94 94),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),Z7145,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5227,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R Z7691 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4156 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 Z989 52),(R (R Z5276 u63 63) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 Z1953 104),Z6420,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,(R Z5582 u117 117),Z1207,Z1207⟩,⟨Z2233,Z6745,Z2233,Z2233⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z514 u12 12),Z4688,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1472,(R (R Z5737 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u126 Z2382 126),Z6885,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3517⟩,⟨⟨(R u80 Z689 80),(R (R Z5103 u84 84) u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1729,Z5984,Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z7323,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4208 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5423,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z6493 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z296 u72 72),Z4524,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5646 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2256,Z6772,Z2256,Z2256⟩,Z3324⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4728 u63 63) u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1565,(R (R Z5778 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2428,Z6959,Z2428,Z2428⟩,Z3589⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),Z6057,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2678 52),Z7367,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5480 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z4587 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1361,Z1361⟩,⟨Z2295,Z6821,Z2295,Z2295⟩,Z3375⟩,⟨⟨Z609,Z4989,Z609,Z609⟩,⟨Z1608,(R (R Z5831 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u104 (R u80 Z2489 80) 104),Z7024,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3632⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5181 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u52 Z1821 52),Z6136,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2740,Z7599,Z2740,Z2740⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨(R u71 Z1169 71),Z5548,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u122 122),Z6692,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨(R u90 Z1421 90),(R (R Z5702 u100 100) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2345,Z6852,Z2345,Z2345⟩,Z3430⟩,⟨⟨Z649,(R (R (R Z5053 u63 63) u117 117) u127 127),Z649,Z649⟩,⟨(R u1 Z1672 1),(R (R Z5867 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2605 82),Z7157,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3674⟩,⟨⟨Z926,Z5245,Z926,Z926⟩,⟨Z1897,Z6248,Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z7734 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4170 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,Z5286,Z1038,Z1038⟩,⟨(R u104 Z1962 104),Z6440,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2912 104)⟩,⟨⟨Z262,(R Z4484 u100 100),Z262,Z262⟩,⟨Z1223,(R Z5596 u100 100),Z1223,Z1223⟩,⟨Z2239,Z6755,Z2239,Z2239⟩,(R u126 Z3303 126)⟩,⟨⟨Z519,Z4700,Z519,Z519⟩,⟨(R Z1497 u94 94),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R u7 Z716 7),(R Z5125 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,Z6004,Z1736,Z1736⟩,⟨(R Z2664 u116 116),Z7331,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,(R Z5431 u100 100),Z1086,Z1086⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z6504,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z305 7),Z4548,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R (R Z5651 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u12 12),Z6778,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3335⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4732 u63 63) u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1579 u63 63),(R (R Z5788 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2449 u103 103),Z6964,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1773,Z6068,Z1773,Z1773⟩,⟨(R u52 Z2682 52),Z7571,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4348,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1139 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z6600,Z2131,Z2131⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z389 1),Z4600,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5680 u100 100),Z1372,Z1372⟩,⟨Z2306,(R Z6829 u28 28),Z2306,Z2306⟩,Z3385⟩,⟨⟨Z621,(R Z4995 u100 100),Z621,Z621⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5837 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z7097 u28 28),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R Z5187 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1828 52),Z6184,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2774 62),Z7637,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3878⟩⟩,⟨⟨⟨Z164,(R Z4424 u100 100),Z164,Z164⟩,⟨(R u71 Z1175 71),(R Z5555 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z6715,Z2189,Z2189⟩,Z3124⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4650,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1427,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1427,Z1427⟩,⟨(R u62 Z2351 62),Z6857,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3446⟩,⟨⟨Z657,(R (R Z5061 u84 84) u100 100),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2619 52),Z7218,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3708⟩,⟨⟨Z942,(R Z5255 u100 100),Z942,Z942⟩,⟨(R (R Z1921 u103 103) u117 117),Z6264,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2825,(R Z7744 u28 28),Z2825,Z2825⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4180 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5297 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1968,(R Z6456 u28 28),Z1968,Z1968⟩,(R u104 Z2924 104)⟩,⟨⟨Z269,(R (R Z4498 u100 100) u117 117),Z269,Z269⟩,⟨(R (R Z1233 u72 72) u84 84),Z5619,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z526 76),(R (R Z4707 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1510 62),Z5759,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3533⟩,⟨⟨(R u7 Z723 7),(R (R Z5129 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z6028,Z1746,Z1746⟩,⟨(R u52 Z2669 52),Z7339,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4250 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u18 18),(R Z5446 u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u57 Z2086 57),Z6524,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z316 7),Z4554,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5659 u100 100) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2274,Z6810,Z2274,Z2274⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4909 u84 84) u100 100),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1591,(R (R Z5806 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5165 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1790,Z6087,Z1790,Z1790⟩,⟨(R u52 Z2686 52),(R Z7588 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5509 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z6620,Z2159,Z2159⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z418 65),Z4614,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5691 u100 100),Z1384,Z1384⟩,⟨Z2316,(R Z6839 u28 28),Z2316,Z2316⟩,Z3412⟩,⟨⟨Z628,(R (R Z5011 u63 63) u127 127),Z628,Z628⟩,⟨(R u80 Z1642 80),(R (R Z5851 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2535 121),Z7114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z7672,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4056⟩⟩,⟨⟨⟨Z194,Z4444,Z194,Z194⟩,⟨Z1194,(R (R Z5565 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2202,Z6727,Z2202,Z2202⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4666,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5713 u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2360 62),Z6865,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨(R Z676 u16 16),(R Z5071 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1700 65),Z5918,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,(R Z7250 u28 28),Z2626,Z2626⟩,Z3729⟩,⟨⟨(R Z964 u84 84),Z5260,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,Z6284,Z1934,Z1934⟩,⟨(R Z2847 u63 63),(R Z7763 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4144 u84 84) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,Z5269,Z976,Z976⟩,⟨(R Z1950 u40 40),(R Z6411 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7812,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4467 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1201,(R (R Z5576 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2224,Z6741,Z2224,Z2224⟩,(R u126 Z3198 126)⟩,⟨⟨(R u90 Z483 90),Z4676,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1461,Z5729,Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z6878,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3503⟩,⟨⟨Z683,(R Z5094 u84 84),Z683,Z683⟩,⟨Z1723,Z5964,Z1723,Z1723⟩,⟨Z2657,Z7320,Z2657,Z2657⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),Z6480,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z293,(R (R (R Z4510 u63 63) u100 100) u127 127),Z293,Z293⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5631 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2250,(R Z6769 u28 28),Z2250,Z2250⟩,Z3321⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1554,Z5772,Z1554,Z1554⟩,⟨Z2423,Z6920,Z2423,Z2423⟩,Z3572⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5135 u84 84) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1759 u100 100),Z6052,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 Z2675 52),(R Z7359 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4324 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1114 82),(R (R Z5472 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2117 121),(R Z6560 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z328 71),Z4580,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5664 u100 100),Z1358,Z1358⟩,⟨(R u76 Z2284 76),Z6817,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3359⟩,⟨⟨Z602,(R Z4954 u100 100),Z602,Z602⟩,⟨(R Z1604 u127 127),(R (R Z5822 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u104 Z2485 104),(R Z6994 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3618⟩,⟨⟨Z811,(R (R (R Z5177 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R (R Z1816 u100 100) u103 103),Z6120,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2732,(R Z7594 u28 28),Z2732,Z2732⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,Z6660,Z2175,Z2175⟩,Z3071⟩,⟨⟨(R u65 Z430 65),Z4632,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1391,Z1391⟩,⟨Z2336,(R Z6845 u28 28),Z2336,Z2336⟩,Z3425⟩,⟨⟨Z644,Z5029,Z644,Z644⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨Z2560,Z7148,Z2560,Z2560⟩,Z3668⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5233,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1888,Z6232,Z1888,Z1888⟩,⟨(R u62 Z2792 62),(R Z7693 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4160 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5279,Z1023,Z1023⟩,⟨(R u104 Z1954 104),Z6424,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2882⟩,⟨⟨Z247,(R Z4476 u100 100),Z247,Z247⟩,⟨Z1210,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1210,Z1210⟩,⟨Z2236,Z6748,Z2236,Z2236⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z4691 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,(R (R Z5742 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u126 Z2384 126),Z6888,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨(R u80 Z693 80),(R Z5107 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1732,Z5988,Z1732,Z1732⟩,⟨(R Z2661 u116 116),Z7324,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4216,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1078,Z5426,Z1078,Z1078⟩,⟨(R u104 Z2070 104),(R Z6496 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z297 u72 72),Z4528,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 Z1274 121),(R Z5648 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,Z6773,Z2259,Z2259⟩,Z3325⟩,⟨⟨(R u76 Z582 76),(R (R Z4729 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1574,(R Z5784 u117 117),Z1574,Z1574⟩,⟨Z2434,Z6960,Z2434,Z2434⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R Z5149 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z6060,Z1763,Z1763⟩,⟨(R u52 Z2679 52),Z7384,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6580,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z337 7),(R (R Z4588 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z5673 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,Z6822,Z2297,Z2297⟩,Z3376⟩,⟨⟨Z615,(R Z4991 u100 100),Z615,Z615⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5833 u117 117),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u80 Z2490 80),Z7046,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3633⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨Z2741,Z7614,Z2741,Z2741⟩,Z3875⟩⟩,⟨⟨⟨Z160,(R (R Z4418 u63 63) u127 127),Z160,Z160⟩,⟨(R u71 Z1171 71),Z5549,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u122 122),Z6708,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3120 u122 122)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4646 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5703 u100 100) u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2346,Z6853,Z2346,Z2346⟩,Z3441⟩,⟨⟨Z650,(R (R Z5056 u63 63) u127 127),Z650,Z650⟩,⟨(R u1 Z1677 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7179,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3675⟩,⟨⟨Z932,(R (R Z5246 u63 63) u127 127),Z932,Z932⟩,⟨Z1902,Z6252,Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z7735 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4171 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R Z5288 u117 117),Z1041,Z1041⟩,⟨(R u104 Z1963 104),Z6448,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2913⟩,⟨⟨Z263,(R Z4486 u100 100),Z263,Z263⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5597 u63 63) u100 100) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2240,Z6756,Z2240,Z2240⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z522 76),Z4702,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1498 u94 94),(R (R Z5751 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),Z6892,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z6008,Z1738,Z1738⟩,⟨Z2665,Z7332,Z2665,Z2665⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4244,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u18 18),(R (R Z5442 u63 63) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6508,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4550 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,Z6806,Z2269,Z2269⟩,Z3337⟩,⟨⟨(R u76 Z587 76),(R Z4904 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1580,(R Z5792 u117 117),Z1580,Z1580⟩,⟨(R (R Z2451 u103 103) u127 127),Z6965,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3606⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1787,Z6076,Z1787,Z1787⟩,⟨(R u52 Z2683 52),Z7577,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6604,Z2136,Z2136⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),Z4603,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5683 u100 100) u117 117),Z1373,Z1373⟩,⟨Z2308,Z6830,Z2308,Z2308⟩,Z3386⟩,⟨⟨Z623,(R Z4999 u100 100),Z623,Z623⟩,⟨Z1637,(R (R Z5842 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u104 (R u80 Z2500 80) 104),Z7100,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,Z3645⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6188,Z1833,Z1833⟩,⟨(R u62 Z2777 62),(R Z7646 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4428,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1177,(R (R Z5558 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2194,(R Z6721 u28 28),Z2194,Z2194⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z470 76),Z4654,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2354 62),Z6859,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3447⟩,⟨⟨Z660,(R Z5064 u84 84),Z660,Z660⟩,⟨(R u65 Z1694 65),Z5878,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2620 52),Z7220,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3710⟩,⟨⟨Z943,(R Z5256 u100 100),Z943,Z943⟩,⟨(R (R Z1923 u103 103) u117 117),Z6268,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2826,(R Z7750 u28 28),Z2826,Z2826⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨Z1969,Z6460,Z1969,Z1969⟩,(R Z2926 u116 116)⟩,⟨⟨Z270,(R (R Z4500 u100 100) u117 117),Z270,Z270⟩,⟨(R (R Z1234 u72 72) u84 84),Z5623,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2244,Z6761,Z2244,Z2244⟩,Z3317⟩,⟨⟨(R u76 Z529 76),(R (R Z4708 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1515 62),Z5761,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2402,Z6897,Z2402,Z2402⟩,Z3534⟩,⟨⟨(R u7 Z725 7),(R (R Z5130 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,⟨(R u52 Z2670 52),(R Z7343 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4251 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u18 18),(R Z5447 u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u57 Z2089 57),Z6532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z317 7),Z4560,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5660 u100 100),Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z6811,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4918 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1600,(R (R Z5810 u63 63) u127 127),Z1600,Z1600⟩,⟨(R (R Z2475 u40 40) u64 64),Z6978,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5169 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1791,Z6092,Z1791,Z1791⟩,⟨Z2722,(R Z7589 u28 28),Z2722,Z2722⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4368 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5517 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z6628,Z2161,Z2161⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4618 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1385,Z1385⟩,⟨Z2318,(R Z6840 u28 28),Z2318,Z2318⟩,Z3413⟩,⟨⟨Z631,Z5013,Z631,Z631⟩,⟨(R u80 Z1649 80),(R (R Z5852 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2541 121),(R Z7128 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5210 u100 100),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1874,Z6204,Z1874,Z1874⟩,⟨(R u62 Z2786 62),Z7674,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,(R Z5568 u117 117),Z1195,Z1195⟩,⟨Z2207,Z6728,Z2207,Z2207⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z479 76),Z4668,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),Z5715,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2362 62),Z6866,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3458⟩,⟨⟨Z677,(R (R (R Z5072 u63 63) u84 84) u127 127),Z677,Z677⟩,⟨(R u65 Z1701 65),Z5930,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2631,(R Z7253 u28 28),Z2631,Z2631⟩,Z3733⟩,⟨⟨(R Z966 u84 84),Z5261,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,Z6292,Z1943,Z1943⟩,⟨Z2848,Z7778,Z2848,Z2848⟩,(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z977 52),Z5270,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u104 Z1951 104),(R Z6412 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7819,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4468 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z5577 u117 117),Z1203,Z1203⟩,⟨Z2228,Z6742,Z2228,Z2228⟩,(R u126 Z3201 126)⟩,⟨⟨(R u90 Z485 90),(R Z4680 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1469,(R Z5734 u117 117),Z1469,Z1469⟩,⟨(R u126 Z2377 126),Z6882,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩,⟨⟨Z685,(R (R Z5098 u84 84) u117 117),Z685,Z685⟩,⟨Z1724,Z5968,Z1724,Z1724⟩,⟨Z2658,Z7321,Z2658,Z2658⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4200,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),Z5310,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),Z6484,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4512 u63 63) u100 100) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5637 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2253,Z6770,Z2253,Z2253⟩,Z3322⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4724,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1555,(R (R Z5773 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2425 u63 63),(R Z6922 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3575⟩,⟨⟨(R u71 Z742 71),(R (R Z5136 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),Z6055,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2676 52),(R Z7361 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1121 82),Z5474,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2119 121),(R Z6568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z330 71),Z4582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1359,(R Z5665 u100 100),Z1359,Z1359⟩,⟨(R u76 Z2287 76),Z6818,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3372⟩,⟨⟨Z605,Z4977,Z605,Z605⟩,⟨(R Z1605 u127 127),(R (R Z5827 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u80 Z2487 80),(R Z6997 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3619⟩,⟨⟨(R u1 Z823 1),(R Z5178 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u103 103),Z6124,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2735,(R Z7596 u28 28),Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4411,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z5543,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z6664,Z2177,Z2177⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4636 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z5700 u100 100),Z1392,Z1392⟩,⟨Z2342,Z6849,Z2342,Z2342⟩,Z3427⟩,⟨⟨Z646,(R (R Z5035 u63 63) u127 127),Z646,Z646⟩,⟨(R u1 Z1663 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u18 18),Z7154,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3670⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5234 u63 63) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1893,Z6244,Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z7714,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4166 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,(R (R Z5284 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,(R u52 Z2885 52)⟩,⟨⟨Z259,(R Z4478 u100 100),Z259,Z259⟩,⟨Z1212,(R (R Z5585 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2237,Z6752,Z2237,Z2237⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z517 u12 12),(R (R Z4692 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1495 u94 94),(R (R Z5746 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1734,(R Z5992 u28 28),Z1734,Z1734⟩,⟨(R Z2662 u116 116),Z7325,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5427 u117 117),Z1079,Z1079⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6497,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z298,(R Z4540 u117 117),Z298,Z298⟩,⟨(R u121 Z1276 121),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u12 12),Z6775,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3326⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4730 u63 63) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1577 u63 63),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2440,(R Z6961 u28 28),Z2440,Z2440⟩,Z3593⟩,⟨⟨(R u71 Z749 71),(R Z5150 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),(R Z6063 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2680 52),(R Z7568 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4343,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1135 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6588,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018⟩,⟨⟨(R u7 Z340 7),Z4590,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5678 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,Z6823,Z2299,Z2299⟩,Z3382⟩,⟨⟨Z618,(R Z4992 u100 100),Z618,Z618⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u104 (R u80 Z2495 80) 104),Z7049,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z3641⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5185 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u52 Z1826 52),Z6168,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2744,(R Z7633 u28 28),Z2744,Z2744⟩,Z3876⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4419 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),Z6713,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z462 u12 12),(R (R Z4647 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 Z1424 90),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2347,Z6855,Z2347,Z2347⟩,Z3443⟩,⟨⟨Z651,(R Z5058 u84 84),Z651,Z651⟩,⟨(R u1 Z1678 1),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z7185,Z2613,Z2613⟩,Z3677⟩,⟨⟨Z938,(R Z5247 u100 100),Z938,Z938⟩,⟨(R Z1919 u103 103),(R Z6256 u28 28),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 Z2816 126),(R Z7737 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5291 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z6452,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2914 104)⟩,⟨⟨Z267,(R Z4488 u100 100),Z267,Z267⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5607 u63 63) u127 127),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2241,Z6757,Z2241,Z2241⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z523 76),Z4704,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1504 62),(R (R Z5752 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),Z6893,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R u7 Z720 7),(R (R Z5127 u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6016,Z1743,Z1743⟩,⟨(R u52 Z2667 52),(R Z7333 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u18 18),(R Z5443 u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z6512,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z4551 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5655 u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2271,(R Z6808 u28 28),Z2271,Z2271⟩,Z3339⟩,⟨⟨(R u76 Z588 76),(R Z4906 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1585,(R (R Z5795 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R Z2452 u103 103) u127 127),Z6971,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3609⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5161 u84 84) u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1788,Z6079,Z1788,Z1788⟩,⟨(R u52 Z2684 52),(R Z7578 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4360,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1143 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6608,Z2151,Z2151⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),(R Z4608 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z5685 u100 100),Z1378,Z1378⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,Z3388⟩,⟨⟨Z625,(R Z5000 u100 100),Z625,Z625⟩,⟨(R u80 Z1638 80),(R Z5848 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2507,Z7101,Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u65 Z853 65),(R Z5190 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1834 52),Z6192,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2780 62),(R Z7648 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4432,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1182,Z5559,Z1182,Z1182⟩,⟨Z2196,Z6724,Z2196,Z2196⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u90 Z472 90),(R Z4660 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5709,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2356 62),Z6860,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨Z669,(R Z5068 u84 84),Z669,Z669⟩,⟨(R u65 Z1695 65),Z5890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2622 52),Z7227,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3712⟩,⟨⟨Z958,(R (R (R Z5257 u63 63) u100 100) u127 127),Z958,Z958⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨Z2828,(R Z7751 u28 28),Z2828,Z2828⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4184 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R (R Z5302 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1975,Z6464,Z1975,Z1975⟩,(R u57 Z2935 57)⟩,⟨⟨Z271,(R Z4504 u100 100),Z271,Z271⟩,⟨(R u57 Z1248 57),(R (R Z5624 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6766,Z2245,Z2245⟩,Z3318⟩,⟨⟨Z535,(R Z4712 u117 117),Z535,Z535⟩,⟨(R u62 Z1516 62),Z5762,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2403,Z6898,Z2403,Z2403⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5132 u84 84) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1756,Z6036,Z1756,Z1756⟩,⟨(R u52 Z2671 52),(R Z7353 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4252 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1103 82),(R (R Z5450 u100 100) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2095 57),(R Z6536 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z324 71),Z4562,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,(R Z5661 u100 100),Z1352,Z1352⟩,⟨(R u76 Z2278 76),Z6812,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3353⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1601 u127 127),(R Z5812 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z6979,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3614⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1805,Z6100,Z1805,Z1805⟩,⟨Z2723,(R Z7590 u28 28),Z2723,Z2723⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5519,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2169,Z6632,Z2169,Z2169⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4619 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5693 u100 100),Z1388,Z1388⟩,⟨Z2319,(R Z6841 u28 28),Z2319,Z2319⟩,Z3415⟩,⟨⟨Z632,Z5014,Z632,Z632⟩,⟨(R u80 Z1651 80),Z5855,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2542 121),(R Z7130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u82 Z897 82),(R (R Z5221 u63 63) u127 127),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1876,Z6208,Z1876,Z1876⟩,⟨(R u62 Z2787 62),(R Z7688 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4459,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,Z5569,Z1197,Z1197⟩,⟨Z2208,Z6731,Z2208,Z2208⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4670 u63 63) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1447,(R (R Z5716 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z6868,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3498⟩,⟨⟨(R Z678 u16 16),(R Z5088 u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u65 Z1703 65),Z5942,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7254 u28 28),Z2632,Z2632⟩,Z3735⟩,⟨⟨(R Z967 u84 84),(R Z5264 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u40 40),Z6404,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2849 u63 63),Z7781,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4134 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4154 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z980 52),(R Z5273 u117 117),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 Z1952 104),Z6416,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7827,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4470 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,(R (R Z5580 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2230,Z6744,Z2230,Z2230⟩,(R u126 Z3202 126)⟩,⟨⟨Z493,Z4684,Z493,Z493⟩,⟨Z1470,Z5736,Z1470,Z1470⟩,⟨(R u126 Z2380 126),Z6884,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨Z687,(R (R (R Z5101 u63 63) u84 84) u127 127),Z687,Z687⟩,⟨Z1726,Z5980,Z1726,Z1726⟩,⟨Z2659,(R Z7322 u28 28),Z2659,Z2659⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4204,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u117 117),(R (R Z5312 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),Z6492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z295 u72 72),Z4516,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5642 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2254,Z6771,Z2254,Z2254⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4727 u63 63) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1564,Z5777,Z1564,Z1564⟩,⟨(R Z2427 u63 63),Z6923,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),Z6056,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2677 52),Z7364,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3820⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4332,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1126 u94 94),Z5479,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),Z6572,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4584,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1360,(R Z5670 u100 100),Z1360,Z1360⟩,⟨(R Z2289 u100 100),(R Z6819 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3373⟩,⟨⟨Z606,(R Z4979 u100 100),Z606,Z606⟩,⟨Z1606,(R Z5828 u117 117),Z1606,Z1606⟩,⟨(R u104 Z2488 104),Z7018,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3620⟩,⟨⟨(R u1 Z827 1),(R Z5180 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,Z6128,Z1820,Z1820⟩,⟨Z2738,Z7598,Z2738,Z2738⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5544,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,Z6672,Z2180,Z2180⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z436,Z4640,Z436,Z436⟩,⟨Z1393,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1393,Z1393⟩,⟨Z2344,Z6850,Z2344,Z2344⟩,Z3428⟩,⟨⟨Z647,(R (R Z5041 u63 63) u127 127),Z647,Z647⟩,⟨(R u1 Z1666 1),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2596 82),Z7155,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3671⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5235 u100 100),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1895,Z6245,Z1895,Z1895⟩,⟨(R u126 Z2812 126),(R Z7733 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4168 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z5285,Z1034,Z1034⟩,⟨(R u104 Z1961 104),Z6436,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R Z2902 u40 40) u64 64)⟩,⟨⟨Z261,(R Z4482 u100 100),Z261,Z261⟩,⟨Z1217,(R (R Z5586 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2238,(R Z6754 u28 28),Z2238,Z2238⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z518 u12 12),(R Z4696 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1496 u94 94),(R Z5747 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨Z705,(R Z5119 u84 84),Z705,Z705⟩,⟨Z1735,Z5996,Z1735,Z1735⟩,⟨(R Z2663 u116 116),Z7326,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1080,(R (R Z5430 u63 63) u127 127),Z1080,Z1080⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z6500,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z304 7),Z4544,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z5650,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2266 u12 12),Z6776,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4731 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1578 u63 63),(R (R Z5787 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6962,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3595⟩,⟨⟨(R u71 Z751 71),(R Z5154 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z6064 u28 28),Z1765,Z1765⟩,⟨(R u52 Z2681 52),Z7569,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4344,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6592,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨Z1369,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1369,Z1369⟩,⟨Z2304,Z6826,Z2304,Z2304⟩,Z3384⟩,⟨⟨Z620,(R Z4994 u100 100),Z620,Z620⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5836 u63 63) u127 127),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u104 Z2497 104),Z7095,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3642⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1827,Z6172,Z1827,Z1827⟩,⟨Z2772,Z7634,Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4420 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),Z5551,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2188 u122 122),Z6714,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4648 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),(R Z5705 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z6856,Z2348,Z2348⟩,Z3445⟩,⟨⟨Z652,(R Z5059 u84 84),Z652,Z652⟩,⟨(R u65 Z1689 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2617 52),(R Z7217 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3707⟩,⟨⟨Z940,(R (R Z5254 u100 100) u117 117),Z940,Z940⟩,⟨(R (R Z1920 u103 103) u117 117),Z6260,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 Z2818 126),(R Z7741 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5294 u117 117),Z1046,Z1046⟩,⟨(R u104 Z1966 104),(R Z6453 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2920 104)⟩,⟨⟨Z268,(R Z4494 u100 100),Z268,Z268⟩,⟨(R Z1232 u72 72),(R (R Z5616 u63 63) u127 127),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z525 76),(R (R Z4706 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1509 62),Z5754,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z6894,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R u7 Z722 7),(R (R Z5128 u84 84) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z6020,Z1744,Z1744⟩,⟨(R u52 Z2668 52),Z7337,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3775⟩⟩,⟨⟨⟨Z35,(R (R Z4249 u63 63) u127 127),Z35,Z35⟩,⟨Z1100,(R Z5445 u100 100),Z1100,Z1100⟩,⟨Z2083,Z6520,Z2083,Z2083⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4552 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5656 u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u76 Z2272 76),Z6809,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4907 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1590,Z5800,Z1590,Z1590⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6972 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3610⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨(R u52 Z2685 52),Z7579,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨(R u7 Z1145 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z6616,Z2157,Z2157⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z415 65),Z4612,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1381,Z1381⟩,⟨Z2313,Z6835,Z2313,Z2313⟩,Z3390⟩,⟨⟨Z626,(R (R (R Z5001 u63 63) u100 100) u127 127),Z626,Z626⟩,⟨(R u80 Z1640 80),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2512 57),Z7107,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1838 52),(R Z6196 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u62 Z2781 62),Z7654,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4440,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1193,(R Z5562 u117 117),Z1193,Z1193⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z473,Z4663,Z473,Z473⟩,⟨(R u90 Z1433 90),Z5710,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2358 62),Z6863,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3454⟩,⟨⟨(R Z675 u16 16),(R Z5070 u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u65 Z1698 65),Z5906,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2623 52),(R Z7228 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3713⟩,⟨⟨Z961,Z5258,Z961,Z961⟩,⟨Z1931,Z6280,Z1931,Z1931⟩,⟨Z2837,(R Z7753 u28 28),Z2837,Z2837⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1060,(R Z5307 u117 117),Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z6468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z272,(R Z4506 u100 100),Z272,Z272⟩,⟨(R u57 Z1250 57),Z5626,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,Z6767,Z2247,Z2247⟩,Z3319⟩,⟨⟨Z538,(R Z4716 u117 117),Z538,Z538⟩,⟨(R u62 Z1520 62),Z5766,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2405,Z6900,Z2405,Z2405⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5133 u84 84) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1757,Z6040,Z1757,Z1757⟩,⟨(R u52 Z2673 52),(R Z7355 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4313,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5451 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z6544 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z325 71),Z4564,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1353,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1353,Z1353⟩,⟨Z2280,Z6814,Z2280,Z2280⟩,Z3355⟩,⟨⟨(R u76 Z596 76),(R Z4925 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1602 u127 127),(R (R Z5816 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R Z6982 u28 28),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5175 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6104,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2729,(R Z7591 u28 28),Z2729,Z2729⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4376 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6644,Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4620 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5695 u100 100),Z1389,Z1389⟩,⟨Z2320,(R Z6842 u28 28),Z2320,Z2320⟩,Z3422⟩,⟨⟨Z635,(R (R Z5020 u63 63) u127 127),Z635,Z635⟩,⟨(R u80 Z1652 80),(R Z5858 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2547 121),(R Z7133 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5223 u100 100),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1879,Z6212,Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R Z7690 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4460,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,Z5570,Z1198,Z1198⟩,⟨Z2220,Z6735,Z2220,Z2220⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z481 76),(R (R Z4671 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1450,Z5725,Z1450,Z1450⟩,⟨(R u62 Z2365 62),Z6870,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨(R u80 Z679 80),(R (R Z5090 u84 84) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z7262,Z2652,Z2652⟩,Z3737⟩,⟨⟨(R Z968 u84 84),Z5265,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1948 u40 40),Z6408,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2850 u63 63),Z7783,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4136 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25856 ok25856)
