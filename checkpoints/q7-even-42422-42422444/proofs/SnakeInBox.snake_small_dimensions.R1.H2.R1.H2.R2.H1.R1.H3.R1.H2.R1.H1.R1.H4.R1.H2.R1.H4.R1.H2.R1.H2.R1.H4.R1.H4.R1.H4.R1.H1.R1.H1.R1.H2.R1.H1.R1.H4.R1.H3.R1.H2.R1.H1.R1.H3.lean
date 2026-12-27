import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s39611 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 936856486981271620) (lf 90117)) (node (lf 10773096719422698307588) (lf 1035944469373550603) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 8043618185729653817398) (lf 1646665) (lf 1646665)) (node (lf 9445746397715736690848) (lf 1130517866014703642) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9887652997286160605194) (lf 3424599) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9150485882748046737466) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 138004682702958) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1243039678521843716) (lf 3441021) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 65424633159703) (lf 1026915279751708712) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716439) (lf 8043744296414825070664) (lf 16577716439) (lf 16577716439)) (node (lf 974899) (lf 1071961174314958860) (lf 974899) (lf 974899))) (node (node (lf 85837127663781805736280076) (lf 1008900880973791243) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187618913386528) (lf 136347495776296) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321693) (lf 9150621008329054142554) (lf 6510321693) (lf 6510321693)) (node (lf 1941725) (lf 972881983854805024) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335435) (lf 3391789) (lf 936856487383924804) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1008926172627337306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335817) (lf 8043681236124437119030) (lf 14564335817) (lf 14564335817)) (node (lf 59930430972003) (lf 1130496975964553252) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 7822284264148849655836) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 9150593969139103825978) (lf 14027448521) (lf 14027448521)) (node (lf 13355938164705535279146) (lf 1130525566220091472) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14563942551) (lf 819740897712504843) (lf 14563942551) (lf 14563942551)) (node (lf 9076653868811560468630) (lf 1008908577555300392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495457864) (lf 1026930673317609544) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 991349) (lf 114361960628244) (lf 991349) (lf 991349))) (node (node (lf 10805829783) (lf 981884783653765174) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119008) (lf 837764095804915756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510338135) (lf 1130514566271811592) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 828759099599880230) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 8560262135479863541828) (lf 9463472261)) (node (lf 10920940892388331913224) (lf 125351439925259) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175256455500754599946) (lf 8486466144289054965814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1062977070777794724) (lf 1071947978631921702) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5435957261) (lf 3457383) (lf 5435957261) (lf 5435957261)) (node (lf 4362477609) (lf 8043735265026314502172) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 909415) (lf 1071957875511640072) (lf 909415) (lf 909415))) (node (node (lf 50031738724379) (lf 85771235967004) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584825526706189451290) (lf 1008916274136809512) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14564368585) (lf 8412724220483030745172) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 828755800259641370) (lf 16712130743) (lf 16712130743))) (node (node (lf 106113677910173) (lf 1035930178205564986) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 1130534357749841932) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244301) (lf 936849888971980842) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9731907717) (lf 3408201) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 981870486713860124) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 1116992771199942710) (lf 14027366541) (lf 14027366541)) (node (lf 7047274597) (lf 1130517867491098672) (lf 7047274597) (lf 7047274597))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 9150566931048665137180) (lf 1499315) (lf 1499315)) (node (lf 120960574963908) (lf 8412724209487914467392) (lf 120960574963908) (lf 120960574963908)) (node (lf 7449944145) (lf 855771899526119436) (lf 7449944145) (lf 7449944145))) (node (node (lf 8043618171440365453450) (lf 7113867271) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 117654858416168) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 1008923971389489238) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315186360) (lf 1071961175254482970) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885984291) (lf 105560230330379) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 8486484153190006341676) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179345) (lf 138001058545686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 1071961176730878000) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 999910180299456586) (lf 155655)) (node (lf 11611185285) (lf 1117009265149542484) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 9150422830154240180278) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181475939) (lf 1130493677161185312) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 3227993) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 8264961085922410414108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 9150539925943575281722) (lf 14966989007) (lf 14966989007)) (node (lf 136355080093924) (lf 138003206357080) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10256777044238822162438) (lf 3359103) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1396180759362191382) (lf 864791188308672552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1777753) (lf 963880278534307912) (lf 1777753) (lf 1777753)) (node (lf 13651122103079349665842) (lf 101165404733460) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120957017759898) (lf 94565113888779) (lf 120957017759898) (lf 120957017759898)) (node (lf 175926222913568) (lf 7822239236948668891180) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853205) (lf 1035951066711900256) (lf 14832853205) (lf 14832853205)) (node (lf 25636552798) (lf 7674728328156437577760) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1597603) (lf 3522861) (lf 1044949475510779984) (lf 1597603)) (node (lf 126456052433063) (lf 1035947770391609434) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270217) (lf 900819988146356278) (lf 14564270217) (lf 14564270217)) (node (lf 57731139018789) (lf 138001461313572) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8412580074508629049372) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 9150620990736868098106) (lf 14027399313) (lf 14027399313)) (node (lf 7315742821) (lf 1130534363252768862) (lf 7315742821) (lf 7315742821))) (node (node (lf 12416458889) (lf 864776894657298443) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 1116994970222805032) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 1117002666804592712) (lf 136903762043093) (lf 136903762043093)) (node (lf 991351) (lf 6493992586751244533782) (lf 991351) (lf 991351))) (node (node (lf 12819095707) (lf 100064887128118) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 7896071249239915102252) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 1130485979237498892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3449251) (lf 882806693175001126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 8781623070961850581072) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 126450951569419) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 8412697182392592056374) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798886) (lf 138001461362730) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 954848890023739420) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 9150539929242110165056) (lf 14698569923) (lf 14698569923)) (node (lf 7449960551) (lf 8560172030501967134728) (lf 7449960551) (lf 7449960551))) (node (node (lf 85232590831888008332066826) (lf 94560953106443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 1117002666804314152) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 8486529211176512684116) (lf 16711950553) (lf 16711950553)) (node (lf 1117028512710705334) (lf 8781415875692177211418) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805813393) (lf 1116994971498381370) (lf 10805813393) (lf 10805813393)) (node (lf 11953868501719538221060) (lf 8412670155297269645356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332690051105) (lf 137999849668628) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211535) (lf 999903582290165802) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 33538124898341) (lf 85769020833820) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906414733) (lf 8043645209526441345082) (lf 15906414733) (lf 15906414733)) (node (lf 7047274569) (lf 1071953476190060592) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 9150593952646429409308) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 1026926275271098432) (lf 48934106587159) (lf 48934106587159)) (node (lf 7315529777) (lf 7453232280287582666764) (lf 7315529777) (lf 7315529777))) (node (node (lf 18143888236557) (lf 136348770959400) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 1035947767908483112) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 9150611998930776129622) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 828753601639006240) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 954873081494143048) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 8486511174787770613804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025113761) (lf 1130525562327777302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 8560262124484747264048) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 1044949475108126800) (lf 548883)) (node (lf 1026915284114751620) (lf 1026938372113596502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 8043645207327418089526) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913024067) (lf 101165808132128) (lf 6913024067) (lf 6913024067))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8265123232001670463546) (lf 16040714443) (lf 16040714443)) (node (lf 61030211084331) (lf 138004682752110) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 1008906378532012072) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 8486484168583169130568) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 936836688792256532) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 837769595577647158) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8486322023603420708908) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843421) (lf 9150621013826612281444) (lf 1843421) (lf 1843421)) (node (lf 17248821441) (lf 828759099465662500) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1044957172092174430) (lf 1409359877)) (node (lf 26940786663433) (lf 1117012563684425818) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 8265096208204882935862) (lf 119310502109321) (lf 119310502109321)) (node (lf 107598678076773038304034852) (lf 792724801734443046) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 7896107269240841109532) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8043681241621995257920) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 828752500516749320) (lf 7315693613) (lf 7315693613))) (node (node (lf 101165808402568) (lf 963856091493089308) (lf 101165808402568) (lf 101165808402568)) (node (lf 16711688377) (lf 981890277923356712) (lf 16711688377) (lf 16711688377)) (node (lf 15101272279) (lf 8486466160781729382484) (lf 15101272279) (lf 15101272279)) (node (lf 974951) (lf 104465953898518) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 900822189384204346) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 864785693569187884) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1130494775330652172) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3506497) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 136347495776263) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832771275) (lf 8412724203990356328502) (lf 14832771275) (lf 14832771275)) (node (lf 15638257831) (lf 1130531061228175402) (lf 15638257831) (lf 15638257831))) (node (node (lf 10805715085) (lf 3375473) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8412679153700431380508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076869) (lf 8486466149786613104704) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040902830) (lf 101164465160204) (lf 16040902830) (lf 16040902830))) (node (node (lf 120407060603027) (lf 109960491499560) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126004372998013082) (lf 1026937269984591912) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52233044189211) (lf 9150621005030519259220) (lf 52233044189211) (lf 52233044189211)) (node (lf 1693419988264583256) (lf 972878684917268506) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123705863938193) (lf 963875882702389312) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 8043744281021662281772) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332555800609) (lf 138003608223764) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178773) (lf 7969930282029413957674) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155211) (lf 3260753) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298791052) (lf 9150449853951027707962) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7047258185) (lf 138002266783818) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 9150620974244193681436) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1116998268758081600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657385143260282928) (lf 828759097855049740) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 33537051025429) (lf 837764098019508268) (lf 33537051025429) (lf 33537051025429)) (node (lf 7084410014100092207262) (lf 1035951066443415592) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224371956933029609626) (lf 8412724223781565628506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 892989) (lf 8560081971703559094304) (lf 892989) (lf 892989))) (node (node (lf 12013854883) (lf 1035937874786959432) (lf 12013854883) (lf 12013854883)) (node (lf 15503909065) (lf 1026915280154820652) (lf 15503909065) (lf 15503909065)) (node (lf 141302345441489) (lf 1130493676758532122) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375389) (lf 107764891713604) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1071975470918910040) (lf 1204357)) (node (lf 56628540153895) (lf 117657073172566) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 864791191127326774) (lf 14027399365) (lf 14027399365)) (node (lf 15369789603) (lf 1130517866417356832) (lf 15369789603) (lf 15369789603))) (node (node (lf 385031) (lf 3539291) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 8412553052910864777244) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 61030076604459) (lf 1130522267282505802) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782145171) (lf 85764591550475) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1116992771199516712) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 8486511190180933402696) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 12752191508) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 900819985864507403) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 7822257251347178405932) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810589) (lf 1130494775062216712) (lf 1810589) (lf 1810589)) (node (lf 3195139) (lf 104465954013220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 7969930296323065118788) (lf 2483134469)) (node (lf 57727112224777) (lf 123154631311456) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 9150539923744552026166) (lf 128107668906121) (lf 128107668906121)) (node (lf 1062977070778040516) (lf 138001461329958) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 8486403079600620503068) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151123) (lf 900825485704495168) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 104465953783816) (lf 1957999) (lf 1957999))) (node (node (lf 972878685320429704) (lf 1008892087766876188) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 32439015923739) (lf 1116998268757737512) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493385) (lf 8412697198885266473044) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986798647) (lf 1071961174986047510) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625612834976808796176) (lf 981886982677020730) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 1008928926708973774) (lf 138001461116940) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293449) (lf 828759099868315690) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 819740897712603164) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832722061) (lf 1026920777712959542) (lf 14832722061) (lf 14832722061)) (node (lf 16040911015) (lf 104465416757296) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 8265123215508996046876) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 8412697187890150195264) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407076245678) (lf 828747003226963980) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073868947) (lf 123154631229480) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124077) (lf 981902372551442472) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 981902373625217110) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185305) (lf 936853186433122330) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15101075617) (lf 1026926274868150283) (lf 15101075617) (lf 15101075617)) (node (lf 14295834821) (lf 963864885371519020) (lf 14295834821) (lf 14295834821)) (node (lf 12986944728738600452128) (lf 1130493676490096662) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326229) (lf 972878686393663536) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 774704904928591900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 8265042167208377647162) (lf 5436465227) (lf 5436465227)) (node (lf 57731139051561) (lf 122058139672670) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (node (lf 1458340) (lf 954857684640038952) (lf 1458340) (lf 1458340)) (node (lf 16577667287) (lf 8412670170690432434248) (lf 16577667287) (lf 16577667287)) (node (lf 958547) (lf 1044936278015803404) (lf 958547) (lf 958547))) (node (node (lf 33537319477269) (lf 963864884028997643) (lf 33537319477269) (lf 33537319477269)) (node (lf 864796144030826654) (lf 125351439925288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321755) (lf 8486529214475047567450) (lf 6510321755) (lf 6510321755)) (node (lf 2056429) (lf 999900283084193824) (lf 2056429) (lf 2056429))) (node (node (lf 8338730055520019054755) (lf 963886877818667092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663258818) (lf 1116987273641803820) (lf 126457663258818) (lf 126457663258818)) (node (lf 9445746397716005191888) (lf 1130500273828397082) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 122058542874718) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 972885284000301124) (lf 155653)) (node (lf 11611185315) (lf 116555346771979) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 8264979114614571089974) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746396616225063072) (lf 999883787524096026) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 95118293082253) (lf 3490135) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 7822239228152575868956) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 8043735281518988918842) (lf 7449862223) (lf 7449862223)) (node (lf 128108608659657) (lf 138001864179780) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 1396146124410372118) (lf 1035922479140667432) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14967038103) (lf 8265105225299742343240) (lf 14967038103) (lf 14967038103)) (node (lf 811091) (lf 7969876222341210996748) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 1008900883859898412) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223011888) (lf 6863008545114027376684) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820701) (lf 1117012562409242714) (lf 6241820701) (lf 6241820701)) (node (lf 140754267504860) (lf 999903581619077152) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 1597579) (lf 3440941) (lf 1071967774740168778) (lf 1597579)) (node (lf 100067236438178) (lf 1026940568519524363) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638077641) (lf 8265042165009354391606) (lf 15638077641) (lf 15638077641)) (node (lf 57731139264581) (lf 792723702222815268) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187979) (lf 3375457) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 7896071240443822080028) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 1026922976736215098) (lf 15101206735) (lf 15101206735)) (node (lf 13355929156955920744490) (lf 1130534362313244752) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 12416376969) (lf 819740903416971292) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 1026922976333217832) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987481672) (lf 9150611991234194735176) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 958565) (lf 127556100358164) (lf 958565) (lf 958565))) (node (node (lf 12819112095) (lf 1008906378532012043) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231053472) (lf 9150422824656682041388) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6376087639) (lf 1130531058946473992) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 7453277330577507614758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 7969930299621600002122) (lf 11074084997)) (node (lf 1400875) (lf 125353654567012) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 963870382929657910) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 3359083) (lf 2214731785) (lf 2214731785)) (node (lf 4362477585) (lf 8265096193911231774748) (lf 4362477585) (lf 4362477585)) (node (lf 14698602707) (lf 8412670166292385923136) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 1044939576282251272) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738740763) (lf 1116978477548142603) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 1026930672914726952) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885013) (lf 8486511196778003169364) (lf 16711885013) (lf 16711885013)) (node (lf 16577781975) (lf 855777398023864346) (lf 16577781975) (lf 16577781975))) (node (node (lf 123705863954589) (lf 102261695397899) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021443) (lf 7896161321232462676012) (lf 55531042021443) (lf 55531042021443)) (node (lf 1004422578034032798) (lf 137998775795732) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260685) (lf 999900283755282474) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490004101) (lf 3490121) (lf 13490004101) (lf 13490004101)) (node (lf 33538393350187) (lf 1008892084880736284) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832771213) (lf 7379562422871689527354) (lf 14832771213) (lf 14832771213)) (node (lf 66527500755045) (lf 1130525564072607792) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 8412724189696705167388) (lf 1532083) (lf 1532083)) (node (lf 120960776315076) (lf 8486511185782886891584) (lf 120960776315076) (lf 120960776315076)) (node (lf 7449944113) (lf 7969714092754625363980) (lf 7449944113) (lf 7449944113))) (node (node (lf 8043618172539877081226) (lf 7113867275) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 1117010363385823272) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765570287405265141786) (lf 9150593984532266614870) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058410315055288) (lf 8191264180520473935898) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2886000675) (lf 105562445267008) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 981879283881033772) (lf 14295801989) (lf 14295801989)) (node (lf 141302345490649) (lf 138001461198870) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 7969903263730184568880) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286727) (lf 3227943) (lf 1044946176573243466) (lf 286727)) (node (lf 15369347237) (lf 981902375839809622) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778806339) (lf 1130494776672829472) (lf 6778806339) (lf 6778806339))) (node (node (lf 10537246853) (lf 3277145) (lf 10537246853) (lf 10537246853)) (node (lf 1062946280693907596) (lf 8412535038512355262492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 8265105217603160948794) (lf 16040730831) (lf 16040730831)) (node (lf 128108541542600) (lf 138003609010270) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10256777044239291965446) (lf 3383707) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512780695877238806) (lf 900819985864507432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 9150548940839411433544) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 104463939616788) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084556) (lf 94567328989228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441187618913386528) (lf 8043600165833586163756) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810651) (lf 9150621011627589025888) (lf 1810651) (lf 1810651)) (node (lf 25636487262) (lf 7969876233336327274528) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 873787397950750852) (lf 3178801) (lf 999917877283504216) (lf 873787397950750852)) (node (lf 26940786663461) (lf 119853881704459) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 9150485880549023481910) (lf 15638012041) (lf 15638012041)) (node (lf 107598678076773038304280644) (lf 1130514568150859812) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302667) (lf 3514795) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 864776897476165660) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 1116994970223198266) (lf 15101206673) (lf 15101206673)) (node (lf 7315742765) (lf 1044909887320129544) (lf 7315742765) (lf 7315742765))) (node (node (lf 14563942537) (lf 954848888546885643) (lf 14563942537) (lf 14563942537)) (node (lf 136902151184567) (lf 900825483422728232) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 8043744303011894837332) (lf 14564384981) (lf 14564384981)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 1116992771199516683) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 8043645201829859950636) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195735) (lf 1130488178260787212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8560289163674697580624) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 126453166194790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698504387) (lf 8486484158687564480566) (lf 14698504387) (lf 14698504387)) (node (lf 15638257891) (lf 1130514568553513002) (lf 15638257891) (lf 15638257891))) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 8043744292016778559552) (lf 14698569875) (lf 14698569875)) (node (lf 7449960527) (lf 7969930263337716285448) (lf 7449960527) (lf 7449960527))) (node (node (lf 102815008792731) (lf 100064886702120) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 963886874261880872) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1026937270387376212) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 104465953931290) (lf 2039929) (lf 2039929))) (node (node (lf 12953329821) (lf 900825483422728203) (lf 12953329821) (lf 12953329821)) (node (lf 11953940559313576148996) (lf 8486457131592242069548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018385) (lf 138000118136852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 1071961176328224810) (lf 3244303) (lf 3244303)))) (node (node (node (lf 221195) (lf 3342667) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1116978477548240924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298791108) (lf 8265006138411358617658) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7047274537) (lf 1130534360165761072) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1026906484061798428) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 9150611986836148224064) (lf 52232775720983) (lf 52232775720983)) (node (lf 7047094321) (lf 855777397084340236) (lf 7047094321) (lf 7047094321))) (node (node (lf 33537319477275) (lf 819749693805658123) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115691372703) (lf 119853881704488) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 1035945569153761366) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 7674593220167616217120) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 981894679258415176) (lf 12013838499) (lf 12013838499)) (node (lf 14430052547) (lf 1008900881645305900) (lf 14430052547) (lf 14430052547)) (node (lf 141302345490593) (lf 1130531059885998102) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244315) (lf 8781623053369664536624) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3522857) (lf 1071971072872398928) (lf 548899)) (node (lf 1368103) (lf 1035945568885194763) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 8265006136212335362102) (lf 57729796874249) (lf 57729796874249)) (node (lf 6913024035) (lf 138001058627616) (lf 6913024035) (lf 6913024035))) (node (node (lf 253969) (lf 3440987) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 7379535384781250838556) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 8412697184591615311930) (lf 1827023) (lf 1827023)) (node (lf 59930565173323) (lf 1130522266879852612) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 1026920777309929512) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 981894677043822664) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 999887084514967572) (lf 2056419) (lf 2056419))) (node (node (lf 2214846491) (lf 864791188308672523) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 819749697295401004) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304989) (lf 1117018059967381604) (lf 15101304989) (lf 15101304989)) (node (lf 141303889002688) (lf 855780697229885476) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 1071978769856446558) (lf 2483101701)) (node (lf 57727649128487) (lf 1026943869671735392) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 8412670160794827784246) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307766132933) (lf 1130500274633703462) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8043681221830785957916) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8265042170506912530496) (lf 5839167571) (lf 5839167571)) (node (lf 1941733) (lf 828753600028393480) (lf 1941733) (lf 1941733))) (node (node (lf 118757994446984) (lf 981870486713761803) (lf 118757994446984) (lf 118757994446984)) (node (lf 2039993) (lf 1026926274868150312) (lf 2039993) (lf 2039993)) (node (lf 136903762043081) (lf 963886875604074580) (lf 136903762043081) (lf 136903762043081)) (node (lf 974935) (lf 936849887629803542) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 954865384912748602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 9150449846254446313516) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 1130496974353940492) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 1044936279760633894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 136347495776267) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906513099) (lf 8486511180285328752694) (lf 15906513099) (lf 15906513099)) (node (lf 16040911075) (lf 1130534359763107882) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456909) (lf 3408241) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 8486466129995403804700) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972254741) (lf 963875880487796800) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407076245678) (lf 104463000043532) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073885339) (lf 117657073008680) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126002723126591642) (lf 1035944469373550632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398212635) (lf 1117009263874359380) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988130267224) (lf 999900282681540634) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 123708011454621) (lf 981890277923356683) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295802051) (lf 8265105209906579554348) (lf 14295802051) (lf 14295802051)) (node (lf 53332287299617) (lf 138004682096660) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 104465954111536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1269899) (lf 3342673) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 8043555121041219354652) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970471896088716) (lf 7822320309438543102010) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7047258153) (lf 114361558278224) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 12416606373) (lf 1116978477548781596) (lf 12416606373) (lf 12416606373)) (node (lf 14564384979) (lf 7896161336625625464904) (lf 14564384979) (lf 14564384979)) (node (lf 1657384043480219696) (lf 104465953816588) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 51129237069845) (lf 864785690750451723) (lf 51129237069845) (lf 51129237069845)) (node (lf 864796144299327662) (lf 123152416636968) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224362949183415074970) (lf 8486511200076538052698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 761917) (lf 104465953980448) (lf 761917) (lf 761917))) (node (node (lf 15235080355) (lf 109958276907019) (lf 15235080355) (lf 15235080355)) (node (lf 15503909059) (lf 9150611975841031946284) (lf 15503909059) (lf 15503909059)) (node (lf 123709622460577) (lf 1130494776270176282) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 111063426596938) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1044957171689521246) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1117010363385823243) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 9150449851752004452406) (lf 14564270277) (lf 14564270277)) (node (lf 15504007363) (lf 1130525562998865952) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3178845) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 837755299711893532) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 8412724206189379584058) (lf 5436465225) (lf 5436465225)) (node (lf 58830516477995) (lf 1130525565817438282) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 963870386419851410) (lf 85771235426332) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 900822184887795752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1008916274808094792) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859763) (lf 114361557975060) (lf 1859763) (lf 1859763))) (node (node (lf 6375596059) (lf 900819990360948790) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 8043618180232095678508) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1044936279626416164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8191291225207982391364) (lf 4630618117)) (node (lf 57727649128457) (lf 1117015860944044043) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 8043744286519220420662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1062977070778040484) (lf 1130514568285077542) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1140957193) (lf 3359079) (lf 1140957193) (lf 1140957193)) (node (lf 3288703017) (lf 900805694495195164) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 9150485886046581620800) (lf 14430150867) (lf 14430150867)) (node (lf 7449960551) (lf 936849886690279432) (lf 7449960551) (lf 7449960551))) (node (node (lf 118759605141640) (lf 1035913683047514123) (lf 118759605141640) (lf 118759605141640)) (node (lf 1414163272303001642) (lf 954873077803057192) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136904298930389) (lf 8486484175180238897236) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986667575) (lf 828750302701420570) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756950164884652048) (lf 1008908580441292858) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1859779) (lf 8412616112101741101100) (lf 1859779) (lf 1859779)) (node (lf 8265145767599913156766) (lf 1130514566540247052) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326217) (lf 855780697632538666) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837764100167843978) (lf 837755296490520604) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15906463885) (lf 9150611981338590085174) (lf 15906463885) (lf 15906463885)) (node (lf 16577781927) (lf 138001461411888) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940553) (lf 3539313) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 8412697168098940895260) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573217476) (lf 8486484164185122619456) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7449976937) (lf 855768600991186956) (lf 7449976937) (lf 7449976937))) (node (node (lf 6862900449933387776138) (lf 125353654517800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124061) (lf 1008923970718318632) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 9150566962934502342742) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956185273) (lf 972881983452151834) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8265006124671624773776) (lf 1026926277485690944) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369576645) (lf 9150548925446248644652) (lf 15369576645) (lf 15369576645)) (node (lf 12986944727638820388896) (lf 1130494776001740822) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162391) (lf 999900284157935664) (lf 3162391) (lf 3162391)))) (node (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 9150359765465805717532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 8412616119798322495546) (lf 6376005711) (lf 6376005711)) (node (lf 8121032777) (lf 138003608961118) (lf 8121032777) (lf 8121032777))) (node (node (lf 1243008891726479364) (lf 3375485) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1507492) (lf 963864884028997672) (lf 1507492) (lf 1507492)) (node (lf 14564384919) (lf 8486457146985404858440) (lf 14564384919) (lf 14564384919)) (node (lf 958515) (lf 1071957875780075532) (lf 958515) (lf 958515))) (node (node (lf 51129505521685) (lf 963864887586111532) (lf 51129505521685) (lf 51129505521685)) (node (lf 860289795624386718) (lf 1117018059967332392) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869909) (lf 1026940568922259546) (lf 6241869909) (lf 6241869909)) (node (lf 2056413) (lf 1044936279357980704) (lf 2056413) (lf 2056413))) (node (node (lf 1351717) (lf 981901276328181844) (lf 1351717) (lf 1351717)) (node (lf 126458200129730) (lf 7084387493895012302902) (lf 126458200129730) (lf 126458200129730)) (node (lf 8302034753247350751392) (lf 138001058578458) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178785) (lf 127556101013608) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 999906881764573252) (lf 286725)) (node (lf 125905692565667) (lf 116557561544788) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 8412553067204515938358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859683) (lf 1130525562596212762) (lf 1859683) (lf 1859683))) (node (node (lf 10537279629) (lf 3178841) (lf 10537279629) (lf 10537279629)) (node (lf 97318390243469) (lf 7896026204447548293148) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 8265096210403906191418) (lf 14027448523) (lf 14027448523)) (node (lf 136904835915977) (lf 138002266832970) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10256632915856606773254) (lf 3506557) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1396180759362289702) (lf 94565113888808) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577650839) (lf 8412679177889687191624) (lf 16577650839) (lf 16577650839)) (node (lf 811059) (lf 7969903243938975268876) (lf 811059) (lf 811059))) (node (node (lf 121506840682637) (lf 1035922479140667403) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223011872) (lf 7084369473998944649260) (lf 175926223011872) (lf 175926223011872)) (node (lf 12839366271999406669852) (lf 1026943867457142880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 210014640652382) (lf 1044939577892864032) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1335443) (lf 3457325) (lf 972891881472720976) (lf 1335443)) (node (lf 126455515504802) (lf 1026940571136852058) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399305) (lf 8412616117599299239990) (lf 14027399305) (lf 14027399305)) (node (lf 59930162520133) (lf 1130500274499485732) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 8043645193033766928412) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 9150611983537613340730) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941613) (lf 1044957167193227358) (lf 1941613) (lf 1941613))) (node (node (lf 14563860617) (lf 837755296490422283) (lf 14563860617) (lf 14563860617)) (node (lf 1515703) (lf 1035930175722176552) (lf 1515703) (lf 1515703)) (node (lf 123709622509781) (lf 1035937872572366920) (lf 123709622509781) (lf 123709622509781)) (node (lf 958549) (lf 999913472794427412) (lf 958549) (lf 958549))) (node (node (lf 14966595743) (lf 1008906381418037302) (lf 14966595743) (lf 14966595743)) (node (lf 1153027619828400288) (lf 7379562415175108132908) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6376087631) (lf 1130534357481406472) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 8781442903887011250214) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 8191291228506517274698) (lf 13221568645)) (node (lf 58827831877675) (lf 1117018059967332363) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519692063694858) (lf 9150548930943806783542) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61029942616103) (lf 1130500274902138922) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3391851) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 8412670146501176623132) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 8486457142587358347328) (lf 14430134467) (lf 14430134467)) (node (lf 909391) (lf 7674728314962298044424) (lf 909391) (lf 909391))) (node (node (lf 50031738707987) (lf 1116978478823964700) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 1035937872303685672) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 1008922871877861460) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781943) (lf 7969759136447480545306) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953329823) (lf 102263910383674) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 8043735273822407524396) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 137999044263956) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 1044936280029069354) (lf 3326221) (lf 3326221)))) (node (node (node (lf 109960827576452) (lf 3162443) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131661) (lf 1026906483658653724) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513037) (lf 7822284280641524072506) (lf 15906513037) (lf 15906513037)) (node (lf 57731273498665) (lf 1044931878425788464) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 8486511165991677591580) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1008911876761583680) (lf 1761367) (lf 1761367)) (node (lf 7449747505) (lf 6493992581253686394892) (lf 7449747505) (lf 7449747505))) (node (node (lf 1286173) (lf 9329000488) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 1008926169741606952) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 8486529212276024311894) (lf 122610245066955) (lf 122610245066955)) (node (lf 1121531562716496056) (lf 8781650062872800903194) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3422904355) (lf 1116998268757737483) (lf 3422904355) (lf 3422904355)) (node (lf 15369543813) (lf 9150566939844758159404) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179297) (lf 1130514567211335702) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 7969930285327948841008) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 972891881070067792) (lf 155659)) (node (lf 125905692565637) (lf 1008923970718318603) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 7822284278442500816950) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778806307) (lf 1130496975696117792) (lf 6778806307) (lf 6778806307))) (node (node (lf 11610988677) (lf 3342681) (lf 11610988677) (lf 11610988677)) (node (lf 1062944631225090188) (lf 8486322014807327686684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695947) (lf 963872581952913466) (lf 1695947) (lf 1695947)) (node (lf 136355080093896) (lf 138004280098920) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 84023517546408279781031942) (lf 3408255) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 954863182198259752) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 8265123239698251857992) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 101165807435796) (lf 2023651) (lf 2023651))) (node (node (lf 120956816408716) (lf 1116987273641295883) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691389105) (lf 8264961094718503436332) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 1117015860944126048) (lf 14832853149) (lf 14832853149)) (node (lf 17249018081) (lf 8191237162221244547104) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1044953873557291096) (lf 1089541)) (node (lf 22542605918217) (lf 119856096428122) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 7896161326730020814902) (lf 114912455598217) (lf 114912455598217)) (node (lf 107598678076773038304280612) (lf 1130525563267301412) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433739) (lf 3539297) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 9150449837458353291292) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 7822320312737077985344) (lf 123709085524113) (lf 123709085524113)) (node (lf 893029) (lf 828747002958528520) (lf 893029) (lf 893029))) (node (node (lf 14564139169) (lf 954848892238331932) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 954868679756480552) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509769) (lf 8265105231896812109908) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 828759098526138390) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 1116992772475125814) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 8265006130714777223212) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195727) (lf 1130491476795719692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3440961) (lf 8781650092559614853200) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1117019159478976523) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 981884781439172662) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927463) (lf 1130517867088445482) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219409) (lf 3539307) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 8043744272225569259548) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 8265105220901695832128) (lf 1744981) (lf 1744981)) (node (lf 7449960495) (lf 8560226073697495678984) (lf 7449960495) (lf 7449960495))) (node (node (lf 120407194837147) (lf 102263909990440) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998078634) (lf 981901273039798312) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9150593986187843240136) (lf 9150611997831264501844) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 13872496543863466164312) (lf 882806692369694746) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813469) (lf 954868679756480523) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910847266820) (lf 954857686116761644) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 53332690018337) (lf 16845881364) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260687) (lf 7969903260431649685546) (lf 3260687) (lf 3260687)))) (node (node (node (lf 352267) (lf 3178833) (lf 352267) (lf 352267)) (node (lf 33538124898317) (lf 6715389547731715719196) (lf 33538124898317) (lf 33538124898317)) (node (lf 990906280788394124) (lf 8412580091001303466042) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 66527500754985) (lf 12752191605) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9150611967044938924060) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 1035933474525855808) (lf 65427317907479) (lf 65427317907479)) (node (lf 1657385143260479568) (lf 7453250294686092181516) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 51129505521691) (lf 819749699509993516) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911309487) (lf 1117012562409111592) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956933029675210) (lf 9150621006130030886998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 958557) (lf 8781415878990712094752) (lf 958557) (lf 958557))) (node (node (lf 15235063971) (lf 1026930675532202056) (lf 15235063971) (lf 15235063971)) (node (lf 15503794371) (lf 9150593961442522431532) (lf 15503794371) (lf 15503794371)) (node (lf 123709890961617) (lf 1130534358420930582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 8560289146082511536176) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 999917876880851032) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 1035945571368353878) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745161) (lf 8412580088802280210486) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504023779) (lf 138001461280800) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 3473755) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8043618171436002656284) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 8486484160886587736122) (lf 1958095) (lf 1958095)) (node (lf 59930565173291) (lf 1130534361507938372) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841255) (lf 1035927976698888232) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 9150566955237920948296) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056403) (lf 792723697592205332) (lf 2056403) (lf 2056403))) (node (node (lf 2214846487) (lf 864791193341919286) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 9150404810258172526636) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810645) (lf 1117019159479009382) (lf 1810645) (lf 1810645)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 1071984267414585448) (lf 4630585349)) (node (lf 57727112241161) (lf 1035951066443415563) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 8486457137089800208438) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307766132901) (lf 101166210785318) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 8265042150715703230492) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 8412616123096857378880) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909))) (node (node (lf 118759605141654) (lf 981870490002604060) (lf 118759605141654) (lf 118759605141654)) (node (lf 16711688377) (lf 1035933474257109032) (lf 16711688377) (lf 16711688377)) (node (lf 14564384969) (lf 9150548947436481200212) (lf 14564384969) (lf 14564384969)) (node (lf 974903) (lf 1071957876451164182) (lf 974903) (lf 974903))) (node (node (lf 1318945) (lf 963872584167505978) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 7822320301741961707564) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1130500272888872972) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 136348770959466) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027415693) (lf 1008906379203444790) (lf 14027415693) (lf 14027415693)) (node (lf 15504007335) (lf 101166881873968) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 3441009) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 963856089278496796) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632900) (lf 9150548936441364922432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040706222) (lf 6125012663782550487052) (lf 16040706222) (lf 16040706222))) (node (node (lf 102815008776339) (lf 119856096297000) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227823600260169882) (lf 116555346772008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905947) (lf 8412697199984778100822) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956299961) (lf 1071957876719599642) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12953329809) (lf 981890281211904064) (lf 12953329809) (lf 12953329809)) (node (lf 15369543875) (lf 8412679162496524402732) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600517712) (lf 1130488178931875862) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227925) (lf 882806693846089776) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1400971) (lf 3375445) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307651620) (lf 8264916049926136627228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472298741900) (lf 7896107285733515526202) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 66527500738633) (lf 138002669437008) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 945853788618670227) (lf 3539321) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12349489316) (lf 837764092583575592) (lf 12349489316) (lf 12349489316)) (node (lf 14967054551) (lf 8043735289215570313288) (lf 14967054551) (lf 14967054551)) (node (lf 974965) (lf 936849886958714892) (lf 974965) (lf 974965))) (node (node (lf 51129237069837) (lf 900814492802809900) (lf 51129237069837) (lf 51129237069837)) (node (lf 864796144299327646) (lf 1117015860944044072) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956382669815962) (lf 1008926170412744794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711431637323710524) (lf 936849888300892192) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12013887651) (lf 109960491778120) (lf 12013887651) (lf 12013887651)) (node (lf 15503909071) (lf 1035922479409578028) (lf 15503909071) (lf 15503909071)) (node (lf 141302345441441) (lf 765696606900404250) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473693) (lf 114361961480272) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1071978769453793374) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1117010364661170262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 7822320307239519846454) (lf 15638012101) (lf 15638012101)) (node (lf 15504007331) (lf 1130534359092019232) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3211615) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 9150422815860589019164) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 8486511182484352008250) (lf 6510223433) (lf 6510223433)) (node (lf 13355938164705535475786) (lf 1130534361910591562) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10805764233) (lf 774704900767711243) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 954865381221548072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 118759604551700) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 954863185889493046) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 8264979109117012951084) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690034775) (lf 138001058430984) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 6494019617145101828134) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8560226106682844512324) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 1117015862219309152) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 1044961022799544484) (lf 1130517866820010022) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731789) (lf 3408231) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 9150485866255372320796) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 7896161332227578953792) (lf 14698586323) (lf 14698586323)) (node (lf 909419) (lf 999900281473581064) (lf 909419) (lf 909419))) (node (node (lf 1269787) (lf 85769020735495) (lf 1269787) (lf 1269787)) (node (lf 1414163272303001626) (lf 963880277192015912) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101272277) (lf 981901274113589332) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 855771900465643546) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756967207516225552) (lf 1026922978950807610) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973726) (lf 1130517865075179532) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178765) (lf 104465954062378) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3260741) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 837765199679471754) (lf 900805692213231644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832771269) (lf 1035927976967716918) (lf 14832771269) (lf 14832771269)) (node (lf 9076870068535266394278) (lf 1130511270421233712) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 8486484144393913319452) (lf 3691405331) (lf 3691405331)) (node (lf 120960776315090) (lf 981890278997311552) (lf 120960776315090) (lf 120960776315090)) (node (lf 7449976913) (lf 7453178237092054122508) (lf 7449976913) (lf 7449976913))) (node (node (lf 8043492070650799079562) (lf 126450682626059) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575917) (lf 1026938369496236072) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625000986) (lf 8412724221582542372950) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 136904835801273) (lf 999903581216423962) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1335331) (lf 1035933474257109003) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 8265123224305089069100) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212113) (lf 1130496975025029142) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 1044936280431722544) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9887580933094851559428) (lf 3490133) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90673421238059478307602444) (lf 6863008536317934354460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 8486403096093294919738) (lf 7449747535) (lf 7449747535)) (node (lf 8121032745) (lf 138004280049768) (lf 8121032745) (lf 8121032745))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 981879282806915112) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 954873079279550536) (lf 14967038163) (lf 14967038163)) (node (lf 974947) (lf 909831587729326092) (lf 974947) (lf 974947))) (node (node (lf 33537319477261) (lf 981879282806915083) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581121) (lf 126450951569448) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 9150612001129799385178) (lf 6241869853) (lf 6241869853)) (node (lf 2105581) (lf 1071957877122252832) (lf 2105581) (lf 2105581))) (node (node (lf 55528357437477) (lf 1008922874092453972) (lf 55528357437477) (lf 55528357437477)) (node (lf 126458200178888) (lf 7379535399074901999670) (lf 126458200178888) (lf 126458200178888)) (node (lf 9445746397716005191840) (lf 138001461231642) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 130854635896942) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 1044942878038360132) (lf 548869)) (node (lf 15369281699) (lf 1117009263874179083) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 837769593363054646) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611021453) (lf 3211609) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 8043600157037493141532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 954865382698156090) (lf 1712335) (lf 1712335)) (node (lf 136904835899593) (lf 138002669486160) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1396180759362289686) (lf 1116987273641295912) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076798002144061571222) (lf 8486466154184659615816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 7969930265536739541004) (lf 679987) (lf 679987))) (node (node (lf 87971467575436) (lf 1035922481624170540) (lf 87971467575436) (lf 87971467575436)) (node (lf 1441187618913386528) (lf 7379517379178834346028) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 9150612004428334268512) (lf 15101305051) (lf 15101305051)) (node (lf 25636552814) (lf 1071961175657136160) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1597587) (lf 3506477) (lf 999913479236993104) (lf 1597587)) (node (lf 126456052375714) (lf 1035947767908483083) (lf 126456052375714) (lf 126456052375714)) (node (lf 15638143177) (lf 8486403093894271664182) (lf 15638143177) (lf 15638143177)) (node (lf 59930430971973) (lf 138001058660388) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8265006121918684200988) (lf 11745452199) (lf 11745452199)) (node (lf 15101206729) (lf 1035930175990972474) (lf 15101206729) (lf 15101206729)) (node (lf 893035) (lf 1071978764957499486) (lf 893035) (lf 893035))) (node (node (lf 14564139159) (lf 837755301926486044) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 102261695397928) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 9150620998433449492552) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 828750302432985110) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 100062672109579) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 7822284272944942678060) (lf 1597507) (lf 1597507)) (node (lf 6376087583) (lf 137998104690700) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 104465954029606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8560262142076933308496) (lf 11074117765)) (node (lf 32438747488291) (lf 1117018061242564708) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291233317385788735498) (lf 8265123229802647207990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400242012188368994) (lf 138001058709546) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 5435957257) (lf 3441003) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8486457122796149047324) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 954868681233039424) (lf 14430134419) (lf 14430134419)) (node (lf 909359) (lf 7969876220142187741192) (lf 909359) (lf 909359))) (node (node (lf 85231410240267290920763402) (lf 94560953106439) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 109958276907048) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 9150593983432754987092) (lf 15101272265) (lf 15101272265)) (node (lf 16577650871) (lf 8191120065332397817882) (lf 16577650871) (lf 16577650871))) (node (node (lf 15100813471) (lf 1116994970222805003) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 8265096202707324796972) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690051161) (lf 137999446966292) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162383) (lf 936853187506864170) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138699) (lf 3195211) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 1035913683047612444) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832672909) (lf 7896071256936496496698) (lf 14832672909) (lf 14832672909)) (node (lf 8121032807) (lf 1130531061630828592) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 1008892085552283676) (lf 1466515) (lf 1466515)) (node (lf 52232775721043) (lf 9150593972437638709312) (lf 52232775721043) (lf 52232775721043)) (node (lf 7315726417) (lf 828753600296828940) (lf 7315726417) (lf 7315726417))) (node (node (lf 18143888236565) (lf 136347495235595) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 1026940568519524392) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 1026938369899003990) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058409375531192) (lf 6493992592248802672672) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11208532131) (lf 1116998270033264704) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490641) (lf 1130517865746268182) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162395) (lf 8191291214212866113584) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 999913478834339920) (lf 286739)) (node (lf 15369281669) (lf 1008923973604081750) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 7896071254737473241142) (lf 57730333810761) (lf 57730333810761)) (node (lf 7181492323) (lf 1130500274231050272) (lf 7181492323) (lf 7181492323))) (node (node (lf 11611119757) (lf 3359067) (lf 11611119757) (lf 11611119757)) (node (lf 1062946280693858444) (lf 819740901202378780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 9150548933142830039098) (lf 14966972619) (lf 14966972619)) (node (lf 136355080077512) (lf 130854635348078) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 981884780365135912) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 8412697192288196706376) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 104464342319124) (lf 2023635) (lf 2023635))) (node (node (lf 120957017759884) (lf 1116987274916986924) (lf 120957017759884) (lf 120957017759884)) (node (lf 106115691389089) (lf 8412535047308448284716) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 1035953265735155812) (lf 15101305045) (lf 15101305045)) (node (lf 17249018049) (lf 828753601907441700) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3260721) (lf 1071975471321563224) (lf 872488965)) (node (lf 57727112241189) (lf 1117012562409111563) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 8043735279319965663286) (lf 128107668906181) (lf 128107668906181)) (node (lf 107598678076771388835266596) (lf 1130496976098770982) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695883) (lf 3375461) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7822320292945868685340) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 7896107289032050409536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 892973) (lf 828750301493461000) (lf 892973) (lf 892973))) (node (node (lf 14564139145) (lf 963856087935844363) (lf 14564139145) (lf 14564139145)) (node (lf 1581241) (lf 963875879145439272) (lf 1581241) (lf 1581241)) (node (lf 136904298930391) (lf 8412679184486756958292) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 855780696290361366) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 864793387331960843) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 8412580083304722071596) (lf 1614019) (lf 1614019)) (node (lf 123710025195679) (lf 1130493675819008012) (lf 123710025195679) (lf 123710025195679)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3473729) (lf 8781695132953935151192) (lf 188423)) (node (lf 102816082665643) (lf 1117019160754192486) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027415749) (lf 9150566945342316298294) (lf 14027415749) (lf 14027415749)) (node (lf 16577798375) (lf 1130525563669954602) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 8265105201110486532124) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995625029) (lf 8412679173491640680512) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040902862) (lf 8560262102494514708488) (lf 16040902862) (lf 16040902862))) (node (node (lf 102814874558611) (lf 105557411561483) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998078618) (lf 1008922871206674472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 1035944469642133588) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583272) (lf 936849887898239002) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 106113677893777) (lf 963875879145439243) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490495683) (lf 9150539918246993887276) (lf 13490495683) (lf 13490495683)) (node (lf 53332689952801) (lf 138002265882644) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293455) (lf 8781559999676346351658) (lf 3293455) (lf 3293455)))) (node (node (node (lf 614411) (lf 3244369) (lf 614411) (lf 614411)) (node (lf 33538393350181) (lf 7379472334386467536924) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963874826322060) (lf 864793390150582330) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8121032805) (lf 16845881528) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1035913683316555804) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856315822162) (lf 9150620994035402981440) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1657385143260479536) (lf 8781415867995595816972) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 15944730714125) (lf 837764092583575563) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 1026943867054456872) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029675162) (lf 1117010363385987158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 893021) (lf 828759099197227040) (lf 893021) (lf 893021))) (node (node (lf 11476983971) (lf 1035937872303685643) (lf 11476983971) (lf 11476983971)) (node (lf 14430101705) (lf 8486529189186280128556) (lf 14430101705) (lf 14430101705)) (node (lf 123709890896033) (lf 1130491477735243802) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293467) (lf 8781695110963702595632) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1044953873154637912) (lf 1138821)) (node (lf 30239724216359) (lf 117654858416139) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593321028) (lf 8486367065097252634678) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15369789635) (lf 1130514567882424352) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 3490139) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8264979100320919928860) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 981886980462428218) (lf 16040845519) (lf 16040845519)) (node (lf 59930564976683) (lf 1130517869235929162) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14429905047) (lf 85771235328007) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841239) (lf 100062672109608) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 8412724213885960978504) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 101166210138132) (lf 2056371) (lf 2056371))) (node (node (lf 6375612447) (lf 900819985864507399) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 7379535393577343860780) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 16845881461) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 7969903274725300846660) (lf 1409392645)) (node (lf 26940786647049) (lf 123152416636939) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 954863183674900534) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474179749) (lf 138001058676774) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 927837191354318986) (lf 3506533) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4362477615) (lf 8412616103305648078876) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 8486403099391829803072) (lf 6107619411) (lf 6107619411)) (node (lf 1941677) (lf 8560081958509419560968) (lf 1941677) (lf 1941677))) (node (node (lf 118759605059720) (lf 1008892084880637963) (lf 118759605059720) (lf 118759605059720)) (node (lf 1531963) (lf 105560230330408) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 8265123246295321624660) (lf 16711885015) (lf 16711885015)) (node (lf 7986798679) (lf 1044939577221775382) (lf 7986798679) (lf 7986798679))) (node (node (lf 53330676293661) (lf 981886979388424203) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663171) (lf 7896107278036934131756) (lf 1663171) (lf 1663171)) (node (lf 122610245099679) (lf 138001058463756) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260681) (lf 8781695105466144456742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 774704900767809564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624713357) (lf 9150593966940080570422) (lf 13624713357) (lf 13624713357)) (node (lf 16577847527) (lf 138001058758704) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 3457393) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8265123235300205346880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073901723) (lf 123151745089547) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362575931) (lf 1117009263874179112) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 8486484176279750525014) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905775456473) (lf 909831588668850202) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813457) (lf 1008911876090232843) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 8486466138791496826924) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 1130491477466808342) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277077) (lf 936849889374634032) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1663115) (lf 3391829) (lf 1663115) (lf 1663115)) (node (lf 90673421184014633310388236) (lf 8412490002516081475612) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 8043681238323460374586) (lf 1695823) (lf 1695823)) (node (lf 66527500738601) (lf 138003206307928) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 1507506) (lf 900814488306286632) (lf 1507506) (lf 1507506)) (node (lf 122610110881943) (lf 8265096218100487585864) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 972878683977744396) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 954857688331354156) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 1035953265466703912) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810525) (lf 9150593986731289870426) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 972878685319921696) (lf 2105595) (lf 2105595))) (node (node (lf 15235113123) (lf 1117002668079775816) (lf 15235113123) (lf 15235113123)) (node (lf 117661570236610) (lf 9150620983040286703660) (lf 117661570236610) (lf 117661570236610)) (node (lf 141302345375905) (lf 1130496975293464602) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 118760007991384) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 1071984267011932264) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1008926169741606923) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 7896107283534492270646) (lf 13490495625) (lf 13490495625)) (node (lf 1876069) (lf 1130494776941264932) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3277151) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 7379562406379015110684) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 1008908578226700346) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13355938164705535475754) (lf 1130522267685158992) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 12416458903) (lf 774704907143184412) (lf 12416458903) (lf 12416458903)) (node (lf 9076626847213796245654) (lf 981886979388424232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 8486529204579442917448) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1126035161941164210) (lf 130854232637460) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805829787) (lf 963870385144250422) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119024) (lf 8412553061706957799468) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338139) (lf 138001461084168) (lf 6510338139) (lf 6510338139)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 8191327254005001420868) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 1035953265466703883) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829979639883) (lf 8412679167994082541622) (lf 58829979639883) (lf 58829979639883)) (node (lf 1062975421309026468) (lf 1130525563401519142) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 3424615) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 7896161312436369653788) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 8043735284817523802176) (lf 14295916739) (lf 14295916739)) (node (lf 7449960495) (lf 1044936277747367944) (lf 7449960495) (lf 7449960495))) (node (node (lf 32437539397651) (lf 85769020735499) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414163272302936090) (lf 981894675969933352) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136903762026697) (lf 9150566961834990714964) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130775) (lf 828753601236353050) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829789) (lf 1035930175722176523) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 900814490588217388) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 1130522263121756172) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 909828291207708714) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152083120300038) (lf 3342661) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 954848888546983964) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 9150620988537844842550) (lf 15906513093) (lf 15906513093)) (node (lf 1908841) (lf 1130514568956166192) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 981870487788011548) (lf 3959840787) (lf 3959840787)) (node (lf 118761551708356) (lf 9150566950839874437184) (lf 118761551708356) (lf 118761551708356)) (node (lf 7449976881) (lf 828750301761896460) (lf 7449976881) (lf 7449976881))) (node (node (lf 8043618172539944263818) (lf 126453166161960) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362575901) (lf 1035945568885194792) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955624935450) (lf 8486511197877514797142) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1153058410315186392) (lf 1044939577490210842) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2617548835) (lf 105560230330375) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 8412697176895033917484) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212065) (lf 1130500273559961622) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227927) (lf 1071957878195994672) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9887652990688889487364) (lf 3359063) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 7084369465202851627036) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 900822187169611834) (lf 6375989323) (lf 6375989323)) (node (lf 7047028777) (lf 130854232694894) (lf 7047028777) (lf 7047028777))) (node (node (lf 1243039678052057092) (lf 3416479) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 30239992635415) (lf 1008900880973791272) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 9150539933640156676168) (lf 14430134423) (lf 14430134423)) (node (lf 974931) (lf 1044939576550686732) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 981879286095626284) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221944865) (lf 1117019159478976552) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510321749) (lf 1035947768177016922) (lf 6510321749) (lf 6510321749)) (node (lf 2105565) (lf 936853186835775520) (lf 2105565) (lf 2105565))) (node (node (lf 55528088969221) (lf 1026937272601968724) (lf 55528088969221) (lf 55528088969221)) (node (lf 126458200178882) (lf 7822257256844736544822) (lf 126458200178882) (lf 126458200178882)) (node (lf 9445746397716005126304) (lf 1130514567479771162) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244321) (lf 909834889216999492) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p39611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e8cd9167055a1dec3b58769061a46041bd8223015602cc0c881b1035200a40ee81e7031611348d6879b1c1e37e46da8e251c8a398c72f81690aae09ac539479b809e46dc8d791bf0f3609841328daea37f0a5c70b8dbb1bfe3a6c0648169090645828d7c77b03161da46d98e211bee38347258e4f04e205a42ab8a72a35b06b40559167235a37728a1c2ad2286079c8d7919e8f471e8c05051bd91ce1f7a8ddc6bd166d20c63ef88e70f951e8e3d187cc8f4f1e9c418400b852e1da416291591056002c02787971bba2054868824b23731a646f251b780d601b46fb51b59bf206646ef51ab91ee1f6a8a1d143055a1c5c8d58222a2c3013c8b051b380ae455e05091570f6146c615691af861a088a8a1c779055a01c48d482890ef6006c0128e95228602940d1818901211fb646787ec8f370a6c036876909021a645f1824b102e1e6c3e480a1019237bc2ab8e1aa2871de4156807123520a243bb876b06ee0dec1869143074a072c04851ad804a3a540148769016606c40d6844d1bbe37646ea8de51bd2098434c855717c546ae18682f4a2871ddc3b580a501a2450a8d4c76b03de09728d3c76b071a0c341b950cf85fa0df486747a38f461f8408251a5852a01443b580a122b21f2c1be879f06e6202c17e821aa3470df417e8372a343060c8c4519f8e2e0bda867c2c5219e086a8cec8f90fd1466e3bc876b05160a3c03a82a9233307a412e519791f21f228cac1a30ed60a8c8c9c39106ed46463cb918f8ff606ea751c0e9009e3a8a8a2c7770ed645128c6c1b90142462e8ab87faa3131dac3b4918780e6057a8c2c0a50595460e3cb87b100ad46063b581a3071e0dda8b0c0e901423a8e3e387c90f961e5c3cd879f0ff61fa43ef81bb029216740834e95835244ea24dc2310192458402881b90ff61ffc3cb879f0f8e201c3da80a1043a017c02b8643093600d475190931d2945fe082805722fb1f6c47b87b0a2f70cbc1b95179837203ec8bbc7fd22eb23e43e95173a2e60cbc74051738ed60dcc1928e80a2e3242c46e51678ed601d48b3516f86ae1dd28b6c90d22d723fc4625169901e02843d387cea2b71dac3b4915aa2cf0aa412c51658ed60c3c1c78372a2c71f043cf87d501f545860c8876b0ed2064c0ca8e071bda457e039915aa2bb078c10d515b81d6058a8acc2c5014220ac8abc8f70f8d374e0b38dd2a2ab1da423f9153a1a23a728a8c5310a0d453e052914d814e0dea8a5c2ad2293079c11151479222235e37787ab8f56235a8a2c0a701b2450e1d28376a2831ca43c3906b0e9910b6022842ca27f1dec38a83dd09b544f624c846aa2771dac3b4906f80e6058a1bac72920dd0dce1ba80b106e544e60598376a26f0f6441cc59509b51eb63d6883883e714a43b141f183e207cc38f50eb8b3243aa89ac6850ebd44ce4248384a263045c18f512f810a11d2896c7290f1144ae0e4818ea1e343c441d47a991da1ea4894c84d0705449e39b84eea24b0b8417b51238e820c9c3b151218e821e3c1958762a23f21441c2511da17a00aa88dc7af109144662eb87250966229c43c84d6a22f07a40238210a22b12ec29484dca2271cd43c45111870a0c1c4248833921620ca887c0b50b8144360d88378a2170b8c884c33305ed441e2ea887711fe2292882c4bb0a56440e2cb84dca20302d41bc50ff898614ac2c484dca1fb0cbc17b50fb85c60bda87cc7210ea143de2c58782a1eb1cfc29b90f38f1e0cc43b148e191c21c2243cc8ef10f1210e44b88ab1085223e485888ea1e3242c474487f921621fa877c76b069e0d441778256a1db166404281d1031543ae0e78085031543a63899086a1cf0aa412a50e5854e095a871c5950d660f8423550e18f0a1bb486fc9091216234286ec5d521b723b447788a6a1b318e43c084daa1af1cd418250d58e4a143425984d4a1a70d3c1a9807503d20aa412b50d180ee12341db844c8ecf1e343b350cf900e23dc41543538ed60d4a866c0a5015216fa865c3f90e860fda864c8cf0fc1431e246864b87f2192c327871ea18b0b8c17a50c3815e00aa860c7230c6242fe3ba88b311de240285ec1eb03da1c7a85dc743091a0fe285cc48d07ed42de39f85b8a16b125c05b50b38b2211c2858c70d0e32141a857c1a50b7542b63c78766a1571cf43b250a98b2211d2853c43700c942962a28766a1471adc3c150a18bd21224257509f85a6427605881daa1371a3c345873d0ec61ddc38f509981b2019284bc43300c9425615286d68bef1c2c28390948bdf17dc2f787828bbb179c2ee8782a12b1dac6465093890e10642dec3af07f116e62de80b30b714236243908c885b036c2168064a12306942f484890b7d423e243842507f1423621284aea1171dd41c188fd11fe212a844c20f040e00aa843c5990f0542163ba888f2107242c47d50818556096283fc7210e9e18b483ec8eb116323fc458507b84ea1dd441288d9120541e638a90778d6e41d62c88782a0e71c7417b50718af21572252c4a5095a02da837c74f20db1e1c835c8e920d3242c48450678f1a0cb4832c5490ec5418e079815ca0c31c843978750a0bf12fc260802aa0bb1abc15f86f2a0b70b6482cc3570675415e82b85130a2a32ca82bccaf0a3a333282ad055183e147461e50558a2614546115053857e1abc13a5051843208f23a6c7210e99) (ReplayFast.packedGroup 6 0x137464f8519190d17de3b5838d06e502063b4876b05be325c04087170e2a0be46d9922f1b2e396c081832f066631bc65582b91742082c651867722de23a44858909225a166c2d1859f191a17dc2988c9e85bf0b7c8a88751183145be394874ea2a30b7c3b5916f0ea20dcc737922f0206365c39a8081066633c48a8859b225a2424486890b11fe23a441e874f243219dc1ac8ce904162ec28a8c76919ba1c2c38a8e8b0b46167c669915119c9479e1878e32a2df1c5c17c48ed865e0bd2448c90d107723fc4484751865e467a16fc0810ed60df41ab8373245e365c0818e6f05be0b6419e883b107e211448588ef10aa21244748837122a1d4419991130ed2360c38587150b36168c2cf8d6f22a236323a8c72f0e9e0c14119838285bf1da462689a701021dac1be8373245e040c6cb83570e161c548b78c610e52479c19e833f03ca0b7c91a884d10a623bc42a88ed122a1d4489685090b36168c2838c42a46b013c1c1838505720ad40ca824b020a48ce8de8818a3cf20ec485884923530b041c1516f8ed60df41b983331cdd02063b58b27010206d49198b3706ae45bc58b9133a43220ec4859132a2df1dac0408b2724662cdc1ab91a9020606d438b870b23ce45bc18e51e78ed602048f3819f164e48cc59b83572352040c0da87170e160ddc156831f22df0e1442588ff107a45ba8f3c76b24662cdc0408dfd232a068c1b983771bf20bf414882a9055a37cc15f91e6a46702049198dfd071e37ea919c0810ed225943b5819f0396057a918c8ef11d946a68d48db3245f37f4916d1431bc546a66f08961a28637ea43bc8831156244a276c8ff10ed02060408db3233d02063bb8081056613b459b832f074113b66fe91430ed62c9c38b870b06ae13b490c8b1722de0c72276c76b164e0d5c88d40819c2a1ddc1d18e5b166e0afc72d8e6f06fe03246fe91431bc606543b48b6b12c6258472482931b9a03948b788450102215448a84eca2df1dac5939219064a2c5a276c7870f161cd427685a5021925866fe91430ed62c9c4b287170e16090c19f884510aa24540408e910f0e0aac39a91a906422c5a040c84510aa245444c883b121623ec3b48b6b0102120c24087890dfe158a040c297160a365c3b58b270ed22dac4b1896101421f1c36f88f722de1ef42be8a690102023c6dc522b889a3a12914c25d1c91479e0288df7236e078c8f3915ca44f0e346fd511b8706446c41d52258e6616843c452239d0a1204748521f80e61dac90f522183520dea90fc25b04b20094058913aa43b198c83f5143834e450a90dc0311b99486616c833ca42b0ac424586d4a28b242c484912c8fa71f4c47c87b2928f251c8b991450d7a2c128d6cdf70d3237fa8a2c2b3128e1e6c8b98db31c6e08ac11882331c4e367473e91ad014a035c8a251ada35e46b24a3cdb305661c5c38587770ed60ac490a837b06ee0e9490c831f128e38dc118811d1b39251e8b392150e161c5c158876b06f636cc90c831f228646dc908837706fa1da457a8afd128e1b5423b84910916125c0a19159019a3a8474b85571c01050e0a185a71c09486615886590da1485e24b86d4a42b0ac46d982b3016606b40d186d90cb2473a909c48b016d484614982951c5d482e23f920aa41f033c8ed4da7a41e48446d381671b5548460bb81691b89483e6e38def02de36b28fec76b23f9482670b81951bc947f6904837aa32f47f46ea81931bad45ee0c88e0d032606546fb91431bb9388612580a1232e205a40ac8f7102936ce3b5832522f536be7108daf1b6548261918376a3f31da48688e4a8f3f014414b80a10f961e7c40586c123a1469603a82a90ed6096412e825f03ba46928c6c02f00f94596473880a9c4309c41328e209b931ffc6ccc8e70f691e5e028823123f10c3e8b982970f361dac906920923961e5c0d69143061e45946f983731c160df40c981231b323724026816723191e5e3cd91cb241245cc3b48ddb0f2e06540ce8e0b1c7e42443728e3ca3971dac033806b00da37cc71781a92395482606492091c151e5e3cd8ddb1d2a013c8b9920d052e1dac05087c70f961e5c3cf87fb0fbe483c705838f06e60bf4082520f9d2a013c3b58769020a041c17e84e506e60df40de85c50b72168471f520d8ed21204905d0d11c75043602780a110620432904c0c50252366274ac0e301d23a52903c0cd01414816485883a9d2b3a546f9520381660dea900c76921a147fe3608ceca3fb06540cc8deea3f713ac6ac4daf84c236ba8fcc03100ad46063b587170e16068c8c0831f06f547de47c87bea3eb0bf48ae50838e121dd484188dca3e71e248f8c775210624223d7c7af12121e228f7d069115d47b68e68ea0a2e31c248b888aea3d7011c0484013802611028f4c06d00a2078c8e891e7849620248f2c8f9102d478e0e983a4a3c301448e851cd892647328efc19302d2028403e91dd8f8e23dc3de51db80e2010404851d98ef601040c651d78f9602828eac48f0b85474e0ee825ca3a3078c10e51cf8eee1dac38b870b063e0e941b951cd8ed2470a8e5d13b05524726012825ca38f0aa412e51c18ed60bf48e08372a38b468470751c38a06170a8e0c38f1cad456e3b4848121a2397a8a1c07322b5002e0368265017e002a3cdd17322861e6c8cf51bf80ae000c08251af8086429a8d6c6e51ce9)) (q (ReplayFast.packedGroup 6 0x48a40618191014a02ac026918d24fa3a1c94f802d005e00cc01a8db91c523a0c048924504be115c72d8e8504620a5423c91589b8f030c04b8191009a1dac1be8dc705fa0dcc70f8dfd00d648ac8c6922924fa3a1c94f802f006600d46dc8e291d06491422b8e5b1d0a08c414a8479254f455c02f529f812e37f4074806b036a040c0d980c3032202cc055804d0ef61da43bb80590f6223dc3ca87db002a041c1d384e5089a16e4742860307523a0c94cc41b07ed49f68c680971bfa03a403581b5020606cc0618191016602ac0268769245a01643d888f70f2a1f6c00a8107074e139422685b91d0a171493e522d805e00d49168db8a4fb025c6fe806b0186064402680590f621ed447b88e70f2a1ffc00a81bb07524a7c7415229816202ac3b581dd03c648a28c6c1b50206025c0d98769080249f4743918d1d06102c74484f50bc216e293ec41125324aa28c6c0971bfa03a403580c30322013493e81070fb623dc3de929f08c246346dc529f82d211846dc527d8166139494f522b812e1dac17e83731bfa03a40da81030366030c0c880b3009a1da40b2927d03761ffc47387b50fbe48ac083840109ca16e49548e870bc23a2420592a6a55310040598407254f3a0c94fc3af07ed49f63bd81b5012e062c3b582fd06e637f407481030366064402687690b8a16e427281070fb623dc3d8922b24fa4a6627a8e88a4fb174c743840b245b1184741522b8ef606d404b818b0ed60bf41b981030366166c061804d00b2017c0198231245a396a8aac1bb09ca17142dc4e1f86fa1dac6e382fd06e638e26e3c37d0186025c0c880a5016201348aa821f1be601ac93487db0fc223dc46787bd0f621f346e380a12532387c0198057046e38cc71b82cb24fa097c9158db0a533030c05280ab009a4a6402b802d005e36c492280911c660a0c9085299812e37cc035837d0186029405882b51c6649141658db104be4926017922a9b8f482c6e3421f812e064405280b122fe087c1698df8843f06448bf821f0186013403592690fb61f8447b88cf0f621f3440692831b6a0884017822d00ad45fe0618231052a45fa915c16900f5087e0618191014a02c4026922b00d649a43ed87e111ee233c3d887cd101a087c118822d05a608860c880b3016238940f18299014208848ad86430db239aa916c0b1248e38b40d88e28843f030c0c880b3016201348bf8057052a0a6414e80050066389410f92790c861b64729522b8186025c0c880b1245645fc14a82991bf249e46fb522b812e02c4118822d245545560da9154a45749246fc51558ef6025c0c44dc79c7e06c471c40978352025c71c80b3016249cc94f922b1b8e120c9469154a45701b403791f89b8f49cc0d48e49253248ac91681a9032202c4055804d0ed21dac6e38161004a038c08287e1119e1f34050829b044a1964748529981764a62950c2931cb5371e0b2929f0352064405980b1009a4a8494c8dc701420a6c952c6d51d21371e915922d033e064402687c70f9623dc47387fb0fbe041408580e51b8e16840dd52a3864a0c7294cc13d24b2067c05980b10186031c70c8dad08aa4a6470b52a1833e1dec03c818ea53f06ac0d48e8aa53b02cc0588481251a3aa2915c097035248ac71c529b809a00d42068058a4171da490552998d324a4636a8e1ca4574a4491552978ed24a12915c2fd035202cc05880ab0ed2088c014922aa52349cc09e925903524a4494ac6991c914a4e0589148a52306a405980b1251f3a44946c6590db1474e1be82d2a37f02c4055876b22ba086c8e98e0ca2ff01348df88a1101e086c007800522fd46fe02687b90fc646fa945c48322a94a268688e169c1338349378e08812f04f492c81a9016602c43b48097046208b472d8e2924de392436a8e91250f1a64942d0d11d09462e2e780a1231606f2941c0a501620b4a916c1a9245936a693c8da8a5031da423f90d11bc9025e0cf81a9016202ac02687690ed6486c70a80c300ae1ec43d988f711f21f1c3df9281012e0a5414c8e5b1c92487c93c825d04be36e4012807b02ca0582940c1a9033e385406181ab1d160644026876921a23a14037847f014146663b582a3244138963b58e251c8a01d48cc526f83d249ba93fc44d1cbd216e473885aa4fb0a440698e3924f70e34169527980e21dac1408258a3bb477405052778f92028293ac7d301f549ce03a923ca4e305940b492451b6d49be3b5807504fe096a8d8c1e7236149b602680bb00f60164935cd990f8149a60748104a4cf15e425b859d0ab949963b59263835249861518376849301b4124525fa2de08f492ec81111e145be390916ea4b70d7415c838aa4b3020438b832505ed495e1ab8382a4ab0a7c12e523d8ed648f2929d14302614946486924f91fe20f2926c04d018606540dc8105237a1ffa925c873108e1f12924cdf1248f034c14282caa48b01c4069828523d5490e8ca8df8a48348c4426523f83f60be291ec1ef054e097291dc2a1044548e63a792378eea23ac47f88fc9023236440852358e161c5408f812d0a0d454600c8041192f063c0b042df854245220afd0db0bad02068cf876b05be27143b48717010217dc6fe8dcd05f20cbc1998cab192e2a6c0af80b1014a067c1658e15050a05dc6dc4c978ef6325c0c780d3050a0b5264bc77b0ed61c5409681cd1d12) (q (ReplayFast.packedGroup 6 0x371600580b10ca20892189c00b016602c436a879b0eee06d41d18dc124e620b404b800b24e646dc0c8804d1bfa3a4436280a1062645626e0c0b301621b5415f82bb23763a42189c2370f9638a418988e72526378c3ef82fd24d108861108e8a9b6f002c6d8d2731c9136a63e380a0905f115474243139c5239bc1899292905b4a8472447efa3061f1a3d2c64d1ccd0bfe3b4847f2509002e05980b10daa002c0d682ff061f3a4414e8e3885ff002c0d68e91001606b417f830f1d151b0e8688e9a861f0c3c00581ad0f4a1b0c3f78e39016220bc4168231045a3892417c1ad245120b62418191009a01ac36083808fdf002c0d680971bf91b0e00581ad012e1b0c6fe47a589060c3c04b87690f4a49646f987ef21a246b23f7c097032202cc05880ab009a1dac12e927924de00a40ee8dab1be201a4017822d01420c061c087c70c8623dc3d883008f4b120c187800b03420644026806b01421f1c47b87b10d861e94705922b1c111e96241830f0322013403580a10d861f1c47b87bd001606b403580b101561dac724825924f2097c9248db88d87120c1878191009a01ac05087c911f2219c00581ad0ed2434403584831d0a0eb62ab83978d321112187c00b034206b410fc0c31c29002e17f800b012e064405880ab009a1dac6ea8ddb1bd201ac10f9281061e377412e802903d2376411685f71bda0a741cb8381018a02ec6d48dde872f02cc38587150c8619146f583ff07f2109c2834381a2d20872187c00b016602c418786d51bd90c3e0058ddb05320bfc6f49281012e37540358191016201349008de50aae1a646f191811bae030c05087c911f2219c22242ff801606c4110c1af1bc5087e05880ab0ed607740f1825d1bb907063b484812511002e110821f075a385400582311cde396c1cb838080170eb410f8e150442040c05883ab061e0bfc737800b012e37f43b490d11d0a155c598400b812e37f40358191014a02c4055804d0ed607041cb8e5b018a0a542fb8e910906456412f82591c92002c1308db923d638a22fbc0b3093702c436a43ad8162040c10f83ab061e088404b91811bde0eb42fb80971bde01ac0c880b30162384c1c68e0f018a4a447078483234a1e7c70643ad814a02c41188e1324f6383a17fc21f0206025c05883ab05fe37f48c08dee875706940d88e1485ff0df4110821f0206029405882ff04620e048c082d31c1d0e0605280b105a6396a17fc0b10206087c187837d044202cc2fb86c3245201ac0c880b3009a1da417f8e87018e11ec05087c70f921f2c47b88f911ce1ec4433880b043a190c8688e850aae11041d3800706030fe4200805a85ff385424d8e6f06020bfc91480e9009a0eac10e880f11424804742847f0aae0e021d5c0b30162190c36c8e910c8a3a34211923507f90e066cb806b032201343e787a50fde02840a480c506be48b41c0801510960eac1d687b591fe237c384449ba452064402687b50936086a3dac0b301621b0e14e92a48bef088410f8103016602c43b5918106e60bf42fb829d252117de0268191237e126e40788a10fc649a2187ce8b2302386a110c21f020602c470591811c71087e6e38e1f043e088418782fd0bee38da187c2211b8e387c10f81b11c7e482c74a91cb012e37cc0618191016602c40269269249a1f840b488cf1b621f3493c80a11c5e0a6c36a8e428443387c6e3821f036a040c05980b11c66473c36a830e843f06c40618097032202cc055804d0ed2087c110882d1b6e1ffc40088e7119e1e743da87df10161f34417849b00ae08c410b82151bf2398c03580e90142005423f83a724fd126e0618191009a00040018107093608c410b8e63014211fc9008e5e8937139406180b30162013402f84010936389414c91d10c860ff224dc02f000a000401680c3032202cc058804d052a3704050821d02ca1b0c36a849a9b6f088410f81b10186064402681bd037205946db87db0fc223dc46787b110561f344068dc500ae00b40008005005e00d46e08e630b9e37ea6e0c1910166029405880ab052a0b14050821d04be1b0c04886d51b8137ee6da8e5d08c239826e2c1b10186025c0c8804d0462085c6fc8e6300d6173c0508e6122b648547354db78322030c0dc81bd0362025c0268db71c0a168408380e51b8920b63b582210186025c0c880b101560134116922b0f621ed447b88e70fb61ffc41681bd037236dc6fc8295058a097c13082591bed36de0d8819101d2059c08385a11ba1088610f82fd0362030c04b8191016601342fb8dfb1cf601ac07482211c4e00cc0ef922b0f621ed447b88e70f2a1f6c3ff8015020e06f41d384e509d6173c73b8e7508420fda110c0971bf601ac0618191009a49bc9388e471d460a64050847f240239c210fc097032245fc1108df91bf60e3410f4221832245fc061804d00d603a4934924d0fb61f840b2816911ee233c10f87b10f9a20349158221071a36da915c04d045a00cc02b4db79b6e49147134e1f9b8e030c04b8191009a387c71c917f1bfa396c0749269249a1f6c0b2816911ee46346dc87b100b249140198e289c3f371c71c81b5012e030c0c880b3009a1dec3bb8dfd245201ac0748e1f02ca062c91581b907461ffc473879d0f6a1f7c08384e524fa016400a8401074e0fda93ec0a5016200cc7148285059d387e04b8dfd00d6) (ReplayFast.packedGroup 6 0x1da40028e1f0b861394035804d1d3b47346f180e9033220c60508831020d39ee70f8e7b1c3e20ac3b483131d3a434423c8e849d3b050c3b480051c3e170c035804d1c72396c11891cd09ea378c744819908224a9a748c07108e139de3b48e769cf70a4436a4e779d0e424470a4e5d827a1dac0c991971c2a0c641bd4e4f8ed242448ca8e869c5b42440c54e2b8ed2113603b844c9c3f124c0a14e1d8d7a2df26dec297053a38ca6d6c7691b7a42446d64e0f8ed2383c8488e609c2f101c24f4e0780ee1da422683b10ef20a846d580b701a642a26f3c2af251937666e481bc9ba347b46f347a5809a190c1c08231046a1e92462c8c511fe20be486878490570a9436a42218ef61da43bb84930b8616fc05b84f501c2037430141438ed2434411081430186031470d8e63232a3a2a3e7c29f24f1050e41782211d523a6c2408e8b0f9e393c34c81431c7e37643cd4143905e088475487cf1c9e01ac09e876b100e398c118879f02862c9a403c0050ed60a8c6e883768f9f01ac002804d0ed601d491e82a922ce38fc12e837b06ee097c14e81dd03d20bf41be8e2d045a086c4078807114223dc3e7882b01420b140c98e63232a386a6f2c0a905a5374e8f38e369b5701dc24280e1016d08863b490d104411fbe017807e8443155c417928b033601ac74e82210fde392c74282ad05460c0470347ef8442155c6f24301818603146d58e16844320bc2ab8e9d0602392c14d928b033601ac02682210142030c0628e171cbe46547424221905e155c74e83011c960a6c0cd8005009a1dac3e588e70fbe202c742837b06ee0bf46e982211c750c0641785571d3a4a2c0cd806b1c3a1fbc1804e1d818a02ec72f92791b75381e71d8e5f1bdb08c43cf4de585523a12180c04d0ed601d491e825d1c7600a40ee81e9053a38ac050822d00660c026e9c04d22ba08c4738838d1cbd1fbe057882f0aae3a74945819b00d601343b5923d04ba38ec0f4829d1c56028411680330fdd37461c68e7a84430c6493482209b9f190c3674db5818a02ec6da482f905e371e24a86d49b57465472f421f8ef21dac03a825904ba02dc0f4821e905f0ac474a45f389221b52189c2b10da9087e06a828e812f122c005c2ab0da9001605880b3012e001405d80c7001636ac70084550daa381a005c21f03460694745800b016202cc36a83132402087c0d281a303421da438587151bc63a4474286990be6141c8fd8e888be7087c0d180b3000a031c74380a50842111e2f984ae8017002c10f81a31b610c4e10f81a50346001406380bb1d163a1c6dc8557105d087e00280c50186002c707821f234e384a10fc21f000b002c05980b10ed20014868928d1c0d001604b800b24e646dc0c880b301620134002831303460694007915301421f2447c8867251a373a189cdc7062606c43b484471b6f434491144479b6e371c05880b300160c4c0d8800f035e001404b9273236e0644026876901421f1c3e488f711f21ec44338e9121a2378c70a8e85231a111c00380589b6f36dc189c00b24e637442fb80b10166003c8b9829b0626469c7234dd18bee002c1899153000a025c93991b7032201340508dd1234e06b48b98097001649cc8db8191009a02843e488f910ce00143b48dd321a237b400880e9088e37926f6cdd30ed2434404b800b24e646dc0c8804d01421f2c47387df0f9223e443387c711ee1ec40028de11c1213946f684471ce137b6059804d074e001c1fb840100b1374e00592731c8d37463e488f910ce46dc6e7c7691b8739246e0ce9121a20e5c7424005800a068c0d28e94844337a42ab8de4800b002c05980b10ed237440d8800f000a43449469222828b37b42408de4801f36c414d928e800b00146e881af012e002c93991b7032202cc058804d0ed202843e488f90fd2205c868928d1b6e05140a3800f01d209348dc8dec828b374400287cb11ce1f7c3e388f70ff606c42cd81910ed205141108e149b6f06c46db4005800a17dc6e18dc11c39370e0b38dd3090248046e740059ba206c400592731b8e389c6e881b11b8e025c0059273236e0644026876901421f1c3e488f711f21ec440b8db721a20eac0a081af0362059c6e18e911cba025c0059273236e01341268005231a01626e8c097001649cc8db8191009a1dac73b915322aa06cc6e39173053602843e387cb11ee239c3fd87df1ba245a46f48e1f1c3545a66e8800b24e639dc04b91550366371c8b9829b22a646dc0c887690aae434470b91611bc937466e887690aae434470b81671b9d45560d68e94a2a702cc05887690daa4a2c94e86c29ba3386c0b38dd09d471da48a94e958ed23a2c86885571d0939de8fc85571c9d397634c8e849c871af48b94e279c920a6c7484221844245547044e1f8372468c9344e09809a041a703c00b24e6025c6fdd259235a381a223c699088d37c617e82229bd745cc7484dd9a34e39ea6eacd9910dd0c4e00580b301620c4c72d928d0f350c4e1898dc780160eb605980b125190c4e1898097001649cc8db8191009a1e6c41683ac9b8312043b481c1090637026e2c3d50c7d37060d286c2875b0eac6fe8e911c923a2c17f80a10f9223e443383ad252d0c4e0059273016602c405587690eee1de40da86d50f360e8c6e0831305823a4472486e31d1a371401481e7089a0a2474286991609)))) (q (q (ReplayFast.packedGroup 6 0x4e00584771bce36cc40d80970016027404f8477000a01343b482ff1c723a2c11885c30a0613946f180e91c121f6c3f088f7119e1ec4406805723a200d43218012812f002c3b480971b6d086e8ad8e6a8017001c0868807001636f48b9879b072e07063b486bd16d5002e10d8007021a01ac02687690382002c939882d01421f2447c88670f4a37046d8800a8027424c741400b84360704035804d00160c3c05087c911f2219c403810d0ed23a1c71c90d104623a1400990931d060ea4220401381421f2447c88670c86004c1c041c1832639dc0e04dc39b9e474204bcdb3012e39226d9c21b1d0d201e003881b1b66395a3cfc2a9043d086e3b4821b08ee11f423c8ea306264a1210dcdbd100e45cc372821a872f08c46e9421b800e36f4403879b22e61e7c035813d000a0134719821b0142066c8da91cd1cc5086e002804d0ed61f243e588f911ce219c40583971c8a01d4154825d06f638940ee82fd045a086a1cbc76921a2397c086806b072d201e4038dbd8f4a36ae24a83128f4b002c18cc4951bcd002e0028769092a002c0cc83188017206c24a800700d638e400582951c92078c3d286ce900f001c403481b800e396a403ce5b0dca37aa3cfc30f1b7a45ca007d211053238ca003c10d000a1da400382a1001e11dc3cf86d5251637ac240880701c202dc3658a2c900f1da47508e971c0e16fa3cfc47708fa11e46f38ea284433a1c6f580e11b56206c05b400f800e0a8400287690442003c0cc8e5d232a0c660e091c31bc5003e0078007000a0a843b5837b06320bf48d3822124e61e7c403481b90363a12007c06b009a088400382a1001e02843e488f910ce49cc08687691b8608846f380068fd301c403b84708443001c1509273000a1dac110919506f6469c72e82fd063212548b9879f80d60134723829b01421f2c47387df24d23782110c22109260702110c00724e61254713810d00d601343b480a10f9223e44338dc28383066c7454007800a1c5c385876b000e0a8c1bb837b071a0c7c1108477038220ac1519173251612048f68dab239a3a6a0e0c4770932454c0e04221800e0434110879f105645cc3b582a3000a0ddc1c687691cea43440708e71016e01d451686991c8d1e7e1108007054600148ca810d0ef61da43bb849922a617fc3cf8e0b1c7e173c6ba86d51c851e7e8ca879f05461fa4403c6d51bd50dd6390837484430884003876b054600141bb838d090e39d2110c0af000e0a8c0029195100e08843cf4807800e12548b980af0ed60a8c0028377071a38dc151800504421fa66d6800505461dac1bb837d0fd2201a6d6c00505461dac1bb838d232a384a3f4c06b009a0a748c5479f8336064c70d40078ed2001c23b882b1b6d001e0038e8700d6001402687690f3e3a2c73b8489032620ac2e1830f09ca02843e591cd11ce378c3ef8e4c8f3f001c74380e1021a01ac002804d0ed2066c3f4882b061e37ac05087c911f2219c8688e85103602dc14f879e90371da403a929514591fa600386c3890e3a1a003c00708ee11f423c882b1d45001e003806b000a01343b484930b8620ac272830f1d39093647c8866800f1264086806b009a1da400381c11d1638e40cd90d11d0a20ac18780a10f8e1f243e588f711f2239c3d887e910ce1f7c22083a700220934200841107ee3a2427284fb020e378a0e0c76908f611e43614007821a01ac0268769015e02d423b8e8b0336434424a8e85061e37ac05087c70f9223dc47c87bd10ce110400381c10f3f0e5c72441c18ed61f3c12c81c11b7109363b490d1021a01ac026877b0ef2001c008805b029208b40b28e29248a11c20e0c25f00fd050e6dc87cf1c9104360028143021a02e406180c50176031c73b8e0f1b5a0a8c8ca80711c32051624480b6821b050c0a2810d03820ab490b879a838304340a292731c3e1da48688de7105a488c754410d828a04343b48143000a387c2df85c300a61dac1508e4f0382469c1bd8319049a178409c424d8ef61ddc8b441c19c3e051415086d5000a1da40a185bf1c0e488c73d4145821a1da40a180051c3e16fc2e285c309ca166c09e876b049a1ae440d91551b7a374484890d1239a465c8e791e70f3e07048ad814501d245fc70482fd0fb60dcc47b837d0ff606f23cfc06b009a02843e387cb11ee239c3d887df1c7a0aa46ef82310f3e015c6ee8003020d377e6ef8e4d81d2382271ec00523f9374603580050ed238f47308dd1046243440cc8e9709021e7c8d28e4ca2ab206c3b48143000a387c2e187170e161dac151837706f60e34898481b849a1ae43b48db722a9093670f8deb0626093221fcdeb056200143b583770ed21ddc84891fd074909360a18e1f0ed200142e185bf021a20ac2e284e500d638e472d8e7721a24734005921103263a146f18e491d5210fc07481e31c121f6c3f088f7119e1fec40d81bb02820932086ce1f021a379c6f5847d22ba1e6c72d82971d51457670f81430ed200142e185bf021a12643bd8777054245748ca916989ea180a8aece1f021a379c6f5847d1cf7003c754410d89321da40a180051c3e16fc2e184e50ef61ddc73d8deb08fa45548a98dbd239a13d430186e500d604f48da8ddf01d247040865155861e3aa28a9c7690b7e170c3bd87170e161ddc3b582a3232a0ddc1bd8603071a13dc18f4ea98286) (q (ReplayFast.packedGroup 6 0x38a40ef837e871b0aac36c437f892e064c02887690daa1b3c05886430b86473410e84e51bc6203c07488a10fc6041a10fc04300c906ce0028d9f045601940218e2880ab125c24d877b0ed21ddc02a40939c2a064c3bb83a3000a367c0358e8b08fe155c049848b06fe0aac10f812303650dfe2458e5b0192014414a80a10f96239c4058e4906fe0a5402882c11b850dfe72480051b3e036c72d829500a21da43bc876b18d233741228bab22b20a2411991af1d19024e70a819300d6396c0648051052a3a2c23f80a10f9a233c44f87c711ee226c2ab86b90eee0e8c6cb877b0ed21dac74385ff0126173c66b8c910b520dfc39987871212243448588ff11f620f446f838d20b60c94623438d8d2e1a6c19c87750e1205b42598584861f19a487041438f9a028204bc479240d01562df85c30a62180a007cdfd001e064405880ab000a1c4c385876b00d6367c71c8051245210fc1878deb24460154724814324de09747148029071a1974746908f0c8a08bc74380c10701015621f92231bd60c3c0078e3924523a140028d9f0322029434c879f0f360eac02a8425012e01440028d9f00d636e405e80a10f9223e440b80650496010c1358e2880ab003c21f870b000a367c05980a50ef61c4c3bc805500820c34235865d075e107c1fc479f814a06840d7809a8f3706cc361c0051b3e04a4737443f8bee003a1cbc0bd23bd08862a38602801f08843b5800f00ea0a7c12e80051b3e37ac06c80b7071a1b0c3708e8c871b036400d830d88560192180c0e1090e02da0a2c0e10289088600787cf0ef61de4086c01308e101563bc877b08e1003e002877b0ed21ddc3bc800f1bf639246cf8e851bd6036434c8e6f0252015404d85bf0b8613d4301842500ca010c02091d91b4e0a347148db904d629e204dc0051b3e1da474a8093084a019402091d91b4e2b7a02ac49300a9025e0208064801f125400982a50ef61de400780d91d2202da049ce8b1c2a1dec3b487770bfe3a1c2e78d7480ab121c74287770ef617fc74587690aae1b0c70a8deb0b9e1a646ba400f800a367a005ce8701963852003ce49053238e2002c00b000e00143b582ad06f60c348cf40078ed2434400580050ed21dac04b807302c600948e38097000a450c180800b000e496404d9173044204348d0919b128e003c34c82651b75003e3b4876b00e600140b180e323120594180800f0126372c02a803124e9086e46787d6821b003c003925922f61a64904409b801600148a1876b05620ddc1bd918106fa0bf490b87690ed601cc002816301c646240b29143001e026c926819d1c35026e6eb81971bd1025e180800f0126026c0058007000a01343b58df31bf208c404b807522ce0aa412e825f06ee0dec0ee90ce812f002c6d5810c801f4804005800f000a1dac156837b061a0ddc9398777012e462410d81cb0749086e04b800b00a6465492940979b8e0432007c00b0e2e1c2c00780972286086c9329199071a0c7a04bc0c50186002c00392431bdd003e00580050ed21c5c385876b072e0a441bb837b06fa0bf421f8073228646240b19181063e059401280e3071a09740078096887f1dac005800505220ddc0038df3052a489c6fc4397872e002c0039259087e1b2c8b9443f872e11dc189800a872f0e5c005843f05521e6c036806f1c951e6e00392590602002c1cb843f05520ac41109173009a02843e388f70f62015434c8ded1c7510fe3b4876b00e600140b180e3004a46240b29143001601341bb837b230209741be82fd012e01b405087c70f9623dc47387fb0fbe06e40828dd6872f0c0400580071bf237fc6f9839708fe120423c8e05087e38021cbc231000e37fc037800b000a01343b580a1234a1f2c0868df711ce0ac440591f506f50c060058007000a1c5c385876b05460ddc1bd838d12c20c7a005c769250a001c9178dfd0ed21dac039800502c6038c012800b0436496403783011c7249cc724882d0d3237ac157879b072e067474584971bcd0e5e026839701411e6e23b8de6872f01343e588e70fbe37c4082430180de001c9178dfd000a37348c481650016086c90d8e5b0f2e1ecc47c87bf0602065470a91a100fa36e2180c00b1cb6001c9178dfd0ed21dac039800502c6373410d87970f6223dc3ed87c7052a01bc071804d0142041c23b847f09ca170c74542219cbe391434c8e6a8437001406180c5238a36d202ace451b961e5c717400b800e49643b480551bd64a1c005829f1c9104360038dfa812f37749268e0c80ab001c002877b054a37f40399189092a02dc06980dd031d004e245882a8017001c00287690ed637f472480732392058a003c0050ed2043400380b9018a031c00580971b6a39840388455060207048b9879b1c66121c3cf8e450d322dac02a82350026344a0e0c2b12425025e0058007018636b2005c007018a396c08680070016031c002809705421b0c1104097812e043400380bb018e002c74387691b7237ac71c84551d0a1a645b58097001637ac08680070176031c7438db908aa3a1434c876900aa08d468984231d19027e46d885510a60e2a04bc007018a396c00380bb0285002e00380c50016122c4158e5a8027108c733400b800e031c7434007821a001c0058013012e45cc3cd821b241a08c40e040978026002c23b83128027002c00987691b6d) (ReplayFast.packedGroup 6 0xddc1bc82e906a536961b380b6828b0a8c0d881449b4706c46cd45278a4e368625d9136838306b40e04d9f837601f48fb87fc9b3b0ecc1f44d9b856242d26cbc7d50f81325e6ea849e92c3124c1fb49478f8201f2477c8ef01f5242e3d98909a3ee01f2483c0db214d24162ca84dc920700bc02b490187d21acc85948ff890e0fda47ec5d30375028606880a091f7029c052837691f348143e448f7a17a0842477d1ab0fa1239e42a918e91cb134c07e48e384360052470c3af07fd237e1718352828f0cdc0a348dd9b32016a2dec4950b79236e423877491b3125405b48cf8d5a1f2a464c5990311230e1d7841d07d1230685f862e917f0f6c35990e90c7122ee3e880fa820b03a40c987c10f7a1f0c8de800b0fb604140a381b905fa0cdc1be8370916b458c03d48b3875e0fa2455c775076b211c1c243b3876a0ecc38f48a985620de2450c7cd107a175244fc42b043d028605084ae9137066c8b0438180a20e0244bd0bb0a0d22361db90c69117031c70b488980d249b2441c76b21a5220606e909e90fb065470447ef80d21fba439c29923d1016e026805a80af013402b405d809a017202cc04d00b1017e026805e8c5f1c8c317414780d6051a03fc06900fd092e036824a829301ac0a4407b80d201ea221c06f08850876028821c820f013c0834109809e0422085c04f021504160278104888301bc220444580de111203ec06900f9135e39284d68e9f1c843a747538e421d4a26ac72509a921ae1ae90528c631c8c318462b8e4618aa316c7230c59219e47788e090cb23bc45f486391de220241bc8ef106d217e47788b28f9723fc3e5482191fe20823f9c8ff0fe51e76473879c90b3239c444480591ce20123eac8e70fa9215647b8da88f2b23dc3ca485391ee2192423c85510a5211642a884490532154414481390aa204a3fcc8550ff120f645588a8905b22ac44b48259156220a40dc8ab10f9205e45588628fef22ac3fb480f91b22322406c8d91181202e46c88b48f43242c3d048079216230a401c90b11752006423888c8fcf211c43947e3908e217a3f0c8cf113d1f7e467888a8fb7233c400479991f21e623ebc8f910b11f3e47c88028eeb241c3ba47cd920a1dd23e5c8fd0ee91f2647d87748f8f240c3ba47bf92021dd2384c8e50e111e9647187088f43237438440158f4200523cec79d00291e663cc80148f2b1e5400a42ff83260bfa3cfc597222907ce39f81f28f3701d4872479780ea439a361c04b212d1a5e06d908c8b0b037c850425d80ea097212ac07504a9095e03a825684b301d412c425b80ea096a1a7c76b069d15be3b4856e8ae31da42b845738ed215ca2b6c7690ad90246038809086ab1dac1aa43518ed60d421a6c76b069915d6039906282bb01cc0ae415b80e6056a0b0c07302c1126e3b48574887f0edc85c43ad808642621bfc0db235d00160028da286431ffc0dc43198d661e0a17fc06b01ce059c0a341b38f261e0a0b1c8d9104904360628796814311942f7409b8f2241d204bc79120ed024e35b846a80ab16fc2e084c30ae5003e423886a801723dc3f340079cde001402a8007001e04f4002809324e620b49178d9f1d0a385472d804f032a01bc0648dcd01ca04bc744800b03563a2c04b80a08017003c09e922f1c2a001c72d8e85000a367c04d8195009e49cc416877b0016462204bc47f2539024e003800f228604f40028093245e367c7428e391c2a396c0ca809b00de032414a8dcd01ca04bc7448097231206ac74582ff014313ac41840978ef63a2470a8e39052a00146cf81950126002e0b2818f019e019400584251d0d002e064806f012e174c8c887c6800f001c0078e851cde04f40028d9f01b249cc72482a10016020491d8699004a37ac1d6913a80170ca41694007801e01cc3b4876b000e067c0b1802500161dac92a400b801e001c8a187170e160c840cf91a1027a020438b800b05ed004e0028d9c801704a4002877b0ef236846cd8699021a3692003c00f1d0a01cc3bd87690ed6001c3e7829f04ba009464b4007800a367c04d80d900ca10040378e15027a48bc0ca914301261c5c38583210102001c72486991bd6004c743800b08f202843e388f710da39bc23c80051b3e04bc74485d3093d026e039877b0ed21dac8a84093809e01446ed400f9bfa39bc0d9800f24e600143bc809b1b3e3a1472d8e49063237ac34c809301b60dfc0328043008247641448daf1b4e29e21bfcdeb1cb600146cf843706fd024e007809b0632024a1d5c1e70421026e00780051b3e0eac00780051b3e126c04d43ab81b20a8493987770ef20b4c16783a1075610fc146449b81b20a84939877b0ed21ddc3bc82d3059e0e841d5828d00820194194812f0452180c1f885b88137003c93980051b3e3a1472480d9063237ac34c809a887f0364020842500c90eae19482de801f003c6fe43a380ea4202007c6c3001d06ce00280558252367a007c00f1d0a01ac70a819300aa488c1d18e5b1c2a032471c8051052a02843e488f9102e37ac0028d9f0126036c21b83ab00ca392400b81b287570a540028d9f0ef6078c34c824b04be09946dc818923b50e8e6f58e5b06ff1b8c74641b381b61de43b58437235e019400d8041051e096a049cdeb1cb61b9474340559cde396c70a8e39052a00146cf809300aa036c21281b3043e))) (q (ReplayFast.packedGroup 6 0x24ec7138a4d0b0616042be8a01146a289c29d84bd226e1a824dfc35f06b627744df833121f50e3e1c788cb20a50e3e70786a1071e289c035806f105a37e45009063226d3c1638587829e07136c38c86389d470f642714a3f8a1228fa707c38f144e389c5268e0f0a9228d2707c5091c4e2934035806f0af2167c725889310c6150c29b8a01142612d451fc73309dd27be25e9136930b0aa41bc495d897a136a1c7ce27149a0e3c4ae8a350afe28042a18e7692bb0e3c3b7858d0ed2389c526878d1e061e0c50090b113de151425386b71c1e180c4c288cd03a620a475189dc871f16343b48e27149a01ac0368a3f0f061e3c1c789dd031a063c0a981b5137e0d5c19f924f109625741c34a3f8d6628fc39190b49e0714ec73b438f8b1a0e3c04789849c930d5c19f438f9c4e29343c789dd0f1a28d4034806d0d5e0e3c15f8279103e20a444787750e461c9451f8e4914013b8e24b86d69d3f389c5268e0921e6277274cc3b707f13a4e3158dbf90be231a350cf0513de425c50090a1146a1a8428b90991c4e2934037806d1d260f1451f86b31b7e3a647e68ddb0f060a043c78fe313ba2576160895c9b7f27bc84b8a012132428451a85170d423a4c1e28a3f0d6612747138a4d00d23a7c6df84750f0612143c789dd095e037c0c78ee3036e24ea74fc4551c4e29340368fd11d3e0a0c3c186410eb60bea749c9ef212e28048508a350a2e01bc03490371e06127422a90388d4327bc84b8a01214228d428b857f21321c947138a4d00de01a44c286a1147e0f143588f051d2640dc781845b0f061e3c4ee835d057e12743388a498f8e1eac37946a193de425c50090a1146a26142bf90990e4a1acc3508a491e0e3c1431c4f0780d201b432f895d093a1abc15d86f304ee20844694a499c4e2934037806d0c0a1c4c3c18a490f1e1aac35189dd119a20a44354f0593de425c50090a1146a145c0348f0508ae113c24e8f069e0b01bc0348f0508c2127482146a19c4e2934037806d03f6433c85c878f149227741ae86bd0d41433e0fd8e27149a0bec17c875b0e2e1e0a85cc75f0e1a18ea850c9ef212e280484c8e27149a01ac037878d214237e4513876921721e0a863c71b0c7d42ee40d87cca17327bc84b8a01213201bc03590a11bf2289c3b490b10e4a42d635286b71c1e2614407838f0f8d42c63b790b11c1e1acc52488c7147e182442f8671078a18aa858ce27149a429e3c68782a1432254407905380de01b48295099a132164451a509f86661d8a84cc06b00de42646fc909ea133426484fc58b144d426641d88a50a2e15dc2cf849d0ba9425e2ca8e77144e137425d9063142620b439985a312261e22848c59f211f15e42eb4e778b1212f426e4e27a11e23ac8b78e271cee28fa847ce27147e45ac5248e0d8d523832846c15311bd420627688b10c561c0c26a506380d601bc25884bd0976289c50985638b46158a713c06f00da389c475916b20a72924731c6a71cc53aa625e84e09d471dbc3b9806900da3892750c20b05f13a761058e9b85c60be21c7c35d06c20d644ee893b137e0b8c0a982f703120e3c1a74e9784163a5619782fa9d23162c0478e8382a60632724c06b00de3a447248e4b144e16247414e918aee15e451384bd1d070f842704e279c4e27bc3948e83146a147487c46a18d561f2440386a0863b1d1c18e4e278e52389c7418a350e5243e428c85131402284c1ee84bb09bd3a2e1ee84e29d131e442fc4e878f8e203c3514e8589761372741c5911c7e142474189ef0a3628041f084e29d0738fc28486b30b22019c25383db08d6138c500850f14263a0c32f916e9d0710ec31c864100860fbc1f58619089a00ac2d58113216139ee403881e9cef19dc4ae4e7187c218fa735c7910ed641d2733c59b0add398e35e86a09cc31e440e983a09cbf163472d4e5d89da168445285d49cb7054c2b74e4f87ba4362726c6190055392e2cf855e9c9301ac03784b1097a1584513487990f2135a723c5191c8b1ca487c8e438e521ebe3d788e89c7f1ca487c4e3d85520dda18cc58b063138ee30c8617005538262c08e089c73201c3e44e338a3213541e0818f08ea06d424c85da9c5f12f42b64df98af637e2714d241070907460e881c3016d389e28490f89c4b0afc13c4e1f8d4a1e0a70dc06b00de15dc2c3858f144e37e45004e19a46e1d3270bc2e3069938560f482569c1f1acc5248a3f1c1b01bc0368dfc9c1748c44634e0980d601a4703c35f036e0602702d2671126380691890f89bfb18243514dfb8f221e0a6fcc4b50ac137de1548349244137ce03880d1016d37c62c585729bdf0ebc94c47a58c9220343d24ded889a0ec48544de9a3561ef26f3c17700f5378e2c9818e9bc3122c3694ddf8b6a130c2b64ddd834e03ac0ad4ddb8d6e11ca6ebc0a9014e1b52300c5470bf718043bf85fa9ba703c4171815a9ba342b43b381da9b9f130c2c385ab0ad9373610882e505ed25861d7850312c1372e0d885c08caf194c32b871e9b8f01c40c643bb87760ee438f4dc3830a370c1cdc39b0f05370e04782d49b830a8c06e8391059536f625a855a9b770b8417a4db981c20b4a6dbc41d07f136d623d88549b6706b405b4dad805e101c6d64db182d201f26d7d1ab231d242648487dc887310e409a4dad921601626d5c29b23ad36a62ca87829b4f) (q (ReplayFast.packedGroup 6 0x48244bbc7cb11d61d4a4a5c3590e42247e83088eb24421f2a34ac5810a320d6439086950f9623ac830894a8d2b1aac4b24693865e3d6c4b6925912ee476448f858306b60b64397869313061e4434a497b9e1a3c240b48ed08d2b260c2c1835b0e5e1c842c88e1f24aa1f2c0a088eb244e43e4287897a8d271c8403b80750a3243e447587cb12fe1ed44c586930d2a3efa4bfc07700e612c425a8df112fd4966197807100e6246c4bf859524b202b4055807302820dec7a55259831a247a92ac7212437486c3ba521580e201d435a9214a4a719dc83f524d8a72136a91bcf43129948a63c0828aa3fb01c4039859703193c2e03880731e15473e35589c4a32f163c8cb50339c021efa7c3c0af015601dc03991fd0b8215c27abc7211ead3d76304862c9eb702b4055807706f6001a7abd2371e8719f43a74f3da4522502785c59303a6062a4eac4b509ad246e03b80730b12246a49cc1cb0315246e25e8572823f19cc4b4405580aa02b405591d912360dec08f48f9906e0dc60818306823f007c055811b023e477c8e78944823f0cd408f894480ab246c8ec8055003e02ac08d80ad06e223e449c811f0666251249cc939128a0d6c16c807700e62754422833d028228c42618df093ab01cc48a89d5146237d60a08f4a93ab01dc03984c3093626562cd9112927302bc05680ab014614dc8e8877f0f1a47f42df81db0daa27544ca8935127225042cf86bd206526560a0899493ab01dc03a80731e863d5c7ad8f5d1e7a3d842e68699147126564ea8a21145a1af40db8f8691f3007c055811b0146248c4d68537023e47443bf878d23fa076c4ca89a0823f047c785434180ea01cc1a08df511f149264078840a487235c3e352418f8e202c315523d901e1a7a91dc28b246b02b405182d2a42b082c1464e399c721a7a48dd1d900aa040c90a89230e5e0b6448d867d060e1eb43a7522fa3e21e1a916c3592391485605580ad06f64852915c7c70f561bc2914c1411459489e03b897f1b9e260a911c71b05f1488635386af13154856785811f239d3c3e35686a714853c2e03880731da73b4c785499580e6248c4ca89a5028206dc79e4ee18e5e4852769ced31e1e05bc7704f0b9e163cf290dc8452431485e03880731e763b640bb8f08a42b0c1c87c87ad8f5a23d2908c3ad074948360f18794a417050447c833ca4131aac4d45207895e11c2900c59f0ab947f603b807323f7130c2b951f9805e016493587eea3eb072c0c351ed940a146451c51eb83960e828edc07100e6164c0e6818a80ab015449391d980e201cc2cc818ca3a31cfc3b140559322007c055811b020647648e891df13921cbc02a850921f223a4419830705ae0bda02ad1d923a2476c05780ad015601dc03987770efe1e4402a86d5137615c44dc89c50b3e1af480e51db815602b41bd91daa3d302b405182cea3cf1eac3e3487990f21efa85dd0bb09a938663908e18a3b702ac00f811b23b247448ef89c900e201cc1d081d91376476c7a851df8e7e14dc3c78762a3b302ac08f80ad00e201cc197837123b23b4c785cf0b02ee3b6a769c16702d23b4a8ecc07100e647628edc51d0a3226c46d089b2a3b33b8479e816f1e1d474605580ad06e2473e03880731e963bcc0b78f189ea33c747a8816f1ded473635591cb8d921f2c48691baa3931aac12287c9240a0cea8e3c1f503ee1c7a8e2c71f03ee0d4a8e1c5e50b8136de1d78db6a38303a4418503f80de11fc42a4f8d84763eca7c5cf8b0b96174c7c64f8ba07e173c7c551bf83520d240ad51bb8e621e1a8dcc0dd236f068c05b51b581ba069405b51af892a0ff28d6c29f04fe469e0f48254a303068c8c0433986721ed28d2c6ad1f99468e304907ea34319bc318919fa0fa1d3a8cdc35d0709396e2618e5aa333164c8cbc5251d094656304862ea32341841ae9236a31f0d7415f908aa31b1bbc8c5c7ab11e10c26448855c86070c0c3808308a313155c22051838d32110a8c0c2a306e145fe1518378a2f749ac03d5169907a1f328b3c0c708f220c2472c03d11c9458603a82a9016d4576269851e8fa7102c26987d300b1456e1a383728fa71f4c07e515581e241ba8a9c7990f6520c60278830a2a3012c015513b8c3644663a2871ea22b0a4c0f08261049543a605a80a9044a006c03250e7834e03ac08d50e589ea436624983fc9d33123474c50d386921e5a16ac82d1226225440786bd0d3a1bf43c242cd85aa029c16650cf848a1af47e550b986c60ba41a646cb8b4a1b2c3c247af8f5e418285ac599011e063a858c2a306f542867f183a4a13319ac37750978a163fda831c7731e0e168443a9053a0d21e12821c5490ecd40de2c885fc9fc705143014fd18ee6142c88c4fcd8c0e18b2783c4b30a16135a713c1d91c370e841d282a306f6383e05282ce949b16849128a3f8bae28d641e8912942715242c985fc94030ccc1d049dd8f1e1e0a4dfc58f1bf524ee2c784da8d43130c2b7438f9c4e29341c7893b137e1a82412c6bd0f0d1a8682988cb0d42414c4658e27149a1e344128a3f14691a864ee87f700d20e3c49d806b030206d441686a1104b20947138a4d1c1e28d42a1853714262802350c6a1147e28d470d8e9f894e180a51fc7f7147d383e7138549149928fe1c7893b1c4e293474f8a278e224422509ca130b4212cc51f49dd871e) (ReplayFast.packedGroup 6 0xe0c7e2c84712293efe2c6815303113ee688384d49f2308c41168f909f4b1ad41058fa3a18e0bd2451c4b3224e175443f88a29f3b0a541c04f95833244427adc58d031d237624f88dd10dd21a623c84410792216c4344f53a1860fe27a2c49507f13d06073816f0291159e2b3906e83e307c411143bf898a0efc38f4ddf8b1611246ef4f3d819e0192786ce290ea53c263e3880f0d393bc640788949da304f419e4e9391d622c43154a2d8ed61e0a50cc53f226d282e1e289c58c1218aa4ddc325224926e60d1916085ab1a9c2cf82d50e061bfc4dac8c50d3926ce8b982b10da10b562cf86a705aa262a4d0c6ad0afe145c338899f878a42024cec6151341266e35686bd0c123a4c34e499185ce0be24c5c5790b3e156a4c1c6bb0c1e1a724b8c6b7011e0a2a4b6c3d107be00aa4b2c6b106ba07f415c827c92bf14f473b495983f60bea36cc1f3242a0cbc36c8959015e1b64011873f07fd25663c7826d0ec624b62a5868a8db307cc36c92150d11249e7cf8fab0d323ed236cc6d9065e249c4af80af015a259436986bb203d249e36c832f015e02b403b8075124e3f1480586d314961a6480f49278db202b419780af0da602b40108223124e24b480f495390be2352496c6bb1351249e10c8fb28db30cbc32f89270db209b4496894d949e19ac4b446d9924e1b64496c67d0cce257a36cc9270cbe02b419780af129a25a44af878f0e7e19a44a986d912a21b04852892d12b1253632f832f0cfe19ac52789f10a9642b2493c32f015e02b405589270e7a0dec4b6894d14a925b605780ad0cfa25944a6c6d512831af47fe492783e6249c337867d242a256a493c32f0cbe09b40f989690ce6485452343418e7a09b63c7876083e707cc1a089c9065e26443979237124e1c844b891cf11d61f2c4b880ad014601c403a894d059e0aec778826d1f71249e4b689bb1e16249c2be8583128125b62bf8579128326cc48d89b88d271c8428e858120650d060f98991065e1e3c4cd83410d261d844a089c112e202bc05680a300ee01d44a682cf057608647d18f9d138a1b4c34c8fa4928326ec4b880af015a028c00b80210d0a1a044a689b1059e12bc4de8211057607f424e8f94925b02bc05584e50b42170480e4693815e02b439f873d12da42dc4da89c1133a271436c86c920390d06197878f130507ce19781f30f220d0434985490ec6262c05780ad01561cf44c386d906f61b247fe4693865e3c2c05680ab00ea24b44a082450d2524b619787911b4202bc0558073125a153c0a085c31ea6267c12285a31431267e03a80731e81240603b80710046005c480846c925b0cbc3c8892d048a01dc0398a2d0b0e15cc3879064925b02b405580750d270dec7de43418d2602bc05680ab00ea263c1bd86d5219e29520f9c69303e624b416c899f147a295448d8a310af2263c35582450b2a246c518835900e201cc1a08141031a25124cfc69303e6263c51e892d133e28224d0c6830c71267e52a897f8afe1c944bf44358c761c6c17a442f83fa18c20f9c9a11da210d4197878f085e246c0f9899f126110be21a832f085e477c498442f9da210d4197842f23be267e05780ab00e6282c2dd899e885f0cbc3c790f5085d3b4603b80730b363b442c585709da310d41978f0923be3b42784d1df14153b462cf8a0e944314cc8e849a1865e1e3c05680ab06f647aa21ac4e5065e02bc05680ab086a16ec1bd899d1ff1267e0a08f52933b16842d18a20933702b40108222886b13943c7832f123610be4b687610ec6162c03b8071133610d4217846c933702bc051807700e2008c00b899b07d212bc236499b815e028c03b80710d66481a4b6c0af015601dc039870f0b82126a496c693065e01dc03989ad12da24b44d2899b1342246c4ce90f5133e3b442cd907309353b4690483590afe1c943e6881b00e201cc28584b31c0606d426b81871246059c90b4e03a2d2175a4cdc99b23b2248a4cdc14123be26942bc854f12da48241ac80af015601cc2dd899f24ce16744168e030f9924b634989ad065e266c7858923028224b44b64da18a5e47424cdc78f065e02bc05680ab00ee01cc4d085871b9e15c42b9837b0e1e1d8c8e183a0925b01d4039899b1e811a560ec83a48d271a4c05680ab0d2a0dec05780ad00ea24b234ac69514721e441978983815a02ac1bd893983b20e8249ad0690f0d24b636a90ce8e131c2448fc81b09a91a56349807100e61a54496891f0b2e24e248fc6930d2a247c496891b126a15e46d0492d930624b270fc59908e124b648f892d0afe368616c8721245a25024c1c07100e647d248fc07100e647d449146958d260d64390807500e6160434a891f241226743e4891b111e26840a09267133e12ec4c1852b1e8a266e12289a89307142428e91371335252e0da8134923f0cbc34986950e4216041ac891f0d621dd442282d90e5e05944a5891b12fe3cf419e497f85b248b24a5c3590d621f2403b8073140a091430483410f4205042588df113f5247e39785810b8a0d64390891f0f9623ac87c851d0a26252c16c85812459252e28491ed143236844fa491f80ee01c435286ab123e28142ca83e108e5247e2e280af015601cc4ff891b144a16fc0a0859f1ea51a56349832f0a3216041ac87210d2a252c48f80751352091433e8fc492970d64390865f1296))))) (q (q (q (ReplayFast.packedGroup 6 0xd743e653ab8a323142068c0d101214ea63558baea74f16843c253a58afe2a2290ec6070e564872726c6410c760f9472653a3a0164d729d0c5a123e54e7e1748745063d42ee39290baa73b07642fe52eb8b1a4baa9cdc50f0a3235729ccc1b711554e5e1598288a72b0acc1455393a0fa1d4a9c8c4cb02b215ba9c7c76b05d244ea1dac3b512294e362878acea7170ba41b7834ca713143c6b053878c121aa49c2d0bf0c593c2630486a91e114e0e24284aea70335d42898d58a6ff050455b537d8e66168c8f9537b946a17529bcc44d090a11d29bbc0b306f1436e2eb90db0e994dd633786711a514dce2ca83e309c14dc63948e00a6df147428a8d60a5b71cb496d536d853e09729b5c025004e097405a844ca6ab02c40599354a6d306a41bb53458d5a4d129b3c5191c661d4a743c6a71d0d4d969288788a6c7127433f86ec9bfb1aa46fe5361836a42d29afc3c1093248229aec7350f0d4d6e09e818c9c67166447588f309da20f47195359908637e2977c81b116d3bc697786f70df21a8c7788560a5df1f24743888f25dd4d5e8428df8a6ab0974014844c9c171cac70592f4a6a7199c99f929f121d4d4628c851b1a3526761ed899ca69f1b043339140a69b069c075815ca697037c25753498a1e40ca9a3c8eb0e9d4d163378976a4f31a0493c5343a2d64d0646986eca67f1cc43608784a67b4694377822b0c914cee3608d4e9fb73f5c7b785cf1fb54ce60e28a009a57167c2d08d2aa66f144c28e8cf2931712d44c55335898e1c7a999c5a31abd4cc68349112a65f1aa4670438791b60e1a8f6c5a10a1606dc9128a3523d94cb61e290d4a657197434283f6a653129c2a285f8a64f0f6c31f53258d7a4502991c5170a163422990ce630d7a203c4888786a63f38a4830531d87ca0836106863ea637067c05b53198f964c5e475916ea2d306dc8b453158d5a1dd2989cdbf0c594c4628b85191a454c3e28b85191a514c361608a48a6170a7c1695309826a10c40984f898e463e22983c67114154c162888d32a607145c28c850b1a154c06398821925694bfe0cf81daa5fb1af41ba503ba4323e2e92887869f131aa43048e869e4b1ca48194f138d5a364a788c5091e22172c2e98f8b09a63c4a788cf11207617347c44f1189a63c942e68f10a5b7144c81948dd818e23723d7c7350f5d3a4e01e92da8cc7198c749529781924a5a942c0bd2509191e398864690d30ea443452fb818606ea831c73320c5366e0388d9aa513039c944527b807249ea946c05125190b5635e82d4920316444804a0b8d52282a509c1cd14254be6060807ca3730a8c8dc52f781c20b3a6f3c0371bcd158e25b85629c9715e47254dad818236b2444c02f111149362c7924ca5db163497652e78b124b9a95cc4792571485e0d59216a55306ac954528b806e4a2a904c599241146563549194a5eb1a9c4c151a58cc24692979c1b111513c1e2bf8f069cb7163472d430d81b20c323f7c0bb0fdd37fe035876900de43446ff52f18ed21dac0b08027230e02cc22681a9000d159e0d585669b431e346d04f3d80823cf2977c7030ac14bb60a98570a5d7054c2b7871d06a54ba624984f51bdd4b9e0a992bea5cb0ba418d52e3904209e2970d16b25bf234c37752dd8cca07f43588fcca5b7134c07f52d983ce089a705ce0b21f145f6072803110fa45f402c52d785c60d3a96ac497036216fa969c6af17994b462c784dca59f038406e85faa58f19c496352cd8ce219a433d8d909a4f349c965c6670cfa2d12693cb490cd6349a964d2c71a4619f45a152c78cfe19ec5bd52c58cc219c43378d26a2f700bc8bd52c392a61bba2b3c0f30acd366e0678d9a886f010421b8f3ca58307a410852bf897a15ba95ec71f0766187630e802aa0a71ca482952bb875e23fa95cc3a908813d163268f448f3707bc3cd517b817645ec02b5217891e485a95bc3330ec11b460d683788d9f1b3c05a86d0a56b1b043c3890f106e219418287050c913a4e39586071d261d3a959c599031d4a5e0bb9296a563165427052af8306057226ac57b096a1352942c03725094ab63ae868ea5571ea43a95169a2d2176a954c56902b94a9e0ca80c9106149f693e84ae9dd301a40378ee8a54b166c93652a1870a213494fd23122dd4a763599086a53346f40834ef988c23be27e1d01d20121a647e145ed8be217b43c1529784e201ea94ac6b705a14a462f784aea51f162c238516382ee458c945527d8bda49f2945c17725154a3603681e30f314a2e05e807ca51300dc0b780fca50f1f543f5528582ee367a6cbc037017a365a940c63924ff1c64270527d8be211943c1527b84e201fa93cc6150c7149d63d588470dde1dc41c146478d82191a939c6c1237549c639690f8a4df0314118829510aa20c43d8800300ad0e060f18380a3c30a648f0526d9c8645ba934c195037927562bd89d4a0a71d3482988e8a4cb1824354862ca4b3185431d52558d1e1a3430a863e872f01ac1cb52378b2a3a126cbc1771b2d489e3948784a42f15a42df52098d6e023c23a51f58b2e13828e0c1992381365e03e8d9701f947b62bf85d6a3d700d402c83cb0fae1eca217c6b1085d477e2bc91f2a3b31d04195826ca39f1ad43c151c38966135289bc331224f1e3c3b1871121f94446160838aa20f1f5c1e450b7944e09b2852d1132017) (q (ReplayFast.packedGroup 6 0x351c5e78cc906ba53c439194a51a7e15e42cf87cb121a444c4dd8c38a9f7492c24f54f9911e51a2a7bc8530f79098e358872304c61f2c3e4938711a6201c3778261299909a6678835d21160ae45c0426384c6234c458916b1eba09a4a66507d83fa41f43a9525385f2494c57c54f58fc60f22a79cbc5197e0d7484582b9169953c635886a9179953be3a6907da0fa3d72a76c74d11d653ae458923f1eb953a61ae8b88926b24d446853a38d7a4e8a3f0c1430fc216a2a73c6a90e4652ec78454e58d5219cc16092c31eb9538e39984b70b460c243c4502b804a40aaa69c6090d52243448888b1104245ac3d5919504fa1a74a6986f0a9c3168c88954df81164acaa6ec077016d531e2c681530896531aa6dc2f127dd536635e86730f0a47bc7ae54c98af25322a6bc6ff20e109be392826ea9ab0b04a6a546d83f60bd2989c5330ec909be2cf857928d9098e30486ef04c609bc98994cca9ab19cc37754bb887a0afc1ae87230eea20a413e807910d61f1c40591950d320f04a5d922aa8071a9ca0154d380f20f0421e94baa57b053c039876b05c64af427053c78afe4f1aa68c57f2789533e2a184dca84f167ca1354cd8c121a7aa63d4c705dd47163b591c527dd532e2c681531cbe15cc8779446a9931ccc9d050bfa17e2712a63c08b031953162bf85791a71530ea5086f2813f027c37954c1857e4174a5fd4a1070552f64a986f2a977126423649a193424d0291ec7c70c1248f2a5cc60f0e721aeca5bc2190c9152d6933882d275952ce1ec9428a963212c4108274a95f123c2dd54ad99b20d745ef430b80a20c2c4cb54ab8e464e1a977d2ef0c6152a60a994a2a94f02a42e053ad8d564eb2a52c15305c6528e44182f8a0db41b487c54a18f56213aa4fc7250afe25da702c72d1c09527615f82bb1659526e1608ba4a8c31abca30513d887a44f2a4cd0fd19c9518633386c128c148ae15f835d2455525e15f82bb16615216377948511a1525615d86eea927390c3a9548fa91e524617190fca91f442c3c9941ea91b0d747008b73109a5162a45c35d2631522621e8df89c8f167c7235487887a0f042355485a0d246eaa41c2bf248552061939124a8ff223c2ae547d85c6512c01550ad841e0be272ec5171cba435219ac54b066a42b2a3dc5a1267d51e61608afca8ef1af49ae498586a626141a75475857e1bbaa39c12d0311200e40188d0a8e30ae4852546f8d7a1cd43c2482f8f9620baa36c7cb121a1e2aa35c4c32845503e09e940ea86307a4a1843cb8f2a215c1e5463d8c2a18f29a4c72d269151a625a9070a233185488c5201896a4802969c6a725a5519e397872b186951962cc86b3003a022c1f29378a8c70aec524546185765092a2fc2bb04e94ad639a92b4a8bb315c28b8c2aa8b715fc2bd8d76a8ab5154660545985720e0aa2bcd77096a351aa2ac51d1959514e618851b1845513e2bf857b19ad43be05590eea8931224224846aa88f123c2e0520780e201dc05180af240d4cde0398350a60751249819337288d5136177834c83f307e412980b6a893513ca269448a8a315e469f544f9a5a351c28a8cf6a89b143c28d8d02a89701cc01093eea89334742868d62a88f34d42888cfea88b183c35d869ea8871c84819544183460622a1fc0d3059d50f638e90fca0a71af48294351869e0d4403a82eea87701cc03a8350a057053c9f75027815216ea7c1cbe524ce2f6a7bfcf7f204e174c7c14f7f8b9a172c7bf4f819f0240942e7902a85df0bbc178802a9b8f01cc6e3516780de459a0e4c1c9031e033c099543998324bd460b4c0f8e5e1cb46075437816a02a41675435893a4172a19c2bf17f14de69bc8472890b12142265431853e095a07ec0fd22ee06ea913c6bd244d505e2cb9416a3771b248dd542f8d4e1abc5f154098d4e5022a16c6810ec950ae2d0851326f6489aa14c5970a82138aa13c5a119954b96805878686c70d8c19492e4a84b46348b754238cba508624a83f6a1df02c40d890ee933b1acc4ce541f8d664ee2a0ec5a10a26414aa0dc5a30f09506609e8560a82f150c27154158d7a1a74a09c6fd0f0d50460b1884f0705503e0da8188a81b152c855540b90960e2aa04c6af17f1501e2bf85791a795016337867b1a41500e35786ad17e150062cf91f2a7ff16042bc8adea7fb144c28e8d08a7f72bac3588a78a4bf0ae492f53f98b3e444a9fbcd7d0af2361a9fac5a30b3e358a9f9d3f31aee15f457453f38af2160457053f187c611d29f7c353069e0aa412b53ed98a215e462453eb8cea14749f0862ca7d315e453053e7954a15e455353e582be43e29f1c3c109c14f8683e874ca7bf339c2c08aaca7bb094414653db8e861c7a9ecc6a90d5629da9d4c6a92751447e3fb911ea7af0ba41b6834ca7ab0e147e29112a7a7418498f88e90b924cc29e8c74525794f3e2c484bd279b012c27053cb8572422a9e4c6c9130645b48dd53c7985e15e461853c5978a15e45e353c3a78615e42be8ac2a78734dc2c08ac0a7830de41a650dda1ba1d4a9dfc2e906a9467e354919f1389494e0fd9252a76b260c8b693b4923f1ac43e548b7938a247c45b53bb8b064eea897c599225d188e3119082a77b15ec2bf8d74a77715ec2bf8ad8a7731dac84353b790be21329dac6c90e621e129d9c4b521754ec60fe907ea75f1ca41ae9032a75b) (ReplayFast.packedGroup 6 0x12dc1848784a5b702a42e150338d7a098a6aed1f124e51e6ea2581f702a643b405b84490b5a4bb2110c4a704411be625a84b71a69022e0458269839a4aca0fcc4ab094602da0fbd48f221607e41348d87206607dc37c91051ab91be628a879a83ef40cc37c81f9291e09a4519910b1b0e35049cd857b1ae2054c2618df1298e07da8d1c2cd0d1e3fa2819c1f904d2523c8858d870e52361487c8d6791d241a441246f985c61be23cdd4b31a2d1be60fc948f04d236145f386ab2216361c39090fd19c22dbc1b3c35d279509a60fc948f04d20d9c37c8d7b2216364c17182f9110604f436691051acd1be62cb84bd02a6468c2b94367a91e442c0fc82691b26352ca528e471af509a617182688607452c3cd8e1684d343f4171836704d244140fc948f257a5312134c269220a0d9a134c36704d207e4a4792bd20661aac4dd86f906064eba819cbc91c8e2f7a181c72f0e4240cc28c8302a57b1dac0a984c30b6a4fbc1a98747238d0d9e4dd83668df34e4ca56835d1c8e2f221b3c26903f2523c99883670df21dcc9f6857919b24af46aa46f9a6620d9c13481f9291e0be4441813d270e1be43558bd529c62f7a37cd2db1aaa1be461f533184d207e4a4793b126621dcc2bf8cc327a630ca998d48f03f209a499886ab1792391ca548bdea663523c0fc826927621c84a5493af0e5e43e481988e9266252b29d8d39b1a5f144c69753af9866391c62453939986391c66c52db8e424b6a9c3d4ad0d9a333c1ae8bd484d307e4885948f05c60be4441815327ee35f409e8bf30d5609a41ae86f9270326ec62d46f98b3e1cd4889890d23e620ec37c907083f30b8c0fc52bd8a264f4a8d1c59709c2115c0c6461d8e3212fca11461b8e861c7c188c61b0c390b7635e82bf29a61e120fcc2dd03f21ca418892bd17d652642cb948d0a123a14271936f07b2346a1b3c4bd02a6468c1b34311a1fa0b7495e8beb0d6235140fc872319ca0d749c0850f1ac20bdc1888b73277a19dc98c538197d633941ae8d451e4a52a49de537182a60d3a95ec6090d5207e439482f903f619bc83f43118ed6054c26185b5069e4fbc1a98311238d494e2d18e42a38b0f4c27041f782a6130c0fb91a391060d3c8e285b506220bd28c8c029042107e60fc82f91106054c88582dd03f635dc6c695012322358c39993f529b22dd243bc87709e1464617c81fb0b2e182425d84e10782012c31788af20d246ec6c58743257944a6383855ca1d7090c8b594cc85b7182435482da9c0b4e4c3164bc38afe2d325b0d22526e2243a365c5130a322f0a2dac1530b6a396a0fbd44b02a6220c9f783530f3607da2dac5b713090d9e25e94ca85bb16d40fc82dd21fa0d9a2dac2f7065e16d417c8883027a1b2c366859f0af207ec2cb89bb220a2d8457d867724d92d863948e0516c2334c6218f9d86ba51c27aec6a929dd381635886091eba3812365c5b505f2220c0a981fb0e4626ec88286cb17c6337462693810d620d749e991909c0b41fc33b8b2e8d9b144c70246cba20a1b2c396872f18751b2e30486a920fe4fac33b94b3167d16d617b832f0b6a167c88582f90d9633c45fc8b8106ba0ae485289bb18c11b2e2bc910b2a02220c0a9813d03f61c8c30486cb0c5a4e1c457888f1f391b2e304859f0af254042cb8723220a1b343658f5d0cf2335465d92672852224c1e0885f0c5d3d76391835d275a1efc416885f0aba465425893e28b6b0be4441815303f6442c45d8d8317ca337ca808b6d057244a442f8f5d232a0f042da50538ce62db27ced267220a3e0e66a835d17b522ee66f835d17c91b368828f83160e224c33c885f178218bc1e094288d972ce4a5a8b628b6b2db433c94291a290d9e28c94a91c8e16d45f18cdd0d620d74a4f867706cd16d628c87290d5253b435494a91c8e19dc57e83678afe1464a548e470e424ebc59842dda1fa52a4a7881f90e521c8416e8d3d198e2f34a03859f06ba47ca16ed4a929e207e44dd86090e520b741b392530b6a171c93645b58e521c848d181fd29162cb21b3c7290cee2cb4929835d060615e45a643038e521c84a00830285bb0d9c181859f0b6a0b7482945b58f5e2e221b3c7730af24f1c9e98cbe85bb19dc16e43038e4253ca16ec721169a2cb4586857923210b6e33b93b0857b1e5445d41f985c607e2134d0fd19d507e6134910b291e361c0fc826fa92233aa0fccd4d0e4a364c5f986ab0afe0d743e5890d237636440fc8d7d0d7a09ba0fcc153244a35a42618743238907de0a9835303ee0d3c1b38e5b0b6a43ac0fc4269a922442c1348d8d0c122fb4a8094fd0e46339c1ae94b128b635dca2b87cb121a46ec15e89bb18ad0af61ae87cb121a20d451d873522264d7484186cb21164df42d386cd05b60b7415c82bd1f3a20c418154b1a21609a45f68ce706ba0b8ca80815306a6090c5ba81fd057252c41c155059042212a134c2e321fa09a2998c59f26614f6e262861b27b5540e35e867304c509a68859501137609a2a80c6b10d522fe2134c2e329fa442ca52826917ca2e54a8094fe84d3442ca7e94a50afe0b8c39182691836318462793ad105a4804a80c13d294509a62bf872304d252942bf82e30e463a6c0fd8883027a1cd4a7f8cdf06ba1f1c8e691f3101636042d091951ab60f141f88d14a9ff15fc2cf92011122444aa7ed4912216))) (q (ReplayFast.packedGroup 6 0x6c41a75515829e0632a89cba70afe2eb2a88c4890b81543e2bf85daaa1b05440c6546b8e1e51aaa85d44b07ed46160589184aa13493ca5d550786ba4b9297cc03b25f153f60f4825aa9e706a483754ed876200aaa4cd49918f2146c64254998a325262a73cb4f0432350aa6cc0e5020d52b67158006a8a7514c28e94aca8b30d74a2c52db814a4b6a2aad24f0f6a155419e53418e664d02a69c183027525de3908976a9970d5c1c254c786ae4862a5dc359243152d6225846aa96305342b754ad983a308c28c8c2aa953517417b54a59942168464754a3900e1a7aa4fc0e5032a20c28a2c3af28b93e468a28eb11f223e3aa4cc51d18e5523e911863aa91b2ee428c8bb4a8bb0b94173802a9e4b1c8479242eb85d65172a45cbc117da145c5e7547f835e04e2a3ed47d02620454837547d822604c2a38c63705f14fb62618876a28b4fb48a2545d85da00aaa2bc2af044941b6394906ca4df014493754559fea174c7b94d2d8b42356a695cd2b1a5949461ab878924a20cfaa19c3d72803264417c82e500554fb611b822b1d654ebe1ab931ea75b3afc7ee82311f6544c62cb905f09b906fe0c7818d037e41ba3a3c7472261387e0478e1ea5db517461c52c5a58a32ec664851719cd4b16a2a851b0a3232ca69bc1cd0bf534b669685a31a6d45167d08f911d6906160c28782a1c3164c85350338e524eba6f6c1a50b8108ce1198fa1046a3ad26d2c5991bb522a63bf818890ef16342b6423b85824292119c23304763aca1b2c3651b491be62c98dfa8cc71af487045b1853e0b3a045d491011514b63948723233e134498c4303839a0c0a045c9bb01150c0e2538600811707dc17188770e96022c12994030a12164c6f6852d039a0be40c48de30d1e19bc79e81fb060608440a5813303da07a49f681031c2e0ac4a2587290e9e41fc47487050c12181c419830718b914b60fb825310ee500c6f6879b05c6022c2848593094e50042fd852d0b361be42d8877d05f207ec1818211005207b40f4844d1c2e11ac45483c10cc640cc31891950cbe19dca258b7ca06745144574ded83ee022c28485931bda12ac25381cd27593e0e7c1851b0a1e34227c1ccfd0a2a34ca6feccad0a2a32f2449c4b50af60b7243bc8931bfa442c43b8f8317f22e549768bc09f07094ca0188931bfa50cc885887703ee1e6c3918f831b0633c42bd918e9f070b8c12988931bfa50cca00910b10ee07dc2c9879b1f0615ec045868f05f206241818211029607b40f493ed1c2e0ac4a2592c52065512e3a1865ca86714240fb85931bda12aca00808b275b062403290e7026537f644982e304a614240fb84a71bda500488585fb10ee166c37c89851bfa2fe46308cf128660d748524dfd827a1e6c9d68be50af612d435e8dfca75b1c8c7c1857b096a15744168913275a51bc60d4f839f06337aa00c1cd03ed37b617181f71bda17ec37c898502a6170c05a93ed05f137b617181f70b26070c4c282f902a6060c9f680b50b8617e43be8ded08e14fb61bc8e151c2d4fae87381889d47164c75153d38d1e405a351c2430d454f060a98572a2f709c48bd53418e6235b2351c43d0d454c1e05380a506f143be1d783faa057182434e425385c643f412989bb11270b8c17c888302a6052c81581f72332164c44992d109c64c1c25f804b21dd4c1e17182f9110607dc8cc90e70b26138c0e68133085a17ea877c5c328fa02d40f493c0912714f40fb425385c643f4171940304a652a49e988930af643bc2bd87730cde4d045f18753057e1ea2877d34119b9224e9f581f70cde4d049838be30e521d4c70088eb1c86224c84085a307820f145ec90ef177d4fae0fb866f27d633743a988eb1c8620ec84085a307820f1466990ef19714fae394866f29d94f4e9a08cc7179a19bc15f835d25554f1e35e918d0ea54d063379324a60f0d7474fc7232689094e17182528a5b14b474f52ed8d7a4c1c8f7935c8f3716ac72d425384a6442ca48879aa57b22c49a0479baa021c8c0fb92bd10ee1e6c5fc8cf11b060d742bd87c92766223c1e083c51a5243be29684a7294643ae25a857b0b2604f42ae8df90b3610f42fd818308d91e6e43b92bd0f362ecc35e8b07247e53926fec13d172a4d74486883b0aba07342cd85fa8f37540439181f70b2637f487586bd0f362db2875c57b275a20b417c81fb110604f4a5d8df89f070d746278735276137f666f857b2a062ce243bccc9179e354c35e8b570f3707f4a724253a216094a37cc14b21dd094e87e825285bb51fc3e442798e6621dc3c24253aa021c8c16e8d5317f235bc678835d04f2094c6c142798af64df2129d43317f20d74a8081f70b26054c9f7835304a6090c3cd81c3031601e4a08827885bb54040fb859305ba37f49e386f90af61af47c1873321d53e0e5ed8cd51f064bb29e3cd5b0e662f9445d8cdf27631af415f92e4a5db539c85d862904c537f60fb8153069e0d4c12182a90f3616bc1b792ed087a37f44078911104a4ebe399873518890b76a8081f70b2634d45e78cc90e660d7415f93af1a7e168c16e81fd16ad4ebe0fb859302a60d3c1a9824305521e6c2d781c325da062c21e80791bfa4e4e73d8278a70f3f143c353318ee60ed49ae51358e7a44d245bc3c50ce222da89ac78d0a8a44d2875c5a306121e1409e890d21d60d4a184c7330b46) (q (ReplayFast.packedGroup 6 0x26b439d8a55015e02b4055807700ea01cc36a83790d7a3ce49ae90231f963a3c7b0890d0d3615642a38a31205e161c99b84e90e3a0ce41aa89c890cf25341f889f70cfe25a22acc9ad015a02ac03b807500e60de49ae90231f963a3c7b0890d121e1564433833905ae0d4c4e454a3aa460914a51881eac071a9c52a518f8d5e463a1c3c58106b606dc1c351f9817647e2b00c6b3240e0f6ca9551698b0245a2affc8df06ed047e08f8a4691bf01d403988de93db27b43398950abfb129c8594e4d8d663932afdc6bd2a9557e638882f4a4ff1acc31c4e718b2a0f8493f8e70abeb19d439695f4ab3f009c2648df12b3e15b2880d5f90f2617043a09100abf31cfc3c953f1810e1adc146828f04a203849f8802aabef33042c08aa0abeb4f844e255f3959615fc57455f18b0215fc56255ef88ea11c41e0843d13354f9e9f385810afa335aaf6ca1907b212fc9bc544d86a20944a264351805605641a855eb889216b42b6420d8d6a0f9c10655e98c32081473853ffa7fe2b9c2be8d74a70f4e1ca65526b86c216043e547efa4d61fbaaf3c6ad1c315796072819d020d578e2b490aeabc3093c1a651a18d5a4682aefc1d30bf945c68b8862a843b0a5410e55dd832e4a12aa3c0c72a8d42fe35490be9c531cbc71455db9e7a04caa25d44b07e21a3aaecc73506b648ba8f7c82523de4992a5bc739296d4e5e1ab905b0706090c9cb55d786ae422aaa7c2b32a9d57560fe92648acb13d421f43bd877a1594226552386b2548aae9c25106a5574617282f4ab9f0b34ae6c6b504164962ae4c6b50c75136e2ca83e109b552f6a5e86308f5b1cbc33695c90f5a45baa8bc1ab2a2d4f4617593d0ab97162c2b655c984325542ae3c53d09c503f6072819501f95716a5683b1000d47c616c833a9e771cbc7a14edf892e0c4a404d1f11e763b7a3e7c8090f9e0802ae1c6b30c8147c60bb8ede9dab05dc0b38ed485570aac12e46f78d4e570c407869d282a1bdc8f855c392221f1c37a8786ab83121c1fe511ba236416aa6bc59f20d2223ca6b8784ab7f165427155bda6ba3f148cd55bb8e4a160c3e555b991fe00740324edf9dbe059c76c4f3b82de3ceaadad5b72b6a2dec3308b7ea317462c37955b78cfa19bc3338b76ab6b19cc3358d90806700cc02c55b3805e01eaad8c0e9020d56be8e38254ab5b471c3cb55ab8e961a3aad4c4192575569e0178058ab4b1abc3568bbaab471cbc3968c1e81df03bc08d55a1887a15b2acfc1ab02b53b5e036806b1dad56762168602ab371f8c3e25599956a167c5594f818f1a180a47ec0cb11f93dfe7bf8f80ab2f2a24531821915c90a9e30a86810c7507be0f782a70445565624683b707fd49d636092730cd60b0448892751229564e1528de521290a263be8288a11f1674847452f8f1a14ba989c73f26252d862898b60ab230b8c38f558f8cde1ab43918e190dfa4e12ac6c54109bd562e1af8384ab131c743888506ab0f16a40a4919d11395616360866706e9560e35e92bd24c956064068910aaff49cc8f791a4aafb151c69b557b86464492abcc57d2aef0d6c3e55575864636ea8acc0cd08f64562aa7c6091016203caa7862ca1ef1da487b5343a6861a72ab9c04b29d955c6452890d0baa1b843c2556f9086157291ec723247955b65a286bb168d55ae2ab8f3eaad3093c0fb5567833e056a01fc3a9007e00528c9c1a32325559601880e702ce030c0a4945300b1558e0ce84eb29b1558620c8960aabf039c0c98148a5f717340cb92faaabb03ac95447d380621f4a1cac3950f05556e26983c8a57f162495f49a1893a1ab44d0555989da2182aabcfc529953b4616c8ed08973039425c84f0aaab05049335553896613baa2bcdc900b14f962bf851927c9462e8c5874ea2a71504a2b405ba2a6016aaa8c2d90609553e9e181fb04860a2299ec6070d5a24344878911116221943d5933caa9b08ac377554b8cfa0aec3579424aa1b1ca4412545787ba257232cc65928ad4ce63c79338a65316449945297806e4a5a297c73f0a5d533e2c6950c9b4b023c6d2502b8d5240aa9e0c58d278153362cb94cea7871aa4a6653bba7764f0a98ec6b72639271635489c49ce31acc7384d9b8362366a93dc0bf24f5284e3c68a129bcf02f46f355218b0e5482a99c6b52a6525762c4895ca0cf1d048334f95a1a2001a3d1c04f0f45370e0c98f94913703546e1446f80d6226a236c46f0f0211b2aa4c19529b1551e203803500b1470603591c0a23b010c88e491f8e46247aaa2c5d5146a1e22164c7230f950b1e16482c7016d14be297875eaa870b04845554182360b9c17b553f83f618c2a9ec53d25a138a6714874eaa7706dc2c085d6a6a34d4467e851d1a8954e6147828d058e0972a95c07100ee11ca99bc07300ee15ca72ec57f1cb9369e0398075015602b46d39336898f0bbc015814f098e54aaa9bc61707ae18e29d9c57b2765514e8ce87b2a6831ca49a052eda8a64bb2a19c3e7286554d671e81a30352062aa99c619040a18ea176c2ed20dd34b69fa8d2d1aed54c60d18186aa5f3e9c1168eb8aa5b00ac0a78350aa57044c07a552985d21d1aa93c20f2951549696b81a31309548e12282749bfb37f4287851b195d54862d586a0aa3f0194099551d84c20e0aa8dc3d7097e138299ac74326695466039807506a553b603b94ecaa2f) (ReplayFast.packedGroup 6 0x16a623f85cd0b51372620592fb1b9228a28bbc8fd22ee2392b02c0e70fa5462623f9188ac07011c0c65237848a48dab00c69f24920ceaaffce3b0416474aafec20b280157ce0cf815cabc70eec1fd50c78f0250cc86382f8aa7f5174a56871ea7c34f84330866916854f865a2867116ed19d681f867527c154c6014825aa97f146470c4fd58cde0dd275aceb51fae101c7ea54b1804a006410854af8ce61abc36092c325b9528e1ad9442a8b7083c74d525d8a961d043b24f438cfa3d0c92e823e863b1dfc23a411985c20bd418e8209023200aa3a3c2e1064a1d1aa28c3c11f49511ea5f86eea88b082474d41d783ae18029eec35f06ae2a529e0c58315654efe25390a89fdb3fb48258fe78dc63f9a7f6c6e10dca3fb26abcd570b4235ca9d6c1ab295d0bb617482eca2e73b7c8b9438185320e0226dc4bb09b54bce2958e84a47b0b9c75052378d4e5112909c3d92b7d474e35a863ea393053c1a98283030d471e18384eb222546de1e0843d1b49460e12282d906b20cea8b4c7110e1e47d488dc2f921d30f04a9f50cf83f64652454c8a9074942e672f93c12a2e511a81fc6750c61408e10193dc9f97082417c4fb9abe6160c2c08d469f3700ac82f83d323e93db635b81f69ecb516ca288d469ec71dfc3be846b08e6035404848938e4a224a70fc6b71c3d3d8635786bb0c1e528a7a9c2b1236d3d1e3bf818e9e1f06a4a984db5819636d2150c2a105be55ec1654f098752460a700c0a7044527fe2f28e0091b30a9446c49bd80ca43a44de449189220a944ff49f5875e27d2780c6b7059d3bbe2c884ae9d7f065c81f4a3381c228ca758c0dd05a5380624795e29bd70df497940f381e203cc6f54df5889a162c2b74deb8caa196c38f4a6f8f761f9c4454a4b884623fa51ec479093d28ce15292129453030c02c47e58fca1f9c24f4a2586ae446a12ed1c704b928762c784e0942326ec8a44a0f835a046a221c4790752110a504c42b0ca243a41fc49ff81b202da1d9c3b322a127f68e981bc877b123c1de49fb883e14ba1c0c06d070127e62b490d093ef4accaae49f5883a3d12041c083031d25ee28c8b88901320244bd49ed9efe2d3a4f5c4f909e61c7a08ac115026d27a62c694b09383166423549bd803a0fe2087c10f01e908e60ab92d6846b0d7c8b4422f845e3e6c7d9822d1d7d08be11c8235045e3ac211ccf8f04723aca4d8c35303520d324c3c1c70bf525d611993ac92d315fc2c08a5e92ab16fc7c380b6929b03c40ad493186be0d5c549491b976a160c537490186ba0d7c537452f808a01921bbc01b00520fa208fc11f0a5e047c1bb89010cf626744fa4377a42a48844d68377023e19ec333891b1262253446f89b1133a27024a6c65f023e19ec333894d03f61c841ac82450f921f1c40381632a461b8c34f87052391253635995c324b20f6c4f8493180ee01c42bb857b2c021accafe89e89237047c333867b130e26744ba4901823e199c525437786ee246c4aa486783f61a6e1928dba86ef237c08f80af015a02ac03b8073120225344aa858b23f61a6c2b8859b12d226f44ff88671e1e27b449889f7094e151c1bb86d5204a1b8481749318e4215fc70187bf036e38046e3872d126125a62c589692c01253608f894d0b163e1c0ec879113f9240608f807700e624042c591fb13f225a44de850f0cde28424b4c07300ee162c2b880710d664a3c2f485e713f9240608f89fb12d2146c33389eb133a28a234dc07300ee37c438c85710ed2237c32f869b24fe58041ed86b30bba240234dc86706ae1a6a4fbc9f7023d27f6039807723f602bc011822107ed27e64fc850f0a32283a4fcc9f90a2627f24ffc67b023d27de3378a3293cf12cc28784d6935b1acc4d649bd823e19bc4ff49ad8b2a0f84a954969823e19bc5124955823e253633e8954928b163c29c8e8a90cf047c33789da8d37047c33789bc8a5f14bc33e895a8a5f19bc08fc11f0a5e02bc011869b07ee210e29592368d37165420c842109c514be297807700e211b487183d9148e19c44fb411f8a5e047c34d858b1f0d1a6e52a80af015a1b545048a31096a28f42cf80af015616fc2bf88df1392210c0a089450d361a9435b86b3131e291c35e824506b248f234dc07700e21664238952b0d36106428b89f6908701dc03a80731e8e3d9434c8f628d3715fc03b807108e254ac24c83c11f7114be0578023003e005c010865f0a5e3d4c1ff856186664c4a297c0af0046197c39e856107ee14dc29745618a961cf432f852f86661d9208fc0af0046197c08f852f07ee44d41ff45538e4a20ba19cc76902eb161c3c1411f8672263c52a81750f2202bc05686d50d7a37ac83a86b5023d0ce603a833902ea42e44e48a551e16251405780ad00e201d403982450d7a1b547a48eef02d207647b64175815a02acaff817489d31c8c78441758672279c03a8073277e05d44e443558d6e421a0bac35714aa580c05780ad00ee01c403a80730daa1af474790231e02433c7b0898f06aa24343e585770aa605d451889450ae2062c35b85e921650d5635e8073104a1e2c3998557143a54845184339929a02bc0558023003e197c43383f7143a046c19c835514623c2c4a280ad015613a446f837a8ab3210c2b044e980e650ec4e4832f1be90d5605780ad0042161c99b86d50e1e1c64111865c8673)))) (q (q (ReplayFast.packedGroup 6 0x37341ea844b13810a16142920d854650fa8c2d0fb014e0294892837b1fe905860b0858b2b3e51728c0c4291e790a1e87d804700e205940b3920f1e9e0a1c17b94a91e7a05848bcc3cf2969238e072804700e2238c79e840129520e9c1e79001007a3a4c26994f50fb1238e2848103026d232687d80d71e36059489282fb05ee0474799812b01ca40344648ef522f200dc12f80fb0fa21f548d587c12ac601ec80780bf1fae227c24990111fea047c8dc48c98256403408e8f3301ca013c06b821f05ce07ac0218071030600ac7a783a700d6238c1418fc12d021e56035803d1d261f443ca88c903c63eb2471c04300e200ac1d3821112da2674a989001044e3f0401e8e931f5a078c47140578062030c02b42a19d76460478d803105ee0bec892816521f60154150818302423bd480691852b4e1ecc8ba81012002012c8a251819e363aec01882fb224a059487d8f3301ca072c07d821b0f6e23247d6810d1fea46047eb48c9a2963fd2150d12521f6015478d8f4f01ce01ac018804d05ee0b9c17d81eb02ca03ec3e888c9017202ec0628ef51fae011c14282a1235a00ac7d68fc1074e4832464cf1b006205947a780e701f6086c3db912521f6015417b82fb00b246148068121119146162059683009640028bcc2f721f65a2cb438f1b1dea00dc388871d02ca0394b448f75031e02f40ca858d2d0a45e48aa8fd706fa4612b45cef505ee1c4438e90fb1e36061c08e8f332d1305940e59685059a3f5ab43cf33023a3d6e7ad915ead0b039405f80371cea03ec3ea87c100f609947e095ad1fe95a0e2059681a28a4002b3fc0e1095d59f65888b190a322c321dac3b524e559ee04786b726f15406a808bf30d56364aaacc50d21aa556420b56798a82484a4f7c54113dd59de39186ad2aed42fe39190be89b714a426d5071a49e20ec19e870720e1268633889a09a1b15f468656758a322752b39c0d7043d388614980c91c4139162cf8e44846b127411a54b78c1e52dab38c66f259159be3569634acdb1aa498c556f8b06050425a956f243144a60a0857d225159ae02586371185240e05d8902a73316049cc56698f9247cc90287012ca9599e6508581153959960db958aacc706dca6555f79fea3f4c3728ffc8d43130c3504aa7abee160c2bf8aa6a70f06dc9c345b789864bfc0ed85b70add3b469278ed0a65f4cbc67246a18d4215b244bcf7f084a04ca350c4c30d42377444b56618e221c5c38e825cacbf19bc33d8c7b06b62adab2ec0ed141d058607881608a57150429583f7015e596e38e93d1a6e65172088c11127a151d63579474ac4f1984b135565832655926e4c0351b91042e0ca810aa74f1ccc9d3559f8896567aa91c6ab2a4551ae38c946a8117187c04542538c3e094a751c5391d45381e2c08e069f1b08c47c655df81c2122a256c7912bbd075e25681d6a4bb0cb492e56598d6e43da88bc283222d124603b8490a38b16548e255eb8b0e57aaad3c0bb2b4d464e1519192aabf059caaf4da78046369a994c78d265138be2c48e2e9daf01a476b515f834e457ab2bc4950ed2434418980069f2b1da47ca452d8d5214b29a4c72526911c263928708916f1aa445b430b809e0c2aa60c35d298150563539414a4571abc915532b8e7a4caaa35c4c928d5369e00b8da6acab0d5c19e54b58b1652d2110c591044153462e294d0a893162ca2452018af64802680cd010b42343295dc43f257611c2b29c5cb1fe94a267a0928725114eb62b493acab630664ad85651850a50fab27c5910c061df423555b384ca56ca1c9c3930f0559362c886b3094e0f6c23542ad855a08a2b25d23f0c6155162a08e8aa7730acc24c86f2a4e31684aa252678c2607da43fc5a12c61184e35b93b88797181c30983ca89e3109c7a2415f82be49c2155c1e9055512e6933816b211d0c86259872d0a3215fc87c93e511d623a447984ed10fe20f44f391c309e212e42ea803d032a03ec06587d5064159263728f7cac8f1b941c556458d0a0d02b21c53f13dd58c60db9630a67b1b0499e933e90f31c9443c50a18e66495c7e287889cc31e442c990a11cc1590629e910285bb15f40a082dca31b46343a7563f832e388286fc78721be1bc2b1ec6af26331c8498c55df8b26577ab1dc6b7145958e630394b6ac6f0d8435787bea4170b64905563586be550ab19c35f0f7d58c68898fc52b155036342940cac5f1da425e93cf11ed58b634091d8a8bf1abca2f53c78d4e4f1a3e7c6bd0d823652245c48b095d00e611581df04e200e43e7562b8d521ac45d849e98b6e27a2a57c2bb295d58a6391872519f1589e303933f2c4b560432352bd8d5a1af495e89c4ac4724d43764e2180da3882a2ad4551fed192636092732b021922b10c1ef04520ab41a6561f8cd652e2b0ec1ef1c2e0d4c15681a906f136ee1938dbaac370bd43888762ac3314ec3b35617905a20ec3e688a502f2175ab0ac58114e1502e52487cb0ba6502ab09c2d90f69566e1608af6807700ec1e4959b00f958467928e3f1c8a23d42e488472995474629b91d0a9df144ca77560f835e1702462c6bd11894b5696a818eac1b06540dd52d58b1a164c96a4a018f1e2802b05c3db2b8544a6896890d249e20ec894833cac130d841ad8ba282b7056c0b081ab0ad93c262408f08ac0f0eec1fb52fb8d7a4f0a080c4d30201) (q (ReplayFast.packedGroup 6 0x41263c891e2a08b166c2564fe59fca0be2817c2f90e3a47d2810c2f90e3a1372800c35b2add3fae10c866b25693aa638e92d08b1316247544fe7827a531a7f2c71d09c13f5e1ae951d20b5057e289815e9f831cbc16247a98f523cea7adc2b31eb3023c35b828e9e9f23d442396648c47188c85d4f49a8ae06ea7a1c5e51f7d3ce617193709e6741cc8fa4e2d85823f4a308c6a929d5157635386bb0dd90f2e30883ca8ab7023c2cc854f0b361dcc2ad855d087a04f47168e1e9e5f12f42ba4f039bba0d8c873434b8e3e0d2cad74ef586b20d6c53d452b9e0614ac87e82e70e3a3bd474a832f0b2a1384025802b2a363732796c5a121b53c0e29590fd05ce1c7477a8e9504123c0a295c90521fa008c2954905a1fa1c744824f218096373278dc2a92cc13c4605a837a9e0747140154ef585ca43f276ec6b307c216549404e7587b649fa29fc68707ba14fc3af877d0efe3c0a739c66520a1393e2cb84e29c1f035c095852f09c52f4e386870f0a7e393a0f3c61903ce18ea365c6cb17a6143c5e34dbf9b7e40aa4c3c531130d2b6656c85a3159d34b637086eb1fd527b6907859101252536a0293751b25225e039931a8f73153498190168def20a4a91465bace24b1c964867316910436086948a8cb335f42cf8d868cab11f4241848120890316359925880ab010c02a81e713760312231c06900de3b721d5c06d00d63d2218ac6bd0d8236220f7c14129c503ce35e86f680ab383c18a832f062a46c402a810301e607bc70b40f3862a079c17991b102520154081804301e6118c1119293015a02d4097833307e21ee432d86551412170c1d5889719cd0eae44b8b751ac63284696894c844b1c8c3928d4c81e70c5411280f30932010c4ce83ab0852484c3dc81e723620fc432c841f0d6e04a40fd821300a639cc235858b0b721ca47a189ed1cea143c7888b5a9ce7079c02183150caa196c1798077141243420f7ce7303dd3aee23c849f249601fa73ad02f0dc240b23dcc591083e03cc24c86550cb6079c18a82f30252010c301877d277e01c450490d12c9d118e18a91b100aa040c73942afa0be1382079c0f3094e0c5419280f3008646c40f782df06660cbc4ce83ab0d6e0a2c22a8463000e06ca079c04303ce107c1128315064a088c056805507e20abc05a929305be04bc17991b10cb619540798a09204a170c3dc84eb20963f9c82647b98f721f748ba8f2101ca3a4c810431583ce010c17b82e1044602b43cb405583ce010c18a81231c1e0bdc87d80ed05c2088c02a94a901620fcc08d4315862a383a3cbc3ed28b90c5611283151ce60b7c3cb8f371e721b8c7974315a362452c18a82f69ce71d1417092a29c1f26ec96c4e018e5a53ba504c7690e3e132e2658a0894233ccc79686e51e692826264802a937b59247b740f387da52b4079494d85824282079c3ed01e600aa471c6b7277d22d6287851916b52056197839c8fa70d7c45547b9ab623d623d3cb07057e2ce23cbc2af14211a7e6dc80b52cfd0a668b9800684c31d3c475916b231a098434f41e383c60a641254795aabe514c02b46518d0e4c4a162c72124710af60ac84cb01e908962158a090ca200a44de80a704490a1e0d4834712990a162d1956e8437029405984ae82e74184835935c821b146c28c8bb8818b380403240bfa0921b8c7f2407b86e60bbc4c240159e360a1487d81731bba3d3c073806b224a0bec17b805503d60b9c00a8fd7248a46b416f8ef51f823eb401b816f03c6014403d80bf018a3aec08683a70056012c800821b023613ec3e9900c843702c4707410d81ce01ac15e40c59e3605cc14290fb1bba3d3c03580e7224a0bec17b8055002a3f5c9228ef502de0b7c7d691ad1f82078c028807b05ce07ac388871d1cea010c1d6911d024a37341d3900d12da1e5480040bf817a02fa03dc03704be0824a2e83a70f3a1f0403d8de7017f02ec10d401585ee0bec0b990fb224a01541428ddd1e9e3c6c7fa80bf0412452ca2e8fad074e043400a80c50192086e3cb8eba821b3c6c018803d1d7640048c283cf00c90056028825f01ce01ac1628ef505063f040f1928d002a1ecc10d810d01f63aec1438797823a3dd2162c0e702de22d205fc2f702e63fd4388871d05f63c6c14290fb1bba3d3c0738e7522c656b477a8fc1006e05bc05f8265116905ce14290fb1e363ccc0728f5b036a1e5c03891931fae449417d82f7008e458c12f828302c2238c7e08f4f201a460475d80c500620a4c7398ff522963eb40f1810d04621ec43d987b9102a45d43d38249049603ec162835b0d4e05cc455543fa48a0bea3cbc2fb1e363bd401b8f5b1e66039414290fb0f2e097c17b82e72ace3d3c0b791931fae02fc45a51939eb643ec8c947979eb643ec3cb8fd72327464c7fa4797a1f650fc0f487971fe950fe77a8f1b1eb60a1487d8fc1287e05bc7a7956701e20bdaa1fc265017e3c6c01b8f3301ca22d28b1c285008e46140484f5b9e363ccc7ba82fb1eb63bd4471900d230204c27adc0e5006e458a4a3c0fb0faa251a150cf5b030d0a167fa82a105ee0b9c17d90fb287e0a14464543f830e063c2c694f2919343ec8928372854323241504285850a3f5c89282f705ce43ec023807103960e943be877f0f1e0624a7981a906f60ac4a2e9013287e082c37190110d1e0fb4344543f808e) (ReplayFast.packedGroup 6 0x43635e882523622442041c65b02e216345c3835706b231dc2848cf51e46072c1978e95031e0624a698083021a2ed2041c083043d33d62848dfd0be24b1263bcc7719ea4c9467e4cf5a926166c3b887530ee60d641ab8769264a32e45df83550d6e1e449638d1a98ef4c946904b8798e622a614285090a1e526463a85f1839a16ac2aacdcf1bc611542fd4285a64a31fa0b8c55502e2320455e835b1d1905c632d88a90aaa05c414296290be22e1c63b8cf50e5205c435687c920d2481441292191a26050455d4cf58a1233e46878ab71fa244a43c8859b03b240da63bc2850aaa22a42f88171170e1424b148c1d25da30946108a811e6e1e4435684b5065e076416e83a50b3642c496785fd0bf602cc7774b8798f61ab498c45f182e217c43978b871c321d4c475924f24321ab45dd4b87abce31ea454c5552cbe1554312835b25fa2aea312d2fd18fd156e8a086bd1575155632d96290ab6155467f8d231856320468a87350d5a0b6425a857b0f921e843048d288aab156c1428555065e22a22f8cc250be236722aad629170e1cbc3a68e6118ee1cbc3a688eb249e58a490c855519ea1ebc2a893448aab0b64397874d11d241a4b1487af20521d3447584ed09aa15ec2aa8625263131de639917318ed3986475883b09da33e4687857b096a13544bb83c11e9256925c3d629184a17c49a248a98a12072c17d813b026a0eb48af88a8895b074c7858e610959156e1428b8719fe30ac6408d150e6a0d6416c84b51782458c486890f107640c441b83070206156c816517d83f63a528b1c735208b2094694503199fe12d469187730ee220ec8408f5f87823d2279bc93925d92e1e8b788e910660a145c38f370e5e3d7c16c830702064a94816c509095a4c0cac490fc9ebf142479194989e6f14249768f23a08a49b25c3d16f11d241a479188eb170e1cbc79b8f5f205320946894f5f8e5e45bc47490691ebe3e164128cfc9ebf58a48b788eb0e5e0d643b98771210212d41e096130c1223ac41d8bbf1e9316644ea4f37904a31fa5c3c83b0ee61dc460e8bfd184242041ac84b50b320f044ea8b869e471ca4761c8251a410a1632d828497774dfc6874285850a188c74681710c4658a48b788eb0f961ab45dd417182e253845574bbbac5233e465a8c7b184a343c5dd82d922c53a36b148cff1a4630ac6408d15157a05c4356920a9b3b1ab44bb428586e60a1474685090cb658a4a3492c51d86348c5a48d1d1eca1ab46ce4ec3a2de49b495085cd17713a36284865b0d1e51a4746428586e6196c347828509ca40b47618ffa9d1b1e4c7468355172d3b0e0968127025e3e1479b8ec31e46030c8be4eff81d2561a559c2bf070517c660e857b18410a16347865b1e92188c2f888b915660a146154ab38a12188c1b98dfd0e521d3c47a8847070a1ba60da8f2302ee059c77f8f5f1e7a377409945f18d1e196c7a4862306e63a34b148ab3291640b4a7082850a9a52849e085c52b4a23d42c890a3108e178c2f885f5206240a47c28197019611ec24f88710fb606f437483829e930dcc7a4902d28d24c0a142ccff190234541428d0aa9e734549be8d0aa9df30849be8c1e917322e455754eb98564a8460554e18b0615f467a54a18f921f2c83488eb27823454a708d0aa91730ac610948b183d2ace55e8ab31562522e2d19492a8d3164c0e68de303123cf48af81329e9305941b9854d0b8a164c0e68de303123cf48af8ec31e463cdc7c280c3006206547a452418e464902a2bc3bb0c954f0e45788072785514e1e091a0a883188c65a8ab71a2e06dc9b840f581ea4dcc0154c63950215f461044e189c23f9426084bf0412080c01546239262188c6314a9f953e318cabc8cb0a8331ab4a05c6a71a414276053909ca80b165c73b84dd098206fa7cdc597011e06340a78dc7288a3a6c1018f9aa7734ee49044bb991ea211c475924f18f232cc5dc8c22a783568c3a653bf98f60d5c65a5375811e06fa86dc24514492e5e86d8c6306ba2e5a925d24b19014dc66918cb51c52309298dc71d2c0d4b760d494409ce70574a588e9a91732af42878ab0902707f496e82b91172204c7395311a2d622f2985c1b722214bae8c7959b21153676160940a877f0b8ca228d9d1b4a0efcb3d490192022a7c1b08ba48e1358ec04546278572548a311c35706b62a7a310c72d09660b6497586230c42189c38452eb8e5a12cc70c874d11d613b4b09862523854b1e047858b11d638cc458908109621c0c1e0856d0c5a482422481fb2cfe0a3a5dcd05b0706090c15982bf12e22ee2951d0bb0dfe510a949c6b713b94a362a481cd1f014a06a4c8c809fa34c4468b49d5811e36940c6843d283105c62bd93c082d716740b889d51fa221d40b594f882e305c4b0b94689777343c65a8bbb0af6463a37bc6f724c9492e3378c7aa473584c31284d4a3c71adc047828ca3631eac356954f0ddd21ae122886aa3270b045a151858cde30aa8c0c66f197545ce2bd9344a2c70d5c47588f5249e211c19e833b0706050412182b312e22ada37bc6f7117144760fd8dbaa1b70d641ab8ba49e873d0c73b50a983f63a6a839c2bf15ed397ea228e5ea0d7466ca5094749cbf4bac72f82510995414635990a890730f4c41c45058a0a1d141ff504d81ba4c2a21ac20b0d6a10d249cc32f0f2224e2825c6b30135))) (q (ReplayFast.packedGroup 6 0x161c30185fd0b5e129248fc5830af62b6a45cc35711711b6e2d087210db5246e0fd8f58917338fc47a884720da1b8c1c148a996c2333a36dd5710f961b9c36d942a86d70dac05b4805abe2160c57147af8cfa1a9c5bc479d8cfa2992312c67d16a1188e1af95ba8b93131430d43bf85c623b2129c02d05c643f4311872f04a632d48c083be84a7196c129862522de23d4423926d06ea48c447587210d5a1af43ce877325420e0c2e482c10f5e20144af8d1a900b2aec2be8d128f5f1dcc55d95bb16751e76b198aba877f45bc4749069104a32e2129c625005a369c17183bf0b1a054c3ce8252877f196c016916f11d241a417183bf05f207ec87d86250c461cbc88991a10f5e0f042728e4f0a7a08b23d7d16f11d220cc83488eb116207ec39786ad24e646848b4907f078218143828e4f23ea435c95684bb097e084ca118d06877f196c01682e30c4a0594311916f11d623c4458883b10220efc6588cad0d5a12d42bd8e472c96390c9298cb3078232bc2c98e9b13aa07ec5d2868f16560b3415d8531039a09047f48dc91ee10efe8b788e920d21cbc4128d130e5e23a4834882524e61ab488988f5108e4fe42d183bf07063f04160857b16750efe1ae8bbf0ed6346c69285931a121d0c1df46258cb60dd435e8d208b6b1e4c93342538d2a16d431282528f3b12f497382e31e8616d485c46e98a7a393a34ac15305c63ce472f81b11309188e61291851151182e1ad93f90b3e0504838890c8be3082401545c78ed2161c6fd455b86c2247a2a8c4b524710ec68b291e087030d6448f422d9a02167c2d18d028107023c0c3402d810600b46918c2b19021c8c356822d157a0d6c0b88d15050a1f242c0895f1a390a1683492052226166c1429218845b020c295822c8497167c8ef422d805a32ec0418c81045a165c69186ad0e4630ac39a824b097a47d418581b5031e062422b813d1c5e48642cd936486174f54899859b050b04f495f424b9a2a4414a7985791a3a14f4a34422d86ae14ac65d402d8cb6020c295802c82e305042be921a805b05c4125802d010608b428482850d5a142473b830b24da4c642e38d0d2b310c2e2c792d109c61c741e0872f247e4682142c373156e4dc434786e8845b05c4397824b045a00b4041874d11d623d49278847243204f414294930b364afc39086ad269e2a7c8d48380850b51044af8bba82e3092c116802d01063094356918502e2142454087211cee308463191290b3e53bc8cb8c228497196c041852b050a020c016822d0496165c18585091cee137472794050e2a11a4a3483438f26421a185c72f0b2e1d34475924f243204f40c481b5263e524c356859b12ee4afc2a88cb0850b020c016822d0496461418586ad0a560a12185c5970a1239dc742946920a90a163a988f5108e450436386c52926302c4cc899702ca53acb089257032e0b0c473424b8cb6165c2958c2526e245bc0da88eb1da20622116cc7b1faa1af463f402d810600b429586228403023ca02402d8106165c2ad872f0ee217c41428359005a142434a402d85b247f42cb872f0cde1d4c8a09493264a23ac47486c70b3622c4927906910660c2c3d78d13097a39dc95f8e2f23ea04f41d8845707820d0c0c786310c56592c03681e1049604ac305945d103200b4402879d04023b84182822d01ca1a3c75547afa7f2168c68d91991a110a16041855b0be21cbc92587af0a120a123d7c5970d2b408472781fb28a517c629593be8ab7020c5fe83570a56302a2aac7910d2905c69928c28810758a40b880830aaa348c6158c8119fe1cd42f888450ab5189667a93028be32454822455b8e6a486409e855b0afe3474a908d0b1a52174625988250c12584c486455b8d5a1f2483490448aab196c2aa808302e258a42e887290c4a156c67c8c1d155e1ab42f887af108a24547c247af955e47c43d7858119ee1e4467e9659048a246a3d7d5d90d7a33f22f8cc1d195a38a47e0816d18ee48622adc1710aaa020c2e886250e5258a4287855b0be21ca435687af108a24543ba88250b062aea3d7c519243204f43d7858326311ebe45c9521156917c628492ed183e161c2f8455b8106156c4868ec28c4b142463994990a1e161c63a85f18b56373c1db86a08ba31ca43a988eb11d241a42ad8f850ea623a483488eb0e521ab441295bb1575156e67c8ab7283256ea2aac65b0aa90e0616c872902e6418498f88eb11d223d43d78197249e20cc423848323e20c1492b80c9070115560b8858d0c4a14242aa81cb065e063c79e813a8aab18942ad8165010605c42a785550e5217c460e8cad05b21ab47148fc106ea45bc93685d1032e120c47588e9249e41a44199219238e3bfc18345f182e2189428785f10a32020c2ad8c77243204f46ce8bb922dd36762c68cf5839a062263bd29f107d17c628492ed0be2307a2aac50919f24dc47e8850f24da06d4682859b0aa918962ad8171010618943a988e920d223ac927858d11524864889813d0b3650f42b748a9a5fa30a2312c55b01061d4c992934f11d623a447a924f1066211c3948cb9185247c41c1955105820afc439455b82e231cc92588a88107020c2ad8c8106b62af22adc0832cbe020c31181710c4a0d6c557855b0a1222e428c8ab50b0e1e442d5939c976b1af48d84083810632041ac8bc106ae32ec5c3c1cb2169) (q (ReplayFast.packedGroup 6 0x29fe53f836117092fee5fd835b14fd486e56a922515cd48368fe9432a41747845d8835918dd47861ae83571741477e8ef8bb106c22aaa8efc35d06be29e28e4d18518de0d6c55551a18e1e4c6a8c2c35f06ae2a6a8b9d25319b9436e21f846aa05f0fcca2e41d183a20622805ce191f8241527c2c3c113891e863908609233e133c3d04eff9a8a16045644eef83f64f8c3184e8ba28a186a72fc5790b022b6a71dce3b0b0615ec5434e3b985e15f45414dfd8e3a47149e84d2f955216046704d2d951615f46244cb3986615fc6284be797ce15fc5e44923a77a248a641ca6d0b022e32636cc370af6313259acc830af232124d2d4c51a81248ea038d448f3b24344124625951e160c61b44df971256ec5364435818a3f020b9c9230b022692062c1730f3a031432f832f086903163ce817309be031459a862506c234bc8b94b35a01605ca52dcf8514b60d8457a479d82e603143ce86b5023e197c105864107be37f23cec17309be03144ce8b3506ba1896333867d160502fe69680be82e71e7433e866f02e603146368b230c4a5114171874b2b6a047c74d8203039a47241f6802a8c4b19bc33e874b2b6a05cc26f80c516020d743124c6d8cfa19bc3a595b502e6137c06283570c491e7633e866f02e6137c062874b2b6a1e741af8625a3422cca0b9c6250e9656d433e866f018a2de41f890db02e52e7e571836117cd2a666368a9906c22e7a636c35906b629da4a2cbc906c22b123d7c7af15320d7c63647af86ae0d6c55444df9376199c33e84df162a03144ce84df0c4b19f433789bb1625150635e93a689bf137cb3c80c489bf1ebc2a084df0cfa19bc312850f23091ebe26f867d0cde2de40b9c6bd02e51506adb84df818a267406287af09be15043c08e8a8f5f19f40628667128a1ebc3978cb2928b1a9c4ce8b7c8f5f3bfc06289450e5e19f433380c5023e197c3d78593039a34bc777899d16fa2cd46fe93b1160537f6a99923d12da57fa3d7c67d0f5e45cc72f95bb121a38ec9ae4cb39bfa32cca214d2f8cbe0cbc87e81cb1d2a10d417282e7041e34bc3be878107420e94906818e9b3b40bc8fa820f1b393bbe1ef8eef2b853bfe062865f133a3bfc105960a98ef0c4463b42dd896e168c16e47af818a267433e866f16a229943d78583269246168c28b5ca343151c19781d902760cbc031879705ed46161f880c48f2f047c3cb5181836e0e128b9c6670cfa299a8b2c58b0d6e11d4235808d010e11241b2944c9e9345947a48c30a2cb14642898c2ca2c72a0c2878a84a283076409d512998a21604545417186b605c286dcb5d0a262dba86bcc330a1e30fa85cc72d0e5e30fa858d5e1016d421e70b89b106f141860a7802aa08b4b5c70b814b2ad202da0c5c283031540de28c85131a653d262878c3c82af055c6ab85710e3a545a6abc1570ae533d67a48c32986b33842bf8cc286df4e6c1b74c179aae167c999490199ea24045544a8d982e30d43118a8ca063314c28c8c34a05b0564a6d42bd85e20af2814c28705ed40861ac8c6aa01726740624fd598aa15fc61b4b839faa0d741ab8b829fab2fec1ac8b849f8f29fc2c18c0c9ee33f54618858115053b867708b8f0d522e4a770c6ab0d623162730d62b275233a24b4d3d927f52016af888051a8122d68058969169d031606288b49b5306dc92d4155804e52a2062c67b018a26ec3a5865f02aa094a6cec20720bd2ee62609088975f1f2483491130b9a22aa5cbc6b71b51055630a8ee0821f0554087490186c22eba062c65f1ee25734062867b0cfa2cea062cf710c2a19ec8108901018a2ee45cb4c238b2642240e6818f03123cf407581329773164c16689bb023e197c93f8f23211207340c7818908c2053ca7e8e6106e63f1c3758fba972f26ec32f8c2303ee2e5c5df927f17720f042bf92a2920319ec8108bbf120219f452e85830e424bac6ce50219ee23a54107832f0c2a047c32f8f232951031632f80c51ee1308e3a592ed26a24b14a4681f7057e436c9404bb983ee308c5dc9060977f1a9c3578bbea017160c2bf8a629fc70cbca544fd58b064e927e8cb73164e29a43058b6a9f0b0d6c1ac8a569ee31d2c32d4f498af631227a1c3110cb93cdea6893c50af62f72791c3d524fd3bfe3338eaa9ddf011c0c74b358cfa2cd2770c3e124fd1b6e2c086da9da3402c412487790ee3772761c6b51bf53aae35386af17e93a3682f953c9cc319ec33e8af7168e091458d4e3b8d7a38ea72fc66716a518f6ace813a8c0707642aa83a11fc617f22ffd2590f021df431e860325d217fa659c67d0cce32cc5b84e43840e083c82f958c966b199c59a4e3b8cce2df26fec67d0cce37265b8857f16a522d633d92ca86db22d41b64d9d8cfa2caa245cdd709150e6e1cd85fe9a5f047c32f896d1c7618e268ac3dd2851137e1ee854109bd344e9c68ac289bf197c31c871909bd3436295854c9a031684a9d4cf98cbe3b720edc0a90166076a67ac35d06be29da659c51916a50846014801d042127a626189e899230294a534c778ed212f438f436f9a5e35021b6cb4b0a262d3a18fc36d06de02da18dc31b063e0db46d94c7386ba2e72610c3af28412ff62ca905f17770f8c2714ab58b8206ac2b94a9f8a5e04ca4eac57b0afe32424ccc497054a02da190c5a10641265e15c92568b5f1e440ec8220894b) (ReplayFast.packedGroup 6 0x486409e8e670f110f1e2768550878733944218b6119a5043e9fd84c719d208fc672872f018a1d3c0878cc70d5a4b3a087c2e3288a278c4218e9b238a334c101802b20be043c4c2815922e508fe5558ce50b0227844f189df0e5e03143b891c905c62cdc3a788eb11e223a447988b109da2044419883d1ab2331c28c9081078e0f0c26b817901ee3a6ca8793e503f611ec83f87050c1a1e643d99547048208fc066821724ee067418344d7998e135c38190a90c5935662ca911b09c134ce39780c51c1d2816555872f018a1c843a788eb116255dc31890a918dd131e9fd872f018a38cc3a788eb249e166404790b5031a06d409e8081298e131c3b88e28898f371410090b5039a06d4479883d11d622c40628a05098e35646518c9f0a3215fc699935f210135666e290b5039a06d42cc808f031a371c0629445029e3a6c17181fb04064dc401584990b9234cc6c28fcd1b1134ce28c950e940b42d40da8599011e063435b88f3107a28146998e91191a501464f4d339b8a023c35b88eb107622c491880c5124634cc91e84b51ebe501a699cd75280a3562502cd331a8a2814289908e898f44146a584c7190d281664381531a79131e8828a050ed63a6c171944503f6080c7e684c726a2353aa03cd8525d6592c1ab82e3193d38ce9f893fb280e4414663872f018a339428c857f0e9a23ac47887ab0d6e023c719870324aa3714674525591621ab484092550c59501e9fd8cd3280e4fc46725407a7f61cbc06285130e9a1adc0478201198e50162598e32a7f71cbc062874f11d241a4a3b4995839a1664a6f81891b8e14c43b582e3029e131c72685c90d1a129c4ca8d36a5a33a2c96853e79ebe13529f1d0a924c94d960db8e28a693130cae5428d80ea01c4146532f9e7a3aca98ec6a9233d4b46a3484a70b66455483794b105f1371610586b705f24b4438d8dc4a5a3082c90a82f928021c6c98e43df8b060f7a958cdd305ed4a7e1058ce0a33f1d3c475916b1162467a92ac3c126c9467e304919f268a499291ec4b526353a2e2988dcf0b56115469b40898416485435a81cd247a4d2417c8de312da1a3438e871701123a2c92a4c738c361a325d6cbad06ae31ca8b8c2191af1415e0e68de30312439c30095da9fcb1acc2c9876b00f617b41ea89c09f37082c91e808928020ebc94f4f4f8e5e383e7a7874e9a5f1da41a14ce18d660be45dcc71b05ce0b9431f83d507ca00aa4d2c9a5298a15ec6b8407baa5a01ec01541c98b1e07349f581c8955316541f08207041e0aba1f3d51b1fca0f9ca004aa39ae215f45714201a3fa4714b2d82f71f3642d409682008c7b2674aca964c894b032c47341c78b1e14f40e384e3086618f21efc57b15490f4610592151f4a0bd41e883df28b9075e0eb84a525b518f62c7853d09c6071c707863c93b7182445887b524ca0b5ca3644c1840650020e3c53d25a204ec09b84c1038e046a454c60922e11ebe1f085888d270f8473891c517724ac225cd057018a22a425c8e61058a4cbc48044b9818a12e482b8ccd195e333c55186a9265e1a4a25cc0c51152415c25c87ae91534f9c2c483c1233e34ba3d7c0c51152402a25cc74d11e620f4475883b265e33844ed8aa90f5e12e487d8e9b288a33641018e77024e0af48e2802aa65f1dc4304919f1c0a0f040fd85951fc922a635488a9265d05460a88e4d27f618dc9f153fb8d660be492a91d587aa5172726cf1b21123932300c593039a0624b2684a70c022a7e2b481ab23a907262c981cd0a7a393c0e48a9ea7e3073485a53e38d661da40a885ed296a42229ecc593031204f43b58fbf0bda11ac21e8df9175657ec598536583f64d928e9c99d198940862c981cd0a7a55140c48e4f21ce0f9c0e4951e975b40845d6496da42a082c91e8ea10e360b944b691d2a637023c98d53d187c236729e2c1f719094f061f095be9323082c1ee8990a77f51645e653bd9fae2c9a9dcd1a927712ace5598ba0a7732acc58253b18d5a2de29d4d1a916a93c867998f20a0fb1aac83e53a5961a188c52c536796224d9c52c539d85824f1a9cdc20b1ce14e361f0895ca6db0aec5d4504d9eb241348f14f339e6647f41eb926ca5bb0a349b6828e80f7053c96e807aa6ff08c47e95371a41253b470f4f2185f63c8479953678b0225da9b2d3b91eb14d4601385c8a69f1b3c80c53498d6a523a9a2c1fb07821a8a53ec35f06ae29f2536c35f06ba29b29a1c6ab24d526464c8929f23a61c6c7e5533da42a1ad4a9b864107ce57f2965d6432595043e178810e84a71d2c12947098b321c22956c73125594a3605d95b29c9b3c6c726520da41a36768fe8d9c9d07164c94649878b1a3a0a2d9c5b3130d2f4e3438bd2a667162cacf4f238ef6063a78dc6171e45118e0358462844b1c841124345868a3c6a98fc3172cb9471625f91c4a63715fc9b351c78e66471a719c57f1c654bae39187bea36701348d952e781464fc202dc04d00b54b3e2bf94bea5971654af652c78d4e4d0a962c19b2b0d4ab6339933c820300f408045a9832e16a26dac1971b6944060d8910086a350ec1a852a58a2a57d201fc06f007d4a8e35695828cdb19b497e529fa42a57fa940d43b289949b6a9382faa4971ab43538c588d47478c3518da49a27344c28c8513157d48e61b08bcc970b2e141b0835915352e165d0835b14f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c093872f018a07342c9826703122cdc663813d01023384a6f81fb040e1d3c35782bb284a23ac47883c3231647fc276881105c63efc0a7807b133a090466e85c919723e0c20384d484cf465c81041e3824e4fec0f18267078e09ce77f857f0b062b9a133c0f527f6078c8ef81270e5e03141d8874f11d623d49278847078e09cc7e0838b193e2fac133905a87171cbc062874f11ea211c1c584a50a32135c0db925b275e2c9a1c5d18114f109ce39780c50e9e23d4423827317d651645b9427385c61cbc062874f11ea211c47587f31d36220c09e84c7086a135c0db8e0704e60e2a26bc72f018a1d3c47a884728b229a2263c0c526ca29e2252cac9179a36a45aa43c7935a1a4a1d8c12701ea4fec0f191df0e5e03144f18bb119ca1a4c66386af259d0e265d891df047f1abc15e41e3a7f6049c07a872f018a07dc90581e3047e33942bf93d1198d078e07a93fb03ee482c39780c503c608fe3a788f5108e4ee20f1c0f527f607dc905872f018a2ec40b6c6af0589049e07a93fb02da08fc8ef812715d60e240f1426784ce0e0a1c4c5830afa352c4af8d7a83c7500c21a412781ea4fec11f816d0e5e078c062874f11ea211c475924f1162049ca0183c70aee0ec425284d70b060e22252c53d09c60f04318842f27790f1e9fd80f5047e477c21a4127a3be1cbc062874f11ea211c47588b12806049c2bb83b1078e5164534858316a90f1e29e8e9b21d2138a1d8ca790b0615f45e6895f17c508fe39781e3018a1d3c47a884701ea4fec11f8bf128b22de211fc1e30e5e03143a788eb249e05b40e68593031204f4a638de300f2208407a93fb01160f1a0b6c72f03c603143a788f5108e03d49fd823f02da2bac5f88d85036e496c5bc416da3be1cbc062874f11ea211c474883311d6493c2528551098e4ffc2a785b305b2531c82d9551070a0c1c6e1816d01d229e40a48fd728b21fac90e83b08b672a6c2c08c9e8aa30314358896926ca2faa263d1df024f1cbc09344a5a3be1cbc062874f11d622c425282c90aee4ffc2638eff0c4615fc57344c7897a3bbc74d44a58e5e03143a788f5108e1ac44b4966517d508fe39781e3018a1d3c47a884711d6493c07a93fb03ee478411f8ca317e2531c82d919b070604f413381b5058a15dc0c4423f81ea4fec0f181f723c21cbc062874f11ea211c475924f0b32129411f876f098e135c2bf8c9f298e503c8cd44d78e5e03143a788f5108e4efc5aa44c7818a2fac9678bcc847f4fec07a81e3094a07dc8f0872f024e1ac4a788beb0a3208fa093c0c5024d12962cc8dc703ee1cbc062874f11d6493c41088b10e96210ca5991c5005a596c9b782f705f207eca58823f0ede45a4318962f078206fc271807928e604f4a6383c797422594593423f83ee478474f41e3a7f633a407a8e611762078c1e391df15561cbc11f8cc70b060af21e3d3fb0e5e03d45d8823f198e1644062808b039a31bc6f18189027a0f0c2bd8cdd1d16334c287874d2a1223aa1e1d3fb01ea482c21a423f908614f4b3c8cd32b7e2cdc65c83c103fa145433a41e3a7f633a407a8e6117621cbc0628ce503c6331c2bf85190e9a23ac1c08c6f03ee477c96741e3a7f6339407a8e6117621cbc0628721108659e49fe874d11d6078c9358aaa83c71cbc06293fb19ca33a407a8e61108659e49fe874d11d622c44f191c52cb6022c8b482f9241658bc805857919b9049e3a7923125d503d66e293fb098e03d409381e3047d0e2639793fb018a1d3c47a884711d220cc83488eb249e2a6c16c94c720b6532c1ba911324ae0c1c14980c9090611ba11fc72f018a1d3c47a88470b8a08fc1af93a9071246a45bc43898e5e03143a788eb0d5a188a11fc72f018a1d3c47a884711d241a449e893f15d629a49ae91130d5a1b1c36282c123160e240cb84a483c71adc09fc13f00ea01c491d4127898e4fec55580f513c604fc663858319d2049c8e483c2827f14f4a9e810f00362ff2093d3fb0d6e16442638aab13c651141718b371e761ab4475883b021e331c2c18a0507820f1465c84a711c611ac21e812719a616cc4c2813d1bf23374a5a8159098200aa093c2e313c61adc9298cdd1d3652d41018283005605641a9410f8a7a54f48e284c117f903d6263825f27f6043c093918501ea08fc26b872f018a1d3c47a884711d220cc47584ed249e34cc6a28c9f05b2531c82d9551060e0e146e1813f03c6059c40c89e7253108fe8c2872f018a1d3c474883311d6493c3908aeb15922b9c54d85190afe0b64a63905b2aa218841838dc301d2078c919810681eb1cbc062874f11ea211c474883311d6493c421823f1a6647142ca86b71472327c270965b05b2531c9cb83e3060e04f4101810320be03d211fc72f018a1d3c47490692435049e08793fb098e049c11f83c709af160c2c08d44878f0d7c6998d8507871ab415ec0c5263108fe57586ad15922b9c171944511be1cbc062874f11d241a474d81fb0406487483f8aef0c0a08fc5048e4715bd08fe3a1921a824f0b8ca2288df0e5e4fec062810f0e9e131c2ca884321f63a6c8e2820320be00ac26e812701ea0af409e823f1e9e35849298d74847f2b9c56a86cd15bd043e9fd84c70e5e03143908aab19d233942c0823f021e31bc1e18cc70a324b3c310874d19a623ac474924f20d20f1c66e858b0986) (q (ReplayFast.packedGroup 6 0x49c357897682673714040808918aa03d46219105186e14647ea8c5902662e4c093958f03fa2c5a099c519018a1adc3a9931b11d623c438187ab24a903d6044808118aa3064062872d0a261d3447588f111621eac07a876f1faa15e4a598c4d1852162424e83c107c21bcc82e8c5905662e4c48d903e81eb02040448c550a260314396874d24621c8409980f517261abc09387be81eb1acc047843501e904ce040808918aa144c062872d0e9a23ac62c8133172607dc1c08c0682671adc047820101eb501461b40898102031407a82db094a0f0c29880890ede15dc1c481331c761da42d58dcf0986112c350843d05e618543a1959085e71ca49a3916b13062a32099c389011215dc07a83c30a620b6c3a581cd29be4acc0c491db1e7a3384a69813318460bcc0899143098a31cc78d43898112020407a83c3094a03141c48531094e38ec2d585fb036a3f1c3b992a0871303d439484a7018a55f42cd874f11d241a4913408981020b6c062838901ea0f0c29882db0e960734a6f92b323b633847458089184651a401384c51e361dac1718c7281130f0c07a874b05b602240e692b31d16164c0c480810d4e14c425280c5133a0f6cb2684a70e5210f4162874f09c623ac41d916b21d6139ca1c43c38a5a0b6c07a84a501020f0c0628dc50c7a3f1c26b8b89090a12e2296c3c30aee0b6c07a8081018a1d2c0e69057031e06248ed85090a8e3e6c296857b29be05445c59497278d14b606283c30aee0b6c07a90570a1207340c791db1f3612940408c0d09722e22242cc2d0a2a30721e1c52d05b60204062838987860e24353931887873a7439483c3090914b625282db01ea020406281cd0b26415c0c4818f23b6142409e8f9b0d4e25dc3a98b8311d6516c74d8153029e20ec10390890d663f941ea843d09c64f646fc84e786ba2e2a271d4e91819135e2c19163273a296225cc2bf278d12961e382db81ea0204252857709ae12e429882db186633d42c185ab1b9e2a2c69b81cd08aa063a16dc0c5010203d425284d70972137c27087291f8e1dbc3b9916f05b623aa270c72909c1137e2988577039a06240c793f101164b4225cc08101ea129426b84b909be30cc2c18a8a89bf020407a84a509ae12e47e3876f0ee60314394874f11d6138416dc4df05b64e92270c74f11e21adc5da44b9810203d425284d7018a12e461f90d70e5a359c3a644b9894a03d404084d7018a4fc4304876f0e421ca43a7907f11d623a40fd906905f20b5c3d087b5185a12e4273912c89af15dc29e895f232e138c1e084d51a5a59e463192a5187615f454244d5a32e3a8c0e444a581020314252924b2631129607a8081094a30541af835d15164fc45c744a58ee203d404080c50c1205cc1e182e30e5248fc83f4173a7e2022c5c140f582e603d42bb8081018a1d2c1e38f711b8a371c67081f703f6135441192310ea612943a744d589aa15fc6098b8d10d6300a26acb89181a21ac5ff44c7971215fc5c643b1951215f4623417381ea1dcc04080c502e60ec40f18cb30a5a03d404081e31ee207dc26a80c50e962e245ff967d03fa0ae437b43b1818a020407a8173076232cc25c857f171a41f458844b9971241f458643b1818a02043a988eb01ea05cc3b78773076244a4641907d26cd0ec68e28821116247f40fb965b05f207ec9328c1516262e3c3138c0482e705cc0f18f7119661ca498e41e3908659e482a41738aee1d4c0f188eb040222c48948173138a0e2e1e084e083c71d4c475916b11621dbc7b88cb30c1238149a289c481eb0204062874b01ea0f1c6e2812703c64bb44ce90310e560b14355838a83c7020406280f51b8a049c353897681eb0204062874b03c612e407a8ee1076225da07ac4b903c6020406284c72cda03d226acc130a323032263c1e3010203143a9897711ea1aa44238c1518a2131c8c08a8a898f305447a8847216a06d41c244b983c6020406288432cf241543a9897711e61aa4770883d182a314461f82011a022a2a0f1c081018a1d2c3b8812703c612e407a8f4925da131c28c8c1306be2a248cf872b07e240c2263c771181a0d7c541919f07e2519a25cc75311d622c425c8c1318a20d5c93290a9180512e63a988eb116212e426383c305c613541af86111515135617186111829131e35b931b247a1bfc98e8c1518920d5c7488c0489733034619835724ca42a45ff4127824e0e220f1c8430ee208040f144a5a5da1cac4ce9030890b1a9c162443587c216546d292092a36162424243c394fa2fea1d8c0f5295659f40fe838b92f62e321c4ca6d14fd078e04080c503c629f41af8e9b150a2a2454581fb1c01078e60796790971049e0fb8b8281eb4eac61940818e5e020406281270e9e23d4423877301ea4fec9dc4127824e0f1c04085770ee6078c9fd8cc70af6160c66e8aab039a3efc0c48b3718de04f479d90f1243109067f38188810303d49fd80810482477c1c486af08690e2639780c50e9e23d442391a91609090609383c703c616443978081018a1d3c47a884711d241a4475883b249e03d49fd874b039a06246e394df19c204f410394c704820d749d48ab31f7e265482b8fc11fca5224a1742418e5e03143a788eb249e07342c88189027a531c47490690e962e847df899517c6494c5ec4081a7f6020407a838881034fec07a8bb113c6) (ReplayFast.packedGroup 6 0x1702118c6a71f724c0c1188ae91a8e358c25986bd116e361c6e28bed16ea0d8433f82bb2b764b7a118c54d26061274806848b0d7a406200ac32f224e55ec197801504620d04340865f0d4e0b5c5448ac3159e2b8c39a87250966276c3ce42d785b6442c16b42db893a1af437688d120d24e9c55f89a115a10b5e5408ab1155e2a4cb148ab70e6a1742118c015065e1b3c1188ae515862b3c35e860f0e6e1c942598e8107961e743da875705ae578a118c6cf065e2504367801522161e3c19790e5038e03dc35e901d202612742d08ab081ef59fc9a583a4802b1e3c19783c3068200541cf82f705f6491417382db0d0210fc236804b1185005688583c3038e0c4c07c832f20520d0434082f705f603dc38e871b263e0d148a581c5025607541c4839126560dec00a843f1bde0074148849b1f86373412f8a11009e06741188eb5045908c637283ab1f6a3b04118915887871e3c19786cf0d7a0f0c99c839f05f63c7c92292b11df605bc7aa43cb865e42da1e1d10b07fa071e05a920281f306c47888dca81ef1e3c500817d0749026e0e3809b065e14ac07b848515e6354c07c83c307a211345c08bf906c20aecadd88d307e236543e7909887870f2c07cc52b01ee12146a98d6f0a1603e207bc32f070203dc29a84b907a22e045fc82bb1fb2449417d8c6105be3ebc10c83c2897303dc1e5c52b0702354c3928af30b060cbc6c98f1321f60bec0fd8af319560d6c3df885f234a0f0e1f88d9481ef0e04579832f1ade03dc1e183d117022fe415d8fd91e3a43ec17b82fb05ce491477b8f5102ee559c7bb43c387022bcc1978f13078635bc197912518c21cec57990fb19560d6c2958d530e4a160c9d040f98b5e363207bc52b0702354c259872515e6160c5298a51065e100425c83d1089a2fe41b084c501f203dc17b912505ae318439d90bb21060f2c4ce8d94898b14ac6a9858310f112e61c085471b1a14ac6a9872515e6160c1978f1321f644946558c6106b6129639d93a087030cbc3c7854b07021d8a04dc1c7065e14ac04d848515e6354c98783c387863632242c509226d0abe1578d0919fa142c68d4435865e4502157c2af264614346b042afa60a351204dc1611a520cbc21a809b055e405a04dc65f065e058404d8af31aa60f0c22685830e4a34a46c6849d1b8a2fe41b08a4905762e0221ac32f02c2026c52a843505ee0b9c7264435865e058404d8af31aa6160c39284351a5214c46c6849d0cbe11345c090fb05f632ac105835b28c62fe2226cdc5281110d60b08af3065e15341e1c1d90aaa24e40bec2fb20524914404409b82c20cbc4a693d302c234a45798d530b0625347898d93133e22941e2832f0d1e39f4803809b0a62363424e82672022543c0be8ef8813734a46a98d93078a253478985831ade1534996809b10f61adc4058bf90c6207f45c0416182c2150c4824161865e42dc1978161224d0e0638882f682c343d42a4827302c20e0468d8abb1a1258a469086ad0e66442c63f835b27410e2678884ae870355ec0b0854904e6197c87a832f05ee0bec17381fb05b6005424e8d611a8a361435682f3878a4bbc99642db84360dfc08d8131090e4d2a0b0c65f0d0255ec0b08c291a4a4c045a341618a9209cc32f90f50f1e0cbc0b08a8f15ce2b545648a690e761274aac83c11f4a29e435990f70d5e0aec56f86f30b3a2354431955282c31a042a490f50f1e0cbc88582f705f6083c31a92d92b82005436c849d16e6362462a8c9f043243dc0b08f3f028235d2157c67f1701099e39287c710160f1431587032175071e67882670a12071c199940d19da1b3c8ff82af19ca0b6c669850b0b42331c80e89ef0b710b6e6728a210ca21dfc6748b37255a17342e5859f1efa404c66e80df0b6d0abe199940d19da1e34833876318321c4459b82191f6a4b6417a41c784ce32e40e38ce50a2e1444663884319a5071e19985090f1a419c6d0876719a614340e38cc684cf099c199854b281a0aba133c2670f1a0ccc2a487630e7a0abe8ff934e84cf32e45558ce50b0212741338ce9166e19fc1e38dc5198e477c5d8872505761abc52442679972339424e8aab0b021c8c33886ad04ce331c4cf83c510c2105a133c333155616042a190fb108639dc8e494271141097673889ad07c21654359951b26f2011c15795e9012202a406a844d21c5078e530857b14bd05ce550857d197d05b6458916b138a521c8154151923e34e42be8ac482672b942be8d72824f298c2be8b6481eb3d648f1829f04b9022639685131c310206040808901ea049c09983c70c4904ce0448081024e03d454780c50e4245bc47a9231108e04ccb1b8b928267306474e8c0724ae0b0458b4127824e020404480f5151e04cc312857d12be3132099c08901021ca460c80f5151e0d7c062924b0589049e040808918aa306407a8a8f0b0206dc0938c370a3206dc1af80c51e19049e62a80c51086078c621872d1e5903d6040808913521d2c07a81cd0b26049c133813318da4acc0c494df1d16415c30081508267020404480f50e52306406293f117260d740b641278112020407a81cd1832031462c812709aa4fc461b84df25662e4c62180790a1e1d4c475882112ca2c5a093c0810112316407a80c527e205cc770931881eb020404480c518aa03d46219105186e3f5428c81331726))) (q (ReplayFast.packedGroup 6 0x20400283db065e3e8a245c48b010123062c3856e916f54bc7cc48a18a5602023d3caff0afe2be23cec79d0f4d218635393b08c771acc430863a90f7029481345758aea4d34283487986be4e623cec2c10f3921ae1ae82752a0a5162430d3270d1920ce15d827690571abc3964823a786499240cd3ef04ae15d240ac2e306a626c473947f3994232242858c8e8f7319cc5c047b596ae19cc6a647af86ae44ca312c9770c4a0b123d0c7250f8d1e7615d8bb28f33082c4c8868d26791e2610c8c948ef72ca43398ca48d071a0cae643a583fa0e923abd2f52622587a113c22725b2574212ec7af04b91d4e9c48d448e8f361c57681b719d5078e0f1857d0b062d321b6c36d16ea2d8c2858b568e5f2ba4565850b15ad1cb615d918c8e570aec37b46d99cbe2a8a36ac2bb1ec11b36664835f15951b1e33882668d432bcc2c08d8c8c6318c4556835b18e1183e357860e8d271a9c78946759aa6160c57946518e4623022e4c5c91b2518c61af8357153915762ae913d1c15189e24c816c8c4318842c1857d17891896395872f20611886538857b14e51876635857f18c90fe6664835d179d0f7e1fc8bb307f20f7a12bc0b104ae26c2308c58d22a9183e1ae94828c1b33c41ab8caa8c03023c1e788e28ba333c41af8af289bb1374742870f0c3915362d5854c8b9332941228bf28b6f0f948ea45b383b64d2a23ac475270611ca2d5c35906ba31c22a8c0b526ed15365d1835717650c5627b857f062913de35e933a87bf0d7c53d42d785ae34fc2be8aca82e70f7c0b943cb8a7a0f2a273c54309ba135e3bf876289ab161c9c843f986c20d7455643f58d5a35721f3c78d0ec50f2e75482f6874b1c8c9c24047a666162c7c3802a802b2b1c1b08bca800b0cbc00a8005008e55d402a8746808f005417d9673043e43ec26a40159376011c5c3801483e70bec10494a8808f001487a848b065e011c93680271c9a122c197804724da007400282f7205e1a32023c04721f9071645983ca808f07142458015065e001417181cb05f6139c09883a51e8e13dc3bf804703125174a3e844b27d9071687e8e9505be1c6c1fc800521ea15340024015802a0cbc0028531228103de3bd87792b8a11d200ac00521ea55ec00a40bf9dea582454e40158a560cbc26b81f3038a3a6407b82fb21f60bdc0fd871b068211b4023945d26661a3496c927f12ea196c05f83e7002903de74c8487212603dc257877d0efe035423941c589ae07cc197800507ea0fcc17d90fb05ee1c74173834128ba4224023868f005a07141f983f508da0f2c27d84f50262559c6fa41f380ea01c446f81f3245215420e2d34b0389135e295832f000a135c2d582fb05ee0b7c922871b05ce0d0423683b71d3242242a6c54d289516ae00b807100ee237c0f9846d242a22ca00ad3bb0b56005439486a71eba3864532835b164516ae5ab8b7516f61f3c4d0455191be07cc35b92068a9b125441543f9a86e08441fc434186824512242cea104161c6cae4409b8096026a1e5c48507961054204840f1d8914d699a85c9005512161e583e787ce102c2018ecc87cf3b24208903c873b009c1f4437ba18e0f9a05fc253169100161bd832f090a0cbc1bd8005073a02fc824439d9a1a0cbc1bd80052af60bec17b83ad05ce072c1ce8a0f02690dee00285350f1e0dea29ac535000a34343c8837a8a6b0014273c32f039604ea271c5a1168112e61e28e5c87970f2c25c8405080e3b3a25ccecb081a411a1bdc1cb06f5001629580048917237c0f944358d5e528a1e5d0412072104c76343ab866257e413643a185060d4a1bdc32f07560e82157d5c10972292a135cf8f1dce09ac7cf40159fa22c5a002c005065e00542aa80bf875a0bea00ac00506f60054157854d07960cbc17d83ad043e029c05480db0daa02fa1e5c32f05f600141bd868f1e7a0cbc21a837f0c6a18dc18e437b865e12120e2c37b07390016002832f2af604ec0e29541026d00160028e9482c33c6ca54400587960cbc00281610a9a155449c82a3059e02a46f7409ba3220fa2002c09b002a082c0b0854d129a1e4400241618a1200540b0409b879600541be86372b56026a16ec35b05b90f2e19784e707960cbc271874b2b5615342aa924509164142271c01506fa026a262c64f2c0d0dee0e3821b229a12ba00ac015065e138c1bd82fb065e03143a583ad0aaa1ee21bdc32f05f60054ad584e3065e1d2c02183ad043e081cb3984350d1a028c05380a5102a1ddcabd94a906f6009c17184c48a5b14b42fd44e389c6076400a874b26060314992452d8b0e4b6a273c54d127207641d544e3865e04ec00a80c50a124c92002c00520ed00561be801489bf09fca1844d7890e59fa26ac0a7014a03641bd8814898b193c1dd90c32c0d12e632783ba89171a3c10592f7016a0a8c49c967e890b1e3c17d8435ace648421e1cdbf24c90eae17b931f02610e7e08d81308713030c0de434180960bea16dcd690b4635f2118c6bd2c4502fe05f904f1fd21b94823417d8d7a4b0a00ac015046224e4197855503b20b6c0be8abc85b700543538231065e155415982db15ae1af4399878712221eac377867f14d50b6e49c832f0aaa07640be42d78b0615ec5704231865e15543c885492c360eb421a4015865e0054981854d0462342c68e86bd0b42406480a85f7092e) (q (ReplayFast.packedGroup 6 0xb0435e8fdf203e0b3433995cd1a09238e59e8005183e34240408d0b174257346828673000a32bc59e82c10d7a25747f7930711c52e866848005195e2cf432f86811a0a1ab416086bd228e51da34dc00501021d2c34d820b0cef342c59e8d050cee45bc47887ab17421af46844ba18d5a19f437782c114eb00146574a4d8e3a44224dec5a121411cbe689872e863b2cacb188a5c84571c7c85e80f12ae5087659693871639077e3be831c8073077c01c822b0439257633986bd206923e647c85068c973af42ab8eac89fb13f432548a7ac064b02431c68300091d964a995d48eb30d8456243cb89661cc42d0850b274e0f2c48745d7887e5704877846a8a1f14e490945018a0213f485e43e78e7e1d920b5c64d235d045e5a3816b0cbe045c97e8b4882d7045c5a480c51ef5045e0b58f7b022e2d041f38a5d0a1e3ddc85587650e7e4f8453a8cf91675143e2c085090a6e293459e43e782d60f9c59d84ef8a865334387876487cf045c5a0816b07ce3ddc3b2873f14e90f9e2bf85090a6e2cf42d087330966175c45383cb90c613ba0b5c16b022f152408b416b87ce2d0c5a0816b167a43d41e586ad0a1e42d452e450fa1ea2cac708887887cf1a041f343cb87962caa1f3cb450d821b3c7be43cb859a2bdc15f8f6e822f0f2c08b83e70d1a349c7bd43e7968a368436091af1ef9045e7bb81170a1e2d2439e83e6822f045c0028da101022d220b5c5c509ca05ac7bb850b167616847bc8c910b722574297813a82d713942e285090eb22ec45d089bd0b8202c42cd84e50b8a1704648821b02d526f63ac8bb11742166c28480b5015212240b5cf751efa384c70889bd0dba0b4c1678acf25260d5459f85770b2a2974701816b16752ec65d8849717412ec627285c51742372c7b94ba18b423de2268c4d107992e4e23c888a970b214c95c4b83806a0164aa380c31ed52bee5c18afb057e2cba5c1c2c126d921ae15c886a969702d46f243b596560ed45a24b378f1a41da1cec01907390d361a682a3210d095e12b815d27dd2c5e359907496272cac8358af6851738f4930828a95cf1a043b0420d88724c2431c4205840a08349264ae5811a4b7221cc4390261267e2cf899e95c71a1c8ec42058d6a1864102863e841b1c64106905e95ab3cf423640898112507428986dd21b92b3e3b4858b252519263988648959b164c1f095c693835654ae090ef13812b264698079104209f2555c44b15552afe357866b0d822afa563c68724b92b163578abfa3ce525251ac5a10baa28d499f430f8d820c3a55ec59f1a1d2aee35786a716092ace1ea83e505d52ac6ada86890f3a0b3454d4aab899252d42c595110ad92a8e59c835f14d52a6e36787cf1fdd2a4e535835b16512a3e3398a6a951b2dd42c08a6a9517354c2bf8d8c95132dd42bf8b56950b2a145a7857b16c92a162bc8bc295034af48db92c6853f478c7ac83c1053e36e49044a7fa24229f62a5800494eb142c28b8b3c8e0742ec38192408a37146c5e3858314e908d6356823494f31ccc4174a718d7a20ba536c7230d5a1cda507cbbb226124d649a94748d8f1ab436347378e6e1b045074a63893257ba525c43f257611ca507c5a1105d146e2bf96148a2b513c507450f8a2a143c28d8b3c87d3331c2bf8ce4802f005c01183e92a5528e62c893372bd602da0e4d1050391071679e81c4946728140404a11a09a42d2507ccbf0af23302096c12d21691d4e81b8752940b08f4500c61f1021278e047879120ee074c79149df994e0d645fa4811865e072c17d94df216a3732313c6bd104a08c4313890c8be7053c0c444e18bee28cc2f98e1e898350dc84a43a58d620e921ecc1fd20f508f611e808086cb02341f4423d8cde08f2130c3d90f2241e4926423d847a1384a4884c08473237c00286b704c2237c1718005094212a41b282392161156e12780b68983277c4d4855b0a5600148b788f1101a23ac276827313c62044b3b8729164e1ab42608f57194e0fc464685a11e0e05e49f2481190220d6c64349e3acee327a2adc61f1352156c1ad9491180d277e547852b22de23c44068a6913522b9c2608aef000a0df4564832107e22b52408c72304e6233a2adcc552496160498c4261a2f2459211ed2fd047a098430f940322de1c8c47588e929222e845c295792b762042130d16f11d622c42ad860904c249922add16f11d6187ca01823d06c256ec391926b0ab600144d493ff13de3512408cba117c62e4c1428bcc84c31ca4130423da2de1ca411e8d6714f108f630f940322de23c440688110e521d2c4ef8a8f14d213040fe954b05762bbc83f823d0d721814109944b15aa26a45b08ae693bf1ca46b342618d7a09824d4c5af00090ec61d885811351049e093858127d1276e4ed85790afa29d24edcbdd0b0229ca4d4c579150d2686b3a920102ce42424cfc5a11599265691c8ac8932307f413d44c18d82130241ccf850b11191e303864689831994b1c401b8036130225fc4bf107114fe5e9853e8db71ccc36d42618d5609821cdc7910735260e1ab96688d2b237c34a497b8b324dd21a5d21f069525a61ab961092831654973493d8e6649c248fc0272801155619785549237030475d4905816a44e247ac71923e9075e8f481d7059d045e08b81348a2b2cec28a8b4a8fdf1fbc48148e385460b4a461c69b0d66) (ReplayFast.packedGroup 6 0x84e0be82730aee3e1c1d986950ed20d543b787730ce618b416082ab2352212c426884f116220dc3d5829f0dde1bcc30286fd0e0a0c5424c83050e7a387c109844b0a2a1972316c6b70aee1dbc39a862707d105f613985771f0e0ecc6e2862d196605f43a0cc0d0afe304a316cb0d0afe2c420bec2730aee3e1c1d982c10ce605f47ea43b3811e533c3b487411b760b841938203076607cc2258da482fb09cc3b7860902fa0a7e316862b03f60a7a28ac75b03e5138679b851504e637144d2808f0d6e15dc3b9892309c257bc5da8499109e4a8c1c181fb1eb513866e289a50ce62a12155c2ab054a1382155cf59055625c2402c9d516691e6638b91088ecb2fa42bf8bca8a372fac2bf8bcc87cb2e642bf8b9c84e70f944dd8799100a08f47dc93bb0ed215dc139886b154e4a4c28d88b5174219cc3b2486b93763dc49ae886b0a361adc3cc880504e624448d88673116921ae48a884728b222d23ccc7990d6615dc4358fb927761da44ee48dda112112c7b1486b93763dc439a886b104a09ca435c9bb1ee2243c9188f3b11691e6655389bb1ee21cd43b988b505824b941f2c6bd04e5079e35987410ed249e44ce861507ca2acc38f8a0903ce51aa395c741064e1d8449691228e131cf43af468d8d4e38e22c4c41111b90e861d0929e87b31a1c00243a180ee028c0578f0b1c3e36941ed84ae85d30ba43468ca91d3a0f62174cd910d5a088467783a115e20ba46a885830e4a0d7caa18b7e8a4b088467783a115e2362c1748d510e4a0d7c6ca86a927310ba62928d910e460ba2292d39b07b10ba62ca83d90d6e364435682e918be1cd4ada86271b290ba66c885890d5a14941ec87cf0d1a32a417486b7044233bc1d08af106be4f5c9c583531e5e1c248cb8a392682021c9ca92e48e131a3465482e906a604f41d08af11b0215f418491971ad916262c486a91b2916261108cef07422bc443c8d8a87b30e8457883d90b0635442be8d81044216241f08ab08c77163cae343d997ee0f646c8822119de2dfc15c83a115e20d7c16686af0c7607ec7388d510d131c94845463b87b236441108cef16fe0ae4527918f0e4a388c5548d5087b3187c39543a18d1a32a41ec82210b69053ea2282e3029e54541d0891e87b31a3465482e307b23a841108cef16fe0f645fb86af0d12090c31d81fb10d51a263468ca907b22dfc171822119de293c1a9814f28b23934427865f0f561f3c5734525848636445bf822119de56d46ca87cf05824b8497d43d99b221a3465495b50d120f64045868d19520b8c2c98a4f288a023ca8a852523c625c44d88203054629d2292c22119de2dfc3468ca905820d2415490ed05a62a6a1ecc68d195236445bf822119de293c79c8e1725ae36041218799029e052c2928d510af60f645fb9445049e29d21ecc6ad05821c8c1ae83d88a4b164c5278a0f0a4a1c223ccc25101151c263468ca91b221c243be853913811a365bf868d03f61e645fb81fd1b2218ee911863a8f331a340fd879915e20884508479996fe0884677835723521e646c8897f17ee1adc42795b5176a36523ccc97f0f322fda4bfc68d03f62dfc1108cef06ae265c0fe884b1b2239c46a895bb0d5636524b6c59f028241c23ccc22119de0d5c5bf91a910961e646a895bb0d4e3652346c97f16fe088467783572352212c458868d1b2256d49328d948d1b12144b6868c92ff2fdc1108cef16fe0ae44cb884b1042548c6ca46639cb2575a156c6a70e6a167c331422184423a5cabd8d911b2a1aa462f8b7f2b6a1a243e786cf0e6a209481a91ef12220ab43d5954d1f6d0886295822115e226a46c58bf72af6317c6a887250e6a1abc935890d104a3652395cb7f1b22540c6ca42218442362c5fb957b18be36540fb8ca90e5625fc6a8472b800a34543958d9091c71cd4471472b96fe07f430f95b50e55088600281d30f220882611cb512cf22d0a60fc7330d7a506a60ec6a70cc5306606188e6982b59cc09482fa981f0b8c843434d85c60d32603cd992b4d30162d0937b274d2ff60368daa97f7366c96a4bd98a9e16e25e9c0e70aae4b125e1c32321f50cee19d8845122a504cb004bbb800a02025dbc53707cd139e52684e697631e348324b3d8e7a50b2573c6af292929d60fc937090571cf434546b98e7a2b9a34dd557244919de10588c2862700146578b3d062649d4683431394ea0c4c4158c1e86270c4c63a83570d361ae49ae8915108e46a459e4313862619dc70b8333218a2cf426f8e2c86271a6c415837d0aa20c4a415cb3d0cee20ac68286ad0d361ae433982c10dde234c46888b120d21e1c37e911d0c5919de415867697431ac4339949490571a6c35c882b167a2e845db94812a96342a415cba1176220ac6858a75176e2cf415d873d183e1a6c35c833306ba1abc3b0878d1a061cd4ade90a50b9e437a415cba1176e1a6c35c95a3167a19f44154bb197422edc357869b0d72197c3408b3d1a16568c3964ba18416573434088c31a15238e7c591828d37001459e8caf0d36307c4718bb71a122576a3b8fc528b1219e42692311e751a6e0028caf167a3424433869b0d02341435e911d29c91a6e59e8d0b0d3657ec5db48679a12257468580c522de23ac4588ba11a0a219c9324ba18e8a00146578b3d0c2a5734461865d176e07ec109925e92bb00146578b3d064e)))) (q (q (ReplayFast.packedGroup 6 0xe8c3e0827281a70aac06a8fad015238dc2628fb3077a3b9c069826c877b38dc05482ab098a3ecc27a80d51f5a13e47d080d91d66133c3708fb5212a03547d682ab01c202e471b8657077a3eac23c849f0b8a324227cc2ab01aa3eb471b80a90a2a131627a8427098a4362155c0d51f5a02a471b8fb10556173c2e58f691f5e03747d08575084e13cc26283fc89e7109c27c84f328ad15d606a8fad0a2b1bac7d944cf90de0e8e0708c068557140407082ab0f8236642678fa101b20e8a155cfb1055603547d6847b01c202e464b80e12b4d0aae75980d70555140677380d3099e3e82000c04d10de21b46cc8db500020162267c0d51f5a1b943758fb5099e3eca138c25f04e209947c78e151f3d038606a8fad01c23ebc2088403081e3acc7d48fb301b213864fa838d8a023e82070c0d51f5a03847d984131d660364136c6eb1f41038620080d51f5a02a4070816b0c9a13ec27a826d1d323cac7d880d9019e035c774804f1f423b9c7b482730f7a36d4149838d1f3d038606a8fad017202a47da80e11f6213847d48def09ca13ec795819d0a2a3e8406980dd1dce3da42e7851b9e2e05dc6d795488a2b03547d685018dca3ed2270c0d51f5a101c75980d901c71b947d040e181aa3eb423e840101724ba42b28fa91f56101c0378eb30256036406781251ed23e847738f2b04e60a5c027819523b9037e0928f2a81ab038c7da80e11f42036c75980d51dce037c4818f8d099f02a4053864d0da5131e9608f9e87d3102c20a8fa903d327d47d940df8f6647dc3d8800b01b63acc06f8f6901aa3b9c0708fa1014e3c5c0bb92971bce4a347c7825f1f3e469c0f48fa7066e434c17f8f3e81c7038c7d783e91f62178427a8c9087d303847d0829701b63acc02680d51dce00bc03480df1ed202e4241819724ee21548fb87fb23663c5c0bb8de7057206e21d1d5a71d65038e0718fa901c23e8414b80db1d66013406a8ee7005e01a406f8f690172102c51487b107463ec4241819710a90e8e05c80db01aa3b9c06f8f6901c63ea4759802f081628a43d991f7074636c479f43a38f6647dc3d880e11f420a5c06d8eb3009a0354773802f00d2037c7b480b9074621547d381951e5603ac03f807d04ca05948df8f9e8747029405380a309023eac2b481f921990aae7b48273a5163c5a071c0e11f420a5c06d8eb301aa3b9c017806901be3da405c80a9014638dc20c83af2b52432c272827325d213ec2798fb11e56120c0cb91b3254e3e4407190bd22a109cead4841901520ebc86580e11f420a5c06d8eb301aa3b9c017806901be3da471b827312c23cac1558481089e3eaa155c19509ca0ebc05c80a323664a9c7c880e30a024542139c0db1d66037c7b48faf09ca03847d08297009a03547738069017202947d885cd0906065c47387e102ca05a42a785751e7d09b67598fad080e36dc7d442598e461ab43e4417d8c12023caf784991501001e139800704be07dc12c817d07461874136895d05550e8e12c8273000e097c0fb82fd02fa02041b983a3057e28941228a8b07cb0b341d9c3331fa50e8e12c82d9000e0ecc1f24259937609cc003825f03ee09641f4817d06e60b3415f8fd5048a1af47dd83a31fc10fa64dd817d0e810f960be83e883cf1a040f343158e721b04972417d862a05f4110c99d000905f6110817d2b0a37221d9c24506750c56408827284430c540be954b000d05f60be8a89000a0ecc00383e50442267427081ff15150f9654480070cd61b0457388d322d648dc545417d84e615dc0be876907c90ece0be876904e615dc1d983e593ba1acc40843b3800e097c13981f707650cee35e876f0ee60cea155cb210afe2c72136c273000e097c0fb8c870afe327a12ccbff0afe300a109c259016a52b20bec577150a05f4aba821304da3d9450288c3134909b619889dd0e2e0bd2109c00704e61acc7b68923134a20140ffc2bb03fa07fa0beca85000e09cc0fd817d0d663db449189a5100a0aec0ffc6730ded05f6542857702fa197c0ff867d1ec907fe3c783311e0a09b20beca85000a001c139876f02fa26944ce81ff1eca1ca418a872c83ff1e3c34388be82fb2804139400782fa09cc5c380070556031497e851a800f001c109876502fa1e3c1398f370ed24a745f3854f24ce0f9428d87a70a2a18b420081ff0e56131a0ffc6bb0cc218243b7876d05b21d5c39c82192c3e1e9445e886511622354932862b0dda07fc26788688c5b1e3c34591d90396386a109c17d04261456198817c800f05f400383a18662084eb228004800f05f456782730aee4a4c54283a1134a023c35b8213000e10f449186090aee0c543398a63258d084e18a89b282fb05f41098515137628cc13986b71a5e3d9228acdc505be13866a6857f1b0d0ece644857f19410c1617e808085bf26ec04042ab979e15fc5f6417d82fa084ea8989bb098e1e9c3b991a9109241a4a3b851a82fb13846e2877302fa084c61a8735055615fc5a882c11da2352a155c7351b8a1dcc5b782c11da23612109c17d04e615dc7c383b30d2a1dbc3b6877304260aac2bf8b2105b21cd45b986090d7a209419d890d048622c4b0991e3099e433a155c2730aee3e1c1d98695042605f404794cf0d6e1dbc3b98b1d0e6a0b641558b550d7a189c19d865f0cc2090c6e491e312e21cf410482df1e85) (q (ReplayFast.packedGroup 6 0x3b9c0608f2b02de03c403e40ed880215947d7841101d90d2e78b834781ca05dc01b88ef2a910b8678b816701ce3ebc47282e0868b3c5c22a928b1dcd0c5e1518fa682933c5c07381930fd605242a790d085c3113c7d442ab8aae3d02067c003019e27ec06781059f5a0ebc08294211f6a0fdc24980b5000638dc3728fa1055616447808a4a855711a42c8839b05a50a1e64b8058820b3eb475980c71e2e00c4200841d083601647d987b10f6e46ac3ed8105032907561368fb2832b047c00186eb0dc23e8446c8fb4820b3ebc2e28f17020a3ec42fd956303423caa082cf17035e06940d58f2b1ed23cfc0b3960c819f17147d68f171f52033c0828191032a3accaa380c70f6e1f6c0ea847b1f6217940d58f691e7e059c0dd41d59f5a0754759419583223ea42e28fad1e2e10a421f8fab00de11e40958f69024a032c9428f2b1dce013c4f681652c1a239c3fe824d08861afc2fb8fb4820b033c7d485c51f5a06542f28fb108f6041412ac12b1d6506560678fa90b8a3eb47b4819504aa3aca0cac429087e037c7d48fad1f5611e403780cb0b8a3c5c001804f032a4a14773807113da0594b0688e70ffa0a4412680b70886125435f8fb484ab08cc7d58547087d08ceaa38dd51725033e78b8fa9007a3eb47d784d3080608cc79580e5019e3da42fd8195092645dc0b38f3f03560952067cf1704663cac0728fa91f5a3ebc06782739d66551c3d991751d25033e0e6827304663cac7d48fad1f5e100c78b84d3087e33cc2758fb10bbe033a139c1d9039a06d47d48fad1f5e100c78b84d3007a171471a842b1f661d9c062852316ae332436688870fae1ed430f86e72222134446d42338466047404ecfa91f5a3ebc2018f1709a617147599547013a1eec21d87e717263eacaca864d1f6a11f444542339f523eb47d784031e2e134c01e85fb092606bc1198593031209562e1854f0ad221a47d542338bf63da47d48fad1f5e100c78b84d3027608cc557842b1f661d9c0628aca84673c5c0b38f3f0b225574067422f8e222ec20fac035145103b62278fac80bf14bc759403388ae3eac23c8401083e10747598fb3018e00cc437886d1b32215402f829101da08ca0eac5c50209073e2168eb28067115c01941699f5a3acc20884fb1f5d051ead380bb121504e614880b682173acc02e95a712ea08bc9228ee6806728f47d54001832e032c4378871000236643ed95a700be00cc1c48ee7056a3e3c9228fa0820b29bcaa340f19bd256c206cc493275a06ac7d580d90b7503b6b28822e81c316e42a78eb32a8e1ec442992b91f56123c6f6947f0b8103762308ee681ab139427583f709263ec204ed5470f761f9c3db87df0a3e2e4c272809c81a7174c2e58f691f62124c85740cf88da024c907409d887e3eaa042d5470752441c3d9407f84be246a017c1211e55000e2808f1701aa3eb40018fb1005e3da42e7847b01c202e401b817729f601f2017c0031f62027405480a5014e37cc06e8ee71f423c5c04287eb005e097c132810b1f3e3cfc0cd81f504aa05bc0738146805f02143e080a5014e02a46f98ee701ae3acc01780b900fd021605280a7015237cc77380d707463aca001c09d01c2035405c800303aa3da417080d31f52033c7598b830f621edc00587db010a3cfc07681bb0b8a21ec2a781491f4e03a415540ed83aa3da40428f3f02ce3c5a042c0d31f52038406a81d5019e3acc5c187b110a6021404e8fad014a03c40ae92a9039d03662a792b8819f02140ea80cf1ed102160b280d31f5203547d680d91d6636b40428ee681b3075406a8fad01b23e843728fb517f63e9a069c0d325d23eba067c0cf1dce03b4001809d017202940538fa7263e0a1c7958f3f020a09ca076c09d014a05940b48dd31e7d034e0768eb3019e3b9c0ea8f6901a603b4759813901aa3eb40ea8f69013a000c17088fd0ffa47dc0768eb3019e3b9c05c807c85c306547d382aba63e3caa09cc0cf1dce00dc78b40ed83aa014c07692e9027109c6ab28f3e83d73e7c1a28fa681db027400180a501da0b8408d41d5814602a405391b51f4202946f98ee701ae3acc07095a70f6647dc04e80a723f249ec12f82651f1e3e7c0f582e304a9073e2a782708217027438d87110e3a029c12f8265039d000e06a8fad02163ea40ea8eb32a8e1ec48d584f50a063ebc79580031f4d09c695c8faa83ab139406a8fad0172033c06b8ee71ed213d42818faf1e56174c0ca851a8217042c7d341cf86963e7a085c0d51f5a042c2818f2b25d23ebc23e8fb50172075475981cf00063da48de85d30ffe49a44dd8dea8217042c27a8fae82173e9c08581d5813a028c02283af05de0bac8a7410b9f4e3acc08585031e55042e06a8fad039e3da42e980e101721f94001c1cf1ed20654272809d01c203547d680b9021621f4ad882fd00063cfc8ad837d04e1073e272809d01c202a405280a71be63b9cad387b12356075479595b11e7e0a1c1a381cf26d1075604e831703aa4c1a138c5d31bb228a204ec501014602a415580a7077a3da48da8fa1013a3acc070827123f10ef61de809d819e035c7738f69013a034e0bb8f16813b033c77380d51f5a13147d480d31f5e035c7b485d301c202e497c87c30f8a1f6c3f3849f013a23f2262c0d91f420aac06a8fad015238dc1d7841f07ee13f428a43bd9d66) (ReplayFast.packedGroup 6 0x3aca02fc0371ed2002478b856509ea017c20084291e7e3accab2854f01e1027601b8f6901963ec400685cf0375017e27a8a9e809f013479581251d6500360068fa900121ffc3fd8d99009e551c7598429087d00de01b8ee708aa01dc001848d00be02dc0d18fa680bf00247d6805f087e109c7d9831704d900be78b80e5005d017e0068fa90012013c3d8954704a9013e00491ab09ea0e6c7d84037801204ac01b84e500d200347d480091e2e000c75980bb009e05bc79f848d076e13d427d88971f623cac148839b01ca067486488310f6e120c94d8fb509e23eca027ceb3017600dc78b800d1f5200f420d8008806f00dc025c401087d00de004800d1e2e00dc79f816f02563acc7d4803d028d00de00489ff1f6200dc020c009087a10fc08880fa806f00240908f2b13fe3ec40ce8f17009e01a40068fa9007a000c7d680110182059423d848d087e225c2008429084e0a448ab810a801b002422b8ee701da0e8a004c0371dce003402f81650096002479f80411f62066c78b80e7006e3b9c7d788e50fa246acab18f2b08aa3eb48bb80de80bf00dc773804b00823ec40048f3f1f5e3c5c22a84572b7e3eb47d484030b96134c02f851f0a461394275874b019e3cac397811d02ce3da202fcf1701ce221c442917523562394ab1816700bd012e0208fb1006e3b9c21e804b08aa3eb2020c0371dce115422b8fad1f52010409b8503013a038202fc0df1e55010601b8ee7008202340478f171f5e115c7d484d3007a11547d684032b7e116c0048f3f01ce0edc02f8f8f013e239455787d908561f8c7d986290799027e7d68f1702ce3da40d2809f08560c347a2838c813f3c5c0b38f691f1e3ebc7d484d32b7e000c7d986411ba218a40628d4c80bf00dc7738041011e11547d68003248a227c0ea40419e2e3ebc01b8ee708ae3ea4269803d08aa3eb420180091e7e039c00180410122059447287d90fc60f3430f8dcd05f5010678b8faf008209ca004c26b00be3eb401b8ee71f5e3c5c2e580cd01fa060c7b48197019606ec3ff91bd2ac63cac0d38009001b115c7d440098196172c0cb81bb0ffe1f543fd8077087a3c5c00188e50012003404f81391b6903f606680371dce10f402f8fad009601047d785cb0b363c5c22b84591f5256fc2698ac31d1217e43c68aa11596297c160867d1f420c347d940cd806e3b9c21e805f1f5a012c0208faf0b9611ec03b8f170006059422b8fa9007a134c20180cd093e21bc8de885b10b2558c1e483cd0a463cac1d3823d091a377428282eb0635033602f8fad006e3b9c0b280cd287e3e82025ceb3018e012a02fc03708aa3b9a01bcfaf1e2e01e401b805f1ed202f40bb819900223ec40a48f3f089e3ea426989f71e5603f42e292168293017c7b48f1702ee00440a487d505c1017e21e816902fe3ec47598faf00be3cfc132801102ca557409b42658bd2485a02fc0bb1e2e05bcb02844300be3ea20b4c265084a05a48684265891a3ebc78b8fad002205bc79f811d1e560994135c9f91f610996060847b09d60e220cccf17006e3ebc05e819702ee17346cf41699e2e3ebc71b8003089e3ea42698453091a10fc0b48fb1095e17142f795dd1ed105fe75980bb009505a62a78f170a0615a47958f3f03324a22088c421087e0e6c3ee91f702220d147b4411188aa3b9c05d825481f71084212804a81e3124c2e181b11f4d012e7d78fab1e2e3acc018804b1f5a10442e5847b050d027e2468faa80ff3c5c0d081a704e23da2025cfaf1d66012c78b8031000638dc22a8451089e114c7738fa90816051c0b2817702de3da479f92ff072a3e9a025c4991f5e3c5c75980310b8a129c22a844f2b7e3b9c7d4840b09a601640a391f90f661edc0bb817f0d5e45043eb87df195a0f3429182bf0cde027a01dc0110886073a008cfad01f63e8428a80fb1f4201fc759801101e2012c78b803b01ce3cfc0728f2b0c6e0444444825f04ca131a088ceb3009601cc7d68e37080210440b483af2cd63ebc1fd90e709b2044207dc07f1e2e00ec0728f2b002209ac12f80fb080205a41d7943707ed03ee03f84431d6501fe00880f100963c5c01d80e51e56039c79f81a71f5a00dc00186c31f66019408e840108623da47d785d30dc21bac7da8fa109220a947d5807f059d03c600880f1008b0114001841f00c903c607880fb04d73acc78b803b01ca3cac0738f3f00223eb403c8889080210440b483af1f5e0fec1fb90e702421d145a5836305423c0a07dc25f00f2000c07885b104d5037e08e8f6880773eb478b80c1006e251a008cfad1e2e00dc7d48dad25f23acc3e087d50022100c01d40119f5a3ea497c87c10faa36b47598f17006e004401dcfaf01f63c5c07280de80234be43e087d50182134c47280110075110e78b8037028d10ee08e8f2a883713d47d8890907350ef60958f688747106c21f439b9e2e139427d95e51e5503c67598f8f1f423e448bd40ed8836139478b805f0aca13ec7d88f2b033a53643ee90c923ee1edcad38eb3025603c203ecf531f4d017e200800300fa03b402f407d8802000c7d8839b0a5e01f21cdc401087e13942468003089e115c7d68ee7018211ec1c48f2b0a5e05a21c4c0691e2e000c072819d1062536414887dd112e47dc078d28b1ed101f67598401087e139478b80311e7e113c22b8fad02d2))) (q (ReplayFast.packedGroup 6 0xce0058f69025610b40058f6908763ebc7d484251e2e134c01e80e500163da407f87d12356558c2c28fb080473c5c01880c7050d003e00f8154801b000c0398da3000237dc493400b8016016c773800f001a0134997400d801a002c7d685cf019600047d5847f032e01bc78b80331b6a475c93b88e70ff646f48f2816502ce05ec0bc81bd1e7e002c0118fa91f5a38d41d7804f1e5600fc7da86e50dba422a027c0030016016c77380231f520124048825f00e203ac9a68ddd00564a0419b834903ba09247cf40338016016c77380231f520124007807100060a440198f2b00a63ed414b804f1f41014e1d785bd092a50843a186531b6613fca9f40338522002c0068fad0b9e032c0cb800300663e840278fb5007e46f43ff89fc807f3c5c0118fa9001e00fa027c2910016016c77380231f52000c71b829b1f4e3e7c140846908ce0e4c168403380163eb437280331f6900feaa484e5184100ce0118fa900163eb437581e88047003c005805b1dce00347d685cf00023eac119932e801f00340058fad0b9e032c0008fab08fe3c5c200800f1f5200f41d48233093e3acc437842910b6556c7d7400f8016016c773800d1f5a173c0cb80011f5601bc20f8eb3009a00ca005c0230842008c007800d032e00047d58f17001600fc77380bd25164a143e087bd0b3a46f475f9549009d00fe01f80228017008c0008fab00163ea478b800d08fe014c773803f800638dc01f405387524a2ca7b8440807f121c93e4023801e00047d5800b1f52003423f819700de3ebc01d8eb30d2e3ebc0058fa900023eac78b84d3001a008c79f805700de11fc0cb800f00763acc4a5803f00a6153c9a6915f1c9e017c2048fb3036a10dc6f1405f801a3ebc2e6831319ee54a46d084ad010233fa02bc0011f5601bc0058fa9001a11fc0cb800f00761094759405380023eac037800b1f52003423f8197001e3ebc01d8eb3084a3ebc78b80011f5600340058fa900463cfc23f83a9129600fc2d4889d049a110201fc1a70b36000471b84e521ce121c47f83fd077244ec9c7887705d9008e07381670aae2394943955e801f000c01f84e5001e3acc21295b8801f0a44006800f0046100478b80030842121c2118faf1f66558c08f8f2b00ae02da011c03f09ca002c7d48e37004610347d9848707fa19343278fb52c0e0a6c0f5402380a600fc2728291001a06d4001848711fe008c05b813100af00047d581a72ad601fa01fc09500ae3cac01f8eb300be01941488003090e13ec47f80231b663e9a032c1b50275017e78b800b1f5200f4006840100b21edc3ef84211f5e17348ae403f884a015c795805f1f420a4478b803f01ce3cfc03981a7060100fe02b8f2b00be3e841d68f8f013202540058fa9001a065c0008fab1e2e000c0328f9f053607847d38fb5007e0704aef87db00e601c42e28ed50375019602b8f2b00be3e8414880751f4e06b4180405f80060a4c14b8fa71f3e3ed403a81c080af3c5caa4800f1d660d2c77384251e79003e86487b7237a1ffc04a82911e2e002c7d4803d001a065c001805900ae100424384af0b8a017c0de400b836a002c21681308017003c2168eb300163cfc03981a700ca01340008fab001a11fc0cb806f0006173424381391831027620a80659f5e13ecad4400b9d66030c78b804d001e00047d5800d08fe065c03785570f2a557c3f6800b02861fec14881b900bf0df415a8db91f41003e78b817701b900360da80011f563c5c7d8800d1f5e003c23c84811f5a3ed402f80651d6600c451487b1235602747d4841912c20ebc79580d52a9102760da8fb1001a00047d5800f09023ed402f8faf1e2e0194759803114521ecc3eb84d307520f22032cfb1001a00047d5800f08f23eb4212894b035e140c47f80271376046a02fcfaf0802017c7d484091f6605ac2818134801f003c7d3403b809a102c061915703e9003e00681b502763c5c0068faf00763ea42698fb10006003c7da8d9b1b463b9c0398d9701ce3cfa007cf1700763ea401e8fb10362000c032848922c23e7c0da829b001e051403980711e7e061c4048ee7122e0e5a007c0011f563e7c34c8fa91f4202741bf8f8f222a20740078f08813b3e843718fb2807701940e78fb10362000c032848922c23e7c0068faf00023eac0378f17018600ec1f48fb52b52558414d84e5293e3caa01dcf1700ca118477381770075019602d8ee71f5a3ec400180711b463ed40d88493016e0a8c071405f92c204d2006c00d1f61016e78b81770021012e1268bd92571010608f80030dd61b847d089991f6900360da80011f5601bc78b800325d213d47d4803d075200247d680cb08f200342008429084e3acc7d982332a8e47ac2e287b10c52002c4298f8f01b21bac79f86731f42137c073819305fe46cc02d82471f3d0036001800909ea4ba424983f70772003450e80ce801b13d424983f7003a003201bcab50b71003600180652c1e04c2004c4930bc2108425740019e2e002401b8f6900023b9c0bb8011084200342b28fb0801b00dc7b480011dce3c5c0bb8011001201041cd87dd23ee0d12000c0371ed2017c7d8819708aa3eb401b8f6900be3ec42e7800d0196116c22c80091c6e02740b281bd06fa000429885370365000622a8fad006e3da402f8fb10b9e11ec0658009009610fc24f84290002) (q (ReplayFast.packedGroup 6 0x2c82070c33305f5012606f80230e4a001c59082c10d76012206fc3c701ab26ec590800501ba2c840028c9b2902034e0698c9f0d7a037c64d867318d60b040708c9f0c121aa4a7286ef03f6234c458916b01aa18ac1af83c10d462a5a070cbad01be035464d40df8d0257345ce8c6b1806257464f40dd98d6300c65080dd193619dc5ce886728b103765198ca081ab300c63582c101aa1ea465040d58e7a035406cc33309cd035663582c10d5a1c8c01740d38ce6300c64e82190c0e1922067c73d019e034653e90f2819f31ac60180cd0a12150c2a585370046001c63c8c8b019e326c356867104ce0bcc5d6835f03f62a5c09682fa819f03342a180230a6e322c2a58c79000e0ccc35c877d24f20f0486a887520d251dc64f40cd866642aa065c6c10cce5092063c6bd1809030e3048650818328d43b7830e817b19c435686c10c8e200c37640bb8582575a050c6870ac1027e3408708813b1b24a5c958126b902669bf8eb8812b009481640919be21c74ae984ca810b0a3c144808d04a200aa03fc6bd0b321adc0be407d800a163c29c913f1bf501d624e86711839017e29483e680bb1ccc2d0872523e5016e4ac90c080b3091419d922c80af12ac897405384320002020c4b527cd008e0208022807b1ab41648031909646a2011cc31007a539c01180310662013e113800080970f641d5403d80620e84011cc310062008c5e3804b1a821ad410582a700790136171833305e9012e0038cc1169e0b0435687232bae321487d833300610126353924280835204018403f8d5a102c20894bc807b2d3c6a1866b29ce4ad2018c0311a82351c019c9bb146500c66a380230cee2f1a011c0231a8e001c018823e8047008c66080310066476432f832b1a8a001c35e82631a8258b45a786cf1cfe2b12018c25f006100ce6188d450046330400386bd07420cc45a78d430d9e539c113866b1c822b12018c36106b24f1456140238d5e2d3c15c80231a8e1c841ae802f800e422a011c00706660afc1be825f059a39548c740118d7a1ccc972400f86ba0ae4972400d8d4e1abc5f5400b84160b32004c32f001d000e3608e1c800300cc759800908023c5c018800d1f5210647d680c700b21eec3f380011f5611e420e8fb300063ebc0058f69093e172c7d881a5008100360018faf0012100478b80331d6600c40058f6900023eac71b84d3010a3eb4211800d0f66569c02e810b1dce25d4232889a801b3c5c0018faf09a600cc75980011f560ea400480310802441a001c00900163da40018421084e3eb47d9811f0dc23ed424a807c801300cc759800b1ed2000c0048fa9001a102c203802f1f5d00360088fb1001a00247d480331d66002c7b4800300460e6c86487b72a8e00be7d68487088d008e00680091e2e3ea47d784d3006604dc089811500023eac0088fb108fe0ea4759803100163da41e488570fc6214c3dd84412312569c2a78f3f255e3b9a008c00d0066140c27a8136801b002c7b480111f5a00340118fb1034a17a4a88400d80223eb400680091f5200cc759800b1ed2000c20584471f5d008e0088fad001a00cc759800b1ed238dc01195a701423b9a011c0011f5611fc00683f7004e00247d483a900163da43d88853088246242a78f3f033e05740e6822c802300047d580091f5200cc759954704661ec43d985c510a6012c95c859f1f6100360048fa900663acc0008fab090e124c7d68fb1080e551c11983130f6216745c2400980663acc1d7800909ca56a41fb8fad08ee124c7d8800d1f5e10442e58022801b0ebc00484e507ee5084877800b1ed200bc09084931f6200cc75984e52b523eb40638fb508ee00047d5806f1e560674008800d1f420a5c3d18fa705fa43ec0e34011833a00cc75980c71f6a01340008fab00de3e7c493829b24ee09342d18444801b002c7b480031f4e02cc05a83911b824a54140828b273e1542004c03d002200cc759800d1f5a031c0008fab001227d47da84811e2e00c401f8faf082201643dd87e7093e172c7d880458a0604da01fc0331d663eb406380011f56120478b804d00163da400192e909f63ec4795839b01ca06748de916717fa0a4414b8fa71f3e3e841c889b90596387c0ed403d801a3eb400483af00163da41fb84e116960e447d34011801a00cc082800d0012002c7b480011e2e373c8cb803d1dce42cc008863302ca05bc1ce95f31e7d00f68cb85910b8a00347d680011f5600244fa8fb50902002c7b48f171c6e012423488b3007a05940c281830bd63cfc5e98fb0807b17140198eb300163da471b80d1004610448e785f51f5d003671b8003090e002c7b4845f252100260198eb300023eac78b80031f6600f47d684872b52011479584611dce02ec00684151f5e00247d8847f033a0e6c1c487dd1e7e4674155400d9e2e03947d9811f00663accad387b12356041c08495b1033a0bf479f8fa71f620514006803e808b3ecc0198eb3013a3e9c2438fb3023e00cc0058f690002000c0e089b92372249c01fc975168d00f67d9800b1ed200f479581a1032900f60198eb31f66104c78b8031018e01643d891ab020653640ce8fb125d204da019c045007e3ebc0198fad00023eac78b8fa9007a0ea420184d3079221a442e854f0fbe013c2158fb3018a148c29085c509ca034a027c00100662b5201fc00b0779) (ReplayFast.packedGroup 6 0xd6c04480c71b261a4c35e854112221eac5bd936313de00b2063c1310b02590c0bf40c1818204c41ad80890b020ba40c19225121a05bc0be9643005a363c24e8511018d060e060813106b616042d08733030a35240c18d8e830b0d6c2c085a10e661c8c356882f00ba13da0bfc02d093a144449e417d818204c41ad8581107605bcaaa8d7881f30d6c0448581107605bcaaa8d7c81830304a3d890d0b020d6c53686c1079620ecaaa8131005a190c04483370b4213942e286cf02fa1a9c39b8ea7137603e4747417d9a9635ecb218d9282630d6c2c083370b421ccc359813107b626740be86870a7e1b3c73a871902fe061436083cb03262b1c19a8c37198e08ec10e41938d82162c2d084e50b8a1a9c9da81950e6d06162c586871cea181438c899d0d9e14fc1ed86b306b616042d0873309ca17140c293a7121a064c35389b50f96065621e8ea7289200da0c9cd4f23da0cd46764185933a14fc1ad85810d7a13dc39291ed23fe2b8c5678c5d1d5612920bfc13102fa14fc4ce835b0b021684399817f03de35fc69d81838d4e1af42a9417f89ca17142dc8131133a05f4367853f06b616042d086c128f63a9c48690690f9220ec3539555079634f20bec131133a0d6c04482e90d820f2c367899d06b60224174947b121a20ecaaa890f10ca1b042c085a10e6613942e2817f02fa060c8a98d532c3e2d5a0c1c5b91b063a9c35391f282ff26741ad808905d251ec486883b2aaa245442386c10b02168427285c52cc605fc2dc8cdf065240720bfc99d05d21b048a98d5319921a9c1948e7f0e6d05f66279153187104c61ad85810b4248944868913107a04c4a9d893d093a00141e38dc5195a2e9435795ba8263489448a884706b624344b685090a161444b31800519624e3465640898b021684098808881831444060417b8d7a36220bbd04310562ec20b7c723119d05a6101828e82cf254c57340e381c649ca0b0c20b1b75057606292fc829f1c3c84f40c1893a1ccc2d080c082932c240db8a5882571c8c0954125937604920a3c6b31771003e39a800e803f007c0a7414587ba081208fc35d023d050e4dd81c8827315ec6de4021a42a122a00dc021003504de1db848d1c562232098c5130db504b638e881882571aa445441258b26415a090c7152341047e3578e24823b1a9c118411791be4112088c78d1b42044208ac54500090446821854920ce3e042fe813b120e04d400c81af0235017e08883330222017c0fd80d1005a001459589bb2afe2d1439e8b0b0d5a045406c910b1762232458d8b41000e0d5c2528baf0626042629b8ff680bf042457b805f000a2842084c1111b762c2c0028b2b06ba0afc9d18b4681a3044419982fb0222017c0858005165604541058af70212045c32f86350d0203441668e5721c2001cab6860e822f2544107810902c1045602f81110e461c940168b3b02170ccc799405f82162c2c02f8dbb0221042e0028b2b14ba04545a081b702221cd408b8b3b023a0c4c39f85290976042c18e958b10f2166c42686fb11f1047652e81151682001459584e32c61045e0028b2b14ba04545a081b70b021c943e9810b800a2cac17e8a5d022a2d040db835f02220ed4356810b0059045608885490f1a017c089c3332c35017e02f941904161abc57b41098666044202fc00514ba0444084865f0226045459d8333165629741af811100be586408b8313168222042d981db1bda1ccc27185811fda39e44174113800a2cac08881b702262d0208ac005165629742c187250fa5044e1999042821300145958a5d022204240db8b4120ce15241998b0b20862ec438787110e1a1cf484d8b450416037c57b4109800a2cac52e835f03f60444084820b005a2d1c35e94ab078616042c1857d087a2d0459d8b3f1c5e0a6459b410982122c4a088c00505be2d22085c6810e7a042c153877d256d042e5858735021200141058b2b01a2541c57b41098d7a2d1a083d51920c24fba07fc1b70d3500b601680fe820b1cf406c402d9376094c691910b005903ee19390fa805b26ec63d8357184a00b439a82d92816041c0b280fb020a001cb1487bf0eea575c455922f23e620dc42282c3056e1b14183846f2431041668b879f0626464c4de40fb98f600b4a0580fb02121cf40828d1e820f3094a058ab7020a347c39e81071a2e03ec084c78d256d041e1ab963110f206dc55e830b2c5100461608010820b49d45a140ff800a32d207ec373076503ee1ab865f1a421af48c9944681e3050402440ed8dea4b92073c1410ab23922020c4ed10760102071c6072c49037e39c86c1126903761228048812302440438449063d034ea2c835d25c6212a068d073165501260248c6b01a232840698c9b01ab55ec50240d381a2328406a8b9d164257ec64f40d1809231ac1d08c9d06622c8453f8c03019f089c029404986fa26ec0248c9b019e32840698b20819f01240198c9a809326ec1be8b2101ba03545ce86af16420ae41be8bad019e034402440d5809219dc1058ca10d0e582a068c53f0d12008a067c9bb06fa0124003853f01023282024c049194231e433d80df000e035400288c304162e745d6963c8093033c64e80e701c600146358bad0092327a067cb2101ce2e7415d80e301aa1cf434080d1019e0b341968fdc81d71a04ae640e79b8a0352071cc790cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x77208ac00700de01b473186bd101e244408a835f126e4e9c497411580de03ca048c1c30b1603d40e786b7214e01bc03681db004a045437a86fd0e621cd41c781e1012207d49c780071d0e269a048c1db004a045439a8731071e078439386fd0dea070c2c580f5039e1adc853806700de01b40f480071d0e079a012c1c300a6019c0358069004a006401382f102b20d44a8b89850122067a08ac1db0b36070c2c5963b01ea073c35b90a700a6019c037806d03de001c0fa81c903764a042b483491dbe44047e781e9022907d62c5844b097e0f4c6ab8529155507be07a81dd80de01b40ee88c51cc5077649f8a3706be06dc0fa41db8386162c07a81cf0d6e429c0ee81ef03b624fc51b835f036e16040face090fe21fe43fb9069115a21443c296470bb107be2c580f5039e070c35b90a7272215b4225806700da1bd437e87270e621cd41c781e103d2001c0f386bd0d19079e0e180f500ce24fc51b89a71c12079c3fc9315148107762c580f5039e070c35b90a7272215b4225806700de077439387310e6a0e3c0f081e9000e03cc49f8a3703d706dc88f8e0883d307241778c7683c3070c07a835f290224820eec58b038603d40e786b7214e076c49f8a3706be06dc2c08e090b421fe450b88ad03ba27cc24e85db0a2e4bcc50141dd8a4e280c39287750d5a028452041db80de01b499041c9811a1adc2c592cb279e0f8c4a08474838703d4037806d1286070c2c085831476281c8cb8a1b0e664c8452941c38386014c4f280f512860d7c034806d03922634357811f104e058c3fb8e091476257c3d08a06839307740e481da83bb1c8c3928a452736281a0edc05313ca03d44a1835f2a86259a0e1c05313ca03d44a1835f00d601bc0368a2f0afa294c0a6c6a71de103d60a6881f100e03d4037806d1cc6294a0a6c0f503862634029814d13c9070e0ee80f503b6371452281c3145e078444a880f03d1070e047806702a643b404184631dae070c224855a83bb03d44e381dd1082203c6e28a4503d3383452941e183b603d4035806f1bf2281c8cb85631435077602989e500d601b472441db81ea076c4dd89aa83b7014c07a89e5147601b44b3818d145e076c4c682b91f3a28942cd85a1138e396c50d41db81ea014c4f2818d145e0bf40358695138e07669b087ae81eb014c07a418d80d601bc725889127f103d688580f4829b01a4036811e81eb03d4a40833306e601b47de40f581ea01f208ac6c1071d03d603780f500d2023c885806d1dda1664a9a8efc81eb03d40478ed7221604549318970822b023c0a640f5a21603d40c68e3d022a023c03580691db5067e1938ed8831b023c2cc818d011e067c959414d80d201b477540f5811e261c04780f50b1a063207ac0670ed2533c35b8355029a0a2c0ec856b089607cc3aa80f5217a17c20ecc06f00d23bf20e9c06b00de01b44eb8a1f0092008c9ac8e48822b4d549b5906e80fb53f412d82e505f1014e029807d022a44da0e7d2f11bfd01f6037806d14a6073c03e8a0703a6232c731407d80a6076452281cf00f907660e78a5300a6383446688cb108a07640e989c7140e1dac4df41cf8f021de43528a53039e250c029806f00d201b44b381db148a3b0c4c683611cc60aec9c941db92ce1a9452981cf12863834466882903b61adc4c641db80d201b41b0899083b3073c4a1806b00da0d6c19f41d380a61e44035806f105a37e419c8a2e839f073c02981d300de01a4036898d14a61aac4b381db103e234415d86bd04ee07649e48ae70de207ec522838f0cbe12642ff41db80de01b44038e6283b31aac034806d03fa383473d8276839f278c029c05300de01ac0e781d5145e14ac5038df9105a244c889957b1355014e0e7805303aa167c517405394760cc41d08a7f044e255c1c780531345073e0ea81ce83af492473141d594fa44da0e7c967039e250c037806d0a56281c003872514a606b4731880f0f8e07545228dc5131a07dc1ac89c683ab540c339807f1319073e51d8581039e2634529896703aa2914339806f00da3e244cd835b078208e44e341d592ce001403783d10d060c8c1c789ab0eae294a0e7c6af06c21604034806d0a56281c3928775105245f413d41c98d4e294a0e3c35720b655448d4887283830b8cb0e41bd86d20daa0b4c2c702d106ee01582ef2ba506e659c8a6b036e2dd20d9cb3914d621e45ba41b18c0e19941d241ad889a1a4a0d3c50b20290686566825c83370b7c4d4819a833b1e440ec855512720a8c0eb419b832e1d2c3a9836d137628cc1b786772bf61b2a0ccc6e9039a09a4b2093f108c2062404585671a6d065e4dd88a0832b16bc16f41938b5e02020c2c9bb0479060e40087d882ff3954845414982922c42098c05f0576526a082d0fb235903fe10582f481f30e8434095ce818f52c40df40c186665032044c35b0b02168439981310182022408280c70d4e1af40bf8723105d031e07f8089818e04c41ad80890d2603e448685411b2605f46c14105820a030207fc0c7018204c42c080ff0d5a07bc6bd40ff874203fc6748cdd02fb1c8c16e40c786b616042d08733018e1c8c35691f2818f0304098835b011216042d08733018e05f40bf8d4b23da0e84674417f8b02168439986a70d7a150441789150e4a211c1d08b512616330a0becd930d26089453840c78262) (q (ReplayFast.packedGroup 6 0x8cc02f8005137649d4605423380be0bf43218175043908c619991d081fb087488586b701f908be06c821c81fb001416681311376001407e821c845b001416f421d93762eec10e42278d7a081210ec05f000a32ec10e835d06ae2f0464082e305f234a40fd820b0d7a5394016421d937630ac02f800519760b049d18d28840b243c3c341f5878a145c38141ef8782435200bc591002e129c3f441eb933e2b6206ac51d0a2e34fa017c0d51aca00bc50a820b0cee051c17481e9866603fa06acb5f01aa334435689bb188235ac0b3d4770d7a03de48887ab29a900be5eb802f1aca2d7c33981fd02ce212c45892651ad500be06a8cd117ae0d7401782bf0d5e03dc166854901aa334419980d9024a39546988ad30b06422a017c02f01ed059e5af80d528b23342017cbd701aa2d7c16683330d5e035466882b902ce2b4c1ae8e5503d2197c277802e83d3035466882b91caa1abc6af835d1fba1a1c189849d14920f1c003416782ce2d7a0f3c67f2869059e06a8cd11abe06dc92d884b01b234c439293431ad503560ea82e902ce03546b2416785d219dc5af8bd72bf635aa07bcd6b05d22d7c07b8d650cee57ec5eb40f780660ba203ac9bb00ea331407b8cc9181a05d459640f781ee1d2c33b81e681ef01d46628ba70d5e5274065407580ea0204664407583d2330c0b38023198e303439a80f7195a1274338860900ea1af415692c70b36168465f843d269232f20b3c1e919862cb46638c0d0e6a03dc65686710d7a16440f58ba702ce57520f5c6ad0d6e189a0f4c0f7195a0784011849d165a19fc6068735023a331a0f0c78d06661ae207bc0f70d7a331a07bc1e1199203dc0508cbd03d21e340118b2d181a4e9c487886523a6587c66341e983c2332407b854b0d0e1d7c3868e7483c32cb407b88c303c23314360954b04162e9a0f0c99d01ef330c07b81e083cf330c0f0ca33199103de2a580f7198a033634280cc81ef30347f58b2c807723ec07b4025804a00ea0eec02524dd076e012883080230d5c008414f829e00120ebcdc50599044e1f0811283a7029417b90fb0c2244aa0e7c20905f506762a88dca829f151c0ce4105a18a041470b41138f1a14ec0a7893a8223410c089837f0a9236843c6961b182a087c296811081b3289c06c41c98b3e168c61e4019803200220e1c6b90efa0a9a0d8cd79226a35c20cfd49728f22eaa0c7c333176106361998fd90d3e40320c0c33302ed05d610c8333009d053619883a1009d045610f82fa81f7121c27982ae81eb1cd481d40d3935a0f74721837a80df1af4579406d86c206c2035c66b290901a61cc818e80a71a9c3e54025804a014c034874f018a0092034c7290049014e029806b11d601b40128a051482009433b806880db45ac037806d1cc501a6475916b00de01b47318025140a23ac4108a4113121abc01288c312c607ec034406baaf6014a034c06900da20ca029c9bb0102009607a8053022a264c069802512e60d840e1806b00da0ccc4a780fb0fea1fc40b19205297626bc86281fb28bd03ee02980f5029a275c07d81c2829b014c07a81c3066604544c980d3004a25cc1b0806b00d201b42e28581030206d48858373135e47c44228915244a444c4e785cd0b9e14dc812869702750456a4081c281eb034c01281c306be03d44a4811512d6419c4c08e09036e1fdc4289110822b009407a81c30666034c0358115036a06dc4c08da1022225e42bb858729c625f208ac0f5004a070c03587af221625ba089c78d0a92044a07ac0d306be01a403682bf2822047a069c0f500a624a448c8025123a0ae4034806d0d5e034a07dc33301cf08bc884402581f60534012811502ea008c50f857d00a6275c0e1806b00de01b42a1818d0092392407394e3107e12c437f8707141a20dc928873f1376166c28383711345063688581c282eb014c0e184cd2216074a0a6c1c30f1a0454012806b00de01b40c688cd11962114416819f02ea07242be8df9039e0d7c0a641cf83861e3407a81cf00a62e5c4e641c9804a014c035806f00da274c511835f1c923e244db85772c750636012806f00da0634731819f80d601bc5158df90ac6280c8cb8a16831b01bc036888f02ea398c012805313c228ac520835f0afa09620bac1c30f1a03d40e78b16822b03ec07a806f00da24dc08a8895101e398c49f411583861e3401280f51266073c035806f1bf22e5c49540fb804a03d4035806f02ea24cc725818d11322484422811501f6070a0bac0250386014c0ba835f13a652040c6899282eb00940e1805303d6274ca40910b1326182c4d740918e464c52033c78d02e9009601280f500de01b40338091127e075c08a409180d601bc0368581012238243fa87f1101e48147318e4913850246029806f135e27841ad80f280cf00940488066822b03d4029806b00da24947248928812302440e180f5039e014c59b89d6812301bc0368e63119a21140e180f5039e01ac7248b370091019e0e180f5039e2cdc51b4025838603d40e7805300de01b42c586b72c76429c04889d713c2398c35e88c7101e45ac42f891111a615044e7873f05c600941dd8066804b162c012939080cf1a9c35b81c300a6019c4a79363139602844ec867324ca1bbc0fd82b3010902460e1858b01ea073c35b90a70122130c25e8007022a28dc50b85a10e66) (ReplayFast.packedGroup 6 0x360a01ec04d019635f4356804d01be4fcc6bb803d19be00242958d3f020a01746ad4105809a28c400480cb1afa037c9f9803d19be1c8c3e5832f03e624346c1810519321dac17193db23760ba2082c04d019635f457080df27e600f466f87231b0655ec62786bd2bb1037e026803d19be16bc00d403d809a2db40658d7d15c2002401e8d7727e6016e0db8104807b01340658d7d003600242a3805b007a2db202dd21305ad006e016804d00b62db40658d7d0cf2001466f89bb189e2b8406f8d3f021a4fcc00d863b17ca0f04a2c93b7085d043606f8d3f16da042c5f2801b946247146fe884300363f2c6ad8e8d10fe35da06fcb6d0e46160cb37405b805a032c00480d90666037c086850d0a2e044402d8d551b4235c2088cb591b422d9202dc02d0cf200b41e2833302ee001c356805a821b0ccc06c8005137600b40658009169a34e403a86790e46043439e8bb1000e008c356849d2619037e19980d9000a26ec01680cb01be34e403a8ac1021a1c8c39e8bb1046a008a086cb4d185e05d469d40df81b200b400480df021a078c363410d81be00140168009021a2a948d48679109622c45058ade821b160c01680df00121b1a06fc33301b20014065800915b633640a880df036a06dc6b88549022204ea06fc00519b226ec62487250fa6562c4258849249e41a49ae910b192604b48f840cb9b8a013400480cb01be2f945b680d305ae34fc3928abf133a0ba206fc0cb00121a1c29f80a1133a18f4a1780070b72037c3928b4d1a7634ac3358ea481bf037c0178b59157e2f4206fc7cb121a037c6b985411afd037e39b8b65157e2f72065c005009a0024093810d019605cc06c8cde819700240268127021a032c1e382d6819700140cf8009024e04344dd802d0cfe032c06f81131c7618844ae83151afd037e4ed80070762037c26d8c170475032e34081e10195049e00289bb161e2cc40cf93a316d50436002802d009a00240868bab19be19fc0cf86af01b201d43928abf1492336c24e81e119ad0436026810d024e0f1c69f41278d660014166802d024e2f1493a83e124f22f82093c2b90cfe463c93a8e651caa1a043ae93c11a750436392810d14e650bcb1a410d8e4a463a026c04d00120434a1782bc821b04c4093810d03c504c60268185026208b4025c99d009504c636c8151021b143c116404d9376043433b804d001208f46248c9316ce0c143d680051af204c40a691f1025a0af41308150829b0b6441f8845246220dc48a8e3f238e03fa098c67d06e904b63488d7a821b19dc02689bb047a31246498b671ae20c143d6800516c235e407fc3f11aa903ae4ed850f0c4101360c2804d01fd032e76e8006809b19dc116876b001250bc15e89bb01022674025904b024d012ea17810d057657ec0658d7e8013002402580eb06be0134a488cd881ff03148b788e920d254346bd404d809643ec0c2804d01d60d7c1978cde81d701345708009030a2b6a026c009009a2b6c0ea8aa501d61dc407f8327150e059c56f40ffa1f6012a026c9bb03aa00241af8cd901d6012c6088cdd0e6a1af4339820510be49940fd804c81d72cc41af8a6080974f74025835b163e31a40758c9914fe05341d08789180103ae025835b0012324c9ee8c692af608f2025d3dd00122a9456d804b030a2b82025ca6114fe05341d08a8704322b72004c00927ba03ac33b820b01fe0d6c552804b15c103fe634804b193103ae0758a7306b62e6a075c35906c22a52004c0eb001229cc530835d154a2f0c54380ff025a2b840988219029903fe0048a6101d629cc1ae8aa5000a0aec3b880cb133a04c2004c0eb00120d845f140eb80120b8c33b80ff15be360c1af833119b90026004817f02c203ac4318ae106be337a0b0c17f001208c41af816116da337c174957b045e313a0b0c2e301fe05841988cdb166208bc608423182fe00245308add15c20584543822f8cd602720bfc0090ee204b409886c902fe29cc530821d857601aa0bfc36106be2f9457e8bab14fe053410c8b8a825b04b41b0835f17ca0e845d5412d94e62b841ae83a115490026171876b0e52230c33b80c5041e081c12b812d0e9e23a483491bb02624464004808082632f841b08adc821b2f8c5f0866d15f903f6334867b05d103e635e8d5281a31af465540678b1a1adc047844b079e11ca032d525030d017e1718353027a53fa016c21d01fa08cc016878d0a920ccc3b1870b0e7a017c0338d1080bf08cc10e802d0f1a0ccc2a487630e7a001465b89bb184e017c55c835f23a20c4c08885a300ca4f5202fc02d01fa08743cc90e0805b26ec00280f918161cd4068821d02fe0dcc09880eb005a32e402f80fd0ce60432098c21d02620f920bfd10b043904168888847012103e602f821d06660b0407c837d020a23247e94105843a0ccc1be82cd246a1a7c94181cf03e645fc0148027020a4dc449840f9845e034410e80d90666017c00382c102fe422c07c9628845f2efc068941901d60872068c22f000e08cc0028cb701a200b4391821d00be1ab4aa18357221631f2085c7230d620d9a068c0050466346411883130b4208746138cb7244a58c44868ab909da034408583331f3a001c67d8bbd0a1651448e14231843a08c406c8233043a1e3c65b89f1000e33ec392918f177a082c10e814703d108c6118821c8467))) (q (ReplayFast.packedGroup 6 0x46a204fc0bd0d6a027c870871703d102f604f80bd17520d648858c66817b02f4667809f165e03040659329226a166c956802e81970304b3c80bd199e2cbc33986ad0e46001c3df87c710be032c5d495d519a5032e59786730d6e2ed466940c1817a333c59786730d5a00b40608ccd019601d400381f48197036404f40c18302027a05ec09f19a61af44e883331b8a0b3457d8fdf24da1b3c3408f1a813f33541168b2f017a2ea404f8ccf133a5184017409f8cde027c98b40bd8cee00cc667409f83fa19cc458926519a501fe548873b15ad01e65b18a3316b901b60b4802a80b7162c0044057986e2a0c9a18b8880974f3447b403da8ba1c7a01bc77f0ada178c01b400980f2012c01e806d1376304402d802d0012015c66b878d0a92284c741809f0b36126439a8cdb1b8a0c3c3578baa80af00f403c804b00ae01d4036805b005a127428b857f0d6601fc66585a11146175466d88a524f213b40f7407f80f2012c03685c500b600f46e2805700ea00b428b849d0a6e067c0c6406d807a01e4025800900b600b403684991d06127466b406d80f2012c66c80bd00fe016c01e800901c2442488580d900da026a03fc0790096332c01e807f19b61cf402d802d0012505c03a84b9031e335a05ec0c100f2012c66c803d00b600b405e8075078a14dc199807900b600b4025803d1b42400c28b8cd68183016c01e80bd00120e74070910b12f6026a05ec03d0f3e002203fc05b017a00b203cc00500b70304004803d00b614cc89b804b00f23364598867300fe3372063d105000d030601e805b0a6644dc0258bab00f2336459894af019a336a03cc03d0142016e01e805b226a012c2a2913719b61e348918b3102ea304202dc04b007a16e402d8ccb19ae168406c83330a96069c03a405b870200f2025c03d00f20304025805b16ce26ec62480c717be3e742cd8009007a284c025805b16ce031c5ef9459109e1eac01681e71ae1031e016800927e2012c02d8b670cfe26ec62487351ae2127408e8d7a80f326ec025803d0666013c03c805b22e2312202dc03d06660df44dd910b06e6016c070407986fa26ec01e910b06e60ccc070804b16ce016e0eb820b033e3f4a025c9bb009600f402d910b1801016e4dd804b00b60cdc00487230c3e0df4587837317161ac415c81fd132e0d9c4258577104225941668079018e3e4a02dc33700b501b6173897a80970df417e803d00960dcc036819f07c901b601e910b00b70024047859900b60b9c0df405ba21200f202bc0d90079013607b935c8097442c01ec03d05be013401e805700b62dac025800480b7057401e40578cee00f2026c811001100f601e8d7d00ae0f6c016804d001200f46be8dc500ae0f5435983e107b6016c3b581f70df2337c6c186bd17ca51d4468906928ee26ec627405b805a0f046c186bd17ca3264122805b00da032c36789b30426394a065c71717ca360c64c824528e24964a7e8e5080db197c07e925929fa595c729405b805a01341ac8d3f0e4a1af4004805b0df2337c02c87011269015e6c186bd001200f46be94651b8a2f9435786b30b32015c30287130e36185c30c861511ea4de408382e91a7e01e464c92370e4a0d6412288cd1c7220a4003811f0df2337a02bc03d1afa360c6e28be50d6618fc02b80b51c2a032c64c824500da001405480b517ca337c48282d1057e3eea065c057007a35f435986390cbe18fc0fd8d830d7a00246e28be50d5e1dac0fb86f9094622ec66f9051057e2b24a3a4057807a35f435986390cbe18fc0fd8d830d7a00246e28be50d5e1664065876b03ee1be402b88bb19be0afca3a88d311a22084834827d04ea51dc03c8243189e11cc9eb938b29b9032e6c186bd007a35f46e28be5193226ec4718c4e80db00f46be86b30c7e07ec6c18dc517ca267417486d516d9016e69f87250d5e35dc003849d01aa1f3440b8416809b19fc5b6403da0a6002401e8be5009a32645b681ff1b050136004808b001200f603f8d82803725a483688b90dbe4aaa004c01b007a0e0401e80d90196006c01e8111020a01340368723226a03fc0048b3115fa2d9435888788013002407f8111020a00f400d804d226a032c036800700b62eaca818cdc80b7001c085805b17b901b606f8c48809b041407f80cb001201345b38bdf19b235e462482b906290136086811101fe01340758cdb02e601b45d540eb809a0434082811101fe03ac5c58c4b1c7601b2075c04d021a044407f80eb0b0618844098d3a81d7013407f810b01d62f82026c10d0012078c026410d81b200f2075c0ff00360024a5786c1175603ac0864111954a04444dd8a868223298407f8a7301962b6c01e801b1f3a204c56e913507e207aa07fc03d066600f400d940d007a006c1c08105007a03fc6088b3102ea336a07fc03d066603fa086c6ad009a05bc46994d481ff03fc01e801b0012044439886c1021a07ec17a871d0e2e286459b80070f0e41a412c411181fe1ab40828723007a006c0048b6915ba312c160823b211621e42cd932902650436abf80fe820b520401e40ff807a006c0658adb01fe29fc1938cd9281a2d9c93a8d7881ff2d9c62480df02ea35e206fc643074206c466c887f01fd013639183f516d100f602680df27e6032c6be872316da002401e8be50d6207f43e3816328be090c40a8c99048a) (q (ReplayFast.packedGroup 6 0x1040fb805709ee4b4c3e58015296e2652021d57b05bd00ee054876b0075010633b8033845a59e40198041008e0204034801b01ca010c11685af120102060728047018a006c04e93190036010402380330b06020204ec03301d5010e0628033000e010c4a29318808700cc04089bb000e00cc0629319173e2a641b085190ed60b8c5f88b8f1c7e010c04e88eb11d200245f7916b20d2130c3a1871f0c0a489c35e859b0d3a162cad040e5808e500a034c0470082006c019806901ee500c07240f7aaf62402072c19b018a25dc01980e50b0603ae5e495fb1a950396019808195d657ec53b40698336011c02080c50066020485c837d0e9a23ac27680e5000e01a4a01931880d300cc5cf894501d60d840348bd481d700cc1908ad081cb064c5dd4047808200cc3a5815d14862bac0cb8d4b00da361402180092cb21e4c014c32f039e07cc014804680db065411640698b0216840af817913cd019e2c68751011e0d540348066808326ec40880808037010433b801a8087146471f88f3107a23ac41d84ed1341006e020801b01ca171402186b300da00240fb858b018a45bc47887ab032e297c28c822d07b603ac2ae8a6880db0104072859f00da03dc28e802d2cf226749a98b5281ef3914072406d9c8e0392021cabb01ca160415e804106c203dc116404180660104062932516f1010607280330a3a1464611401b832e03940198043021a256c5328b2316a21ca428c90f911d6006c1ab835906422ccc5808b5d0ea201041aa800900ce01b41cc94de80370394019801b10222cca086c10f01ca2c7428c8e3f11e21eac021810d045a1acc2cc899d07b62c94062855d164d043e021810d0cee043c1ac8af901ca146471f88f10f5619dc11686b30b3226741ed8b03018a1574582410f8e5219dc07285c5000e031455d82c4821b19dc07285c5000e297c52d8a570a321abc7924043806605940218a5b06b619dc591404381ca1714003803300862c8c58e86770a323c943578af4808700cc021810d02162d42086c0e50b8a001c28c810d10c23c92086c04302172674116404381ca171400380332b0a2ddc5a980430e52146421a40f7ab0a267402140e5937602044dd822d0216230c33b820f004203140728aff0d5e14ac0039319292203da072c32f01ca053a085c22d006616bc5b74105841e230a07bc359009103ae4ce8a6681cb0faca5440df8d6e11c41b2846a808f59640238792808315e428c804081ab15b400440c7a57e002202ac5970a7a0662021c677160500ae01583330cb61a3c75b402b805a3cf409781230252031c10894b1043e0154021832f066608b405180a91bae00ac558868f03da542a063cee51e2a3e5c7948f67068e03942868d9680cb538c6b74031806233ac0028b7b00ca0cbcabd8c5b07e2033a032c03119d6037c06382db001200c46758065194a14ac6a6900110222bb2063c03119d603546b4832f00ca32940638aed01d600c46758005148e1e442c385470c0503ae0448d8681ab00c467580d501bf55ec62d40d596f600c467580d5065e033a06ac03119d60fc400240cf85fa033c174406584de00c607b80df1ad22dec032803115da164c07580d50582007ca22810d0012291c6c98693183e1af448883090f5604f437781bb0c024b2206fc06500622bb42c980eb01aa007c35b808f0215035603280f700120354652406580622bb41be80651ad21ccc08280df194904160188aed01d601946b480f727ee0024a71813d13760df41719525010503ae5bd80f717e603ac32c810e81d72fcc0188aed16f603dc08680eb020a0b6c087cf9d270104360188aed01ee00242bd8d4d2cf2050a075c35d2a024f2a018c0f7006219646c39631270100c6349835f148e043407b837d01d63294a22810f006104365bd80f717e6540408682251376465c62d82db1f39043607b80090afa0d7c08640f781ee1a4c0638aed06be257c018cb7b1a9a188c018410da7962dea07bc0c706fa1d1c6c38aed06be0e144249069244a35a4349887921fe0892063cb7b102233ac2c680c7058203dc0a9908d05c603fc45382f881ef33ac65280f724ad03fe4dd8694818f20446758d87018e01949b08d6913761a6c34a8ca4818f361c4088bf303ee031c65240cdab6a1e5c30d4067800a019c0f940659376316c03280ff194901960328d8706fa031c5f9810d0012163426180cd0b3615bc09e81d8819b444c06693d4821b361c1be80c717e601942cf936127a903fe62d80651b0e03fc85293d516f60ae49b08bf280cb361c1be835706ba32945f982e3220a35344dd8c5b0d2a0be400494ff00be04f488b80648217364c0d686bd0ed6291c171944520462dec01582c100d64f6c1744105a332089207fc5c50b36168432c8e5b1ad103f609e94d681ef364c4249069109645ac41294150e6610f46e78d6881d7002406a8cea81bf364c06f8cea819b06d4486924f0199037e1ab8b7b05823b4206acb7b1b260d5c34980110d7a0b048d48d6925ca212c37a80532af215ec57691991a99031e675835d04be17145bd82b928b226f44258d69249e035435783870f96031c57640d599d60cdc37d85c920b103364dd824118b5011e00c832f000a52a402383cf0471032e10188ec80db023c00286b700ce27a46ef94cf00d903068028fff0aae3d3205ec2c12986) (ReplayFast.packedGroup 6 0xf1446994d502c5005e016801503321da404b86b7001a017c0fd861f0aee373c0328a2d002e007426495eb0ada00dc2f381c5251d005e0ab86b7145a187c00b8769012e037c2ee81f909aa093c04293d70699019601686730c3e4ccc06f8499257a0f1407b81750022058a02fc1990ed2005433986bd24ca539445888d315ce017c2c180c5012e057202fc123012e01d2021c06f0b0603e2015c1610b0600ca00fc01f078e1acc00a81990aee3a646e785d6803f07bc00a876f2c9a10f49e4800c802b003435e802b000e59e400289bb002a066c998801e805700c4021802b13763a6c00f81fb0e6a47bc00640438062001cb3c802d02fe1dcc0df81e90cf226ec00f8285001a22bc41c401f803e043a015c0072cf219c4016401f8b02011a00ac0050372007c00a816702be0d7c8d4884b2b760f1c011401f8d5e371408f815d036e047200ac0051b8a063c0dc802d0cfe12740d880bd000a06e4016867f0de6234c06295bb078e058a006c00d002a4e6c015401580560034100800d02fa00c4391801502a2007c086814f10f2050c8cb812f05ba00fe4af8008803f00540cf815102fa00342ca80310e4600acb1d8793232e04bc01f801f001100fe00680150b2a00acb1d895f0f2500ae01f800d2cf200b40898015029e530424e802a807f0034b3c8cf9129900ae0a1853d001a59e40898015029e0afc9e0802b0cb6468a015c00d2cf200b40898015029e0afc9e080430cb61a3c16680311fba07f401f802a803f15f49be400d835a010c00a814f029a00340a886231096067c8d4400d801a05343928015029e007c08989bb028a0194086805f000e03d415c804281eb00540a7835d001216341c190a51096166c9279219027a54842b888c10606112409040659376051400a814f003e044c1ae800d001216340fb81530f36022c01882bf062a42940f7859b133a10fc2b8405f802a053c1ae87cb1096265c021401f801a00242c68015029e007c08681a70086371404791a90062212c0f188b1249e0a7c382935b0679007e0068009002a03fa006c14d001a06b44dd81430e4a00540a781450e6a21e4a7f824b02a204f40d381f705c60be496b805f130a0a0c787400d801a061400a814f001a044c1ae814d0af61c943e5884b28b2010a006c14d00ca04344dd80f50af61c9402182e3028a00540a7876b026658d47f5815103de164ca22801f05f20c441018535001a04f41a99525031503d674e817c80cb01949f8815080cb00540a7835704be05340a0806513760514a6380f5249e212c36f925680cb050400a814f06ae15ec39281311306188c3e485a70b4a212c9028e49067a07948458e2129950036006806481f3003407c40cf801a033a018c00d006101fe006807e81a3003406841f5801a5292037c00d00dd06e600681b8836700340d941ad801a06b20f7c00d05d107b60068a9283d7003454741e9801a2a320f3c00d1545078e00687b883c300343da41d9801a1dea0ebc00d0fe506fe00696668377003431841b5801a0fe20d8c00d07bd069e006860c833f00342e8419b801a4f7a0ccc00d05ad065e0069500832b00342a64193801a16aa05fc00d017d063e006879c831b00343e74185801a50220c0c00d27e905fe00693f282fb00343494177801a14820bac00d1a6905ce0068c4482e300346474169801a31c20b3c00d19cd058e0068cc882c30034535415f801a2ba20aec00d14f505460068af2829f0034678414d801a354a0a2c00d18c1050e0068d8c8267003452a4131801a2942097c00d1add04b60068c1a8253003461c4127801a2dd2091c00d179d047e0068bec823b00345d94113801a2fe2088c00d131d043e0068c56821b0034655410b801a2e8a082c00d181103de0068c8881d700344e440e5801a2e52062c00d155902760068a9c812b00345944089801a2f6a040c00d16c501b60068b0680d3003459c4067801a2c6202bc00d15ad011e0068a90806700345ab4029801a2b2a00ac00d002a00a400494911956011c57980570066354c392957b02e23182019c00d002a00cc6c68057008e2bcc0029491195600a40048a550a4e05146b7817d006100ce00680290012011c579857d000a524465585c5011235bc2938d530e4a00ca02bc00d1b8a1a4a014c00d00ae1da400a8a55012e00a2019c00d00d2001400a803300ce1a0c3e74069801a2e0400280150d2655ec3418c611fd60ba2033c00d000a2bcc00a80332bb2082caba8c6080af003400a8a5500cd00560068047000a524465580572af600540194057801a14ac6a98725008e19d45c08bf9292232ac1ac8221157e0ba2023c00d1702001452a89bb065e2044630926d07da033a021c00d17010106006808b283e00c2019c00d15e636340448d6f07e200343508af306b600c40b7890d24e61492010c00d0d7a2fe200dc4bd001100563c8832f1c4d003616f852b001a042c019400d808601b400380c500360034ac280411d5645bc31288e913be41a4afd86bd26ba2e42006c0330cee0054021806d0066031400d872103ee45bc475800d0ee2008402b806928c2011c5f5406995de2fd49358d8880af00840fb866d008e57ec5f4400d83ee001c39087cb001a4884023c76b045a230c0828e4707b6002418c809511b90056021806d000e031400d8721004645bc47588f1101a)))) (q (q (ReplayFast.packedGroup 6 0x8400687250d7a004400a81bb00a624349ae804113760412020c011002a06b43ba884500a62434079922f0f1610f4380859b2caa04f40a0805b01fd008600686bd002200540078725001a01340d8805311a624340d6802100ba1f3440d818f0de21bbc02080428043013402e800d006200840a987331049010e09881210286470c0404041809a0b340c78011036200544ce80c2801f003403a86bd008201340918033001e26ec094404180ea0044014835f002a06b407b8033058203b405d4011937606b400880430082041404a82c1001a03444ae94770216244407d88d68087004402081688023004403a812d00d21c9402c804281f7197c33984850061010e39a83370b3206b405b81950d6e371401886730086003205bc735245e024635e800c80b304b416c80750e4a001c006805927e20472008c1ad06ae024403391a9058249d442781ef0f56051435e80110dde05cc1f8812081230cdc1b981ad016e02440c782cd0cc502461ab81ad04be371401882250e6a05bc048922f1aba20d442588450d7a071a05bc00727e2063c1ab80b681bf056c07d40d38b4600ba04fc3bf0099020e35b805b08e1013674e817d001a00c404189bb01a61af40f3809f06be0134023409f8062020c0f38673001a027c42f93e281a726ec74e8031001a05f43918083002a1f248348083002a209439a8047025a58d4033409f813e04b202ec04100b901ee0c68185001a07bc00a821d006601ec39280de80bb0174069957b020e01ec092836101fa011a092c05d01a6041c03d957b0249041e02e80d32af6041c036812581fa0392083c84300ba07bc069957b031a00540838125157e08643928128824b1abc398801510860492083c84300ba034c35781ef2af6063439882e32c420054083812580660446392922e820f2afc15d8e310982390207ec32f019d037e0f791cd0019034e00a805d0362063c16680c383de00340c2818d0d9e39a48e5405d8ed60b8c02e8615266a237c9ed90891d35017600a8843006208940cb800d292206c43e387cb10161eac486802100ba51dc4dd806680bb19ccaea402180da008402e811c815f037c00440ab8186003204fc735044d01ee036836102c101de09c855f028200a2035c049131603da020c04100ee01ec057857b0e4a1dac04181f70df206b404f87c920d200344dd806b28ee04b2035c08b00ee01ec057857b137600340d6809f0e4a1f2483480ab00d61af4a3b860f2456034c0f78abf00cd034e32f86150c720f049d983f1028502ae60f80fc813f1dac04181f70df200344dd807700f602bc2bd808b00d60d7417190ad05f204b4034820711061af41178107027a07bc18493db013d01ee2cb80830156022c17190ad1b3a48344dd80d307ae081c002807a811700c4041808a81eb015401840cb8af64d5a020c77d01060102035c08300d6022c018406b80d6032c2a382e30196020c3b5929d0bea1acc2f6859302220be42f9853121120f5486d406b801a020c171949101961dac0c7806d0b26044435386bd011601ac01881ef05f207342f9812527b64222065d4910b6902be01980830ed602bc37c81b500ea020c09182bb137604a405bd3a3001902be3b59491068501de065807681571dac6d386f903ed01de3b5809701ea01dc05180ab015a02bc6d380b70df2255207ac76b012e1e0c0a580f502b21c741a78353055207420acc097001217ac0c440f581ea123405b4157a79207ba0a5c08303ed045e35e882522da40aa07ed47702e5020e9f88082816f032c04b80fe811f524417182f70ed61e4c851805b0106023c09381e7037201a42cf93d5064a019a047c76b0f26428c02d800d011e3a74018408f85c642a433986bd24ca208ca7288af0486059c07e83528107237c17186b70b32023c30994452a2a408c9b88157094212a408b8083016e458415189708107052c4d889b90105055e002910b0f25054ea81808082a310040bb402d880e00b20a7c41300590536205802c8287103c01641338cf200b2098c405005904be206802c8257104401641218cfe00b2089c54f0b7d043e2a79186821b153c83740098ade002207fc571001103ee2b9800881f3126c00440f58b5a0022071c5690011037e0ac80088197054c00440bd8992002204bc58d00110216261800880ff1da4004406585ca032a02fc42101f5017635694d480af17048fd85be80871a9c313403f8afe017201bc02b1376444c082402b8326091419f401f8b8e002200ec86303dd005e4318030802b005c00a803f002a005c0d08031003a59e4016801f0afa015c04e84b71376011c16c8671001a00c400f807f002e005409583c10c75007600b9679003a00542bb82e3000a26ecb0e853d078e1a3c26e401f9086005a00ec0172cf200b40f7801f259a038c01840178056005400b8031003e2674016867f008606643b4876f0ee6007404b805f0b0600dc062405f8ede1dcc0b180378582511a00ec015002e00c402181990ed200742c18123209626ec0b1800f0251007600a80170062010c0cc876902ba412c4dd80c5001e011a00bc00d00be07f400b815d0b06048a00bc01503321da404b801d0d6e00342bb876f0ce61af400b94d5094e05b4469401d818a160c03a4017801a1af4339801503321da404b86090c3e1dbc016868f002e10f434e899b22d6) (q (ReplayFast.packedGroup 6 0x3fc4007940d002212bc75c8029805a3fd2007d595001a3c640b284e50a6e3fdc26981011d32060c0a84007801a02d405880a7015a006c08980070052009c7378ff921f600c400c873f176e474429b877f1fee003c17d9109149a1c6c173810d068200aa007c0310162009c87d80b50036044c7fc8029003a001c84e810f1ee6003c7a540318052013a007c00d0036006429b8ff70b9a003a014c00d003a036405a80a70036503400a801105f612bc1b98eb91fea00b40a78ff12cd63fea00cc0190432034a003c00d005243d439f8843016202d400d8113014e02b45db91d10a6e1ddc3bf80211ff23fdc003910b05f64424526871b05ce0434b35802b913e580c7f88eb9007a0fac0a64007801a14dc7fb8e6d23a21ddc00d8843000e43d4056909d1ee617340a48c13231e49d45c68c53039e07cc81793da805302c405a801b022607247fc8027803a008687d8372803b0754006401b81ce003200cc5a30b3e2d6a00bceb91f3208dc7e940118022005c06d8114802f003479e801701c2305410f81d3030d005e08a800d002e3cf400280a3014e029401d80d700c2006429b91d10efe4ac400e801b001a368439f89bb149a0bdc0f8945d07e6008200ec00d014a4ac46d080a90146015c0898085003900864dd8005002a0dcc7699597000100761db945d026d006e4dd8005002a0dcc7bf401981ae006403080a5014626ec09a81550235006679e80a9087e37bc2364017801a3cf45db80170e221d843be877f1495005e884800c802b442c006401186660032007c0f12b2d003600783c7001e005c2ca80111376003402683731f2a1e4c851400d801e210c4dd8027002e00340c08011006206c400c86b100290066008815d023a047cb1880e4802b003c4219033002e00340c08027002a00c439191f2801b00440138015001e59e42ca8031108601fc00d8019009a06c44dd8e9b038207ec108804b279a1c343a492c11c2e303c0068551056252ac32f950a803300c43918027002a00440dd8017001a1aa43e3880b0c12003cb3c8595108626ec0d99033003a04cc00c91f3138a01cc1c58020802f005c35b8011027e003a00bc027002206c400a800f2cf200c431d83c1002e0032013c02701ea003a013c00f0062210c0148197001a1824015801b26e647d41e083d323fa3c84a0081fb0c5e22bc01390690112489408f402b801e210c0c08bd9001a065c008808b032a00c439189bb00fa40cc1b98fc90056092c06e402b801e210c04494c9023d00a6100800e804f07ec018800f00aa022c2cb8011108647d488183c128e604f40069195115e41a49028037005607d200ec133074900660078723018e166c8f986a90019005e32d90be802314ac007c00f2af6006400880270062005c072806703fe003200bc019066e004400e80bf002e009c11281ad016d009e01381ef0442003a013c6c1004d00760078005003a26ec1f881ef031a009e00c801700221cc4013866b1fd6039409483590e4a2b12013c019002e00440d6806d00660d6408840218042047a00fc0b1221d007600780050b320cbc4dd881121fa072c359871b27d6083200cc00f003a00644d480488033007400c8095001e001419789bb020a0fc406740198b8a004400e810b002e003404a9503006203ac35e801f0e4a003c002817103ea075c02184b304f20274081832f0032072c21c8e4c80431684044401f81ee0076a48800e802f003c4d48006802300446e282248023010400b843d001e0044032802100b6011c00e8071003e500401380bd01bd007e00e8071001e019402080470042016c00b843d000a007c04983cf1fc5007e105803103f600740438071001e00440328041008e1adc010801f00fe003400a8005035a126425092a303b256d40f5867303c21e5c014835b024e019c01f8323037a02049ed8118803b008402d800d0082005c21e800f0022019400a86b7035a54e40418ddb03f6082c24c83c100624a8c00e80aa808f1adc1048ae48043003c00285af001a010400881ad004207ec1058031008e07640f5867303c205041ad81270b3e224a023c6bd0082004400a86b7176a52ac48880470b3e1e2a023c04906b6057a010c041001e019435b8005051a4b740468021028e517401883eb07da0604b1381ee804323b4007401d8ce607b200bc021002e024446f809f041600c410481fb001e55ec35b801f00b601fc002800d078640ac339880f024e019c488854128de01e42cd8085015e033200bc011002a003c0d68017001a1af4023835b0f8e13a4407803125ea0072023c00d0d7a005c00786b70042007c0088015000a06b402183f102ad010e0d6817103ea29e402480f702e2075c0fa9063274e05e451f4029835a0d6c05b401780220584007800d00de005c023957503f6082c01881eb0785005e0078feb0e6a07bc08b8016804300440078005008200842d78029001e057c2cf898b105a244c889957b008d010635b800f1cd6023a010c011001e26a400a81ad0042008c07b859f06b6421403b402180420d6c02482d5001900860d687c90196223c0a0806a80232e1c007c00d00421af400880c5001e1c9400a81ad00d2010c026811d00f61d64a8180410241010e35e80c5002a05a4aec89bb025901064ce80308043003c3928011002a06b40108041013a02ec0b04041801e) (ReplayFast.packedGroup 5 0x5e0048011000e026400b91490001005600680090022007475c400b801a00240088eb9001600547f8801d829a042200ac00d0012004475c800b2126003e7fa812b0211002e87795c100523fc2001c00f0012004400280070c8608a400080151ffa19147fd868b000622dc0058098802b190c00a400f801a001c32182290002006c00784e521ea2884989877f003a443400f8ee31ffa0a741f7842b1b6e108c281811312aa3ae47f88ff51e6202e4aa3847d23821ec47a5885301c64ae47f9401f8c8602cc0c881ab035e069494186d71e963cc47b98fd31ffa03a406482950846076c23e8ff4803b003400790f511920034321800f003214cc9898a2121ea001c11480011ffa3fdc7fc83ef085636dc21184831d723fc47fa80350b96162445b8099248e077a00cc00707de1b5a007c643000e003c00ac4950dad003e006800f226e001c32182290002006caca8015033a124c2e08ded1ffa3fdc7f988e103223dcc14e864509023fc40128ffb08563ae200ac00d0c86003caca9137000e005487386d11e963fcc7fc855701f203fc38784d6802b005400780070c8608a4000801d0c8a00647fb8f3109d63fe200cc00d000e08a4000829d2b2a44dc00d855106f20ffc47081910352068c1dc80f90182006480a901b20123de42158481004a192a00cc0190391007679a901d09d6406200ac00d0c8600542a5800d000e006c89b86d7005637842a884970041005600680070c8608a4000801b002a003c89b801d0da200ac7fe8ff91fee19142e58ffb08463fd200ac00d002a152c00ec00d000e190c1148001003644dc0ce802b1ffa19142498ffb1bda108ca2a4015800e190c114800100365654007802b002a0074322801f202a406c2e98423201d007e2e685cf202e108c806401da032173480e4015801a44dc003801d1ffa00547be401d801a44dc003864304520004322801d0856108c32a801f00433fe4b298ff6803f003489b8007260e0de4169819103463f6c79381dd1d5d00760038ffb1ef600560d18378801f152c0064007801a001c004838100410026002801506e5001e00680b5014e006c00380111d72003c7fb8537095e3fd40168def1fe1001e006801d0036002484e8f730a9650347fb8007004604ea003c0070162006c00f8ff90b9a00ac2758f3121ce03bcaca80f8805700bc61e8feb16b5008e00680630a963fdc06c801b176e241c21994551fe2008c2698f1880130034053801b05f600247fc801f176e227c006801b003e14dc022400f816a029c00d8011095e3ae40958ff480130034884871b0e221c74003809705f601fc05a80a70036166c06a80090456))) (q (ReplayFast.packedGroup 3 0x262008c0190009003e6dc8eb128a9002e0068009000a000c58a8735001602849898b770cbe47bc5be400b801a006c004800316e2001401780d90a96425c5a94009801a5034002c00b0012003c7f895a90009003e005800900223ae4009801b029a00b40978ff71fea3fec02f848704360b9c9a5839e800b004475c80051fea04ac0a78ff71ff605ac6f78b4b2bed002e006800900223ae4007800d000e002c4218009002a3fc400e80010022004c0028003003636e422f845d08c2481c00b801f00422cf430a85b713d500862308ef31086004475c809b04be1fba00fcef31fa600e47cc401d801a452411181c306ed) (q (ReplayFast.packedGroup 2 0x1d2009c00d07020012000c00d0012000c00881fb0016001c114800100a2001400d8c53042a085c1c0801b19c60b047e98db92b264a0c5a582d31d620b3413f8ff51ffa170405c8f7304be3ef423e86bd2c7e3fe2008c1fb0016001c004822900020014001801b00223ff40bd800d0a664c4c87a800f0856) (ReplayFast.packedGroup 1 0x683331376009c17d800d0012000c008802f03f6002c00280070002004c06c854b1fee003c2858fd30582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39611 : (runProg 6 (evenMask 217) (s39611,get4 s39611 0) p39611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h84 h90 h94 h99 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39611 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z7743 u28 28),(R u1 Z4 1)⟩,⟨(R Z885 u26 26),Z4571,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨Z2505,Z6276,Z2505,Z2505⟩⟩,⟨⟨(R Z271 u38 38),Z3719,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5530,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,(R Z6568 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3876,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1361,(R Z5067 u84 84),Z1361,Z1361⟩,⟨(R u99 Z2232 99),Z5672,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z2941 57),(R Z7008 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z676,Z4227,Z676,Z676⟩,⟨(R (R Z1627 u28 28) u31 31),(R (R Z5188 u84 84) u117 117),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u62 Z2364 62),Z5830,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3207 126),(R Z7457 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7771 u31 31),(R u65 Z29 65)⟩,⟨Z943,Z4624,Z943,Z943⟩,⟨(R u99 Z1849 99),Z5446,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2561,Z6356,Z2561,Z2561⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z4981,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2057 102),Z5570,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2743 u61 61),Z6680,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u76 Z579 76),Z4063,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1393,(R Z5108 u84 84),Z1393,Z1393⟩,⟨(R Z2266 u12 12),(R Z5694 u117 117),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7140 u31 31) u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4340,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u94 94),(R Z5231 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2407 63),Z6008,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3323,(R Z7578 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,Z7813,(R u65 Z62 65)⟩,⟨(R Z996 u28 28),(R Z4679 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1893 u38 38),Z5476,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2612 u122 122),Z6445,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3789,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1200 56),Z5013,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2119 121),Z5610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6847 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z609,(R Z4108 u117 117),Z609,Z609⟩,⟨(R Z1472 u61 61),(R Z5131 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u76 Z2283 76),Z5768,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3048 121),(R Z7333 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z787,Z4404,Z787,Z787⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨(R Z2452 u127 127),Z6100,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3375,(R Z7647 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3653,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1077,(R Z4913 u84 84),Z1077,Z1077⟩,⟨(R u102 Z1963 102),(R Z5504 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2667 56),Z6516,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5034,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5632,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u56 Z2884 56),(R Z6937 u31 31),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z650,(R (R Z4173 u84 84) u117 117),Z650,Z650⟩,⟨(R u62 Z1520 62),(R (R Z5161 u84 84) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),(R Z5798 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3119 u122 122),(R Z7369 u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4455 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1755 102),Z5287,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2485,(R Z6196 u28 28),Z2485,Z2485⟩,⟨Z3427,(R Z7704 u31 31),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z7756 u28 28),(R u1 Z9 1)⟩,⟨(R u90 Z907 90),Z4584,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1832,Z5429,Z1832,Z1832⟩,⟨(R u57 Z2512 57),Z6296,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,Z3727,Z290,Z290⟩,⟨(R Z1124 u94 94),Z4959,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),Z5549,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6588 u31 31),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z517 u12 12),Z3880,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5089 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2242,(R Z5676 u117 117),Z2242,Z2242⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7058 u28 28) u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4239 u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5212,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2380 126),(R Z5843 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7463,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R Z7789 u31 31),(R u65 Z33 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z4632,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1853 99),(R Z5450 u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2576,(R Z6368 u31 31),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z3762,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z4985,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2069 102),Z5579,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u62 Z2777 62),Z6708,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4071,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),(R Z5113 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2271,(R Z5703 u117 117),Z2271,Z2271⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7204,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4356 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5238,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z6036,Z2423,Z2423⟩,⟨Z3333,(R Z7589 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7845,(R u65 Z68 65)⟩,⟨Z1044,(R Z4695 u117 117),Z1044,Z1044⟩,⟨(R u102 Z1899 102),Z5482,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2635,(R Z6460 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z342 7),Z3806,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5017 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z2836 63),Z6861,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z621,(R Z4123 u84 84),Z621,Z621⟩,⟨Z1487,(R Z5136 u84 84),Z1487,Z1487⟩,⟨(R u76 Z2287 76),Z5774,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3069 u127 127),Z7342,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z795 76),Z4416,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1734 u38 38),Z5271,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2458,(R Z6120 u74 74),Z2458,Z2458⟩,⟨Z3384,(R Z7657 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1081,(R (R Z4917 u84 84) u117 117),Z1081,Z1081⟩,⟨(R u102 Z1969 102),Z5513,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2672 56),Z6529,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5040,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,(R Z5639 u117 117),Z2193,Z2193⟩,⟨(R u56 Z2894 56),Z6965,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z654,(R Z4184 u84 84),Z654,Z654⟩,⟨Z1584,(R Z5167 u84 84),Z1584,Z1584⟩,⟨Z2336,Z5805,Z2336,Z2336⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4476,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨Z2489,Z6224,Z2489,Z2489⟩,⟨Z3443,Z7728,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R Z7761 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z4600,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,Z5435,Z1836,Z1836⟩,⟨(R u57 Z2521 57),(R Z6309 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z294,Z3735,Z294,Z294⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5559,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2723,(R Z6600 u31 31),Z2723,Z2723⟩⟩,⟨⟨(R u76 Z522 76),Z3884,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1374,(R Z5095 u84 84),Z1374,Z1374⟩,⟨Z2247,Z5682,Z2247,Z2247⟩,⟨(R u121 Z2957 121),(R Z7077 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,Z4316,Z705,Z705⟩,⟨Z1640,Z5217,Z1640,Z1640⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5855,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3306 126),(R Z7512 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R Z7794 u31 31),(R u1 Z37 1)⟩,⟨Z976,Z4644,Z976,Z976⟩,⟨Z1859,Z5466,Z1859,Z1859⟩,⟨Z2586,Z6405,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z330 71),Z3776,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z4993,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5590,Z2083,Z2083⟩,⟨(R u62 Z2790 62),(R Z6796 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4088,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R u90 Z1433 90),(R Z5119 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2275 76),Z5756,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7248 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4376,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5243 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z6052,Z2432,Z2432⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3618,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z4713 u117 117),Z1054,Z1054⟩,⟨(R u102 Z1952 102),Z5488,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u99 Z2649 99),Z6488,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u71 Z362 71),Z3826,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),Z5023,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2147,Z5620,Z2147,Z2147⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6891 u28 28) u74 74),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z632,(R Z4144 u84 84),Z632,Z632⟩,⟨(R Z1497 u94 94),(R Z5151 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2299,Z5781,Z2299,Z2299⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7358 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z799,Z4436,Z799,Z799⟩,⟨Z1741,Z5277,Z1741,Z1741⟩,⟨Z2467,(R Z6160 u74 74),Z2467,Z2467⟩,⟨Z3412,Z7678,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3692,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z4927,Z1088,Z1088⟩,⟨(R u102 Z1974 102),Z5519,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u56 Z2678 56),(R Z6548 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5049,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5648 u117 117),Z2212,Z2212⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6982 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z658,Z4200,Z658,Z658⟩,⟨Z1600,(R Z5173 u84 84),Z1600,Z1600⟩,⟨Z2345,Z5817,Z2345,Z2345⟩,⟨(R u62 Z3192 62),Z7442,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z851 65),Z4496,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1799 99),(R Z5299 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2497,Z6240,Z2497,Z2497⟩,⟨Z3451,(R (R Z7733 u28 28) u31 31),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R Z7765 u28 28),(R u65 Z21 65)⟩,⟨Z926,(R Z4608 u117 117),Z926,Z926⟩,⟨(R u99 Z1845 99),(R Z5439 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2542 121),Z6332,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3741,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z4973,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨Z2735,Z6660,Z2735,Z2735⟩⟩,⟨⟨Z535,(R Z4051 u84 84),Z535,Z535⟩,⟨Z1384,(R Z5100 u84 84),Z1384,Z1384⟩,⟨Z2254,Z5688,Z2254,Z2254⟩,⟨(R u121 Z2961 121),(R (R (R Z7128 u28 28) u31 31) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4323,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,Z5225,Z1651,Z1651⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5980,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3319,(R (R Z7522 u28 28) u31 31),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7808,(R u1 Z41 1)⟩,⟨Z986,(R Z4660 u117 117),Z986,Z986⟩,⟨Z1864,Z5471,Z1864,Z1864⟩,⟨(R Z2607 u122 122),(R Z6416 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z334,Z3783,Z334,Z334⟩,⟨Z1193,Z4997,Z1193,Z1193⟩,⟨(R u57 Z2099 57),(R Z5594 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2825,(R (R Z6839 u28 28) u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z597 76),Z4096,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1464,(R Z5125 u84 84),Z1464,Z1464⟩,⟨Z2279,Z5762,Z2279,Z2279⟩,⟨(R u57 Z3033 57),(R Z7264 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4392,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5251,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2448 u127 127),(R Z6068 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3357,(R Z7633 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1073 u117 117),(R Z4906 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u102 Z1959 102),(R Z5495 u117 117),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u99 Z2658 99),(R Z6497 u31 31),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5029,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z5626,Z2164,Z2164⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6922 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z644,(R Z4164 u84 84),Z644,Z644⟩,⟨(R u62 Z1509 62),(R Z5157 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2313,(R Z5792 u117 117),Z2313,Z2313⟩,⟨Z3114,(R Z7365 u31 31),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z803 76),Z4447,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1749 102),(R Z5281 u117 117),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2478 u64 64),Z6180,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3420,(R Z7693 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1100,(R Z4933 u117 117),Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z5525,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2682,(R Z6557 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z458,Z3868,Z458,Z458⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5063 u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u99 Z2223 99),Z5666,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z2936 57),(R Z6999 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z664,Z4219,Z664,Z664⟩,⟨(R Z1604 u127 127),(R (R Z5179 u84 84) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2351 62),Z5823,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3197 126),(R Z7450 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z859,Z4556,Z859,Z859⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5308 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2501,Z6252,Z2501,Z2501⟩,⟨Z3458,(R (R Z7738 u28 28) u31 31),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7744 u28 28),(R u1 Z5 1)⟩,⟨(R u90 Z895 90),(R Z4575 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1829,Z5424,Z1829,Z1829⟩,⟨Z2506,Z6281,Z2506,Z2506⟩⟩,⟨⟨Z287,Z3722,Z287,Z287⟩,⟨Z1108,Z4956,Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5543,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2695,(R Z6572 u31 31),Z2695,Z2695⟩⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5068 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u99 Z2233 99),Z5673,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z2945 57),Z7012,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,Z4228,Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5208,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2367 62),(R Z5833 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7458 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7786 u31 31),(R u65 Z30 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z4627,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1850 99),Z5447,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2563,Z6357,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z318 71),Z3758,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z4982,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2058 102),(R Z5573 u117 117),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2744 u61 61),Z6688,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u76 Z580 76),Z4064,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u90 Z1421 90),(R Z5109 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2268 u12 12),Z5696,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7143 u31 31) u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4343,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u94 94),Z5233,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u63 Z2413 63),Z6024,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3324,Z7582,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7833,(R u65 Z64 65)⟩,⟨Z1023,(R Z4680 u117 117),Z1023,Z1023⟩,⟨(R Z1894 u38 38),(R Z5477 u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2613,Z6448,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z3801,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1202 56),Z5014,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2121 121),Z5611,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u56 Z2831 56),(R Z6854 u31 31),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z615,Z4115,Z615,Z615⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5132 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2284 76),Z5769,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3058 121),(R Z7334 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z788,(R Z4407 u117 117),Z788,Z788⟩,⟨Z1720,Z5268,Z1720,Z1720⟩,⟨(R Z2453 u127 127),(R Z6104 u74 74),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3376,(R Z7649 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3658,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1078,(R Z4914 u84 84),Z1078,Z1078⟩,⟨(R u102 Z1965 102),Z5509,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2668,Z6524,Z2668,Z2668⟩⟩,⟨⟨Z387,Z3839,Z387,Z387⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5036,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5633,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u56 Z2885 56),Z6942,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z651,(R (R Z4175 u84 84) u117 117),Z651,Z651⟩,⟨Z1580,(R Z5163 u84 84),Z1580,Z1580⟩,⟨(R Z2321 u61 61),Z5800,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3120 u122 122),Z7385,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4456 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1756 102),(R Z5288 u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2486,(R Z6200 u31 31),Z2486,Z2486⟩,⟨Z3428,Z7719,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R Z7757 u28 28),(R u1 Z10 1)⟩,⟨(R u90 Z908 90),Z4592,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1833,Z5431,Z1833,Z1833⟩,⟨(R u57 Z2515 57),Z6300,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u102 Z291 102),Z3729,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1126 u94 94),Z4960,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z5552,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6592 u31 31),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z518 u12 12),Z3881,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1367 u31 31),(R Z5090 u84 84),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2243,Z5678,Z2243,Z2243⟩,⟨(R u121 Z2954 121),(R (R Z7059 u31 31) u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4240 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5214,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5845,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7464,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3545,(R Z7791 u31 31),(R (R u65 Z34 65) u67 67)⟩,⟨Z971,(R Z4635 u117 117),Z971,Z971⟩,⟨(R u99 Z1854 99),Z5452,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2581,Z6380,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z324 71),Z3763,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z4987 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2071 102),(R Z5582 u117 117),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 Z2781 62),(R Z6746 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z590 76),Z4083,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1427,(R Z5115 u84 84),Z1427,Z1427⟩,⟨(R u76 Z2272 76),Z5753,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4363,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),Z5239,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2428,Z6040,Z2428,Z2428⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7846,(R u65 Z71 65)⟩,⟨Z1046,(R Z4696 u117 117),Z1046,Z1046⟩,⟨(R u102 Z1902 102),Z5483,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u99 Z2642 99),Z6472,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z343 7),Z3808,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z5019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z5617,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2839 63),Z6874,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z628,(R Z4132 u84 84),Z628,Z628⟩,⟨Z1490,(R Z5148 u84 84),Z1490,Z1490⟩,⟨(R u76 Z2288 76),(R Z5775 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3071,(R (R Z7353 u28 28) u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z796 76),Z4423,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1735 u38 38),Z5272,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2459,(R Z6124 u74 74),Z2459,Z2459⟩,⟨Z3385,(R Z7659 u31 31),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z4919 u84 84),Z1082,Z1082⟩,⟨(R u102 Z1971 102),Z5514,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2673 56),Z6532,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5043 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z5641,Z2196,Z2196⟩,⟨(R u56 Z2897 56),(R Z6973 u31 31),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z655,Z4195,Z655,Z655⟩,⟨Z1585,(R (R Z5168 u84 84) u117 117),Z1585,Z1585⟩,⟨Z2339,(R Z5807 u117 117),Z2339,Z2339⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7418,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4484,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1793 99),(R Z5294 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2490,Z6228,Z2490,Z2490⟩,⟨Z3445,Z7729,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3515,(R Z7762 u28 28),(R u1 Z17 1)⟩,⟨Z917,Z4603,Z917,Z917⟩,⟨Z1837,Z5436,Z1837,Z1837⟩,⟨(R u57 Z2522 57),(R Z6312 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z4967,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5560,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2725,Z6616,Z2725,Z2725⟩⟩,⟨⟨(R u76 Z523 76),Z3885,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1375,(R Z5096 u84 84),Z1375,Z1375⟩,⟨Z2248,(R Z5683 u117 117),Z2248,Z2248⟩,⟨(R u121 Z2958 121),(R Z7079 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4319,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5218 u117 117),Z1641,Z1641⟩,⟨(R u126 Z2390 126),(R Z5858 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7513 u31 31),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7795 u31 31),(R u1 Z38 1)⟩,⟨Z977,Z4652,Z977,Z977⟩,⟨Z1860,Z5467,Z1860,Z1860⟩,⟨Z2598,Z6408,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z331 71),Z3778,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z4994,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5591,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6808 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z4091,(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5121 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2276,(R Z5757 u117 117),Z2276,Z2276⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7252 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z754,Z4384,Z754,Z754⟩,⟨(R u65 Z1694 65),Z5245,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z6056,Z2434,Z2434⟩,⟨Z3352,(R Z7595 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z1060,(R Z4715 u117 117),Z1060,Z1060⟩,⟨(R u102 Z1953 102),Z5489,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u99 Z2651 99),Z6492,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z363 71),Z3827,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5024,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2151,(R Z5621 u117 117),Z2151,Z2151⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6892 u31 31) u74 74),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z635,(R Z4156 u84 84),Z635,Z635⟩,⟨(R Z1498 u94 94),(R Z5152 u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2304,(R Z5784 u117 117),Z2304,Z2304⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7359 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z800,Z4439,Z800,Z800⟩,⟨(R u102 Z1743 102),Z5278,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2472,(R Z6168 u74 74),Z2472,Z2472⟩,⟨Z3413,(R (R Z7688 u28 28) u31 31),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,Z4929,Z1092,Z1092⟩,⟨(R u102 Z1975 102),Z5522,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2679 56),(R Z6549 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3863,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1316 90),(R Z5052 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u99 Z2217 99),Z5663,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z6992 u28 28) u31 31),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z659,Z4203,Z659,Z659⟩,⟨(R Z1601 u127 127),(R (R Z5174 u84 84) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2346,Z5818,Z2346,Z2346⟩,⟨(R u62 Z3193 62),(R (R Z7444 u28 28) u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4499 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1805 99),Z5301,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2498,Z6244,Z2498,Z2498⟩,⟨Z3452,(R (R Z7735 u28 28) u31 31),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R Z7766 u28 28),(R u65 Z22 65)⟩,⟨Z938,Z4615,Z938,Z938⟩,⟨(R u99 Z1846 99),Z5441,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2547 121),Z6340,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3742,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z4975 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2036 56),Z5566,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2738,Z6664,Z2738,Z2738⟩⟩,⟨⟨(R Z545 u67 67),(R Z4052 u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1389,(R Z5103 u84 84),Z1389,Z1389⟩,⟨Z2256,(R Z5689 u117 117),Z2256,Z2256⟩,⟨(R u121 Z2962 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4324,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,Z5227,Z1652,Z1652⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3320,(R Z7529 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7809,(R u1 Z42 1)⟩,⟨Z989,Z4667,Z989,Z989⟩,⟨Z1870,Z5473,Z1870,Z1870⟩,⟨(R Z2608 u122 122),Z6428,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3784,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1195 56),(R Z4998 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2112 121),Z5596,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u56 Z2826 56),(R Z6843 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4103,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5128 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2280,Z5763,Z2280,Z2280⟩,⟨(R u57 Z3034 57),(R Z7297 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4396,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5252,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2449,Z6080,Z2449,Z2449⟩,⟨Z3359,(R Z7634 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨(R Z1074 u117 117),(R Z4907 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u102 Z1960 102),Z5497,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u99 Z2659 99),(R Z6500 u31 31),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z367 71),Z3832,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),Z5030,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2183 u122 122),Z5627,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u56 Z2879 56),(R Z6923 u31 31),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z646,(R Z4168 u84 84),Z646,Z646⟩,⟨(R u62 Z1510 62),(R Z5158 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2316 u61 61),Z5794,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3115,(R Z7366 u31 31),Z3115,Z3115⟩⟩,⟨⟨Z808,Z4448,Z808,Z808⟩,⟨(R u102 Z1750 102),Z5283,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2480 u64 64),Z6184,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3422,(R Z7694 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z268,Z3712,Z268,Z268⟩,⟨Z1101,Z4935,Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z5526,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2683 56),(R Z6560 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3873,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5064 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u99 Z2224 99),Z5667,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u57 Z2937 57),(R Z7000 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z665,Z4220,Z665,Z665⟩,⟨(R Z1605 u127 127),(R Z5181 u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2354 62),(R Z5824 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3198 126),(R Z7451 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z864,Z4560,Z864,Z864⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5418,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2502,(R Z6256 u28 28),Z2502,Z2502⟩,⟨Z3469,(R (R Z7739 u28 28) u31 31),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R Z7745 u28 28),(R u1 Z6 1)⟩,⟨Z897,(R Z4576 u117 117),Z897,Z897⟩,⟨Z1830,Z5425,Z1830,Z1830⟩,⟨Z2507,Z6284,Z2507,Z2507⟩⟩,⟨⟨(R u102 Z288 102),Z3725,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5544,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2700,(R Z6580 u31 31),Z2700,Z2700⟩⟩,⟨⟨(R Z514 u12 12),Z3878,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5069 u84 84) u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u99 Z2235 99),Z5674,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z2946 57),Z7023,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z693,Z4235,Z693,Z693⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5209,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2370 u38 38),(R Z5839 u117 117),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7459 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7787 u31 31),(R u65 Z31 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z4628,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1851 99),Z5448,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2566,Z6360,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z4983,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z5575,Z2061,Z2061⟩,⟨Z2772,Z6701,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z581 76),Z4067,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5110 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2269,(R Z5698 u117 117),Z2269,Z2269⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7164 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4344,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u94 94),Z5235,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2415 63),Z6028,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3325,Z7587,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7834,(R u65 Z65 65)⟩,⟨Z1032,Z4687,Z1032,Z1032⟩,⟨(R Z1895 u38 38),Z5479,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2620,Z6452,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3803,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,Z5015,Z1203,Z1203⟩,⟨(R u121 Z2123 121),Z5612,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6858,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨Z1484,(R Z5133 u84 84),Z1484,Z1484⟩,⟨Z2285,(R Z5770 u117 117),Z2285,Z2285⟩,⟨(R u121 Z3059 121),Z7339,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4408 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,Z5269,Z1726,Z1726⟩,⟨Z2454,(R Z6108 u74 74),Z2454,Z2454⟩,⟨Z3380,(R Z7650 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3661,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1079,(R Z4915 u84 84),Z1079,Z1079⟩,⟨(R u102 Z1966 102),Z5511,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2670,Z6525,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z389 1),Z3840,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5037,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2189,(R Z5634 u117 117),Z2189,Z2189⟩,⟨(R u56 Z2888 56),Z6948,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z652,(R (R Z4176 u84 84) u117 117),Z652,Z652⟩,⟨Z1581,(R Z5165 u84 84),Z1581,Z1581⟩,⟨Z2332,Z5802,Z2332,Z2332⟩,⟨(R Z3121 u122 122),Z7396,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z828 1),Z4463,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1757 102),Z5290,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2487,Z6212,Z2487,Z2487⟩,⟨Z3430,Z7723,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R Z7759 u28 28),(R u1 Z12 1)⟩,⟨Z909,Z4595,Z909,Z909⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R u57 Z2516 57),Z6304,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3732,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1127 u94 94),Z4961,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5555 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6596 u31 31),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,⟨Z1372,(R Z5092 u84 84),Z1372,Z1372⟩,⟨Z2244,Z5680,Z2244,Z2244⟩,⟨(R u121 Z2955 121),(R (R Z7072 u28 28) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4247,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1637,Z5215,Z1637,Z1637⟩,⟨(R u126 Z2384 126),(R Z5848 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3302 126),Z7465,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7792 u31 31),Z35⟩,⟨Z973,(R Z4636 u117 117),Z973,Z973⟩,⟨Z1857,Z5464,Z1857,Z1857⟩,⟨Z2582,Z6392,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z325 71),Z3764,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z4989,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,Z5588,Z2074,Z2074⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6769 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4084,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1430 76),(R Z5117 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2273,Z5754,Z2273,Z2273⟩,⟨(R u57 Z3021 57),(R Z7238 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4364,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),Z5240,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2429,Z6044,Z2429,Z2429⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,Z7847,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z4703,Z1049,Z1049⟩,⟨(R Z1923 u117 117),(R Z5484 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u99 Z2645 99),Z6476,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z344 7),Z3809,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5021,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,Z5618,Z2136,Z2136⟩,⟨(R u63 Z2840 63),Z6876,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z629,(R Z4136 u84 84),Z629,Z629⟩,⟨(R Z1495 u94 94),(R Z5149 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2289,Z5777,Z2289,Z2289⟩,⟨(R Z3092 u64 64),(R Z7354 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z797 76),Z4431,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1738 u38 38),(R Z5273 u117 117),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2461,(R (R Z6136 u31 31) u74 74),Z2461,Z2461⟩,⟨Z3386,Z7674,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1084,Z4922,Z1084,Z1084⟩,⟨(R u102 Z1972 102),Z5515,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2675,(R (R Z6533 u28 28) u31 31),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5045,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,(R Z5643 u117 117),Z2208,Z2208⟩,⟨(R (R u56 Z2899 56) u64 64),Z6976,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z656,Z4196,Z656,Z656⟩,⟨Z1590,(R Z5170 u84 84),Z1590,Z1590⟩,⟨Z2342,Z5809,Z2342,Z2342⟩,⟨(R u62 Z3189 62),Z7433,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z847 65),Z4492,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1794 99),Z5296,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2491,Z6232,Z2491,Z2491⟩,⟨Z3446,Z7730,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z7763 u28 28),(R u1 Z18 1)⟩,⟨Z919,Z4604,Z919,Z919⟩,⟨Z1838,Z5437,Z1838,Z1838⟩,⟨(R u121 Z2535 121),(R Z6316 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3738,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z4971,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5561,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2726,Z6628,Z2726,Z2726⟩⟩,⟨⟨(R u76 Z526 76),Z3886,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1378,(R Z5097 u84 84),Z1378,Z1378⟩,⟨Z2250,Z5685,Z2250,Z2250⟩,⟨(R u121 Z2959 121),(R Z7084 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4320,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z5220,Z1642,Z1642⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5864 u117 117),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3317,Z7517,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7796 u31 31),(R u1 Z39 1)⟩,⟨Z980,Z4655,Z980,Z980⟩,⟨Z1861,Z5468,Z1861,Z1861⟩,⟨Z2599,(R Z6409 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z332 71),Z3780,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,Z4995,Z1187,Z1187⟩,⟨(R u57 Z2089 57),Z5592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z4092,(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨(R u76 Z1439 76),(R Z5122 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2277 76),Z5759,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7256 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z758,Z4388,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5248,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z6060,Z2438,Z2438⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z160,Z3620,Z160,Z160⟩,⟨Z1070,(R Z4716 u117 117),Z1070,Z1070⟩,⟨(R u102 Z1954 102),(R Z5490 u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u99 Z2655 99),(R Z6493 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z364 71),Z3828,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5025 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2157,Z5623,Z2157,Z2157⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6919,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z637,(R Z4160 u84 84),Z637,Z637⟩,⟨Z1499,(R (R Z5153 u84 84) u117 117),Z1499,Z1499⟩,⟨Z2308,Z5790,Z2308,Z2308⟩,⟨Z3104,(R Z7361 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u76 Z801 76),Z4440,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1744 102),Z5279,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2475 u64 64),Z6172,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3415,(R Z7689 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1098,Z4930,Z1098,Z1098⟩,⟨(R u102 Z1976 102),Z5523,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2680,(R Z6552 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z436 u74 74),Z3864,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5059 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u99 Z2220 99),Z5664,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z2933 57),(R Z6996 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z661,Z4208,Z661,Z661⟩,⟨(R Z1602 u127 127),(R Z5176 u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2347,(R Z5819 u117 117),Z2347,Z2347⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7448 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4500 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1808 99),(R Z5303 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2499,Z6245,Z2499,Z2499⟩,⟨Z3455,(R (R Z7736 u28 28) u31 31),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R Z7767 u28 28),(R u65 Z23 65)⟩,⟨Z940,Z4616,Z940,Z940⟩,⟨(R u99 Z1847 99),Z5444,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u121 Z2548 121),Z6348,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3752,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z4977,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),Z5567,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2740 u61 61),Z6672,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u76 Z577 76),Z4055,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,(R Z5105 u84 84),Z1390,Z1390⟩,⟨Z2259,Z5691,Z2259,Z2259⟩,⟨(R u121 Z2963 121),(R (R Z7133 u28 28) u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4332,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),Z5228,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2402,(R Z5992 u28 28),Z2402,Z2402⟩,⟨Z3321,Z7567,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7810,(R u1 Z44 1)⟩,⟨(R Z992 u28 28),Z4668,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1871,Z5474,Z1871,Z1871⟩,⟨(R Z2610 u122 122),Z6432,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3786,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,Z5000,Z1196,Z1196⟩,⟨(R u121 Z2115 121),Z5608,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6845 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z599,(R Z4105 u117 117),Z599,Z599⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5129 u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u76 Z2281 76),(R Z5764 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3046 121),(R Z7298 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4400,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2450 u127 127),Z6084,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3372,(R (R Z7643 u28 28) u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3637,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1075 u117 117),(R Z4909 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u102 Z1961 102),(R Z5499 u117 117),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2661,Z6504,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),Z5031,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5628 u117 117),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u56 Z2881 56),Z6926,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z647,(R Z4171 u84 84),Z647,Z647⟩,⟨(R u62 Z1515 62),(R Z5159 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2318 u61 61),Z5796,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3117,(R Z7367 u31 31),Z3117,Z3117⟩⟩,⟨⟨Z811,Z4451,Z811,Z811⟩,⟨Z1752,Z5285,Z1752,Z1752⟩,⟨Z2482,Z6188,Z2482,Z2482⟩,⟨Z3424,(R Z7695 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3713,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1102,Z4952,Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z5527,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2684 56),(R Z6564 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z462 u12 12),Z3874,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨(R u99 Z2226 99),(R Z5668 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z2939 57),(R Z7003 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z666,Z4223,Z666,Z666⟩,⟨Z1606,(R (R Z5183 u84 84) u117 117),Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z5826,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3201 126),(R Z7452 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z877,Z4564,Z877,Z877⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5419,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2503,(R Z6260 u31 31),Z2503,Z2503⟩,⟨Z3470,(R (R Z7740 u28 28) u31 31),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R Z7746 u28 28),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),Z4583,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,(R Z5427 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3726,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1121,Z4958,Z1121,Z1121⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5547 u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2706,(R Z6584 u31 31),Z2706,Z2706⟩⟩,⟨⟨(R Z515 u12 12),Z3879,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5071 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2238,Z5675,Z2238,Z2238⟩,⟨(R u57 Z2947 57),Z7027,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4236,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5210,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u126 Z2377 126),Z5841,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7460 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,(R Z7788 u31 31),(R u65 Z32 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z4631,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1852 99),Z5449,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2572,(R Z6364 u28 28),Z2572,Z2572⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z4984,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2067 102),(R Z5577 u117 117),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6705,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4068,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u90 Z1424 90),(R (R Z5111 u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2270,Z5700,Z2270,Z2270⟩,⟨Z3018,(R Z7192 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),(R Z4355 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5237,Z1659,Z1659⟩,⟨(R u63 Z2417 63),(R Z6032 u74 74),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3326,(R (R Z7588 u28 28) u31 31),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7844,(R u65 Z67 65)⟩,⟨Z1034,Z4688,Z1034,Z1034⟩,⟨Z1897,Z5481,Z1897,Z1897⟩,⟨(R Z2634 u35 35),(R Z6456 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z341 7),Z3805,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨(R u121 Z2125 121),(R Z5613 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6859,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z620,(R Z4121 u84 84),Z620,Z620⟩,⟨Z1485,(R (R Z5134 u84 84) u117 117),Z1485,Z1485⟩,⟨(R u76 Z2286 76),Z5772,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3060 121),Z7340,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z791 76),Z4415,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1732,Z5270,Z1732,Z1732⟩,⟨Z2455,(R Z6112 u74 74),Z2455,Z2455⟩,⟨Z3382,(R Z7655 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z194,Z3663,Z194,Z194⟩,⟨Z1080,(R Z4916 u84 84),Z1080,Z1080⟩,⟨(R u102 Z1968 102),Z5512,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2671 56),Z6528,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5038 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2190,Z5636,Z2190,Z2190⟩,⟨(R u56 Z2890 56),(R Z6961 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z653,(R Z4183 u84 84),Z653,Z653⟩,⟨Z1582,(R Z5166 u84 84),Z1582,Z1582⟩,⟨Z2334,(R Z5803 u117 117),Z2334,Z2334⟩,⟨(R Z3123 u122 122),Z7400,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),Z4464,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨Z2488,Z6216,Z2488,Z2488⟩,⟨Z3441,Z7724,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7760 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),Z4596,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1835,Z5434,Z1835,Z1835⟩,⟨(R u57 Z2518 57),Z6308,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u102 Z293 102),Z3733,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1128 u94 94),(R Z4962 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z5557,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6597 u31 31),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z520 76),Z3883,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1373,(R Z5094 u84 84),Z1373,Z1373⟩,⟨Z2245,Z5681,Z2245,Z2245⟩,⟨(R u121 Z2956 121),(R (R Z7073 u31 31) u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4248,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1638,Z5216,Z1638,Z1638⟩,⟨(R u126 Z2386 126),(R Z5853 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3303 126),(R Z7491 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,(R Z7793 u31 31),(R u1 Z36 1)⟩,⟨Z974,Z4643,Z974,Z974⟩,⟨Z1858,Z5465,Z1858,Z1858⟩,⟨Z2585,Z6404,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z326 71),Z3775,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z4992,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z5589,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6783 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4087,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5118 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2274,Z5755,Z2274,Z2274⟩,⟨(R u57 Z3022 57),(R Z7239 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4371,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5241,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2431,Z6048,Z2431,Z2431⟩,⟨Z3341,(R Z7593 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3617,Z7851,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z4704,Z1051,Z1051⟩,⟨(R u102 Z1951 102),Z5486,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u99 Z2647 99),Z6484,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5022,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2141,Z5619,Z2141,Z2141⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6879,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z631,(R Z4139 u84 84),Z631,Z631⟩,⟨(R Z1496 u94 94),(R Z5150 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2295,(R Z5779 u117 117),Z2295,Z2295⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7357 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z798,Z4435,Z798,Z798⟩,⟨(R u102 Z1739 102),Z5275,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2463,(R Z6148 u74 74),Z2463,Z2463⟩,⟨Z3388,Z7677,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1087,Z4925,Z1087,Z1087⟩,⟨(R u102 Z1973 102),(R Z5517 u117 117),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 Z2677 56),(R (R Z6536 u28 28) u31 31),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5047 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u35 35),Z5645,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6981,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z657,Z4199,Z657,Z657⟩,⟨Z1591,(R Z5172 u84 84),Z1591,Z1591⟩,⟨Z2344,(R Z5812 u117 117),Z2344,Z2344⟩,⟨(R u62 Z3191 62),(R Z7434 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z849 65),Z4495,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1796 99),Z5298,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2495,Z6236,Z2495,Z2495⟩,⟨Z3447,Z7732,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z7764 u28 28),(R u65 Z20 65)⟩,⟨Z922,(R Z4607 u117 117),Z922,Z922⟩,⟨(R Z1839 u35 35),Z5438,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u121 Z2541 121),Z6328,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3739,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z4972,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5562 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2729,Z6656,Z2729,Z2729⟩⟩,⟨⟨(R u76 Z529 76),Z3898,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1379,(R (R Z5098 u84 84) u117 117),Z1379,Z1379⟩,⟨Z2253,Z5687,Z2253,Z2253⟩,⟨(R u121 Z2960 121),(R (R Z7097 u28 28) u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4321,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,Z5223,Z1649,Z1649⟩,⟨(R u126 Z2393 126),(R Z5918 u31 31),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z7804,(R u1 Z40 1)⟩,⟨Z982,(R Z4659 u117 117),Z982,Z982⟩,⟨Z1863,(R Z5469 u117 117),Z1863,Z1863⟩,⟨Z2602,(R Z6412 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3782,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 Z1191 56),Z4996,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2095 57),Z5593,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6837,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4095,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1447,(R (R Z5123 u84 84) u117 117),Z1447,Z1447⟩,⟨(R u76 Z2278 76),Z5761,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3032 57),(R Z7263 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z774,Z4391,Z774,Z774⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5249,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2440,(R Z6064 u28 28),Z2440,Z2440⟩,⟨Z3355,Z7632,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3632,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1072 u117 117),(R Z4904 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z1957 102),Z5492,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u99 Z2656 99),(R Z6496 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z365 71),Z3829,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨Z2159,Z5625,Z2159,Z2159⟩,⟨(R (R Z2876 u120 120) u127 127),Z6920,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z641,(R Z4163 u84 84),Z641,Z641⟩,⟨(R u62 Z1504 62),(R Z5155 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,Z5791,Z2310,Z2310⟩,⟨Z3105,(R Z7364 u31 31),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z802 76),Z4443,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1746,Z5280,Z1746,Z1746⟩,⟨(R Z2477 u64 64),Z6176,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3417,(R Z7692 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1099,Z4931,Z1099,Z1099⟩,⟨Z1977,Z5524,Z1977,Z1977⟩,⟨Z2681,(R Z6556 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z447,Z3866,Z447,Z447⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5061 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2222,Z5665,Z2222,Z2222⟩,⟨(R u57 Z2935 57),(R Z6997 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z663,Z4216,Z663,Z663⟩,⟨(R Z1603 u127 127),(R Z5178 u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2348,Z5821,Z2348,Z2348⟩,⟨(R u126 Z3195 126),(R Z7449 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4508,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5305,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2500,Z6248,Z2500,Z2500⟩,⟨Z3456,(R (R Z7737 u28 28) u31 31),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7768 u28 28),(R u65 Z28 65)⟩,⟨Z941,Z4623,Z941,Z941⟩,⟨(R u99 Z1848 99),Z5445,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2560,Z6352,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z4979,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u38 38),(R Z5568 u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2741 u61 61),Z6676,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u76 Z578 76),Z4056,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1391,(R Z5107 u84 84),Z1391,Z1391⟩,⟨(R Z2264 u12 12),Z5693,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7136 u28 28) u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z733 71),Z4336,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u94 94),Z5229,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2404 63),(R Z5996 u31 31),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7812,(R u1 Z45 1)⟩,⟨(R Z994 u28 28),Z4675,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1885,Z5475,Z1885,Z1885⟩,⟨(R Z2611 u122 122),Z6440,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3787,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),Z5012,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),Z5609,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u56 Z2829 56),(R Z6846 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z605,(R Z4107 u117 117),Z605,Z605⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5130 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2282,Z5766,Z2282,Z2282⟩,⟨(R u121 Z3047 121),(R Z7322 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z785 76),Z4403,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),(R Z5254 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2451 u127 127),Z6088,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3373,(R Z7646 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3641,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,(R Z4911 u84 84),Z1076,Z1076⟩,⟨(R u102 Z1962 102),Z5501,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2666,Z6512,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),(R Z5032 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5630,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u56 Z2882 56),(R Z6936 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z649,(R Z4172 u84 84),Z649,Z649⟩,⟨(R u62 Z1516 62),(R Z5160 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2319 u61 61),Z5797,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3118 u122 122),(R Z7368 u31 31),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4453 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z5286,Z1754,Z1754⟩,⟨Z2484,Z6192,Z2484,Z2484⟩,⟨Z3425,(R Z7696 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3716,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,Z4953,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5528 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2685 56),(R Z6565 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3875,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1355,(R Z5066 u84 84),Z1355,Z1355⟩,⟨(R u99 Z2230 99),Z5670,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z2940 57),(R Z7007 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z669,Z4224,Z669,Z669⟩,⟨Z1620,(R Z5185 u84 84),Z1620,Z1620⟩,⟨(R u62 Z2360 62),(R Z5828 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3202 126),(R Z7456 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z880,Z4568,Z880,Z880⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5421,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2504,Z6272,Z2504,Z2504⟩,⟨Z3471,(R Z7742 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39611 ok39611)
