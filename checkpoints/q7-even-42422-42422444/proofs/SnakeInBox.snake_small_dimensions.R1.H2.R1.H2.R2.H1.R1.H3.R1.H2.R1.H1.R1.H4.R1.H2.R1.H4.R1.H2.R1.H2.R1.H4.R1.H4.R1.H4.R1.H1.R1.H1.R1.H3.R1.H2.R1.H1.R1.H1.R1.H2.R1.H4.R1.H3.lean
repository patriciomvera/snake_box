import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 9150404810258172526636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 8265123239698251857992) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025113761) (lf 720652912099065868) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702989) (lf 8412580087702768582708) (lf 3288702989) (lf 3288702989)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 1621361843598311496) (lf 6272613645666841002010) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 3557007381) (lf 109959619084299) (lf 3557007381) (lf 3557007381)) (node (lf 12550824083) (lf 9150485880549023481910) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1103489670912180246) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 936856480538820676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 102263037575196) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 117660227125306) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558297154224275530) (lf 5903633718300100444168) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 8043699245025388494892) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503794371) (lf 8412670172889455689804) (lf 15503794371) (lf 15503794371)) (node (lf 15504007363) (lf 1044912086343942156) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187979) (lf 918828887084204043) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 954862085505450036) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 9150612004428334268512) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973761226) (lf 747685504979615776) (lf 15973761226) (lf 15973761226))) (node (node (lf 100615985488019) (lf 15301640203) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 9150548930943806783542) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522516036) (lf 1103496268921569316) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1153058410315284712)) (node (node (lf 12819095707) (lf 954875276826345500) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 136351925076026) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832853205) (lf 7231862342004387381256) (lf 14832853205) (lf 14832853205)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 8412724198492798189612) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745221) (lf 1026932873683042380) (lf 57730333745221) (lf 57730333745221)) (node (lf 125909316706469) (lf 7231979442191768993812) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 12080021511) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1026919679543509044) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1103472077786349576) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972860937) (lf 837768490630152220) (lf 5972860937) (lf 5972860937)) (node (lf 9076653868811560468630) (lf 7527136375461634375738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856315822162) (lf 1103509463463952426) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 141303889002688)) (node (node (lf 4362346513) (lf 1008926169741606940) (lf 4362346513) (lf 4362346513)) (node (lf 141300197630113) (lf 7896161332227578953792) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364451407) (lf 8191237149027105013768) (lf 69825364451407) (lf 69825364451407)) (lf 3309873))) (node (node (node (lf 13490004101) (lf 3506547) (lf 13490004101) (lf 13490004101)) (node (lf 10994520702000933650442) (lf 100067638165556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 7010483406417541988374) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 1026922976333217803) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 837769594705231926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632368042000) (lf 134699570364428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1728691) (lf 882802289893998640) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 981884780365135900) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 7822338323837052616762) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 1103512764549021776) (lf 66526426882121) (lf 66526426882121)) (lf 3293449)) (node (node (lf 6644097059) (lf 136347898544156) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 125357211287616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708973726) (lf 7010429357724455305228) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3342667) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 8412553061706957799468) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 8412724213885960978504) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714698912) (lf 7453223273088327909388) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 774698310208405636) (lf 112155286536203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 109963242962996) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448843) (lf 14362329174) (lf 5436448843) (lf 5436448843)) (node (lf 136904835915977) (lf 7453223280784909303834) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 13690830859) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 8412634131997808754742) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430150867) (lf 1103472079396962336) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 1044942872669519940) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 963875879145439260) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 119859250413626) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765570287405265141786) (lf 675614716802023432) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 918828890439909420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430101699) (lf 8265105227498765598796) (lf 14430101699) (lf 14430101699)) (node (lf 1876069) (lf 8559964871516177481748) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769924) (lf 136354475212896) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130857051963562) (lf 7674701306558673305632) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117658348609682) (lf 16643981319) (lf 117658348609682) (lf 117658348609682)) (node (lf 11437512784544503578662) (lf 8412724203990356328502) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531272257522401300) (lf 1103475378334548006) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007261)) (node (node (lf 14966841503) (lf 1117004865827602460) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 8043681241621995257920) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 747672310840082440) (lf 14832804045) (lf 14832804045)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (node (lf 1908903) (lf 9150611975841031946284) (lf 1908903) (lf 1908903)) (node (lf 48933703852041) (lf 13691240524) (lf 48933703852041) (lf 48933703852041)) (node (lf 1099004218327990436) (lf 882786896731209748) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9731940489) (lf 98965375664180) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 1116991672091082804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695947) (lf 1103489669972656136) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 1044925280483475492) (lf 811059) (lf 811059))) (node (node (lf 1261056276323008520) (lf 954862082686615580) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 2039991) (lf 8265006138411358617658) (lf 2039991) (lf 2039991)) (node (lf 14430134423) (lf 1103509463866605616) (lf 14430134423) (lf 14430134423)) (lf 3293443)) (node (node (lf 123708011454623) (lf 119855223881756) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644342851) (lf 954868682575216704) (lf 6644342851) (lf 6644342851)) (node (lf 105785658228184424664186910) (lf 8191291192222633558024) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3424565))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 7822257255745224917044) (lf 12550774955) (lf 12550774955)) (node (lf 50032947060803) (lf 9150611997831264501844) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577847527) (lf 738672808166719510) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 1116994970222804999) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 7896071254737473241142) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 1103472078591655956) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 999895880608448560) (lf 2007253) (lf 2007253))) (node (node (lf 981886983952621706) (lf 1116992771199516700) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 855787295844155546) (lf 8412634134196832010298) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769429) (lf 1103509466953613406) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 15235063971) (lf 8043591158634331406380) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904130) (lf 136352327729216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 666609716570521612) (lf 1843297) (lf 1843297)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 8265006130714777223212) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 125357748158536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430625952) (lf 792710506137124876) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 918828891447050372) (lf 119852807454731) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511117) (lf 112162266251316) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996941) (lf 9150593986731289870426) (lf 5167996941) (lf 5167996941)) (node (lf 16712016101) (lf 909811793030365210) (lf 16712016101) (lf 16712016101))) (node (node (lf 116558232961156) (lf 116556688949259) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685058227) (lf 7896161326730020814902) (lf 12685058227) (lf 12685058227)) (node (lf 14698602707) (lf 1103496268653133856) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 999913472794493008) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 12885426204) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 123157785346106) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 693629115311538184) (lf 122610245066907) (lf 122610245066907)) (lf 3195163))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 116559775957036) (lf 12282290339) (lf 12282290339)) (node (lf 126457663258818) (lf 119860458373196) (lf 126457663258818) (lf 126457663258818)) (node (lf 6778806309) (lf 7010483405318030360596) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695903) (lf 94566456066059) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 136354743648356) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1957999) (lf 882793493800976416) (lf 1957999) (lf 1957999))) (node (node (lf 2214780949) (lf 810742494416699420) (lf 2214780949) (lf 2214780949)) (node (lf 12282388647) (lf 125356540198966) (lf 12282388647) (lf 12282388647)) (node (lf 1098999269653364932) (lf 1103492970520854566) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69826975096895)) (node (node (lf 35736342749213) (lf 1026937269984591900) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 7822338327135587500096) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 792708307113869320) (lf 69825498701915) (lf 69825498701915)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450121) (lf 11543756844) (lf 1450121) (lf 1450121)) (node (lf 14027399365) (lf 117661971955796) (lf 14027399365) (lf 14027399365)) (node (lf 61029808365607) (lf 999880487445659668) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10805715081) (lf 981884780365135883) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 7822257256844736544822) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040845519) (lf 1103509461182251016) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 882796792335859750) (lf 2007267) (lf 2007267))) (node (node (lf 32437539397651) (lf 1035926877187244060) (lf 32437539397651) (lf 32437539397651)) (node (lf 136352328237236) (lf 9150449853951027707962) (lf 136352328237236) (lf 136352328237236)) (node (lf 1108007568553951382) (lf 1103496271069052996) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457285)) (node (node (lf 1008911880453079184) (lf 1117015860944044060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 8412697187890150195264) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 1071931485487562760) (lf 123710025195727) (lf 123710025195727)) (lf 3359031))) (node (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 102266661453876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500821782538) (lf 14228111444) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9076870068535266394278) (lf 792716003695263766) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 102263910547514) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8486367065097252634678) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322191048) (lf 1103489670777962516) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 8560172060188781084734) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 918836583665713180) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 7896161328929044070458) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 630578720528236552) (lf 8120901717) (lf 8120901717)) (lf 3211535)) (node (node (lf 12013887651) (lf 6863008545114027376684) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332287299617) (lf 675616915825278988) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 7822320301741961707564) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 13422805064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 8781559983183671934988) (lf 1876195) (lf 1876195))) (node (node (lf 385035) (lf 229387) (lf 385035) (lf 385035)) (node (lf 846773498580123788) (lf 8265096207105371308084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082885) (lf 136354072559706) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878283) (lf 738678305724858400) (lf 16040878283) (lf 16040878283))) (node (node (lf 1237015) (lf 119855223881739) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 9150539923744552026166) (lf 12685058197) (lf 12685058197)) (node (lf 14698569875) (lf 1103473179177041956) (lf 14698569875) (lf 14698569875)) (node (lf 206716307046488) (lf 1071984262045827160) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805829783) (lf 1008916274136809500) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 9150611983537613340730) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867162) (lf 720650713075810312) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 8412679162496524402732) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 747678907909849108) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 954862082686615563) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 16644030584) (lf 7449747535) (lf 7449747535)) (node (lf 1648386740299874350) (lf 8560226086891635212320) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5972959255) (lf 1008900880973791260) (lf 5972959255) (lf 5972959255)) (node (lf 16577454263) (lf 136351656640566) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653250196) (lf 1103509463195516966) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884563509310)) (node (node (lf 4362346525) (lf 116556688949276) (lf 4362346525) (lf 4362346525)) (node (lf 17248559295) (lf 8412634137495366893632) (lf 17248559295) (lf 17248559295)) (node (lf 69825498701903) (lf 8560145008904202862600) (lf 69825498701903) (lf 69825498701903)) (lf 3260715))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 7822239241346715402292) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027399305) (lf 119860995244116) (lf 14027399305) (lf 14027399305)) (node (lf 15638257891) (lf 7453178242589612261398) (lf 15638257891) (lf 15638257891))) (node (node (lf 14027071633) (lf 918836583665713159) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 8412553067204515938358) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 8560145027595900534826) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 837769590141796380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8412616119798322495546) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401685) (lf 1103509465611436106) (lf 5973401685) (lf 5973401685)) (lf 3178761)) (node (node (lf 2885984291) (lf 15435874332) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 6051198665889813790732) (lf 122610245099727) (lf 122610245099727)) (lf 3522871))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 9150566962934502342742) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 882787996242837526) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 1116998268757737479) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 8043681236124437119030) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 1103509461987557396) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800663) (lf 8560226103384309628990) (lf 8523800663) (lf 8523800663))) (node (node (lf 1279039888305635348) (lf 1008908577555300380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 116560715481146) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 7010429355525432049672) (lf 8120901705) (lf 8120901705)) (lf 3326223)) (node (node (lf 55528894275619) (lf 8043600165833586163756) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 7453178237092054122508) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 819749698637578284) (lf 11611185315) (lf 11611185315)) (node (lf 125908377215173) (lf 8412697192288196706376) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 8191075021639542636556) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020201997) (lf 105565196386356) (lf 3020201997) (lf 3020201997)) (node (lf 8043708269824413548682) (lf 1026938371241181270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 7010483408616565243930) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5704491029) (lf 981896874993221643) (lf 5704491029) (lf 5704491029)) (node (lf 6863008549520194945170) (lf 900819989488533558) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933443) (lf 1103496267982045206) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 8191291225207982391364) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 900825483422728220) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 9150548933142830039098) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275482) (lf 6051207670890045292552) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 8265060173910305767468) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101705) (lf 116561923440716) (lf 14430101705) (lf 14430101705)) (node (lf 15504007331) (lf 5903633724897170210836) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 918828891312324652) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 8043744285419708792884) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 1026943868799320160) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973761194) (lf 8191102054232423186464) (lf 15973761194) (lf 15973761194))) (node (node (lf 118209782145171) (lf 15301959780) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 963870384271835190) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 134701180977188) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2105589)) (node (node (lf 14966579355) (lf 981896874993221660) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 12483280954) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832853197) (lf 738665111585325064) (lf 14832853197) (lf 14832853197)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 123156845821996) (lf 15637733541) (lf 15637733541)) (node (lf 48933166948361) (lf 126457528238156) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474179749) (lf 855765298966937620) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 12080021515) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (node (lf 1712335) (lf 1103473177297993736) (lf 1712335) (lf 1712335)) (node (lf 131407076245678) (lf 855774095059959844) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5972959241) (lf 864790088797028380) (lf 5972959241) (lf 5972959241)) (node (lf 12953510069) (lf 7822284280641524072506) (lf 12953510069) (lf 12953510069)) (node (lf 103367511432038939215151126) (lf 1103489672657010736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075)) (node (node (lf 6509830161) (lf 1026940568519524380) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595480224) (lf 8043735284817523802176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825364451359) (lf 8560172030501967134728) (lf 69825364451359) (lf 69825364451359)) (lf 3326257))) (node (node (node (lf 13490069641) (lf 3539315) (lf 13490069641) (lf 13490069641)) (node (lf 11745468587) (lf 819754096684089396) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 9150593983432754987092) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911075) (lf 720658409657204758) (lf 16040911075) (lf 16040911075))) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1103509461450686476) (lf 114912858317001) (lf 114912858317001)) (node (lf 1108019663920054450) (lf 909823887658270768) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073868947) (lf 1008906378532012060) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 7896125300132025040954) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 134705073340504) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 11208532131) (lf 7527082324569524437036) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 1026926276613275712) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 7231790286609372577804) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 123158724870216) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564941984) (lf 738667310608580620) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 918813498284261508) (lf 112159514787868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059301) (lf 7896125296833490157620) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1117010363788755030) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 7453250302382673575962) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 112158642372619) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856916) (lf 112162400469046) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698586323) (lf 1103473178908606496) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 1071964470836396100) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 981890277923356700) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 9150566947541339553850) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350171) (lf 8559964864919107715080) (lf 122610379350171) (lf 122610379350171)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 7896161321232462676012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503909059) (lf 117661435084876) (lf 15503909059) (lf 15503909059)) (node (lf 7047258211) (lf 7010456383720266088468) (lf 7047258211) (lf 7047258211))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 963869284760207412) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 15033417824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 827469) (lf 855771896036704288) (lf 827469) (lf 827469))) (node (node (lf 117659959222418) (lf 16643981323) (lf 117659959222418) (lf 117659959222418)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330785989) (lf 1103478676869480486) (lf 121510330785989) (lf 121510330785989)) (lf 2007229)) (node (node (lf 8191210140627843104918) (lf 112158642372636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 7010555456314998652936) (lf 1826911) (lf 1826911)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 1026915281496997932) (lf 1450149) (lf 1450149)) (node (lf 57729796874249) (lf 1117004866230616140) (lf 57729796874249) (lf 57729796874249)) (node (lf 1099005867796758692) (lf 7674755343157132083220) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10805715085) (lf 837769590141796363) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 7084387493895012302902) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1103492968507588616) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 855775194571587622) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 981883680853491740) (lf 1269787) (lf 1269787)) (node (lf 1581237) (lf 8412580091001303466042) (lf 1581237) (lf 1581237)) (node (lf 16577716439) (lf 1103496270666399806) (lf 16577716439) (lf 16577716439)) (lf 3318163)) (node (node (lf 105563922088080) (lf 1026943867054456860) (lf 105563922088080) (lf 105563922088080)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 105785658228184424395685918) (lf 8560226073697495678984) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473717))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 8043618184630142189620) (lf 11745452195) (lf 11745452195)) (node (lf 50033081278531) (lf 1026937271729553492) (lf 50033081278531) (lf 50033081278531)) (node (lf 135805726941351) (lf 747680007421476886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403094675) (lf 1116994970222805003) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 8043645207327418089526) (lf 3557187603) (lf 3557187603)) (node (lf 114912724066449) (lf 1103473178103300116) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007221) (lf 1044931877553242160) (lf 2007221) (lf 2007221))) (node (node (lf 981886983751221386) (lf 100064014286876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 846779546229620890) (lf 112162668904506) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288981) (lf 1103512766159634536) (lf 6510288981) (lf 6510288981)) (lf 3293453)) (node (node (lf 11476983971) (lf 8412526040109193527340) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 12885934144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (lf 3326271)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 105564659515436) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 9150611991234194735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 855760900920426508) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 123151744991239) (lf 139275) (lf 139275)) (node (lf 103915460010125) (lf 9150503893848021368884) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 125358956118106) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 936833390794637338) (lf 15638241481) (lf 15638241481))) (node (node (lf 116560313360530) (lf 117656200593419) (lf 116560313360530) (lf 116560313360530)) (node (lf 12148170917) (lf 8043735279319965663286) (lf 12148170917) (lf 12148170917)) (node (lf 14430134467) (lf 134700912541728) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 1044949469739286608) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375596055) (lf 1116998268757737500) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 9150593969139103825978) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 6051252706886319079432) (lf 122610245001371) (lf 122610245001371)) (lf 3244315))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 9150539918246993887276) (lf 15503515811) (lf 15503515811)) (node (lf 126458200129730) (lf 981896877409255500) (lf 126458200129730) (lf 126458200129730)) (node (lf 55531981545509) (lf 720657310145576980) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 819754091852234763) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 9150566944242804670516) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 15301853284) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 909815091565248544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675913) (lf 918828887084204060) (lf 1543675913) (lf 1543675913)) (node (lf 12282388631) (lf 1026920779055136822) (lf 12282388631) (lf 12282388631)) (node (lf 1098999269653364884) (lf 1103496269055787046) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826438225983)) (node (node (lf 4362346527) (lf 1035944469373550620) (lf 4362346527) (lf 4362346527)) (node (lf 175926222913568) (lf 7896125303430559924288) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034719) (lf 8781442887394336833544) (lf 53332690034719) (lf 53332690034719)) (lf 3162411))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 1908913) (lf 6863008549512073887796) (lf 1908913) (lf 1908913)) (node (lf 15638012101) (lf 9150548947436481200212) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 1044916484390453268) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456905) (lf 1026920777309929483) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 7896044233139708969014) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 936839987864404006) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 12080021532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 864793391492759610) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 134703328460868) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 1008911880453079184) (lf 123153758814236) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 119859653066816) (lf 1663171) (lf 1663171)) (node (lf 123710025195679) (lf 5534689831825006821388) (lf 123710025195679) (lf 123710025195679)) (lf 3408183))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 12175256455500754599946) (lf 1117009264277127252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 855766398478565398) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 918839886428602432) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 105565330604086) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1103496267847827476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 8560199081786545356862) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 954865381221548060) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769417) (lf 5534689829625983565832) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 7896161336625625464904) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457315920) (lf 6051225687487578062860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1117002667207360584) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 936825694213242892) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 810742494416699403) (lf 647199) (lf 647199)) (node (lf 846771849111306380) (lf 8412670159695316156468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301387) (lf 14630764634) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 8191093047033168429088) (lf 16040878251) (lf 16040878251))) (node (node (lf 3691241495) (lf 15033171979) (lf 3691241495) (lf 3691241495)) (node (lf 12148056213) (lf 954863185017077814) (lf 12148056213) (lf 12148056213)) (node (lf 8043744303020015894674) (lf 1103475378200330276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018103)) (node (node (lf 12819112095) (lf 1026930672914726940) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 1026922978078392378) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253801626) (lf 8191075019440519381000) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391773))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 127005875298467) (lf 117659287601196) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 1008918475173527628) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 7453250299084138692628) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473613) (lf 963869282075574283) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9150593965840568942644) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1103458883646619656) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 999887084515426336) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5972877321) (lf 11543085084) (lf 5972877321) (lf 5972877321)) (node (lf 12282290327) (lf 12214845494) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 1103512761730449446) (lf 1761367) (lf 1761367)) (lf 1720444884026638398)) (node (node (lf 6509830173) (lf 1026938369496236060) (lf 6509830173) (lf 6509830173)) (node (lf 106115557105825) (lf 8486421113790339317824) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825498701855) (lf 8781505937789120135176) (lf 69825498701855) (lf 69825498701855)) (lf 3178801))) (node (node (node (lf 4899020805) (lf 3359091) (lf 4899020805) (lf 4899020805)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 9150566961834990714964) (lf 15638012041) (lf 15638012041)) (node (lf 135805726957799) (lf 693636811892932630) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 918836583665713163) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 8486340043499488362550) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 1103475376589717516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 855780692129726512) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 864791188308672540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 109963645616186) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348809) (lf 134704133767248) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 6644080675) (lf 126452293746716) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 6124985642184786214924) (lf 122610245099679) (lf 122610245099679)) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251173) (lf 7822284277342989189172) (lf 3020251173) (lf 3020251173)) (node (lf 13758980291) (lf 8412724221582542372950) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 936831191771381782) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 1103512760522489876) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 999903577189843006) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305635340) (lf 1026922976333217820) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864795044787683500) (lf 9150539925943575281722) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1794139) (lf 666607517547266056) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 55528894341157) (lf 8264961094718503436332) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8265105225299742343240) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 693631314334793740) (lf 123710025212113) (lf 123710025212113)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 7084387488397454164012) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 119860189937736) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 6272631652368769122316) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 9150449850652492824628) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 126458199326806) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 7453205266386399789082) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3556941829) (lf 1026932871938015243) (lf 3556941829) (lf 3556941829)) (node (lf 1482805) (lf 7822338321638029361206) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 134700241453078) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 8560226106682844512324) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846487) (lf 918839882200645660) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 963872583295090746) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 6493929528659879837704) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326231))) (node (node (node (lf 873787397950750852) (lf 3359067) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10846928735012479320070) (lf 112161729380396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843529) (lf 9150539935839179931724) (lf 15503843529) (lf 15503843529)) (node (lf 1859779) (lf 7010438369321756573716) (lf 1859779) (lf 1859779))) (node (node (lf 1433745) (lf 963864884028997643) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 8265105214304626065460) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 126458870415456) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973564586) (lf 792721501253402656) (lf 15973564586) (lf 15973564586))) (node (node (lf 118209782210711) (lf 125352782102539) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 119858981978166) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544182333624451366932) (lf 1103509463061299236) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2105565)) (node (node (lf 12819095703) (lf 1026932871938015260) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 1116994970625966138) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305045) (lf 7231871349203642138632) (lf 15101305045) (lf 15101305045)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 1450151) (lf 9150593961442522431532) (lf 1450151) (lf 1450151)) (node (lf 57729259970569) (lf 1035940072937799756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099005867797004484) (lf 8191210134026410508308) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 5436088337) (lf 12080734260) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1103478674856214536) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 8560145024297365651492) (lf 974931) (lf 974931))) (node (node (lf 1261056276323024916) (lf 900818886352863260) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1499317) (lf 7896071256936496496698) (lf 1499317) (lf 1499317)) (node (lf 12618104419557713788950) (lf 1103496269726875696) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195139)) (node (node (lf 6510092321) (lf 14630469660) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 909801897425715208) (lf 69825364418639) (lf 69825364418639)) (lf 3375413))) (node (node (node (lf 109960827576452) (lf 3252619) (lf 109960827576452) (lf 109960827576452)) (node (lf 102815948431523) (lf 7084387492795500675124) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044949476249731208) (lf 1008922873220038740) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407143526567) (lf 8560009908611962896406) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 12482723851) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 1103464382010146836) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040053) (lf 8560199074089963962416) (lf 2040053) (lf 2040053))) (node (node (lf 837756402512576650) (lf 1026920777309929500) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844221098) (lf 8043699252721969889338) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120901719) (lf 134705744511064) (lf 8120901719) (lf 8120901719)) (lf 3178765)) (node (node (lf 11476967587) (lf 7822230229749414133804) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 126456722931776) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926440472734) (lf 7453151215494289850380) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 837764097147093036) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 8781388846397831544844) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7527046280383705464964) (lf 116553869918215) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8043699249423435006004) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996997) (lf 8412724223781565628506) (lf 5167996997) (lf 5167996997)) (node (lf 15638257865) (lf 792718202718519322) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283269) (lf 14227767303) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 9150503894947532996662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 1103478676466827296) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 936859779073704010) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112411) (lf 1008911876090232860) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 981886981804605498) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733373595) (lf 6272586614173472079880) (lf 121510733373595) (lf 121510733373595)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909071) (lf 9150548943038434689100) (lf 15503909071) (lf 15503909071)) (node (lf 57731139264549) (lf 7453178241490100633620) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1695883) (lf 11543085063) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 8265123228703135580212) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769868) (lf 1117015861346893920) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 827437) (lf 8191210140623480274976) (lf 827437) (lf 827437))) (node (node (lf 117659959279767) (lf 16644137080) (lf 117659959279767) (lf 117659959279767)) (node (lf 11437512780695877238806) (lf 9150593966940080570422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 1103486373450989606) (lf 117112149942421) (lf 117112149942421)) (lf 1810621)) (node (node (lf 1318945) (lf 981901273039798300) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 7231916385199915925512) (lf 53332690034775) (lf 53332690034775)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 126455380754476) (lf 1351817) (lf 1351817)) (node (lf 57730333745161) (lf 8265105231896812109908) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 909808494495481876) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 918834384642424843) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 7379535399074901999670) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827023) (lf 1103496267042521096) (lf 1827023) (lf 1827023)) (node (lf 1666396739890462770) (lf 8560145025396877279270) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 32437673631771) (lf 1008905279020367900) (lf 32437673631771) (lf 32437673631771)) (node (lf 2039989) (lf 8486367067296275890234) (lf 2039989) (lf 2039989)) (node (lf 14967038103) (lf 134702925807678) (lf 14967038103) (lf 14967038103)) (lf 3350935)) (node (node (lf 123156108132496) (lf 1035951066443415580) (lf 123156108132496) (lf 123156108132496)) (node (lf 13624713411) (lf 9150548936441364922432) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 999873890375893000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506485))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 8264979113515059462196) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 126458065109076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 8560036930209727168534) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 102263037575175) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8265006136212335362102) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1103478675661520916) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 1071953475720118320) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 864793387331960860) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 9150503897146556252218) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 5460866824533992112136) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1116998269160849472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 8559955859918876213260) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 126457259802696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 8560145011103226118156) (lf 6913040483) (lf 6913040483))) (node (node (lf 139271) (lf 125351036682251) (lf 139271) (lf 139271)) (node (lf 846773498580123812) (lf 918833288486420532) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448781) (lf 1026940570264436826) (lf 5436448781) (lf 5436448781)) (node (lf 16712016073) (lf 999883785980543002) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087049461892) (lf 1026940568519524363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170901) (lf 8265096208204882935862) (lf 12148170901) (lf 12148170901)) (node (lf 14430134419) (lf 1103503965234642976) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 1071971067906162768) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375858207) (lf 105561572507676) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 1008908579568877626) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 6125039683181291503624) (lf 120410684874907) (lf 120410684874907)) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 954857687458938924) (lf 12282355879) (lf 12282355879)) (node (lf 126458200178888) (lf 8412724216084984234060) (lf 126458200178888) (lf 126458200178888)) (node (lf 7047258181) (lf 8560009907512451268628) (lf 7047258181) (lf 7047258181))) (node (node (lf 927837191354318986) (lf 837768490630152203) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702699) (lf 981883683269722164) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 8560199065293870940192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5972877333) (lf 954857684640038940) (lf 5972877333) (lf 5972877333)) (node (lf 12819292327) (lf 126456051843126) (lf 12819292327) (lf 12819292327)) (node (lf 1098995421161226388) (lf 134701315194918) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884563640414)) (node (node (lf 53330676293663) (lf 14227767324) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575613) (lf 8043699256020504772672) (lf 12953575613) (lf 12953575613)) (node (lf 53332690001999) (lf 7231979435594699227144) (lf 53332690001999) (lf 53332690001999)) (lf 3195179))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 7084369478396991160372) (lf 15637815433) (lf 15637815433)) (node (lf 13490495625) (lf 963886876946251860) (lf 13490495625) (lf 13490495625)) (node (lf 13208400238713586335782) (lf 1071938082557329428) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14026940553) (lf 12214255623) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381430800) (lf 8043618185729653817398) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750395977) (lf 1103463281961631756) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 1071947978161979430) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 1116991671687872540) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 8043681238323460374586) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 1103509465208782916) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 123158188531856) (lf 15301640220) (lf 123158188531856) (lf 123158188531856)) (node (lf 1728707) (lf 9150566950839874437184) (lf 1728707) (lf 1728707)) (node (lf 123710025162959) (lf 5682263784414951669772) (lf 123710025162959) (lf 123710025162959)) (lf 3424567))) (node (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 837768495193604148) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 8412697199984778100822) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 8191210135125922136086) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 12885426187) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 9150449851752004452406) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 134700107235348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 936853182003937342) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 963872580610506780) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 8265096210403906191418) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 5682263782215928414216) (lf 6510288969) (lf 6510288969)) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 7822239236948668891180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 8265096218100487585864) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457315872) (lf 6272586616372495335436) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 109962706092076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181635) (lf 7896161338824648720460) (lf 13893181635) (lf 13893181635)) (node (lf 15369789603) (lf 8781587004781436207116) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 819749693805658123) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 8486457135990288580660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 1117012562812010586) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040681643) (lf 7231871362397781671968) (lf 16040681643) (lf 16040681643))) (node (node (lf 5838921751) (lf 1117015862219309152) (lf 5838921751) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 8412679167994082541622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (lf 16712130793)) (node (node (lf 14966595743) (lf 13422362652) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 126456320278586) (lf 105015911309471) (lf 105015911309471)) (node (lf 990912328639266970) (lf 8560009900915381501960) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 8412697176895033917484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 125358016593996) (lf 57729796874309) (lf 57729796874309)) (node (lf 13134550210374361710628) (lf 765693306419363860) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957261) (lf 981883680853491723) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1008905281033994292) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 1103463281693196296) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538181550126) (lf 1044923081460219936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214764553) (lf 94566456066076) (lf 2214764553) (lf 2214764553)) (node (lf 16577388695) (lf 1116992771602710582) (lf 16577388695) (lf 16577388695)) (node (lf 52232775720983) (lf 1103478677137915946) (lf 52232775720983) (lf 52232775720983)) (lf 17249018081)) (node (node (lf 35736342732817) (lf 14362001436) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953460897) (lf 112163071557696) (lf 12953460897) (lf 12953460897)) (node (lf 52232909938767) (lf 7674728314962298044424) (lf 52232909938767) (lf 52232909938767)) (lf 3211569))) (node (node (node (lf 4899086345) (lf 3391859) (lf 4899086345) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 8264961099116549947444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035269) (lf 981901275455766612) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 6051252714582900473878) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638256168252833928) (lf 954865381221548043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 102266795671606) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 1103478675124649996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 8560145030894435418160) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 918834384642424860) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 9150485882748046737466) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 1103503968455868496) (lf 66526963769431) (lf 66526963769431)) (lf 3227913)) (node (node (lf 2886000675) (lf 16643981340) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973774) (lf 6272559594774731063308) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391803))) (node (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8043645206227906461748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 123159664394326) (lf 14698520779) (lf 14698520779)) (node (lf 1621353597059760200) (lf 999881586957287446) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1103473178237517846) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1044939574134636606) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279038238836817932) (lf 12482723868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 954865384040333370) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 8559955857719852957704) (lf 52232909905947) (lf 52232909905947)) (lf 3211543)) (node (node (lf 55528894275589) (lf 8412535047308448284716) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 117661166649416) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212065) (lf 6125039685380314759180) (lf 123710025212065) (lf 123710025212065)) (lf 3227973))))) (node (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 7527109346167288709164) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 981894678385999944) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942032) (lf 7010501415318493364236) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552835717) (lf 102258473926667) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 864790092957876276) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 136353804124246) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257893) (lf 720660608680460314) (lf 15638257893) (lf 15638257893))) (node (node (lf 5704687637) (lf 1026932874555457612) (lf 5704687637) (lf 5704687637)) (node (lf 29140480991253) (lf 8265060179407863906358) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586627) (lf 1103509462121775126) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 999906875724726340) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 954868679756480540) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 8265123232001670463546) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558295504352788506) (lf 7010438362724686807048) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 9150503889449974857772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909065) (lf 954875279644983372) (lf 15503909065) (lf 15503909065)) (node (lf 1859747) (lf 675621313871790100) (lf 1859747) (lf 1859747))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8412679166894570913844) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 9150621011627589025888) (lf 121510062301325) (lf 121510062301325)) (node (lf 15168258218) (lf 7231979448788838760480) (lf 15168258218) (lf 15168258218))) (node (node (lf 100066162565266) (lf 15435874315) (lf 100066162565266) (lf 100066162565266)) (node (lf 11437260579116744491030) (lf 981884782781349942) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1531270608053633044) (lf 1103512761596231716) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2105533)) (node (node (lf 14966579351) (lf 13690830876) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 7822320312737077985344) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 125355869110316) (lf 1368201) (lf 1368201)) (node (lf 57730333810761) (lf 136353133035596) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099005867797004452) (lf 8560145015501272629268) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5436219409) (lf 98964502642699) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 12080627764) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1103486371437723656) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 999889283538681892) (lf 974899) (lf 974899))) (node (node (lf 1261056276323024904) (lf 918833285130780700) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1581239) (lf 8043645209526441345082) (lf 1581239) (lf 1581239)) (node (lf 14967038163) (lf 134701986283568) (lf 14967038163) (lf 14967038163)) (lf 3227907)) (node (node (lf 53330676293649) (lf 1117012562409111580) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 9150539929242110165056) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 936823495189987336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 7527109350565335220276) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 125358553464916) (lf 1663051) (lf 1663051)) (node (lf 15504007335) (lf 8781370837496880168982) (lf 15504007335) (lf 15504007335))) (node (node (lf 5570224147) (lf 12483387450) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 7822284278442500816950) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 1103469879568367636) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007269) (lf 936845485422542896) (lf 2007269) (lf 2007269))) (node (node (lf 981871590588432522) (lf 12214255644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855787295844221082) (lf 8265060181606887161914) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287332425) (lf 134706147213400) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 12013838499) (lf 7896017206044386557996) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1035933475868033088) (lf 55531042086981) (lf 55531042086981)) (node (lf 1004422578034032798) (lf 7674512144379207122956) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 7527136367765052981292) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 8486529204579442917448) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564843680) (lf 8560054939110678544396) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 918828891648401546) (lf 119852807454727) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460059277) (lf 8265060178308352278580) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 855768597501820954) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 98966046916740) (lf 14227767307) (lf 98966046916740) (lf 98966046916740)) (node (lf 169328347742228) (lf 918834387998048310) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 1103489671583268896) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 1071967769371279434) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375596059) (lf 1026926274868150300) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 8412724206189379584058) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245066955) (lf 7453178234893030866952) (lf 122610245066955) (lf 122610245066955)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 8412670155297269645356) (lf 11745419427) (lf 11745419427)) (node (lf 117661570236610) (lf 8412697194487219961932) (lf 117661570236610) (lf 117661570236610)) (node (lf 6778806341) (lf 693635712381304852) (lf 6778806341) (lf 6778806341))) (node (node (lf 1433759) (lf 11543085067) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8412697181293080428596) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 126459138850916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 630829) (lf 8560145022098342395936) (lf 630829) (lf 630829))) (node (node (lf 963870386419851410) (lf 1032203) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11437512784544503480342) (lf 1008906380545622070) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510330671253) (lf 1103489671985922086) (lf 121510330671253) (lf 121510330671253)) (lf 140753864720572)) (node (node (lf 2214846493) (lf 1008922871206674460) (lf 2214846493) (lf 2214846493)) (node (lf 175926223028272) (lf 900825487046672448) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034767) (lf 7674638242969750470664) (lf 53332690034767) (lf 53332690034767)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 1908901) (lf 136350985551916) (lf 1908901) (lf 1908901)) (node (lf 12101532535098593320968) (lf 8412679184486756958292) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 61029942616103) (lf 936830092259754004) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940557) (lf 954863182198259723) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 7527109351664846848054) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1958095) (lf 134699301928968) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 7674728331454972461094) (lf 2023669) (lf 2023669))) (node (node (lf 50029859676187) (lf 1026919677798285340) (lf 50029859676187) (lf 50029859676187)) (node (lf 2040001) (lf 105565599039546) (lf 2040001) (lf 2040001)) (node (lf 16577650839) (lf 1103509464806129726) (lf 16577650839) (lf 16577650839)) (lf 3449251)) (node (node (lf 123158188531870) (lf 15033171996) (lf 123158188531870) (lf 123158188531870)) (node (lf 14161584323) (lf 963875881829974080) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 1044909887320686600) (lf 123710025195735) (lf 123710025195735)) (lf 3522869))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 8412553066105004310580) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 136353669906516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781927) (lf 7453250300183650320406) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 102263037575179) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 8412580088802280210486) (lf 3691405347) (lf 3691405347)) (node (lf 123709085524113) (lf 1103486372243030036) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 882809986475393086) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 900822184887795740) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 918836587021303866) (lf 12953559227) (lf 12953559227)) (node (lf 5973385289) (lf 5903588682303826657288) (lf 5973385289) (lf 5973385289)) (lf 3162383)) (node (node (lf 15235080355) (lf 810742499382820908) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943859833552900) (lf 112163608428616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 864785694911365164) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 136352864600136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 7674755338759085572108) (lf 15504023779) (lf 15504023779))) (node (node (lf 253963) (lf 125353654517788) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 8043735278220454035508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167947789) (lf 126458467762266) (lf 5167947789) (lf 5167947789)) (node (lf 1117020816129425608) (lf 1071941381092212762) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 116560313360516) (lf 14630469643) (lf 116560313360516) (lf 116560313360516)) (node (lf 99517816152213) (lf 116560447045686) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 1103509462792863776) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 1071978764487606360) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829787) (lf 954873077803057180) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405487) (lf 125356808634426) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867210) (lf 7010483398720960593928) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 8265105209906579554348) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178882) (lf 123158993305676) (lf 126458200178882) (lf 126458200178882)) (node (lf 7047258149) (lf 738671708655091732) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 918833285130780683) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8412724202890844700724) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 15436071014) (lf 6376005711) (lf 6376005711)) (node (lf 1648378493358686254) (lf 936836689329520672) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 2214780937) (lf 963864884028997660) (lf 2214780937) (lf 2214780937)) (node (lf 12819292311) (lf 1035927978309894198) (lf 12819292311) (lf 12819292311)) (node (lf 9003002017000365523092) (lf 1103503965637296166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720444884563640382)) (node (node (lf 2214830097) (lf 1117009263874179100) (lf 2214830097) (lf 2214830097)) (node (lf 12953575585) (lf 8265060184905422045248) (lf 12953575585) (lf 12953575585)) (node (lf 69825498701911) (lf 855758701897170952) (lf 69825498701911) (lf 69825498701911)) (lf 3244331))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 1908873) (lf 7527091336166825705524) (lf 1908873) (lf 1908873)) (node (lf 15638077641) (lf 8265123246295321624660) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777123) (lf 6272586621870053474326) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879587985) (lf 12214255627) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381414416) (lf 8264979114614571089974) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750363153) (lf 1103472078054785036) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 855777393594843178) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 98964502642716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8265042167208377647162) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882133) (lf 134703731114058) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 2617548835) (lf 125352782102556) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 981890280339488832) (lf 1859779) (lf 1859779)) (node (lf 123710025162911) (lf 5903624713299868942348) (lf 123710025162911) (lf 123710025162911)) (lf 3473719))) (node (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 119861129461846) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498697) (lf 8560145016600784257046) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 12886040640) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 7822320307239519846454) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322190992) (lf 1103503964429336596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 8191291221909447508030) (lf 8523800679) (lf 8523800679))) (node (node (lf 10477894764999764770828) (lf 981886979388424220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 8412670162993851039802) (lf 12953559213) (lf 12953559213)) (node (lf 8120967257) (lf 5903624711100845686792) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 1351717) (lf 7896026213243641315372) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 116561655005256) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457250336) (lf 7010456379322219577356) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 14430052547) (lf 8265096220299510841420) (lf 14430052547) (lf 14430052547)) (node (lf 1892579) (lf 999876089399148556) (lf 1892579) (lf 1892579))) (node (node (lf 81605370723245044590002182) (lf 900814488306286603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 125359358771296) (lf 121509793849541) (lf 121509793849541)) (node (lf 15235375275) (lf 7453232291282698944544) (lf 15235375275) (lf 15235375275))) (node (node (lf 84023517546408279781031942) (lf 15301640199) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1103489671851704356) (lf 48933972254741) (lf 48933972254741)) (lf 17249018089)) (node (node (lf 10671579287) (lf 109959619084316) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 1035930177333149754) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305051) (lf 8781370829800298774536) (lf 15101305051) (lf 15101305051)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1368229) (lf 119858310889516) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 9150611993433217990732) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425541) (lf 792714904183635988) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1103464381204840456) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 1071944679627096096) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959253) (lf 819754091852234780) (lf 5972959253) (lf 5972959253)) (node (lf 105015642742935) (lf 7379562422871689527354) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 134701583630378) (lf 52232641470487) (lf 52232641470487)) (lf 17248821441)) (node (node (lf 53330676293661) (lf 1117010363385823260) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559265) (lf 9150503900445091135552) (lf 17248559265) (lf 17248559265)) (node (lf 69825364451415) (lf 882780299661443080) (lf 69825364451415) (lf 69825364451415)) (lf 3244337))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 8412535051706494795828) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 8412724220483030745172) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 6125039690877872898070) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 981886979388424203) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 9150422830154240180278) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 1103496267310956556) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 7674728336952530599984) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 954863182198259740) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 900822188511789114) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288983) (lf 1103509466014089296) (lf 6510288983) (lf 6510288983)) (lf 3260681)) (node (node (lf 3422871587) (lf 1032220) (lf 3422871587) (lf 3422871587)) (node (lf 46734143692867) (lf 1008911878103760960) (lf 46734143692867) (lf 46734143692867)) (node (lf 8265145767599913156766) (lf 6493920523659648335884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440955))) (node (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 8265006135112823734324) (lf 3288703013) (lf 3288703013)) (node (lf 14698537163) (lf 9150593984532266614870) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757368004680) (lf 1044917583902081046) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 29139004465171) (lf 13422362635) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 109963377180726) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1103478675795738646) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1071961172301512766) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305586188) (lf 1116994970222805020) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 8412679170193105797178) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 5682272789415183171592) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 10773132750418740527108) (lf 100067101294636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 9150548940839411433544) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 7010483400919983849484) (lf 141302345490641) (lf 141302345490641)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p33445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5480483930f571eac43287e48f5f1fb4404478f90ea1e3a3a4c00f0e921eba851c021083142860758024a13f0cec0934f43833202d23bac0431e85089e02b8226813f1dd404f500f81b6403a848c0db212140b6816807ea13b25641c2896ca1370b7405a5099899e02d284bc1cb0c151f063e0809ea12b0aa4804480390ee200a849c075056a02d23b7c053013e1dbc43a875900be001480545cd8e661732848c4c50169423e21f84d8a11b13142f3508b80ee130406d80b4a11300a403f4777813e1ddc41888550d75421e40584da8ef31de404f50858e660e4a841c09f0ede21d43ac805ea10317bc7a8507f8ede027a805d00b044d41d683a809e90bb21e442e86cca0fb1d743df507b879610ba83cc3ad05a941de2f784de8f831f0411550758eea1f9e42987e6a0e71dfc3c95015801e027c80a87448ffb21943fe507181d24122816d02d013d1dc63b8809e9ea3027c26f8f510edd41be83283b2a0db14142d68582a0d716b4651425d80da0972834c383075d419e43f87dd90f21f723dcc8530f71419643587f28e9b1d34409474990621d22831c5010ae23ff23a9c7531035418627d85f4a0bf1bbc38a505d90fe209e43c88269f97115c27a47db9f961f6a435c86d10d5416e3bb809e9047208c41e8882902f21e440b505982620c2a7c1c2e706151ece3d98f83059d415e06581ca9fb30ebc7ec87daa0ab3fa418450538df216dc39c505185ce0c22827c2ed07120d62826c0cb203521ee43e887b1fd9412e26380b4a05303248145005814602a48025049834a0cdc093504185ce4102823c25f013e40543da504590ea1eca821c8650f551d76432875ca03b015404f901d023d41061848fbd06b140fe43e87daa07b02940e5503b88aa019281ccfe90e2940de3da902105a13dde01f8f769fd73fac38a503581861d0a3b3c8770ecd4096036805703ba409412f87a9206721dc3da47c18f821eaa818c057204940be03880cf011140b63b788750ec940ae05d827d05a140a6038803d01111d3604f874d0ef11dce3b9809ea04f1d2c168502583ba089a3a1c09f0ede1d0c3dd82d080fb01f416790238ece408643b87bca03f01dc26080b48eff21943bf501d8efe1f0643287728e971d2c3e0501b80e240123bdc8750ef540664298794a023114420a47a7a0221e9a80bc8750f4d1e4604f8791202b21dc3b8501381d2049a3c0c78110a61eb2808c8750eb1403e26180b4a01b1d2c3d7500b8f5e027c3a5877682d301cc0b4500983ba0892803c2cf013e1eec43a876ea00b01140445003814602941d450018dde1cdc798871282db01cc0b64f358dde3cd21d1c4cd0c0d0e861d180af07411f6637483fd0b5214c23aac7550fb13ef67de87da83df07b40f786e29fff1b9434487209ffb148c7fdc81b0e2e1d4e3a988709fcf3f3c7e4cfe710f520960dd85f48eaf3f243ab87db104a3fe61ac86cb0b053fde24a85f69feb0f742584ff38de219e43894ff182a605e27f7c81b05ce1d4c3e6830a9fdb1bbc39c4faf9f5e1f6a7f5c30b1fd321a43e3c8790f8d1d3e435874f0fe60eba7f3c75710ce1c5a7f2c2cb075d3f8e37e85409fc303f41854fdf8ea620ec2fa4fdd8d960c2a7edc6ef0e2d3da67b480249fb31d5c3f74fd78bea13fc41c8fd59032148a7e9c83b0ea61fd41d84fd18a02160a7e7c6fb0e713f360e283b09f971d5c7e4c7ef07613f1e1d8832b1f8b1fbc3e8c87d0fa13f0e40b8879106d3f060df83b08f931f241d8874f0fe53efe43d8fbd90fa1f127ddc2e506153ee62d1872e9f6f0474195485f90be1b327dac79d103321b440c478b8ea61e2a7d9c87d10493ec64128faf90fa219a7d6c74f0faa0caa7d5c5411f53205440fc87d103d3e9e3ce8fa590da1f227d1c11d0a853e862d1847d09513e7e3898f9d8be613ee435886d107113c627880a709f5191637386449f371bec1c283289f3315547cbc4ff0a413e56009802108253e4e0f381e506d50a2e0f2828b04e13e462a6854701f53e3e18b80ed021d180e1e986029f1b03a40874f8b8cb21b8a7c4cc3d1f0f311c33a8c429f0b0b443d38f8390ea1eea7c0c37306d53dfe05180a70bc5177e26681a70a9a177a7bec3770e5d3dee05380b103993de62188709085d3dde06880649eeb214c3c04f7389923dc62188f6f8cb23db632f86e29ed702b40124f6983ce07a43714f678e1213242184f65899210ba7b1c7210e061c1421b4f61949e0dcc5d04f5f81a206640e54f5d89a202d228dc0ef0a353d6e2d384ac9eb31b5c36e85509eaf16c42fb41d58b4e12c20e7c1d50146073a50aca1506e62d427aac601098a13e27a9c0d705c13d4643a880a9e9f08240124f4d85761b0a301c0770992120a2ffc6050c061cba2fdc5ff0bf61cba7a5c5510e123d227a0c077079a3d027a4c4c308a217861e584308bbb178405885dc9e7b130c79e4f47833a180426285e29e8b130c22c84309e87035422f80649e83126426084829e7f130c22c842e9e7b116427c4f3b8dea15dc38b4f3983d609c2420c87910813cde36985a70e5d139e27384ef01693cd638a8f338e6e3cc64338f2f90fa21ea796c6f30aca1c5a795c0f902cd3ca67948c610aae31f2794c55d0ad23142793c6f50e2d3c96286850f00493c8e36383089e430bb41bf83569e3f07ac15e823c9e3b16b478dc5050b01) (ReplayFast.packedGroup 6 0x12d470c519b809604528ccc66d0479465e39e872ea07b0edc0cd903d074d055e0c580e502ad465603a82bf0169464e07080e51ba9464615c83a6a31f013c012518d8c421ed638586e285bf0b7c1bb80850531097615082cf0f6a09728c5c2a103b209d412f5189899a10d28b9c4c922e50e7e0d08361057e0e7a8c3cfa50fe53f9e1c48fe6a30b13fc2a98522a307169429851818dde418a8bfc5110b31045e07581648227045c0098112a2fb14c436e8644a2f7142c3ec5179857e0e9a8bbc50b0a610a2e160828aa2eb033c27b517387a610c220dc6910e4110462088017083545c61e68412a2df16c42fa516d8b42142c299516b88fa440a8b4c2f306d5459e27f88170a4145962858536a2ab168c377861908fa165c8aa86a0a2c71ac439a5161881214da8afc5090a6945762db855d0be9456e2018538a2b315c438b51578e7e181a8aac6b10b561cd28a9c2e5070a0caa8a8c5090a650dd61ba872ea29f1024324514d8fbe452e7d28f82a29309a47c04ffd8aae3ff28a3c8190fbd451630c86a0a2870df41b351418b4611f42cb513f906e17ca89ec4030c8944ee30e8024a27316c42c251378a023f567ea8828a26b0afc1d25133841a0c72898c1c50bf144b6896830aa25f187430d8024a25b1b1c38b512b8a16165a894c6e70e5d449e0d6860aa24b0dcc3975123a0ca0ec2890c10902f9447e81f8798a23b09a4351511b8c32191a88cc26906c9445e173835a82f701ac03481bf02f544568368829222721ac38b51118a02161a887c06f097a1fe2886c071019602d26ddc5a30b3936ce024808a83a303640e84dab9b7636ac1598db28ef71dec3b2510b805e02fc222805ea213187c3504dbb854e0a946dd5107807a022a882c5d90a22165a307c19f01e205922c8c5911e55182630787250c11440e288859f0b9e165a880c0eb032e059287fc3cb0a9a431a87ec16502d203e42cb50fb84ea40220e9c19b03a543e629e811ea1ef00b402f50758c4e41d2331c6630cd21b8a87ac1dd05520d5413087b720860c8c84a50f3815e072a878c2b905c143be1eb83d50dc50f063d3822687770f041dd872ea1db130c21850eb8a1214c27a2c64d1e8943a62808580a1cf133421b50e588a610c270cc4b91c31438e066901aa1c3012c074831b021d437e0cc83bd0395437615d82e0a1b7186432250d98b521cba86bc3a705f20daa1ccc39901693d760d48f5c90fb076412f887d0401435636190d38c3e1a9a868c5090fb1433e1e88416a19b134484450cb8546193c35b4f5d858e3d72864c6190d4d431e266842ea18b0b9c1ab50c38b5214ca860c4c3085d42fe18487c70fe20eba279c4c309e542f605280a30749129e06784a701150ee61dc872ea177008c20a50b98546193c7c28226a10f1fe484350b7803e087285ac2f30602043a859c1a91ecd42c635386190c4e0872857c3cb086d42b60ee9017208a0894130831f06a60e7a855c75d00bd178626785e0a1531bac3728350a11f1d1c3e25089858e1b0a0e8c60103a141fe2618436a0f306948095077858e426281bc0ef0fb140b61e58453082d40961e58414a0170f2c20b47b380da09d40ec87b2a0130a840ec903704bd3dce3fb83b087a30f441e786e29ecf0b1c1d34f638336072a7afc7d10f8921f63d287b690f320ec2f9407d817600c413e807c90ef02ec15181d704fa089480b87bb059e0eac7af45bd832a16f23d9c2a10f6501f6034807c90eb01a4816486d80ae402a3e0c0570f8121967b3855090c70f4c7b947e580ae1f92430c0c1211d217e25b907690b70a9483c45cd897e173242cc6e51ec5215e034908890ab0aa4812405f80a6017a0abc06b02ad089602b822480ff01a403f425f80da097a0acc06b02b1056e035815a88df01bc237422980ae08a2116c057045908ae02b822a823f015408f446d80de11b2238c06f08e10986036826088e701bc23948538dca4022425c86d10bd208643688208fff21b43ff47d590da1f523c4c86d0f111e6e43c879a801f2194007483d90ca212a3d2c8650f491fe643a907e8fef1fe43fb47e38ff21f8a3e7c7f90f9d1e863fc87a08f1b1fe43c6483b907a20ea415c83d1055206e41e881a8f3f20f43cf403b90b200ea423c859108d200642c880090872164421474790fa1d1a422c87d10891fb63f68856909f1fb442748338fda20ca409c7ed102520c64188854909b20c4426482f90a620ba3a2c8770e891fee43b87fa8f4721dc3d146cd90c61b323a8c8610d991d1e42d86cc80771d4401d400f8e8e003a3a2c745001d425602b9094a14b060c8524fff8e063ffa7c7c04b1f1d0a2e03a828a9e7b035479e4f5581b23d52241c077090502460388090811b01c404646478dce191a18ec6eb063909c603a82709e7301d479c47218dca1c82299c6e90a65022e038808a811301c4044408f80e2023a325c6e70c95192637386488a731ba429c45358dd214d2298c6e90a6114de37485369e5701cc795416780e6059a0b2c07302c905ae039816a9ecb0f4c7b247b38f66097a853c1992025429603580e302de055a83ac625004940860cc8126a0131c1439042d3854a030c16947b5a0421ed2169c3ad05a516f62de901d023e17043c187e9072516f62df85bd20ea0e4a404c5e30bca1ee6288859c8f2b1ee43ca47e990621fa23f2c2af031a)) (q (ReplayFast.packedGroup 6 0x4bfe83387369a2b4bfc2f585f11a294c160d6837d07854c0e7ee8522a6031bbc37a8a62a5ff344c2f78d62a15703048554807897a201a91fc577247d3f9e37d8fe6a5fb031c16a51bd80ae46f28e0c4c52381172e25b85ca906700c44195249831e4922910c5a3244148b6374922ca1f3064c87c51bb805a46ea60ac675182946be06d91aea36b0ae48da4fa989fe3ea242fc0c510bd216e061885aa5f712f423945cd832a1732963c4b5258d4af606692bca40b169c90252f9833204a26b7c0bf1add46661629198a5ef0e147e752f5819e022a0e8c19d03a1437e06b90de90af02e442b52e785e64b9a2c8c1a30b21129e02284a69e730af479c48e191c24bce035806d222d4bc626892ef858202d2976c7531e594bae08391eea5d31be439a52e786e20d92972c0e90026008420b928708294b8e18486cb0a414b86179837106cd023e067808ea5bf09d416952dd89a24b6e0d485e2a39313fc2a2417382e63a3a0bac17523923a1a96cc5a50a654b5e06d80d70c1135f66ce8d8b026235f2607cc13234e303a96ac1d7055e0892883c0c9220d4b4e01f80e902214b462858598a59f068c08b40bd817a12e443a52cd8dc60f44965c62300494b261e590c0a58f0f1c243846ca58b197492852c38c4a11ec35052c184d20a527a8c2a5018e3d4295fc7a30f514af614492bb8092022295cc5590abe159463141cd839a48a40e552b78ed21e9410052b58b5214da959c5010a413f267e48734a5631d3c38c52ad84a64ab20bac17502de37ea957c27f04014ab61258646a557168c25652a9851a0222953c6dd0a6d4a962d485090a6d20ce13e807e8f0b20cc3c252a3902e14923a6c74d09b94a860eb8224a53f1d4c38c529d903a1f3c187529ba3f213e294cc6f30e2d21b60ee886ca0630aa4818529784b63c8294ac87b20bd1ef63d187bca52709f43a15291806221d2947c6f5251b40e47dd5201a4023e0a0f0c8690f8e3eea0efc1e103be1d1a945c6170c8d4a263e3830ea50f16a48a852859bae06146e952838e321d4c7cc52818d961b1c2a0527f826e389a8b0c5090b52458293ec6ef0e6949ee23e86a0a4cb075c932527987063fb293bc7c70611482e9058718a4eb1f247c150bf85ca42fa847d08f061141f683e82d0a4e70df41a052719cd2368c09b8e98a4df08b43c0811e90f31ce443c8882a4db0e147e783af24d71fdc44252698f8e0c2a933c3710e5d4996151886ca4c71b7437081f4a4c30be492fc37306cd49760eb82b1044d42ae26c90ab101d496e01e80c900c9496600b801d0046495e7928534a4ab1ff440252539ed610c2928c4cf0861493e30f86a8a49b1284925c3cd0905201e23786b71062201a924c57f02b542160ca82b32109491e0c580e5023d49160658088a48702841e6804d004944162d1847522094906207804b0c9148fe0e2923da2461c6291dc8190fe548e627386069887310c3578a4ca46f03643055231a4621f8291ad2350202041c4d85235929e040c54d52338252006405a52319056160a917c36f0e5d48b6284922b8e1a1b8a914c73f1ef941fe83f8464a44f1c342a851eb8d8a1b1c8f5522583364652911c6ef0e250a2e30c90c905161a82910c47d095d484e30b9212a2e3191c322804f22e1487e17b810b063948762d88580880f0fd42038024a147004c851521b870a0ec290cc0490121434e03b807521a5485e05c802910e90f061e0805ea42b040c8f752138d0a19128ebc0ad014201dc03891d6a423219c796520f89d21842902c07700ea4324038801d002248123a8c75110361482483c6af120d48363588736a41721a43e38f82915706b40bc48a39156228a904c571240f041c9015205895e12b42748416915701dc03a88aaa4070c2c900c7cf23ff21cc38b48ab8d56432445551fd90861f2a8fdc2e502020c2a8fcc5a522a11dde25e8776a3ef0e2479a51f590d21f1c828490780ee01d43568906a3e715ac8f8c5010a45479603b80730b4247927dbc7011f6d47be27f85590a453ea6380811d0ab2040c2a18fa90a4547b6280856b020e47ae29191e98616479e3e7881ca3cb142c2ce51e380e201d414d51dd80e201d48ee46578cae1b8a6ffc3791bfd478605680ab00ee01d48efd0d50d4947761258298920f43244834dff841a0a6a6fbcdff1bed05ce72181731c2537fe8e58e3102e637fa7d6c3590fba1f4a741cfad110137de6fb8e82a3b70cac3aa887286eb1bac1ba51d9903621c479351d789f212b28eac5b10b05474e37a82ed06163d7c1954fc78dea0bb41bf8fc6a3a31ac435251cf8ea6148a8e6c84b110137de71581751bed472e0b781711bc147260b98e00a38f1f1c141830ea38b07c40f986e2a38716b441388370be947062f280a309ed46fe06d84f6a1cb0f2c87251bd855e06543b94d6f8176030c6b751bb83ae07fa2e5c5eb0b9546e60d0836102c946de37b8736a36b035c0cd80b4a367035c0ce80b4a363133c21a51af898613d2142c2b5050a46b60f28270808301040324c158cf630528d5ca5123531ab465951a78cf219d460851a599621ab4527487b90f6219a8d1c41f0049468678f8258a33f465405a807306d5467624584871bc541768918f269c3b37a409d8dd29c3341742c1432f81b2032c6f34327864e1b1c1974e179c32387425e8e169cf3112421f8e789c33) (q (ReplayFast.packedGroup 6 0x2ffaa4acc6f0ab2321aa49c559179928662b885791431286e2b28579143552461838526a91f1c24338548d98a6158c5fc548b8dde52263798c88a90f1bbc37a8b3aa90b19d456154838db214c2a40c0a501460e9aa3fc3cb086551f633b8cb48a871be42a14fa38b7e3e8a1bac73f06e951ee1c283ae9f4714147d14bf187ce2fc2a3cca4f03f62b12a3bd26b0e6d3dce1c28f7326c1386637c85bf0a0a386439a5475814e179a5f8c3e517e151ce27684e5016951c62b28c7aa8df15746274a218d562882546c6ab151951b63558a28a8d71b74a34c50d27ed519e38486e3259718849654543903e3cbc28285bf0a861ce408c9272a8cb16fc8a1546387ee14daa30c6f9023a4bdc411c8230a85450e4348867104e3cbc8a18582a6571bbc995545f8aba15a451551158aba4452a2ec20504260092a2dcfb31fa151660639457854e1d0aa2ad1e70a4d514e1f383e517dd514604f882f0b8d423e172908ea89f1be428285bf1c321ce2a26c5bf1851512e17281070615512602590b6a807157ca0154478b6216dc63b5445993641b46445443a5ee3efc9d754419f9a461e8c3830aa87f1f1c3c3543d85c209629b2c4e326c950ee34a8852a873154426685e2822b011408a543785ca47b2a1ac10723d150ce05385e49e673ccc38b54318aea2fe288ac6f3222950be3478852a85b03d4095542b816213daa14cf2f241944fe89f8580a84f028c8bc54258a261b8aa11c4070c8945e61b5917906cd4ed608393b4a843041c187541f856a0d927ccc3e11f31507626985ab0be547ce08391f2a78b15c49e2541b838a0ecaa0cc56d07c23fec9594f9d9f3a1c5aa0bc0150046104a3dac6e70c2e1ed28eac50123a931962b5856f18191eae2bb8c6487231eac1c85415965a159c58050a7a14e3d2a58acb150ada2beaa09c4c508ea12a2a08d40d06c92aae37786f50de22cda551caa3156a16b45554aa38b6e16c4551540f86ce0da403a940c9def01cc03a836897f715942bc8bfa9d533aa477b85f11d593aa62f685eb1d5117be7558ef50bde3beaa06c2ff06020092a05c0cf09f150263498644a80f1bbc90154058dce0bfc30e86e2a80716b489f8f1c9fbb3f742c1540189aa15cc2f953ff8e1608e430b86870ce13f8627e86cb1fc14ff636c8720a7f7187430b9252a5d316fc97453f98b7e49f29fbc671099e10ba9fac40324253f867f08536a7e7052c2c3537f8a0a4dfa9f8c7f107653f5e2a98fd6a7df09fc9d752cd804a0bfc96651778b4245da9c0d381061d4fb64398f26a7d706fc2fa4c758b6231d29f4c10103724e729f3c70b0c461b8a9f2c5bf0b6231fa9f1c40b09614f8626a85f2a7bf0be49165333837e4cca9eec5bf18f54f6e36f8364a7b31684285853122da0f340268414a7af18741038646988b1bbc3788c44a7ab1c2437153d385f20e6c1b253d18e164b329e7c1bf24354f362d0850b009e012c29b51439fda052c8a1474f8e9e1c529e5c3a706c942fe1c290bea793041c29153c7809e105a9e2c107269d4f0e0df939ca1af059c86b8368a78321a40809288a3d347a429453bf8b6e1cd2422c84510cd4ef617286ff0e8d44ee3258647081a44ea7f2c37d1fc94eee9d7827f075d4ee62ca86e2a76f07ec82ad0551e4d22ae3cf88aaa76b47a497553b3829605e29d8c81d0f1a05124fbc1fb13ed4e4637893908123011c04853af85ca0c229d6c5570ad231ea1cac36f05f20e541b353ab89fa148a9d4c569274f04249a753a5808e022a9d1c2cb05294e862b4934ea73f1304303534fa3d64d3a9cec385268d4e6e3558a78a7331bcc5e74fe99fd21c4a9cbc10923d64e0a9cac14b22fd4e4e28c81630b314e4633a8714a71f3f742934fd78b6e3f5a7b9cf731109435e0b390d6a71b0be41ce8364a7173e049c4c3650342059a9c3c79b0fe141561729054a70b3e0c18582e515b14ca61bb93289337054c4cd5383a6821c5a9c0cfe90e314dfe2df8580a6fb19ec544537b8cf626729bcc1bb131d4dde2bb857918114dd605883a6a6e71b1439c50a180ee14c429983cd214131d62db8c74a6e306e49b651138fbe1bbc889536f81d6043a880d1010c1541761bf905ca6db0e1482e536b82a6445a89fc827227d4da6010801702294d9e172830ca6cb13ac05a50638dde418a8cbc6e5232d4d8e2898024a0df41bc38b5063820e418a9b0c6fb070a1cda9afc10926b54bfe97f90c4a6bb3ef48624faf8706417c7d790c4a6b73e0c9accfe920bd0f6e1ed83cd0c894c7698e8880a6af15a42b68c0aa6ab3eec7df8736a6a70ffc9095351833e03c40b3534f8e2e4d3643493038f8e205c981534b8d96148a9a4d0550e314d1e3e48fbaa68b1a4498b5137a26e4cfa989c2db26254d0e128829ca6834a24434533f8a02487299ec02506024cee28a86e2a67316c494a5337a30e0eca99ac0c7210d4cce1d990650e293ff627f8ffc906b3ecc41a53318206418a997c5690a5113ee27d8718a65b445c7de9050a65721ec38b532985b60a72993c4e90c0d3ff60848ffca64b1a1c3234ffd8de63ff2991c4eb080212c20f0c1e11e4d4c86206931f8436192298ec86b20bd4c6e4ee810918dd4c661088648a62f084432553158422191a989c21105394c46084929d0a514c3e0df8178a61b04240df8e32a61706fc5f4530985ba0a72983c389209e) (ReplayFast.packedGroup 6 0x14441ec55d585d20c2aae9c2a1013d54de3749536a4ab16c493e4f9f8de616b47cf48238df2208c39c43ed8b3e059a046c3c708de49541f6403d807a0232ae8c50922a214c40268f8cab9f47e42d295cd809a14c27d5cf9709fe3eaaae5c38905da0d5a9dcd3b906d5572613e80bb1f0954863df82d097cf03ac0778598969b01d4160952095e32f9c5a6838915e1571e0c380c50ef1571626184349fb33c841bf8fd8ab8716a429c55638faa208419586cb0a8949ae935921aa46f48dc30352b79bd238bc0b88e329b4700c413e92b7106536166c28143026e39c26c2cda31b09360e6c181432ac5368e09c8db09b07368c09c8d82ab83007c08755bf803a1052aded4a3021d56ee8e28270ab7306841b090fcab6f169430555b58af6059a6bfcd7f1b2204dc72d55b3898213d2ad8c451259135fe0a181391afd56be05180b109e956a600995a8ab5b0bb41ac55ab834605926fac06d00d637d2320c6412b1d09760ec827504b91ece6ef8dd90f663772ad4c021082943d66f08dd31baa376c87a8ddc9d53126427a45ef9d5217baa6ac0f129a9569e26483d3086d5696327925d0f62213c33e4989838a06ec4c455a3ab462f7c0dd8994ab4707140dc89d2ab4312fc25c85f28d7b12fc35e559f80aa015c196559d8cea1952acdc47d1b755666074812aab2f0694096539f8ba24e7c2cb5595817e41f402f47539f2e1d4c94c55938c6e4152ac8c5772705563e027821cab1b1cf4429558b86e20c72ac4c0fd25b1561e23386b104b61a928e6d1cd0e71561637086db0aa1560e519856b148956062bb8571145955fe2d484b0aafb0b6c96053258c324c92319c4810b2d0fbe31983eeaaf7013c7745175893a45d2abcc73d0e4153be2ab94ef1fb52bee37d8afa9d071bec7418fcea107014c84155778cc24392abac0c705a2136cab9c8130f8555c603a82bd016955be22890fe83e709c40f986a0aadb033c260849d0116005c241556b8d26446aab4c6932acf186498a55658c321a8aaa5d54b0fe14b462d092d0aac704dc73451859f06479c8c25561817e017aaafc5ab0be93f7e7c18fdf0f9955763799200aab718c443e55598c3e4472aabc6f91d06414aaaacfa702f1554e7df8f82aaa349aca63554f86fe5512aa6c4670d41552e3ee9544aa93054c836554782123eeaaa2c2e706b1550e2bb9518aa831ac47e4553f8296413aa9ec5a90a6154ee09981311b3954e61738746aa6f168439751cfa39e1c4aa9ac2ed06fe0ca2a77d16710d144661b99118a5ab447413493da8e93075c3a492d4a6270ddc98953278b4e4c9a97ec2a725f94b061b992c0906702ec41953f18b3e53ba97cc0e925f116f602a85bc8eef01bc3bb50ad855242b299bd3371f05471e14091c727e154ce2d28610aa6312440be552f8372545aa96c1011f0554ae01f8064aa531a2c3905527846e19c2a92c1091f05548e1bc872e88270134209552181b2412aa8fcff12a3b3e9c7c15123a2461c52a8dc2e72a33040490155178a02040c2918fb51fe1461e8c394c690f721ec91155158b623f3aa89c07100ee12baa88c07300ee1672a87d17321da12a2a86c1232a17532c2a85509847e0d02a83d4b52975541636c86db01f5540e2048644aa031e4c3bf9246a9ff185ca7ec70b04724fda046c0c9011953ee30d83fb0c8953e630e820704620bec0fa54f7848a0d02a7ac23103e919ae33586e2a82b16ac3054af795ee5052a79c50b0a1e05b29f2c61d0416191a63cd3e518f23242a64d4c917d950963869424a9e315dc60f54ef8b9e45faa76c5ab0e7153ae2e7860aa9d30feca73c50d0a6d53963638738a6771c2499d54cf80e601d41b54ee980ee533a763c1a906cd387e7638e1f04fa3ba24f8c385070627c2a71c38306b15386a5a922aa9bf16ac8bf4f0b9e0e1ccc78554dd86fe298a915c5112455536ea47842ea9b320242cd54d7856a0aec35154d5833e04a2a69c04f0c8953460cf80f1024d533e1e68024a4ff02cc13847eba99e38cc93f8d7a8d731ae43f687eaa99f2c546c4813d1cc52c5609881331b310f661ec848295ef2c542b98af68f931f241845475814651d2a66c6b10d4515f63ee885d0afa0d62a65c4cd086139fe75e8dcf026e39fa8a9c6fb22a553265d2837f1679531e1c183b0a98b0bc491554c3890245127afcebb1df60eb47744afba75e3d7c8a94af795ee2bec2b48b00a3b71bbc8ed8fdaa95b52b472154ab8e1652d43714af5a9562bd2566c383159953061e59252a97f0f2ca5c4bfb8aee2feaa5ec0f50dc552ee386933aa9730bd417b8024a96b0beca5a54b7816210c2a5ac2fd00492fd62b8857717e93cce3778f329f931bbc7e44b518d8a148257acb5107122bd2a18c4d50bf131e62db8c7898cb3194a188c62a927487c18e82f500492f065e09492a9671c3428a82fd0dc53f8e28285bf1fc552c62d5931c95a70e0c1c28ad2a82b505458c54a9a6c252a439b54ada95a39caa57c38306ad52b60998db695cf2d0c1c48ae6a9570e14a54c38315bd2f765ea85b117b9529e5b885bf16e552963ea8880a94703b407786e29faf041c7eb54a1a0a20e0c9ae549f85ce0b9456b549da3ea417aa4dca5507122992a4cca9109aa2a2298ed31d24f90e661cb8398a927524c5e34bc18ae22f02a4bcaa90ac22a225e0c56517815236a46856f0ab2)))) (q (q (ReplayFast.packedGroup 6 0x169cb3c8ddb05465a146f691931ada1dd403280412c66192c00b80271bb2075c7a282270f521e8c10082751bba12bc34e869f29b632bab42d19304ae35b2b41c2a90d3a3772b40c2b10b2559fe30f869d0ce159f634e8de4acf738746b65679a32643e2b3bc053089612dc7a85675818602fcb39cdd70f7a35b2b38c2a705a959be2268de8acaf3d246f15635866a378212ac2551bd949be6f491931ada06043de8dd70272374c0cf824704a209346ea8ddb1bbe37640358057055e0eb4061827f200d464e6f48e1d028606646eb50f9848e35b287ac2451bbd432e29e8de8801b478405a9195053e0b0c15c8ddd1bb6377c0ee800d044e1ec43f690ca8b770ac425984cd0986132435d8deb1bce379422580c1229a16ec26f5077899e10da7a1c0d71e8540ee22d8dec8f7b091c116c22d1bce116487c422da07641dc6ed91e101a2133c1168ddd0f7a02d47a1819b032e43d23ded0771bb6095c6f682bb1bbe031c12681dd0552378c6ec9633007209d4b2b87bd040143e66ed9077045a37740ee82571bda40ec068804100ca3764b198017004e494432690310f521e8c10082512c6941de83b903b8086034481d507784ae37b46ed8def1bc637a4220824d1bb258ccad2422d899e034403a92250582378405a8f43055e06740cb8dd31bd60c8c8c9822d0f0640349509668845b43e46f4400da3c2193c83b8dee8017064402a832300121dcc80e9043001a08b2004c009001649ba3c0c1dd064608b43c09246867f374c19f8de0acdb0a84b2b54bd81e652f23d3c7a700bd59ae0938dd2a10312dc840458f89ce163c25c8de68b1f0a9c21c85e909ce379c26f858f0d6d58c6b1885e6acd309346ec40d381a602d279fc3d31e7d463e1e8918eaccf00b4b33425584aa377ab33c0c100bd59961288ddeacaf09d4168486d80da21b2408c2a300ae416c41886b68b27193c00196568783026c6f388110b260f046f04593832a06346f585931ba92046301848509b6432c2c7c83110210f066f383d3030247841518cd5078237540c5818f1ba637ac2a6858f2b4e04a409680132cc7187ca5543c18c9e026c2c98deb0326374c07891b91bba40c43d888130fda137c2dd86ba8007000c00583c0a29b01bc25a876ea0e706446e9854d29a9196e8a6954482af491c83981568caf196c32b566188a64b12632cc6517eb15e45fa565f80c21192a36c6ad28d959764eb8c6b1736545c64a559d97922d4c5eb951713292cde2b8857718bd28369c888452b3927c64f88a0d0d5a594a578caf1173e0dfc59b565396662f8c1bf8b9a941b1ab4502ca0315de0e245a54a03870a0e0c56c49f395e20e141c18ada93e327c44f98a050712285a4f8c9f114060dfc50641ef8a8e152c0f754c995ea53225a4cf2716652bb657683891691567630a959c9c4704ec0a081431c45560e1b99652ab032f1c4c981091509289e3558a269c975604ac1454f8a9e1b8a49ac125244d24c67258935020e24c2725c10102062792243c4871c96123c6f344878926121c6f2565b818643eab2cc04f083157ee02486e70dd20f34afd565785621dbab2ac2ab210d57be02495eeaca73e040d0836492a326cc0838950aca3041c081895694bb29744fd81fb16513f562808fd50b012b5e1c1838515ad53662f194d90169593e07b8164aa570354a954acd870a2b325e7cb1b16fa0dfc5e44b85970a2c8c1bf8bceac9b06fc7f8564b8ada4e5ab24c50927a9423e37a908eac8f0854992564589fe155c291564380ee01d4039836906da1cb4370859ca56f140408185229bff01c403a8dfe82eb05d495b56418b521024a89563f880643aa8adc5a522b549ae93592f6a9b302b4054807700e65362b1ec07100ea1c9c14d563b86de533a927c07700ea493a8c3c2e7230d58e617c94ceac6f01d403982f91f0158d613a8ddeac67376431c8de2ac6317942cf859cac5f1c94429516980ea01cc1b89168ac5b45cc87684acac57008c0108302a54f16a420492a7229d58a601085171b7656ac2cb562786e60a2415c836b034202d2b12c3732c460994a085623804a058ca07447588ea17442cb56218c3200841348301223a43247c084cb02c6120ab0fc07500ee432298fc40f263d587613483732582586e14d9619819a022ab0bc61d0416453a1b1c3630dc551de1c19477298d03fe17580ff0615552e1c1954b298d58562659088ac271b9437486eb2c234c6c5625607887e581ab07d485157d49de42092770d9218f2b06c0c1017e3512114c1d70451582e37a9039275d0c9e32a83270eaa2122ad9c49d019e56ca43bcd491a4a338c43b8d38ac131ba4b04960b020226d2b05c6e90dd62a7ab04c6e50dd615c4083810312a9581e6aa804f2bdd581622184491aa1580e0eb96018546089aaffcc9f2bfb1aac61b4d5d98c2345468885ed0be23572afdc4a1083157e62528db2abeb1144afa55f78c2a4ef2afac4571aa957ce03a80770d4d448e37a9122abe3010c80555ef8dce1ba480555ed8cf6319aaf5c6e50dd231baaf4c6cf0da606740cc8550abcf15c437386e92bcb319c33a8c6c87230abc19183910455578e3858340abc3187c35153a386fe3c841d7825b2745577ea518024abbb36ec967d2cf0b2d42ee00a90ba9dc310fc77055db81fa4542aecc5a9081214c2a83d50700493b1e0d18ec6abaf) (ReplayFast.packedGroup 6 0x3d6162866d047a10dc18f853b248d034e19182248137034c06f802119aa03c407980f51baa01ac116809b045637bc15d82c705820b146ef8de11bba376cb3a835500ae3d148258deb0a9e379492484bb0f2108ae116822b1bbe0ad415b8ddd1bb608dc3d482410c9a40c2120c22d0456377c15b8ddb00ae026c0788dd500d6034c11b903d0ee217c46f382b91bc20ad46ee835501e60db40598021086e10c47c884571bd637b4399864f173d08de0788dd5045a08ac6ef82b91bc20ad46ee8355056e376c0ee80d320660982115c22b1bb609046b6805301e2375411696750136029403580d3008208dc81e905b0e9637a416181430756072c6eb42c3acea59c2120c0f11baa08b41158ddb0586378415e8ddd06aa37843de8dd7075a59d412e82411bb108aeb3a809b045a02cc0788dd500d600841158deb097e0cbc6b683a90c9a193c81d8430875359d49329668865f026c0788dd500d6034c11680b301ea03cc0108cd504aa10e47b8966f1bd909563b790832d0219340178ded21ca378a115c0d30042010412a84b9097a40f46f38de50c9a1534ab78f3f090e378c6b68ded22161d6480b822b063e04b212ac0572cea026c11680f11baa01ac07a80f301a6008482d874b04aa37841978d6d0f7a216c6eb432f813603c46ea806b01a608b405980210a9a10dc217864d08721dba12ac0b3014a095204dc22d016602940788dd501ea03cc01080190136063c0c68deb1bc23d746f7825580823354006854d1bda3dbc21b422d81e2375407a80f3004200640208cd51016376c23980b5016e1af46f783a91bca09546eb80d91e86377c116818f1bd6153421b842f08720f047b78dec845b00640208473016a09546eb832f0d7a37bc7a18ddf097202dc4058ddb01e23754035822d1021095635e8def0032010423980b5016e03c46ea8021030608b42e384bf097209546f58de71bbe1534860858f26ca4702116c3a91bca1af46f784731016376c0788dd500d603cc06980210c9a193cad384311bda3e4421c90e508ae116c6f48deb1bc6379c1168d6c8b8f03c46ea818300d6034c00c804108e602d405b880b1bb6015c3bc88130752379435e8def01e600842e3864d0c9e569c2188ded1f2210e422b8deb10be379a2e3c80b1bb6015c0788dd500d6034c00c804108e602d405b905b10621af435b8dee87531af46f784bd0032010423980b5016e172c6f0880b1bb6015c0788dd500d603cc06980df0b8e048c7c883a91bd60d4c0c787912491171e35e8def097a119c00c804108e602d405b85cb1bc2202c6ed80f11baa03d406980df004210dc32685c72c6237aa35ec4730d86335407980f50cc5171e02b806b031e1f0404f831f20320ea41a9924888e7202c6ed85c70b9637840788dd5099a13242678deb031e11ca2e3c5f10d7911ce6f284b300d6034c02b87790f5e4514239857f099a37aa239c4b30042004c2398471078e12146f1841508aa171c6b645cb8b96133c2e580f501e6335433186c30b95153e83b86990a9d412e2a690768b97006402085cb016e17c405a86bd8986379a2e5cdef01e237540c6880b1bb6015c03580d31e8a40f404f882f0d7a14ec0788dd5031a008400c80410a9a37ac6f487330b9a172c2bd857f1bce379487693650c051af60788dd500d6034c0c6880b1bb6015c81e87790f5e416c4188021209637ac35e864f1bda569c21984871bca114c6f3857f258e378a35ec73301a61af2825c02121cd40f607980f1097e12f46f58de51f22569a7a2c0411e8a1c24385812c9e8b03d40798cd50c3e1b8a405c33b01ea03cc00f8cd5047a19ae333866f0dc5034e0698cd5101637947a2866b1bdd3d16010801f233219b434c82fd1e8919ae33580d29017034c405963505fa034c0108cd505660aac6f78ddd0cda1a6c7a2d4bb20ed202e23380d3053e007c11e9199221119ae15390f48ccb199433540d39bb60abc6f082a31bbe010400c829f1016034c6b691b510c3375c406c1431bd1202e6ed82b1099e37ba2e3cde91c3a050c6eb8337207908b602985eb096e17c40208cd50ff2202c430822d1c3a121403b83d30992180c2bd94510a7610dc2e3812d0cb2004c28c94aa8b8f014c2f585f10082514429e81291ba516ee0c4908089b3193c15882270f62204c3f685ba890f115c8604255897212f46f3908b1bc908b62f884d31bca121c25a84d8834f0aec8254041808237ac0d38dd3232635b40cfc7bd0b8e375a020d1931ada08b421c8f451bce17c4b3c8ddb030202c405184b7008201946ec8017008610c46f1864d087a067c9328254845b37a47a28de7045a12dc6f581a71ba6067409c8dd6845b08b46eb926f1bc206946e985c7827237a20cfcf451bce17c4b3c8ddb00d602646ea819f0342068c6e98de11bd6432c005422d9e8a379c2f885c72cf2376c0c0822d032e066c6b68dd51bc201ac157876e8be3030406296728b8f19347a28de72cf2376c8c98d6d0f7a375cb3e845b08aa37b46f18de90c9e17c46f795af1e8a379cb3c8ddb00ae060440695a70a765a0c04f87f9105e202c26c84850c0615ec2ed85c71bd55a0eb3c96831bb520367a28de71bca121c1e384d9101a200c237567d8162028c2189633802e0192ad7c06d00de59f46ee4f459e8a377c8c982511ad93d168c98d6d08b202c405184f92b5e)) (q (ReplayFast.packedGroup 6 0x1c2cad347498c3e186434b46bd855221b235dc2e52a3117c628495d88bd704247f785288b27168c37595228b1f0ff4ae1458b8dae44f2279c50528c9136661486ab18f512ce7df8fce890f0cac29e8fce88e71e540ac447187120bb4216c11d0aca476a1e2c12d2a090f060d485e4875309a4353433fa4420fdc164c0250c4e09bc15f42c3821a4f3400642bf88fa1a9a142c219021a0c72130c089019e3e8212ac725095240bc257424384224c92120c4b7032a1fe211bc0eb02cd078e06182be81c303840cfc3230e9105b61e3846e825f303c60a8c1681371b0c26586a6808311dc884400d85e6562a005c2410016067c6b6800d01ae2182006cde9033e35b400684490136379a006c00d0a9a37ac6f4819f1ada377c0208ddb001602dc1e0880f0136379c25b85eb09bd026e6f4819f1ada002c06c83a88083026c020909e8017067c6b68e1d0016003604d80410251002e0cf8d6d1c3a002c6f3842d03c6376c11b819f1ada15346f48deb089217ac1e0880f0d79002e216823703c6376c151819f1ada59d402980410986002c12191e1016a0b046ee806d001a1dcc436875d0c9a442cb2b400d8016130c02091e1016a0b1c6f08195031a37ac8398dd48017130c0f18ddb008204bc0068285232a3774005880520860cfc84a400b825e130c0b6864d08620f14ae2800b1bca37bc020800d085a026c97d846f0af6121427982551bd6063c0b38dd484ab1534300928482db002c6f284c3008204bc0068285232a37740f18ddb03ba10b411b82a3013640c43d49033100609841a984f5090a11c42bd815502d900360058de500de130c216823703c6376c15196750082003443682c90585003611b81e31bb60a8cb3a800b1bca01bc0cf8d6d085a37bc2618255001a37b432685f11bd10b26216823703c6376c1519675013601043e0831f064659aa006c12f001637940378def098610b411b81e31bb60a8c0cf8d6d2cea014c020864f001a37841428777221e1f041c287bb2ce10a166f08195030e37ac7aa8dd6825f002c6f2806f1bde130c216823703c6376c151819f1ada59d4020843908ae0f0412a8ded0f7e2144327800d2ce21aec1c38de0801737bc216823703c6376c151819f1ada59d41428de10016569c8b9843908ae37b470e85930a9a06546f5400b83c6010480f8237059637bc14282c9033e35b404d864d0016109c22b8e1d025e1c2cb3f400b83c608dc6f782851bc210b46ed82a3033e35b4b3a8f650a76002c6e9854d1bd237ac0ca84731bda11342c94473850a37847b2842d046e59d40f18ddb054614ec0058dd30a920f4c2618cd51ee2026c0208333024d0a16261842d033e35b411b81e31bb601048ca800d1bba37b422b91730c9a0a148188de3202e00bc3ac9561088637a2216c19f1ada38740cf8d6d046e078c6ed809b008233540938129063e15242a68de91bd612dc25f84bb1bce37bc6f2824323c20f4c80f844d0582377484a90170eb2558488580271bc652d49e88f48867f0c7c04d8041023659aa197c58b02cd08b6016805f0ec21d2cb3641e383c60af46ee82372cea08b215cc3cb0049078e0f18de70082130c8f080b483c708dc1658041049237b48f080b503c6067c6b68ded046e59d404d80410cda1334264842d1bde37ac6f28239046604bc25981931ba508de11b8dde856b153c91484f8850b117475442378b1e08dc14291e10082193c1978dee845308a401687a6850b08dc19f8def23c201041429093016a377415c90311bc21eb43f3882f033e121c6b64285856247840cf8d6d008202cc15a900f099a13246f38deb1bca112c8a684d9031e06540ee8dd51bc237741b0828503ae376215ac19f056a35b219fd1e100820cbe15d9098857f0a9c3b9419facca093419f8def23c2067c6f380d50082130c05a8dd9065e095c6f6829f2cea1ef46eb864f03ae089c85c904304ea1efc6ee885b057e378219fd1e1033e379c06a8041098602d4b3a82cb0f7a375c16082c71bc20eb412687b2833f095c6f687bd1bae026c020819f1ba60cfc3e188131bd2111c42f8472867f1ef46eb809b10b641246f041e39bbe59d419f81e303d6376487d8ddc867f13246f284cd1bd6133c6f79675013608f419f90f90967112c259433f8326065419f44b380a601bc15384b3266a420c8ce802707963daa1e0c2a3013601043ae9043044a0f0470e46bdacea137a2f8c4431bc6130c87245cd8c3219222e5c3d70c91090e6f6858f1bbe090c6eb8257101a35b2121cde901b259d426385cb0be237743ac90450b9a090c6ed45f18f7a35b406c84c70136010466a85f100be3874013802f005a40840948de31bb20cf4199845d0c864a6c86745f18886378c32e90e48b9b026c0209017212a0c7c8108dd30646378416383b72159172e0208b4c84870104ab882431bba462c6ec45c7879659822c7c2531bd9153e27a85a709f10ad68f096751bbe17c46f3804100b2403c6b696751bbe0adc6ed82bb1bde193c15a8ddd20621eb441787e705723784243ce1d0136010409481270a76153418f8deb0e6642142e687e506a615ec0b6c16d1ba911ce6f5854d02510f0618f81268753050c6eb41a781b6069a197c2471bb50b0e6f091951bb90896ab080050449026e04d82419ba6067cb3d4237848a376a116c23f21f63762115c64d0d6d) (q (ReplayFast.packedGroup 6 0x21f6ab485110e5a1c9c5fb857318c2173c239d39f23390a2e0f884850af60dcc1bb8a6d26aa21f46378bc516f20a2c17386730e3231c49a4886910ce21cc9ad87dd1e5e1fdc239487d94da0dcc43e8ba1274e25f243ed35514da21f460b8ff713b921f69aa8a6d03e21aac242837306ee1cb41398211264a1864145867305ce14443248f95282e52ec7748027274e4d244c889d913be1bc41c18faf0e9e0a8443e447385ce538c239939582de531a239c2e70706538c8349279031e11ca9aad56903e148e61ee85ea94db0de456281f106f255a45368a9ea27b0e0c9954a77a09e2982536c1f106f21864242837306ee1cb414586730e3221a443388710fba205c797883b042219241ee85210d962a0c5388ac714da4e54a714a6d8b56173c53693e10bea29dc0df894494db29b453f927915790a2e30c864722e20a2a880c9d5157e319c9d38cb09fef0f842f54a6f837e461a502ca052ca507c61bb837306f21aac53781f10b9e27545cb8be1157e32cc6338c9f17c70e0c1738109288107c653786ab090a1444396951106f20dcc8bf85970c1e3d64ac28551244e0f4c264913d0dda3de40f886b113aa2e5c55f8cb31662319c084935483e30dcc3078f5902960de41bb872d0e4e1a8c1318be3247207c25f1c14b032e182c0f8c1f113aa2f8455f8c9f196606fcaa54a6f8e4e1cb41b9916d171e2f8c2d58a6e97c71cb41bc8be726c52e3e9f885cf22012dde1c1954494df1aac1bc837306ee45b407e8a6f193e27548b680fd06f20ddc5f08abf06e606fc8c38b9694df1aac5f18b9b13ae328c56081bf1f061f343cf883b1fee05fa0f8ca6f16ee2e3c4bd93a91731079e36f84151dd2079c0f88647258a1a8a9bdd37b13a9531625c90aaa6ab0e249aa54bb82ca1672a48c0f702d5150628285bf0a8152361c48fce96471bd43778b22a06731e464e42af838a40ca069c2af01a54efe37c93bea8c71ba4b24447988f258a29cfc59f273d50262259666989b1b44626428586f20a1286ec0db21b945d62d4946288eb167c23a46418c3250220f4c1e90c8113062609174a64f1cf4993512b8b4244aa6fac0691be951f628495cea8cb033cafc54598b4a14e2a29c4b928b13e8e37c8fa2962b04d458a543f8dd65312a09cbf32919483e2d3920ea7f7186c9fd53e78b46504a991c2fb27cd020e0419322a8630f2ca7352c99eca4b2425653d18cea4d6a977c6a10d4e133c977538b819636ca7b4c04b1ed14d8e0878113009a45da99bc4592a554c5e02a819120b54bee025810ea5eb01241e684a108293aa62608ea8a52702ec949432f834603ac19752ed8b4a1cf43034c4d8dae1b7c62652cf8b4e13a41ff84a8a0230f2c80844fb8aee13ec4125033a98e419481948798b6e21e2963c5b724dd4ae63ee95aca0c3418494c529b8d1a1192942d0af08c949be0df926aa4cb07142b585f4a49b08ec0fa524987fe48f63499316a29f453c36e95d8a45f06e4a6351fd8b4e44928fac68b10a5476e2d28606a39f47e428490a7a14e460a8e0c10325da59128dac1b91e5a468e83294c6a33b48dc27a8606a33704240bc51938822105c0248f5aa317326c0a989dea29b131c27c41878312061c43d513d8dca1c14aeb86e2a21f005c86050f988fa577428c8111009a01149104c558ae2315287ac6a70d4243ce16086c297e715e42b2857117e5411e0369046a1970d1408950a78c0e429c30550b9ac5643ba196c11d065942b608e8c52a13f09bc0fa509985ce0c3284ac15303720dfc7f8911f2b59424e2d592d0a117054cad650818b62209283bc04d20493f167e28328a0e70bb442e504b8a224502824c81729222172239c30729c6038c86294e308e6462a822c2bf207b1b74acd503b8dde56420a3c05500a6051a819c5771fb53fe6741887f110a1f1c3fb8f830262531a7dfd0d116813e468fa8fda9e8b15cc7ed4f438aba4a6279fc38320a5387683a86a69bdf514c5fb83e3184537b627f86f3239d37ae09b81391ae137a60808107130d379e828830f1bcb040408389728d9b185437e86cc84c3186415f85cd2442011c14682609bc7489c09191a29b4321fc3ee88271ff105960b2816b0346165a0b6c4bd02d900ce0148031006636826f0d0ef085d377e00a801f0221377605290f29bb7007c01194172276105a54ec31b233525464a8810302022a726ecc049219d2d465a88716975f1cfc917435586fe0e245d7425d81860eb41aa825c9baf03bc9b14dd586e609a4b10938a9ba706eca184d6da59e1ee266ac04525e91e56075879498f7032c022808a98a704040a2943f1f7531368778432982b1baca5c86e295d32b4c5744a3d8d5e1aac51e48358bea20d42c04c0f8d4e0a6c265924c973f31e4656412f825e2e7c33d8679195d2e7ea3e8cb0969b008c13882c1258521b61348373053521861bf81b9224521469d78fbf26c120be1bc94b90639204620592b4901f1c94258480d8372040499b480b837248f2402d1fd0c791fe63778c9a8fcf008400b810e8fcb040c083894c8f871f0c081810712a51f0e4da8101153d1ef63de89ad02022a5a3dec103020e252a3d3d2b90f4e15c42bb8c4c8f6727740808ac48f4f4ae43d38c7e8f5b13a40ea47a7a57215ac6294795832e059a3c8cc310d56324a3bcc5b118f91dde2d68c888ee3323ca238c9a8edf) (ReplayFast.packedGroup 6 0xdcc14581e706f20ddc11a81f106622a4c2138c450c7e101c5d88569176d101e339871510ce3cbc2039279184d18fe5b0856916cd101e533927915290cc6549867310f60cc42038bb116c226840df8c3a86632edc1988b66880f19cc43d93a9135107c611a89ab17ce173c2d5837308360a2c0f385110e5a54441bc837703e24f94203863f1526312e2b894f08c7f26a431f8c450e2e21a443887c71076312c5a0952d14f1101e90987b505fa101a625c33127d62d9a198cfdf227a309a0f8c23513562f9c2ec85cf0516079c1bb81f103a213dc06a854d06f2109c7c481131896388c6be41f19356107c11a828b03e2083c20c824d08c907c63968be70b9e176c2ec81f1046a26ac1988465220e018c7fc43318e5a2f9c2e785db06e617640f889ab083e08d414585110832428c024804329760cc414b423593562f9c2ed85d90b9e0dcc20d872d0e56409c23e8ff7222608d425492ab08aa0a3c14980850d4a096416294d8846b106c288872d2a222f9c2e785d90bb626ac23e8ff722263d249b28f3d046936367408e57026e3632889c47d222545fe654856b18dd08d6910823505260962889c72d21ca115c2544ff7850e3d3435249ab86f2106c5f385cf0516079c889834922fd26a64b88985128e26ac4d482e71fed45fe6328c4aa2272f9c1b9841b0bb61cac813872d06e611e45f385d90861419e1f285eaa04f144430f959b2c9e48aa7fcc29704c653627fbc6ef227a480c5b0810912e13f7e533913d15292a4e4d4863f984a2a4c084863e98772efc613cc3b13564ea4613487b94f2299c54a8a93070621ea7cad11316ed35b6395866b0681312e54887c318464d3c6234be7883614441b9872d22fe183c9134bbfa3463f6a587d51d233529de4c08b7d27522e9243ec1c5037225e2259cde5269d106e14581e706f20dcc1bb872d0e4e106c2598b4f10fa2f9c5338b6112e204249e1939d14ee2d9a43ec7270e5a35b443e8acf96f225f40848a7090fb2e445d1897d278629c2259c41b10fa0dcc1bb872d0516079c1bc8acf17d62efc1c48bb114f2261458781090b5612cc7c14bbf90fa49241b9872d10fa090c88284790861218e4318596959f0dcc396841b159e21f41bf8b0f0b56312c2e78bbf1955312e1bf82ed1ff24bda5dfc72d06e621f420d837f159e2c3c2d5828b177e4bdc43f8881110a1f1c3ea87f718952efe63889df037e04249a34b0f8a2245fc2cb814b0c1e41042a88f5903ee0f4c2648f790c92114c3234acf88360dfc396837303ce0de45678b0f152a251c5df81bf0b56486c8bf87f102964ae2587c37306f2079c43e841b159e1cb42888479161e16ac2cb924910c52c3e563926f12a52b3e3968727152235b455c441b86f229841bb837306f2079c145887d1f2a1c9c5678ad112b24ea420d8ade959f0ddc1b9837903ce0a2c43e8f950e4e2b3c58d896b2752106c59e4acf86ee2bcc1bb837306f2079c1458f95159e14444b381bf2a96052cacd4acf961e2b945828a5712ba2f8c5674f958e5a1c9c7ca8b0f15ca2c1452b895d159e2c1c08485cf0c1606b48c34f958e5a1c9c5958d6d88f2440c2e7860709d2218a43ec28b03ce0de41b983770e5a21f25f3cc2713562a545b78b0f02120b941bf830b0f8a1f1c81f87f12a9e0ec40a581bf27e230ea5dfd2f724de21fc54787dd2a7e4fc253bc1ad29d521f643e8beb18922cec288916b2b3631c465589df17462b1c0a581bf0212553c88f817890fb144443e8b4f177a2bcc1c4959b2282052c2d5904f20ce3f3a43ec51110fa16ac8bf85970296183c2a88f590dda1c243828bbf070a29dc3e28be694ef3cbc81f873714ee1ac493d8b6a977f2c5c598896715ba298459a8b3902124f4243ec87d10fe1f1c3ee8bbf17cf11f45f34c4b85ca0e148a9905907611e0e813878297cf2c2c61189a72a8e2a425dfc5110b3a440c0a58a7714e22de456e897d172204249e14a7796ee29da43ed2f716162b741c187390e7611f437b86b122122cd2145c28b10fa4a1a537cbe1172e0abc659487d851614441b9872d08fa35b2432c087021d0a2e1b9872d22da1c9c5c7886510a60a2c0f3837906ee45b407e936317ce16ac31f887d177e2a5453c8a6f14cd2efe5df86ef18963e547c182e70f8a3cbc93c89852a862eda7cac57716cd312e5df86ef2706480431b897109f62d9a5dfcc3b2b462dbc2bb8fde94df0abc547487d97722da462082af18690cc61bc83770e560a1c1a882590e1a0cc434f86e290cb0a2c1b9872d0a2214c48b68d6d08a64f6231fca9313522db45df8c3914de312a145c72d06f245b49b18be70c32152c14540d38546075cae480d285170de4395931f2b7907c616c82dd29b1079e0f895670516079c8b6447399524c2c4ee41e78a220dcc3968d6d03e20a2c242963f0e5614c4207863f07f611cca5181e70dc5218e288917f0c1e2192239c3730e5a0a2c0f8963f0a2235b439586db10c50a2e0f8828b0e4e106e382841a851707c41b9828b10fa11cc5bc8ba10ada55a45ad487d86f20dcc39687270a222b1454f856d0ad22a2455c93f10b9e181c3078f4b08ae436a239c28b03e212141bb872d0e4e11cc4ee8c6f17d2042465c9187035a06fca758ca888e714441bb872d0e4e21f42b48f952ad211cc9ab4f958b56173c5ed89cf19560424536d55324f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c7a09465021e398c0a48eb31c0203b405c82b7101a199c80e831f06fe1d7a234c72d0e4e037c30881e706e6175c0b4815502660de41bb827316a62e340dc81011d0e38cc0a781130a12460ca3e8f410eea51940878eb31b32380407680b900520adc24884688ebf0e847554667853e0a941d28eaa88d323c44768b6f10ea0a7ca3942b78e5612f475f86631e91037e0f383730bae05a42d5815502660de41bb872d0e561c9c13981ad1bba18040e683a5016e034406580d7056e23b45c681010966053c06f91f91c9e35ec0b9800b1c7e2df401482a51faa0e0624a84b510e9037e09981e706e61c9c395872d06ee0de40aa85d7039a032c15b8b8d0b5606b408084b3029e02dc6ee83a50c02175429d81130fce14248c1947d021e3e3406f80ed08d205fc3da87cd0f9e1e2c4398149028a00a43338f2707022e92333c5d50a762b8408f870d245a0d047ba86670ebe10c421c805e8f6b0ddc1b985d7074a17547dd830f15c207dc386922d0682187cabb8431223643445cd86ab16dd11a608084b3029e23b4477879d0f323e943c48fb3061657547dd830f02920514365811f005a16043be84670e8a3d6c2348b6e896705e43ce87991f4a3ecc7ee42b78bae37741d28601035a05a42ea82b717ae054c080951d02f10ade0d682b702260404727800b2a3e31742f5849507ba075461942b7835a14248c1947d23f2043c07e8f8d01da0adc7478153071632741c0c7052b1a3a0437142b7a3f203f4284918305ce0dfca8f8b270e1a0d04abb8853193a1fe490141558266079c29d837906e60ddc396872b02aa16ac2eb85d502d22a1c55a88c914ea231c0dc951702a62a84743947d23f2377430081cd021e03f47c691b3074a3a4c05b80df212a3fc472d8e8d1d1e1e6415283811f66407425a858482ab04cc0f3837906e60ddc3968727171e182c0ec81ad0332066cac28f59150e2ad453a951702a62a84747922d14a904ce0f3837906e60ddc0aa89570e4e25044a1872d0e560adc4aa87052b1a04cc0898509230651f40abd5d1187504ce4a089430706252c8fc89490266181c30885d70baa06b46ee910d074a531c7098ef50fe2125440b89471fea4aca099c15702650ade3968727184d055e08c91f9129656341a4815683b348dc84b41579282250c1c183a1127e390c17686fb06563a0c348824f0fa615f491a86311d8504ce4a089430706055c1d08e431ce604cc6f4835082af250c3868157035a180406c8bbf2b0a072c4aa84c321de066cac6834108ae198421841578c1616ac89e834912a905560f3837906e60ddc396872b0e4e1ed43ff85ab02aa0df41d0815726560d244bf41578e5a1c9c3ff837706e61cac1bc81e70f6a16ac0ab913d06ee0dcc0aa83a1069227720abc72d0e4e1ffc2eb837706e6079c0aa90bd039618441d282c7226a38d428491831e821a920aac37303ce1ffc2eb81690baa1c9c395872d06ee0de43da827302aa18440ec8509230651f48fc877501fa043c00c80e901da055c7c187cf0f8e21cc3f88fdb056e264c382958d1d02528a15bc3830966531a0abc53b12da0adc7558e8702ae398a15bc2b7096736dc09b8e72856f0eb41c28d8512b2424438682b7068107662eb81690a76044c6f281d90a9a31120ecc1131c6a0e0c0ec8e43096604f46f4d58d04ae36da6f2ceab1c6637941c18de882ab0dcc0f387ff0bae05a42d587270e561cb41bb83790f6a14ec13981ad0c02073406880d71cae044c6f28e35298e0e0caa591870fde3bd46db8edb00d61ef4797805302aa514c39d4de592ee25cc6f28c450a02148c08c93b09caf1754284918328fa47e407e810f01da14240d6872b0e4e152c3718e8110a625f41739187280e264a3ffc7270e561cb41bb837306f2079c3da8b8f0c0e48dc30581ad039a06640cd8de70a76044c62287ff1c6b262c4c38de9036d1ffe2698bbf298e0e0c8c384b30fe639cc083958d0ffe04cc3398457089e265a622c96d1bca389c7218e2f02af0e140ab47b5939226041738e350baa31144dc8509230651f48fc80fd021e0c2c07687cf10e6395c3718e8110a627847938719240625ac37889db084e1ed44cf867b13ad3a0632c90e49caf1bb4382871713c138d630392370c16072c0cc8c451372379e2848f4b23053116b2881b6987715443f38453021e13340768f70984f2efc89e88f9835a5052259c9c72c2226dc0db897e83b31bbc38b88690f8e379c0ec84b312e50766377871710e61fdc43487dd0f8e0b9c1c18f831f2a2efc89e906906ae3ccc08387bd02aa07042e082a703b2223482344bb974a54bc64e438b87621fc43f987c710d644b20dbcfef23e106be5f38c2717aa2f1cb088a1511f2054c28092b72a2e205440e81af036e3ecc81f87a10f9e161c2c195452242426425d838b09224a42613cbe70dde0404900934f16852f9e4c589871326418c4a14b8f8e5a1cac39392370c16065c0e64b619f0606e4aaa4a95971e47e2549c3850706294a52ad4dd14e926ae532904f14a926a625f82a7031206f43a149a1820207c243dcfa510f52636a7294e290f756047c18a848ef71dec03f48559d9a215476c486386fe56b231fd37d1589106e1c1837f12d5101e4c1856713190cc60df94c6851738d4a9d8e64846b144443141f18372461a0f3c41b069226ac5f385cf0b56) (ReplayFast.packedGroup 6 0x199cae887e70eda067ca5a8f5b1ada12cc245cb6b0d562e5a0b8c17106ee072a12ec17106ee1cb439381d882e31c340f3872d0e4e175c09286070c16489cac28f591bce066c28a85130682037c8658247046208e40128f4921da01442748603051e1a9a0abc37706e6097424581710afe1c9c395872d06f2079c0ab91f901fa199ca3e827309ba0c2c3e287cf207e21cc2e4878313262f5447d87808f070c2c3e788730f9a1e7c3e28fb320be26545eb8ff102a606b430585ab0b061b147f545c996a6417c50a457f85c60b94173922d159513761bb872b0e5a0dcc1bc825d02ae09cc26e8a150afe2d2c33d86ab1f7e2cfa26ed1e106ee0dcc0f3825d23f203f4395872d06f2055c24581710cce51f47c187c5207e13742e48bd50f032fb40a9954515ea1db6916875f879652d22e4c25d06ee02dc2bf85c921a22f84398c6ab177917262bc8baa8aff19cc0b8931489bb19cc1bb899309ba4c544c744dd8cf61aac4c190d1130905c630f825d0cce122c393872d06ee0dcc0f391f901fa3d2430881ad169e3e0c3e68171132112ce36b85092c7e44bc074950a89170de41bb8a8282af199c8fc947d0a121c140ab958c88d31c14ac682b72b0a11a215bc60b0332076212ec25d0e5a1c9c305860703ce0de41bb872b03b202c40cc819b2b0a3d6424584b309d20ada259c3510e1a50941a0823921d9122e382958d08d343bc22b868b21d9106e0a98109161d0e96360910887034f94a1142b7884e180c87a425d816e079c1bc837306ee1c9c13985ab0bae05a412e8bc30ae215bc5ea82aba8762ea212ec1130e4e09745a18a7b130e054c1738101053e2f1c2bc84b306162e9c0d687c50f9a483c7d9879f176254c42c2429f82025634259814304ae35d212ec72704ba26542b78be72876260a12ec72704ba15c42b78a15052750ec59f425d8a020972148c25b29990976541815304b907be0a9850103dd09762c18109229620a20f7d2312b5907360a984b282e7021c20087ac82e31e7c7f88bd282ab04245bd415186f20dcc567414d94a625640848ad08267298c4b58109163503d602786432059039605e909c81bf080c1078024817b106c4ca838912b502de0f3837906e60ddc396872b0e4e09cc072947d23f2199c08787e7003203a407680eb01be396c05b8775029a364409b8e86816f015433385090c0e184474985d70baa37740e5910d074a46cc05b80d11bf63a3c7468d91054a064401483811d22492c24290d1017a3a5c331843081bf03948fc837928fa043c07680e90cce04cc0f3872d0e4e09cc07a814d0c0e175406f90e50cb2518a06fc37704e60de40f3813301ca47e407a8ddd0e4e1cb406f947d021e03a40a686070baa175c8868373074a05cc3f38019039603448d9806b01da199c28485e902a205c40aa924b21a210c40d7c61f28c5054605b853b08ce054486a86c30d36518a0a8c46702e601ac0a88e1b1be235c47108e111c26385c02a844b1ea105460a8809d1b5606bc24588570eda204c26e41af9dea0a94773419f8e5a492c30f90d12c5905567718dc51e1e3c34029945282a305cc0aa84b502a105ce0c6818b1ce5054673d8dc71e2a062c25e815082e31cac33186c282ab01ac0a88dc71b12122c02a874c82a301ac02980290ee60e043bf8e7b1dea3b9c9238385200d05367a38de681eb47e4a3e810f01da03a400c86670a121cb439587270c1618442eb8f410eea51942a58f492946185c808848528e60a7c07a8e631d663664700805503160adc90b40f582e237ac6f840e581ca15341b981e701ca175c0b48379022604cc1bb872d0e4e03d485e83a5226a072c163861102ea55b435240f586e6079c07285d702d217541bc811301be04cc29d83770e5a1cac3938273029a18440d681cd016e034406580d702e605447178e271c7e03d41528e3906461e0c923415182a20e0c0808a7d2a2e29ea07ac72b1c5e389c71f8e4f1af6002c0c68055054a00a41c08e4d02aa02f442b8e550ed21dfc0f783d301e905562428493249639220a6c37303ce05a41bc81131e8e05d4038956d051e0a4c1489465019e02d40a682c50d4905360a681551d0e04c472d415580d605bc0718e631d563acc74c8eb11d4201541e38035033d05367198e2f1c8638dc71e825d1c7d03961bc80df0266079c1b9837704e62e3c39687270c1607640cd81ad0226039474a8e8f1c5e1cc4399810102060544a3b8a7a81cb1cb4393860b03b206640cd81810c0e044c29d80e502a61ef47218383071229f45758349035d03960a88e431c4e05340728b4702b60e14a8041518202040c534414d9ca2389c399857f1caa393434e860308f655b471e84e92c5a0aac326866d0f0238e206fc1330bd2079c29d837906e60ddc396872702aa037c5c786070c1607640d681810332066cac281011bce044cace8e2f1c86389c728814d171a2df42bf91f1269e393440e8ba50c0611ecab687cf0e0a5634993962d1f7619841a08ae0829b0dfc0a992470f0a172206fc1550266079c1bc837306ee1cb439385d702d2037c308846902a20532333c509230505460dc810117ae054c71781130a12460ca3e8775021e03a46bf414d88d21cb439380df0c220dcc0f385d702d20554099853b06f20ddc743806b02a605440a68bd7020238cc7c181130f9a14248c1947d2ba2)) (q (ReplayFast.packedGroup 6 0x2f0c4c3815303051e1605b837717b60544071817b1f061f1481f80b703ce273c3c18153191d1e0e5bb8caa8f0305fc152873b9066408c815417b86e602dc5c8878106e61cec071815102f615a45bc417b86e64d3c4b981bf02f51e0639d837302a2038c1bb93a116851dee1e594ca818306ec0a4814502f205fc2fc80c1005a491c24a877a8e770ddc1b98b4f03ce0dcc05b815101c61cb439d87810ae625bc868963f12e21aac4bd478192ee21f43c092030dde26023c0c6c70e2e21c441d916f13011cee0a880e3037e15dc0bdc17b0b930ecc83787f1031b1b1c934417b86e617240bd93830dde2e8a0bdc1bf07160a9431b873b0e2e1b1c18587cd0f3e20ec0bc817f02f64fac2fc818d096e125494980071b451cee43488710f361f1c41d817f2baa1b162fc84951b4517260df838b054a0dcc1398719270221a4438879b107605e40bf93eb0bf2063401880bb096e1254471887489bb2b345af42af8d562daa0a8c4dd02a202dc0f3837906ee038c1578a7f155a06e47f8879f0fea531c55e42af82a2079c1bc837701c616cc53e82af156916ce0dd857702a63fc43ce87990f4221ac3c48fb3207e20fc38b8719028e052441285f90d8a1b1c22580c10b6616bc2c3835906b601bc244965483b715a48f84151816e0de4396894d02a215cc2b4894512924344b1f81da82a305441bc837312820ddc4a18bbf12ad05461bc80b7129a0ddc0e2894281c7097c0f3837901c617243de40e386f202dc071825f0e7605441bb8a7b055e2a822e4c0e306f202dc12f873b0ad605441bb8103128617244ab473b8fca2a622dcd4b5004a189c91641db929e1aac4a341c7802256fa0c1c35b036a060c2c241b588ce096c86441838b622f22071c10704be0ddc5e2810101c505661c181cc81c7038c2bb80b701fa1cb48a88107135d038e0a882e7016e079c13980e302b2224c4e983830dde2efc89e8fdb0b823e447ca818310d221cc3ee857d0fee0d5c0ed90690542030c823415982a2079c05b80e30b92277a071c2e7111e22444e089c907062efc89e8fdb0b723e540da81c710d221cc07181590fba1fdc80c83572ba641a22eac24326f517262d8913c8aff19ec33c89cb048627320a8c0fd0e5a45440a844dd86e60de453842a981fa25b4532810922a22d0a12fc72d2bb507764c881011505067e15481dd04bd066e265848282e30dfc17691d306161f1c3f880cb82720ec205bc377016e0de4065835082ab29cc0aa897e82af054c5b04133837205e205bc0cb03ce0de41b983770e5a1c9c26e80b715c22c9c4b58a6302a604cc7c181570f9a22ac305413381fa47e409941578baa16ac53182e712d62c9c0a9958d1f061f147d9903f0b060d6488b850104b62f3c33385c71d021a8a05bc4dd02ae02dc0f3837906e60ddc396872b0e4e15fc0b885ab0bae05a40cf89df06fe066c3f881b90761067e4ab8ab5212a040c07e819e83370bb43e387dd061656b407e815323f2066a2bfc4dd06e62e8a26ec3770e5a1cac39384dd0b5605c226ec0cb2b1a1cb439384dd0cce473c2ea868b21c913761b980cb06ee0e840ab80b706f2137493583852b1a095c089813f028635e226ed58d0196055c05b837309ba0e0c56886950ade2b3226ec3730196055c0f383790afe044c26e457f829a15fc52d893f14b2054c2808583105a20ac3f18883131915fe173810712be2c4c0a994e30fc21f8c415888526e6160a26ec37301960ddc1d0815703ce0de439687271c8a175c0b48e2b09ba2b54529895915a214042bf87c50fde205418783b10a4e18ec0d691cb15b21844ab6828f219115fe7978fb30e761ce42c086b10dee119c8848ada89bb055c06581e706f213744b0893f1f061f143e687c71e5e3ecc40d87f10e761ce483486f712be0a9c28085810a4e0f1c246880689bb0dcc06583770742079c72285d702d238ac0ab837902a607c452d44b38bae24d20cfd1f9033d0e8e6bc813b1c490a7e09c8d72833f067c550425d8e5a1c9c26183a283b3054c62d8109156507361d8906520bd066e62e81091569032e065870d02ae02dc0f3837906ee1cb4393834904ba044c14f84b3039a181c30581d9015202c4092819b126a56147ac83410a2a144c1239509046208e40128f4900a255b487a41cd8b5607344dc857113c107360dc81cd0ae2327420d8ac8839b2a840e68c5c89670de4234d65113720404550429f86f2079c05b815701960d2412e829f2c221bbc23485ab07063fb444287f7027e531a234c3792c221c341bb872d0e4e182c0ec8125033656147ac8341043e092411c931512a2283491a429f8196055c1c1837906ee079c05b834904ba044c386872d0e4e0a7c2d5860b03b204940cd95851c4a0d04123813b1af10a7e26e829f0ae211a44a4429f956625540dc829e84bb1c34284947d23f203f408780e90aa216ac12e84b309bb29b48c381b913b912ce4a98469870606e414f8ab32aa23fb214fc38302a63fc43cc8f2f207e263212ecac723f203f47c189df0f9a1e7c0dc8ff11935074600c810e833f31744dc8153053d032e1a480ca82e311a430340cb86e6239c3968727019618440b8947d0cce1db430f8f4882e30dcc05b82730965032e1bb825d03a202dc0f3837906e609cc0b890bd0196067c259cb790ae23d820cfc5d50e1a1cb4284947d23f2) (q (ReplayFast.packedGroup 6 0xdcc8cd879d0f323e9440c8fb300b6475453b808d2131016ea928b8a8063097c0df80e303ce04141b9803118b62dec0a9837301c6041412f8b7b0f0a0552018c03104be038c0f3810502aa06fc08082230fb500c60f38373020a038c5c5825f02aa14ec396827300b61b2c17282e905d600c42ba815116b900c608081bf03060c3c01880c10fe900c608081bf03060c3c47488eb1f9a0ecc152817b106e20e43cd878902f205fc0a2814f017600c4923901d0b7a1df441a846b0e8905ee0df817a81831e2c3cf883b0181060e3e6883b02f745bc5d2405b820223a40df830b28821f343e3878b0f3e20ec3f8817902fe0ecc0a780bb054a05445ae85751ba64fac0a485af00b621d20a8d63f21a22e643558b6c820b097c0aa8151016e0de41b983770e5a1c9c0c181b7052605ec08242a99f8a0ec20bdc34902f6088c56893e916f9088e08084ba82f7044c0e7856b2619041614981b70e4e1cb41b9837902a2060c12f815504e650ec15482e5038a47b44cb89b312e615d437f837f02f63f34a2087c90fba1fcc3fa81051e421f5441d95350bea088caad857c855326d48f682e7069225620bdc1c50fe205ea149c25f036e079c393872d06e60de40a8818302aa0a4c4bb82e7135a041ca20837f06922582149c7270e5a0dcc1bc81510306097c0aa80b703ce0a4c5b983490f7a15fa149c155021206dc12f872706e6079ca1d829316aa0b9ca20837f06922be2149c3790e4e1cb40a881830226055408481b704be06fc1bb80b7039e159c71941b783ce02dc393872d06e60de40a8818304be05540db89c118ae2e1ca1d8c010ade419c1498c8c836f1c9c3968183036e25e45ba810928760d245ab949f0ade1db418541b78e0a1c9c15489af020e1c840db856f0d2a2662154c15302022d8212fc0b706ee2f6c0f3837702aa0544071837906e61cb4393825f17aa262c5a3818317860aa45e882ab0ace419a154c25f03ce0ddc393872d06e60de40a880e317aa060c5e18b4713160554a178ba90ace0a4e91c934484bf038c1bb8be90e4e1cb41bb837902a2097c0c18bc484bf02dc1bb815506e61c9c154856704be1c14390829308361a54203441b82a6106ca9285ed28b61f1212fc51d01c602dc0f3837906ee09cc50a899302a6097c7e8887b10510aa6139837706e60de40aa872d0552041c0db42a98a760aa48f8881d102e1e3441b943723e620743d087cf020e3e0c18780c112d91db68f391f082ab054405b81e706f20dcc1bb872d0e4e05540c1876d14f629f44a18a7f14ca06ec3da476d8e4e1cb41b9837902a205540c180b703ce1db45388ab915622a7c0df87b48307060c42947b58ad6545a0c1d15121d6060c3f3845329951db61bc89528eaf29f44a1815314c9060e38285090ed905561bc80e31589054607180b703ce0de40c1815515762acc0a885b1159105461bc80e303060dcc0aa8a7302a2079c559815306ee2a1405b8abb037e1d5c5398a8507062b2212fcbdd17d905561bb80e303062fa40f383730306038c3da8b8b02a202dc5c981bf04be05545d287e10f9a1e7c41d817f22de3d5c2ba849516ba43445b647e186160b8c0d747b582aa02dc07181e7030605440ab81bf0f6a1f6e8c38c9c8f6b05440f380b701c6060c0aa815709775474b26415782ae3242246cfbb1f7a218a12fc155016e038c0f3818302a20dcc12f408d8a0247c47e891110a4e159c2d7848d0c7600e4046425f84be2e4c5c58b7b037e15ac3da883722de12ea3dac5010f8e205c18791f10a4e159c1ee863b16ba484c5cc425f9f061f143e687c7207e1e7c3f881d902a632441988c9c83b32ddc9878cac82ab02dc07181e7030605441bc83730e5a03f40848783037e097c0aa81d90f0b552c6394783a2a2318a3b6d5d10aa117561bf87db10c515fe1738c5716260dfca20415181c6079c393815123ea271a0a8c0e313ba0d240a8417b92e6531c4dc415186f2254c393837706e602dc071817b0e5a05440c1897f12d20b9c1bf94372882576c4db41838e4e47d20bdc7092a5227420a8d1f51325038e2bf818302a205ec07187850ae6482c33c867b0baa0ddc5f245d586ee090c5f045b39fd23e0a2bfc1830af2060c0f380e302a205ec2bf85b31f061f1481f80b724021fe40a987828b673e0c3e788730f9a1e7c7a2918b261d15fe0a880e302f6060c05b85b30afe4d6c4e945b382a2038c0bd8f830f9e21cc0c184390ae63d1438c8ff30baa276a0c1c15102f6038c0f383790e5a1e140c18f830f9a20ec3b685b30f6a1f84b1f90eb22a2434420285090fde1ffc087801f0aee0714aaf8de28fff225c355888a8fdf257435589648fc33e0c3e387f11f9a0e0c4cf47b59f061f1c3f887cd0f3e0cc4b268c070e5a58fc86887908b670544071817b03063e0c3e6879f0f0a079c3da964d0b651ed607181510f0a4e844da476d9f061f3c43981711e4d16ce9d08f830f8e1fc44d6833118b9060e3c2815101c60ddc0c193a117562f140a880e302f63e0c3e7887303ce0ddc39690eb080a43443f087b50eda263c2d98bd08edb1aac9c888f31776187c3b647e19f061f343cf87c51f660b9c1bb86f524061cc44c78bd11772054c7f8817d0bda12442c247b595de1aac572418383ce0ddc3c2815102f6038c39681832c7e2eaa0c1d3a11f061f1481f8fb305ce) (ReplayFast.packedGroup 6 0x9521cbc99b15fe306455188690f8e06c415489c7072e2a2417288fd06110e5e13482df06de0bcc973958306fa0e5c8cf8f3508ee474247ec1f72af9223e13492c12ab2187c35382df041e1afc23d81bd873250420d8c2a915fe06c460c81bd025e30445d5863f0d5a287431b888f2ab106f682f886710e63cbc3e887f7182223fc47e8bab151226741c2936125ee1ab48a9921b075e12fc0c981bd28ad06c65d58c1905522bfc0d8812f133a2af44cd916905e60dc4142820d243e06e4965936d28c615945fe4abd954a4dc20d8caff183230441c2905f1e6a4a5443984bf0fee267490d81b1037a51ec47e88ff054e1ab43a14ab5871254542d881531b412ace28094551f052ab628485a5214e47e254ac5cf04bd25b62b8896c85530aa460b460f8b7e1414307435587123cbc81f83551f9d0f4e08e955686ab16ac1aa95ac86b349ac2ea85ab06ab052c96842a986aa0aa41ac8b5b18322bfc608863f133a4fa45d58745180a168437784710d762ff41e98a248e8b0e240a9863720811af62d292288c1f4734316944285530d2c57f8b5b06b230641c491a7025e19cc17686f5133a2eac2be81b9055249aca3b8fc7043e16ac35881190a7a1d145fe435995fe2d6c1aa83591832267482f929510d216ac3ee95ad0296054c9688c0487a71cfc54a4355982e2fdc5ad83551832304457f860f0c7e15c41e9460f96b60d5460c8aff05da1bbc4ce8a8902123faa1e9c2ed0dde481a1aacc1706aa0f4c0978bf70d7a4d5c2ab8bfd0e124fc42e7860f04bd1af61e98b5b18322bfc8d3857d06962eaa1e9cbf706aa1af42ab935717fa167c2e7910307a608d235ecb5b1832304491188690fba1aac57f904f2b96052c12d904517dd15f61c482ed0dde106c793905d10d2219c4398fe703121f743e887f7097e572c194906901861af21aac34b06a90d661c48c1886ab2acc57f8b5b1832305c55686ef05da0d547f3871710d20d64602862b0af92ace60b8355154621a43ee8aff16b63014845899c86b30d545ac8afd18060bb41ac4aad982e2a962b88bf695471c5482f86f51605137635f86c101690d5626e8ae309ba0d5459f4a998d7e132488444dd89ba0dfc5668b02950b39cc53fcdb7026e3aaa53dcf65221129de0dc8c5294eb13f4ac44a738376157c8564a6d9e4a14ca534cc130aee30224a6c3790a6e2534287850d04323d3a52cc2d92135294e0cc812c9493029c05881ca946f0de48994a2d9b0628b474c813b1cb928b66c18d92944f36147524a258aee302a50ac23324c528366ef831c941341d488e49db8372040493a49d3866e565a4e6d0fd0b3512360a9848c9393054c95b91472b59266e60886ad14390d6643487dd13360d624e3cbef0d563042474c37311d1270620582c8936f1b7c17c90b30d4526ce13493db07510cfe19f840b2441267e8c98fa0933326641b0959a933311f415f86a50c3e43324cbd1410dba168c23e82bf2b72166a4cacbf917e2304a319c8190c660092164c4152b36058c164481da0ea1b8a0c1c20528ba189440e41578306055a4c6cfd30bf1262e0cb81ca930f01c408a80251e4a260e1fb953c92f331ec08790370225069e3be826907521a9436f9583034d25dea5e812892df169c1ba496d820e48024b0c55d1f3d25364a6831c92bf3cbca46495d863a1b8496c495b8b4245924abd5790db24b623acd0170eb255824aac57b09052546037806b1cb125363708536928b0b9437d838526c221fc4408f730f8e1f5482c832a92830714830493f842a55aa49ac2e5276923ee2ae906091e70ffc32047538aae1d4a478c4030c8123b693d86dd228123ae137836a91d309a48a483690dbe0be40d48f67223923262858f2a9157291c3578c3c912f1a8435382c12b75224e5b486af1411224634784030e421c948be488f8d622142445c6e7280a4cf2441c6e9294614b47b4487da8be28dc2ab8a2c90f700c414a45af954616bc55648758e461ca4303486b8992575c7b2486580d201bc6fc485782a6513a429c37306c920e63798b22906b3c9429b482d87122d3a415d4252a0d207637188198a32145c01242b7856e1542406c611033a181a403c3a9099644723ffc61926311fbe3d98ba117d22b140f88cb88fc3549463347db958e4ea463847b586ee0de44ee899113be25f47d789528f43189c13386a28f1304ec75f478582763a823c1cf1f0d451df61b98269053103ee0b1851901f51d167ac948e8bdb01d497845bd805a42aa1afc1a106be593a27cc0bf20fa442a072c0a3016213e205ec0e5017a26022d7cabd0b7e2a922bfd3dd194512ee7d0941d228111ae37490d888373c9c7989360880f532c7ac42ab80aa015c7364293807e577a12fc5110aa1088e7d48c8683cf079c2ac85711641079e58885651631076625c9334836f036c27c41838a762fec2af8c0c82f709a4ab2415797f62ffc2ba8c7e82ab1b6c36f867082a312b495d84a8829f053c61f86af1491053e3568a26820b1ab43558a2481c707dc82840c184ce189ca7a40b784ce07d2046c50f021d016e28788648063041407189dd016e038c0f3810504be05541b9803117261cb402d815701fa1e0a02dcc9102a60424a9287c50f9a40fc3cf81d88063079c08280e31932041407183730062054c5d0403182aa00c4084851d04be06fc07181e7020a)))) (q (q (ReplayFast.packedGroup 6 0x4acc5584c019032057c6dd4bffa21e01925fccb3127462e5a5f8c67b1965106e79388730fee106c25f936d28f6062481a4bed8dea0b949044be787c230f25eec12116612f5e63393a913a92f56a2e800c97a307845994bc9949218225e3c0a705c12eeea518110895b02142564b8d866a0962362c51516dd192e5388ac70d8a2a0a0eecf250a6104860ee86730c324c5486d81210812100c3258679143a1abc5f7464b83ba19cc30c931523c2436c09094fb27ae2e342048c42879f460c325850d067b143c4bb412183ba19cc5dd911b042a2a7c2b881dd0ce6436c88d82150c324c545dd83cf13da2b1c0908ac30cf22f1c544412183ba19cc88d821721b6186437391e104724ffc35883cb1e660cf4a5a837d0242578a5e3c3ff17871abc5484bbb860a0f3c0ee86732916446c0fb8ba918a215945dcc7c327052ea6083857127052e9e3578c48974b28ec3578c2a9737569c96743cf879e07725ccc5710aee31825c7d3a913b10f3e38686e723c219cc30c911b21b62e2c98a93d712ee55ec8c783cf05f2225a4bbc217040e009219ed1e10ce64c949eb82170049048619e812112ed0ee605280b309ed0ed61da83b8971b185c2078b028c1b174c3064b75a1d616845ba855097171b9c30c94b2970f15a42ab8c2896eb06a4a1c4a8b86122a2c35789e696e73fec2904b6f8e1a54325b0d3a505312d7e1fc864496bb16acaa04b598c960fe489d4b57a7ce17925aac61b080d2d4e52586af18812d2e2b28571189d28be51786af18412d1e3578c349687167c3974b3f80f20a622bfc57f191907ce0f986a4964f142c2d094bb01d61672591c6dd0b2d2c4e0519432962310140284b0f907e0092581c6e91e4a52aa57ec40508ca00fc29c4af5a2ce21fa572c5970e521b8a571d46f18bd2b6e1cd839d01692b56a6a92e095a320fc8504acd821a2b5253ac5e503461672310c5a50dba188441f84152305273e2548dd9095920feae685328c7f1bbc2d88f9c8c5b51f420a86668b6b159462a4343898637820eec711068607742da812f0cea1c4431693c515b518b663690d115c916d61a3871103ba0d0c33d85b523c210ac2138c19175618b45fb850923f251f433380fd296a12cc4ce8415037245ac60282370c7e19eca8f86ad16b6452450e462d8dde1c442b8862d0c7d16d60ee83430cf616d42138a248b6b1c441a1867b107e30644ce86ef0b6a18fa41fc42703bb0d1c1a181dd15b60d0c0ee867517ca321479688730fee21c43c58565291619ec56889d883bb2b3457183470aca2b340ee82390e16273c1a2883f15ea3cb45588a7110ce0be453a4af5950646d456349cf959a273c0ee463f868a18fa566c34715992bbe075816a959b077418282390e160d0c57a8bcb020206e4577857118a220fc63b951f17021ab451d8acd06fa0ec43f8863725112bd62b28af495f316fc93c4af586860774577d48b0b692b4608081b9270641bc1d8814903fa07ec152959483bb07744de462d820e1c5c9c1920310d218e436592a283bb07741a18f2d10d2219c3e3862d068a254a316c5650de608e4385830515a226d441f862d138a25f417c854313bd29d62a18ac68c5b480453a862c95d713f496c4ad189fe041c379929910d2205c56893828c5b4144316953895cb1aac7c34adb868a52124a0c6ad149916d60808ada83bb0d0c4e3894103ba31f41a386f30cf62f6c79681b910e221cc837878b0fee0ec41528345157204049c1814903fa07ecaca41dd868625040ee85b515c70d1455445b5820218dc81d8c8883bb0d1c4a08343138e07741a281bb20c216dc56341dd8de619ec18285b503ba2b6e31b93828b6b1bcc0df929920de418443888730b6a20ec3fb85f91f820a9435686ab2ae9273e1a291c1153d25061a389df138e273c4de89910b6e2502568c6390a49271e2bb856518f91726356893a872b1ab452843438e2247842e48343072a04bc6598adb0b4a4344875915128fa3e241f98ad113aa52d407e81b915c603ac0858abf230e2e5c8a489c695c70d140874adb98ce15c456d439586861c342e491e1072a304411c842b13aa15e4659834717c22b6c0dc86e90a1251f43338fdb177e52d44398b970fee4b341d8812324e52b6e388834522010e562138343996632042b28adb13aa2b8c5f0834319264844379881f0a810d0e2b286f313aa4704633834322da2afc9b1951b01d60e52571c5650de63cb48e081b9236a219c4398c67172e207c3fb83b106fa2b8c2a08c9295c71c4409791e122f645dc8b68f89009a0fccb1289c695c30fc42544adb868e2b6a1cac395172d2b6e5f089d50372320479688730fee0ec41be88710f1615943858cb3236a2e5c17c823906820d1408c8abf0202051256ac10b00492b3617c834129aa497a41fc6e922da4d8c30f94a28d8b0e0c79945c9993e0d1456689d50b9232bc37882f9157e0d1c5f081bf0aee0404837871707164e0c13f886906fa291c3cd93b324bd17262e48345157d172611c82f9068e2f840df8577020217241c5837d2bc604640a287870f1a1e6c3e3883f02fe5754362830e95a30d1c5f04acd993e0d145cb8cb313aa2afc3778acb85ce550a564c5b711f5271e3578a46911f0dcc96a4397855206c41b7839723c204bc4e3899b05b6223a55ecdd727a9144e2899466954703ac08848ff88f6) (ReplayFast.packedGroup 6 0x586c14a441d883a108487a4907940a532457389070cf60f94294881b10e2521c38943e387c630fc6344fbf98b62de47ec8bc49ddf3b0c77786391df908d62e782349e5b57946374907a99215b457343d58c4a3d941ea889680eb01d40558f2c9147241c45142718d4e09c43504c3f87c20f9461f43e387c60f946124fbd8e823d1276ccc9318ce4cc44ea4e758d5a28c451f918114a116d65e081e7070a16d26c2cd851971314e5cc917e95df566457785dd18a537967928de49cd7179c3044c1b9db23b7413b8e14975b177463f8b9f1cd639d2580c1b1175a2c041c28c1a9f533bbc6db84451df93e7e50286ab1f2b2c2c624838916d53e2e2d391969eeb1aac5854c138dbe304c3244bc781662f1a714ce291b6d07ce218925122e602cc0f94f6b8362305a47fc3f711fe11aa7b3c33f11553d8605780a305c13d460b391789e9f534483c83669e8f10d493f86a89e8b11ac4554f3da0d632520f7cc6f1672277464c81ef1741088e7438c6f1672088c4ee4d918ae23642798d5f310553cb63128ed11ed61b0a793c47b0d4d3c3e86888aa9d03187c1d28e809e1b311c3558cb09e130f9c6374f05a052115425848ab820a22aa63cc6ad19612e7e63c8b9f206616b46454edf94a2290c5189137147d3a9655587149cf3402c2234be797ce319a362c0210d8918b633383cb0c5936c623d90c89b5f39e42a84da9838e52fa6d2cda51b5136b66d88dad0886112476f4dad9b5e10ec6d64db19d4a36c2780c5750af22742714cef5087e3bba6dec7090cb22eea519c7091f150a2e145813d026e38a2223ca331b7e113422084471b7939ee30f85129be313c42088df08a274cec28980249b9745cc92891449b87409429a4a339b7e28cc221843b1b9528ce6e184491e09286650c856f146539e605890129c0345cc2544df19b7e371a6c4ce7b1cf236226f5cdf11bd638026e3c397182d36fe6df8dc7087a10fc6e74dc79b8e11147894eeda4ba089c1518eec9d273c247498dce9dcf2e5c6598b3108e23202771c6e10a1a2b3418e4e81a35a1a9a354cf650d512fee7b291b12289055e0ab8bfb1d013b862d484ae9d9f19748844da7a3621a82354d1b10d5136966d28da708863b3a6d2c44908763692769c09b0d452b567b2865d2289274e4e98ad484e30b041384ed18d461a9403b90749b7f3c24780844b1b7d3afe0268bba9d67013420b4ea59dc23b9a6d4cda91da210fc7694e979e12373c21f95c51e253a56010801702213a4e21f90c11e25368637580fd062a3682748c4c3036d3a3e266907a9d1b08fc9fb4e87990e32642df8cb89d0315d42b18c7e9ce315d46544e6d881213c23bbc1d71c7a58023b8c7770ee139ae08e8b2c89ab1354623477198fa32ac2df87708eef511c3bb87709cd31694ac6845321d50f3e3498403079d211642287149cc72f4c5e584f317d53976a3a86089cb7203482b4e5993aa054c6494e5796ee4e547c14e55a09a022427686109b57569c2544c1fa54e1024b0b821b1069307660f855d18392e6e9a98b9a92bb0dcc17f826506d6560c11b4209a8b236ac104895c9c9f1bd438a88670fa20bb41bf832b0272448a726c25b2b95392e30b946293f327d48f889f89c93041c9054ddd9bba4432713c6df0509263e4c781b926f22f626e2c43316bf0f542984b558dc237120e4c59f0391150630b8b54844b1c4415440998df21502049c01b0449002604c80088007024c00149b38872389a1e4c03907911a3e1b989b28b171a3c2c544798b4611e230dc61b16bd219603588649c8b14348ba44878df2121a71ec2a32b91303e60786a281c3015c0704e358b4643e2717c1952ced076615381d89c5701c4b134ddb8e02558a35dc6f50d75089600a8dda812f0a8c1124009812e0022001c09900050cfe8f2833e9c4f112cb034e25ac86588a1f7c5a32bb90e460c8839087930f241f74e1b9dee5042610c6871841263e4c781c51395259608089649bf30dcc6fc45658ae215945b84e17810a4c22708c983159937ee0dc921a9bf3560c9e54de99ce639a47388e6b1b120a940eb91bb257e089a6f3c6d928d1104e37183d10a5a104a6f2cdab23053056375850923f251f4085946687e30fc42008c149bc71c4459b86ad1c9537661028213063629b26e9c6eb297e519a6e2c2f5159a2044a5c4dbb8c221e9a6d5c40507e62b3479292d89b434eac3714d938aee51c26c8c565183936166598675196d360e5f0867517c935fe2b88b169af332242828c9a942b28547924d758aca15c46284d73a20e46826b6cb2b0ad22c5a64ec9d90cea2752648c121166219d459a4c8d8212591263ac93b142629449e78a42971f2e3ca424c6385ca30ca62fcab90ad22a7a62ec6f30dea2c725e7c50d23052b9e5bc8bcf07062b9a50ac2651429316e0908b1698af0a8caca4c5583423d9a629c3a1039e06aa627c6392b493116025853895e3043c01283f3106915fe63a857e93e727cc5784ae3a75a2b8a621c57118d51d5e3ab89aa81f70c0407d4c3b880a0fcca5c460d965e15a458d41c9839218324d7c571135d283617a8a0c837b0dbc0de4c358b9e2ab25b0cb61052930ce08491e8971f31b45c78ca4872f1c441cb4c29964e45b2613d18b1745308630b950298270fec17a8acc960f1abc5834b47968e2902604c6ef0e6d301e089800a9807)) (q (ReplayFast.packedGroup 6 0x55e043802480670924127825300120d2c1a6803302ae4b6428691f9258a29ea0abc1570cba00348848a7b0c0612042cf823482af00340f983110dbe1b6c370864d0dd648140ab829d010e52e432e92c282af055c44b41f3801a0c741bc864d0c3e2d340ab92c52211055e1548f470742055c2bc91a482af3b2c76d8ec30546075c1138e3d1c26127497a8e2880670d2c1a68009049e092418a831904a600cc0ab86212be607cc0fa8267115507ce2d286eb1dc62b340ee8657079a1a820abc10d0dd6187c0d790d921a6055c0fa826703e614b47b641f39eca09520c3cdeb24e209f45134175837249aa0abcee31c2100ce18c83150ce61bac1828a0d0066196432e865f17761b8c0088027008a055c32c865f1776011414e91a482af061c1548fd51d2a03f42428e350a360a740ab85ff0a9215e4269817480670c6450683150dd60c148b4803303ab4b048d240338ce64b0401988aa830f21ac3504033a582187c7ea85a70e5e055c2698605006601148174033890a4b040d88f4f1faa03f4910857902ea00cc705802d1ae105d638c88670fa221bc4008869102e113c9388deb144e20cc13e87690ed627e43d2874b0dea46ec0ff8ea105de0b4c19441578b4e075425480450a263d92004c34d069600240ba8251049a091c142869703e6496c09786eb030e055c18e921f0dc21b6c36f82f50a6a010c774829d112d055e1d0872d06f245440ab89f11df9061e14283a10d2e496c097803f2a5601940518ae920260aac0c394c91ce23bf2142c69703e61d041b882f3001a487c01f8065014654dc7a84187836204bc34b8579039e3b2478c8e211dd63af4789806904fa568c0c3945283e70e441b882f3001a00fc0328aa3284d05d61a68009069605d41908285039e1a5c51985a9065e42ec29591730bc207cc6e18e270d410a1618c828486430d341a5874102ea0dc40048321001a08347a2432186e20a1608686970852409419741758696073c1a68009025e1a5c3758c6506423af46e7837105e60a1409e8e5280130d2c1a6800904ae09341238325072205d43968319051714cc8a886d928d505d61a5834d0012095c1268325072205d418e86e10a6614d42d480431b5105d61928391243e073c15483a10e8200fc18a952b00ca0284051828b2596404ca31815716264b441e48175299217bc5d64175874205d47cf8efc87931bac86c4391839e0aa41d08c651e8e3aac77e817508e50c963a0837105e6003401f8065014645e4145c0eb0146059ca9b8aa284bf0a2c6be41758cf629bc64f400986960d3412f81cf00121cb453f400986960d34192825f0012073c15483a10e821bac30f90d909e20cbc85d81c72b520e441e5802528c62b34024916d292205d47808579299237da0bac3a102ea02f477a8db708963bf21c8c157079604ac56687ea864b097c004834d064a0cbc85d95a9079645a45668bd4865f13c42238dc6864b0dc41a6834b0e8211aa12fc009069a0d2c12f832198ca0aa41d081cf1e8e3ea46db8eab1faa04f4721425f869a31940048df106961d04375916906e20bcc12f820504261cbc19084a31cf2371a190c74118ca37c47dc8e7b1b8e36fc07290c100423d4212fc34d0696319400486eb05e60dc40068e951faa3d3c6e38dbf1d22039426190c104b245e47bc866b01d6059c2c8825e850b1d046328df11faa3ee46e38dbf01ca077e11b9178801319341a6834b0e821bac129824f04920a146e98c651bd20dc4179800d1d2a073c0ef91250b26002414e832f008a2e546de842e83bf1d04375864d1ba637a40e7800d06e20bcc7a78c65090a1cbc7dc861f00120cbca408b950a9e266c0e78fd51d2a3194339864d0dd636b46d28d890546197c7b884fd03be11cc7588eb7087e36620efc1cf0e3221a443388171b422c5c190832510ba077c11387a90f621fec3f683912b464a5480084bf0d6d0e4675883c91d310cbe7a78a848013073c7ea8f4f06a631941be8b0106ce2a8c075832f02ce01140c080e5095636b46d28d891eca0a8c6b78323072214ec00487c1075a3d7c25b8eb69bd3319418282a90742073c7a38ecb1db63aac7618db70546075c01682270f5238f43d18e1303fe04f41398e43026e40148098e729ba7073c2d4842914ff0c64519d1510a66055c287812b0fd510a62d487410dd61cba142c24f04a60d2c1a684f1050a31942088f6b0852285696088aa88530e847cf8e28850b10a4455824f243e0924129834d06961bac519916905e60a1450a92cb1ed928ce0e78273243e193418283a11f3e28cc0ab812b14fe37a2519d21f0a1228cc7ee81c7053a01246e94fdd92b61974301910894671424375831514653f5674a8eb29fa7327c7e8c6ad14853f1e7218db71dfe3bd401594c49f8b04346f240758c4e01d260dd4d705c1077608681dc882f433c20b84108137026c11781f490ab306c42a4f47817a2b9c0818906882f105c36b8b4c83e707cc1eb86251e8d01d603a907488530de445543d7a2e607cc1eb842921e939c67388c169d0f20642cc4def8ae257925f3c5cf0c6516d62da94c897bf37bc5f34b9581664dd25c2d4451955085610a85cc969b2d347934b45972a2f7c1bf8b2e95d3029405386c295a72e14574838915a62d12517c6150c79287e51786ab0d5a287a0f7ce8703dd31a63558c46987f) (q (ReplayFast.packedGroup 6 0x6c412d82cb237e29642ff85fb0356052c12a8f0d011e39fa0eec61f09d238d4275874121a61cbc577849b25dd061e213800882230c5400486eb0222042c086818707e60ff42968663249e00943d088aa82230d2c01983190636187c004834d0dd63a540c383dd009a3afc20c81110e12121471a801903ba385c607825b04c6089c38483a10d1a10e421286690cde02d412c8aef059617a40ff825583ce2f047ec8565170615645bd422795ce2b4c3a994c883ff36dc77a8ec31dfe12e42de41dd80663a5402684191c6a1bac30f8ebf0e121b646ef834d06320c5418d80090d1a0d2c13881dd093e11dc12c872f1ec2306c3a085e725ad061e94d8008811f20e438b88690f361f7440b8fbf0a52148c8f786cb0c6a2b4c12a835702fa125c5b44033862a0c6c00491690066061c04781df87e62b320c3c61f030d023e019804d02ca45a418a861f00121a343758e951bbe3afc5518419157a1b64acd808e82ab1ab451840939aea5252047c319062a0c6c1a586eb0a3619ac12c8f6103bd00ce0b28319062a0c6c004868d069611940498259046600ca01bc1371ced00ce8b4861f0dd6108421391990cd62b3428d927b115500261a68033025e1a5c1a58305044e002492d8251049a091c00681b102aa0e844f88ec51c8e385476e8ecd1de200dc13e81d703fe1e943b48497106500261a68033044e371c0478009041a0de418e86df03ab45cc2f086a080130d3401982271b8e023c00481d5042651fc8fc900a83ab00340aac3d728fd023e0aa8071044e0d34019812f0d2e00241a5808f041a0de4006831d07421b7c0ea8f4704ba45cc26190f483ab16944a6408f82aa00cc00481d5011e40bc27280170861075645585a71c0105561a68dc7069a00cc34b8009055208341bc815503aa0a72154c155115509766dc8ef1087e3be2113c34d00660024375831b062a0c64113925b007e3ddca9580650142029c12e8fd50a5a487c83a86090dc6152c387425da2e610c421a84ab0c5a3a52113c0330012089c78f825d22e61784352425d9e3e09743338c4d0d51097674a8ddf086202cc11e422786360d34019869700120964113807121c6011414482d92c323b4c2d386250c4e2b347ea950e844f0d3401986970636096418c800904ba37fc14d8267044e3f541e58acc844f21b41548697044d097634b8dc7044e3f5402685a5204a23fcb16422782aa07568d7844682ab169c8b984ae806700cc123824d04a2095c004834d0696496c0aa81b186f20a720aac6eb0362003411386e10db6055436095bb0c3e496c32681d507aa4fda0eac2a9074247e47a3885503aa45ac45541d583aa0aa2113c00d24b61bac18e87270e5a089c021828b082d089e30f822704ba379c29b425d85520e847a394131dfa3b6c7098ec3072208d613e8a4e844f0aa41d0861f0c9a1c248fc842b046a1b8c54c8f470a8e4674257967f10aa075619791a48363496c375803f1eee0c5418c952b00ca028405181b1022e075420b852d182a1824a3a8b272b364f620eac0a70146028437581d5182a45dc73541d58c3e3a547bc8bba836345e4551823701d63d9a05bc61f046602da049c0db21e2507c170403383620024049803303aa09720eec61f1e72199435141d5862a06bc37583208363002404985a500660d34375866703620aa415d8315055506c630f8009012616948b482f30a7237640ee81878466427a0b2c2f322d2187c10692c1223a09a416e958309b9024e177834b03620e841a68187182e3d1c01980090dd6187c0ea82270822128ca3284990d4e096c049820d06f20a7418e85ff05961b8417b81651bee25fc4b48fd91325024e30f82711d02024a113c1d505de0d2c0d883a1069a061c60b8f4700660024375832508564694106837921a620bc2ff8051044e021c1f141d5869a061c60b80330012075436d8311062646942238e79002e01248c9829b053a0914b3f41d585de28dc0ea42ef869606c41d0834d030e305c7a380331faa3ea4142c56f18dd07561a68187234906c61a681870362003410691a483630d340198187182e3a547ea831b050a09140ea41878012061c0d8803304bb47e42d286eb25b20a2c36c86e1047e378412e831c857714dc2868a99085d06c61a6834b036200cc17783a11e8e15e415d8efd072319ec77342bb86960d3401981b105de0e847a3857905761044004916b1dfa0cbe33d94871db10bbe15d8187001a084c80542bb830e0d2c1a681b100660bbc7a382ba864b504c7d442ef8dd645a4179800d088e08141098e7b09863d946f086692211061e3758315030e06bc17783218a5a3d94331910885df0c541a58187035e0d340d8803300121bac155c4472306130c36c8de0830f0c6418a831b01fa0d2c1a681b10066002474a8fd5088e0aac1be890706ce0d947a7828504d2091455180451d2a43043378a950f2a061a155c34d00660d2c0d88fd505560aee1d085791f510aae375834b0c3e3a540198fd5069a06c400483150632111c2618f791776004418d8285048a4b047a781b11faa111c6ef8e95218239ec02285ff030f0aac33d8579030e291a155c5791cfd0a168b4831506360d2c12c82850576111c80790dd04d2560a142c61f29b644745e3425586ae25d44c0842d12b1089e7208db5027a3a9a0f9cba113ba2ce463789c91931) (ReplayFast.packedGroup 6 0x2fac59d886113bd0576139816502d205ac0c1867527223cd494a81cd10d221cc35986b502ba06243ee87f7075e4e8c06188d511ae1d0a0c1cb97166227540dc83591cb217520b4caf3169e2f8423886ab179643445de416593b22e7459a8be503720d642ea8153192d05760dc897c811f000c028800d00120d2c8d5808f023605ac0ae86751e6a4a5435686b5141622b44ff88af1c9e106a0aecf0f1dcd046e50986ad17c1023e4a08cae80a30034001834b069a01440478cb51972532437b8273196224a44958be9167231bc5d0861505da31a40ae87d30fe221fca9a832b07620ebca5482b10236030c359874282bb1f7483995cb2b5a140412d814b208a3262047c05106f208341a6800d00060d2c555808f1b0a1c5443488730fba1fdc5d18beb27462cea047c003155601440068379041a0d341a5808f02ba05a433a8f2d02ca45620b4c16b0e2a21a443987dd0fee05a20b5c383070a2b720b4c379041a09cc79a86b30d6a05a49d19069298e235446b81c103661d0a0b4cf350d6a4a541398b7915ba239447185710835059643987f710d21f745fc415d9b062bcc5a78bc517c21c548fb838905da185443386b1252a1d1c39885ab0a0223b45e9408f98da2e7459a808f17c901461a6800d00060d2c028408f8ae215f2028d1a502ba46ac028808f193903ee35686751499023e7968c911b0606e42b8936c80a322ac4f892951e6a16ac35888ec801b0034179834b041a09a496082d91bf10036001800900a2023c1a5837105e604448b48165001a256c07d83f328b9059628582c30b420bcc1b89169069a0d2c375831b021641d4371870f21d6077c84f826f045e0372047c05106960dc48b4800300120d34047800d040a084c6f28fbc811f0bcc1b891690dd6042c0868f5120ea02dc1378f25159a1b8c20f870e80a30d2c1b88003069a1bac047805102ca46940aec15d235505960068213040a0d2c1b882f3022245a41a686eb0b3e03ec0c18be70e1d0576555815d0e2e37bc38a415d955621cc3fb8ed90b921ab45098dfb13fd014602891a4822353448bc81a506cd01463a080511556057443987f702221ab463a89fe82232aac76c408f8012023c45582f306e20d2c088408f8dd60dc41a6834b0e8203f400191a500a2023a0aecb990e2d044627480f9154645e41b3836b014602c476392250c1103e602680450f59023e5558e751db101467dc88aa806700cc0a181391b0d00ce6cb813b1cc1000e0198009000608341bc90d3063a1b840288c3b0a690146047866d000608340198379063a0bdc00484270256023c1a6868d05ea0d2c0b290d30c3e1bac210802500c2096416e80f900a235d4786405180a21a7414d8db308ca13042ff87ea80a30e84353828900a20f7411394ac81f30de418e86db0dc20fc40438050811f0d34001820d00660de418e82f705ea1b6c17186e106960594869861f00121a3437584270ce24424210812b043e091412380250362012404384650c0613042fd859f0bfe16640a587eb0b6a079c78688390aca3eb41944003801200cc00188ab0c3e1a341a6834b0dd60ff42d48e4521a251644ad853721a62d543a081cf0bba1b6428790d9025651741b883a102d606ac07c86c109ba4d9404184a9106a19b404740f98c3e1a8c79c8670800722ac0ae86c10696000c1d080330c9a002421c834d084e19b407c824d049646b44f880931d96390c76d8db71dae00ac3ac903081f3002430f803300060574360834b0d1a07cc30f8b4d21a6109c1a5868d069a03e4a5c831d0e4e1cb478282591ea636ec088415d82ba22aa06dc0db18350576001861f00121a3488486a302ba3ce436d967e82bb493c00180330c3e00243468b4d24f644243518f392cfe523c0ae91ad28ba02bc0b483c482bb00241a6834b063a1cb40f981ef02b907ce22c84eb03bb306c12c415d9e0a044612c8f6129ae3d4c09687ea81f31004b2f40dd86ca02dc1d34003800622aa05bc36503420daa001c6eb0c3e0bcc019800d042645a41028513069a024c375861f05e600cc006821322d2081428989d3047e092c126837100121a34326843906960d3405b85e909d2169c2328421084a517407d80f90ce2442435181110dda541423384a104da052c0ae80b50bce03740d682230e2e398c0ee906f1daa3c646e88f151e2e000c71741dd90d2209c73181dd1af2161c64d41dd8e660e142c28b2481f3198c07c917906d6028c34e81508223121430f86711f8e1a8c1cf9504816f073c3f5408f8d3a07d2019c0090066023c1a6831b062a0c6405b910704a2044205bc34b0dd60ff42d481dd095212c4869847b016e40a2047c03304a20c6c0479107022306c4455408f80664cdc004803308aa1bac30f8009006601845dd86d91546566c38486ed04a2018c18d868d069a0d2c0888165011e07be2da8d7503dd023e07e808f299207ca047c3a10e2e3b9c4348817011e3bba088c0fd01121eb425587a70bba119c76f87711c3d00ce18c8315063600241a6834b0dd6044401981dd03fd02de05b8acc83ff1a341a58421084a07fc27790d3159a02dc30f823303ea09aca1e41ffa37e13dc12c80a104662b320eec4e90e8243620c3c7410e5d023e57391ef15a500ce08886eb06960d34004868d063200cc0c381dd19aa56641d0831b01fa109445590d30536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c3f08e5726b62edc5da80fd2a9245445d9441782421f8420b935a8fc3048482f88690f361bbc5a08b67037e4ccc16587e115922d8a3f0c031053a01e4080817e88ff11fc53c45238a46198a2e8c5d11f05148e1f6839f0a461d3e10688aa8a471aac1f687690242417c43987f710d21f743e381690a46417c43487c710ce1bbc53c8b4126b6174682880fd0c622baca9c43ed80060fb223fca8f0662299a0b3c2f902cd0fb6355874f1891068617c88ab02cf21b4b0e914922324b0406680130342059c1f688070ba211fc591474f8d561da4090839f0dde417c35688690f361f1c40b87e105f21fb43a74855a2323f9496047ed8f2a1fb450f882f82120c3c31d938e8fdb21b48a4807902964484611474f82d22614499911925820df4165874e8fc31da4090905f10e61fdc43487dd0f8e1ab435581690f82148c5d88a7926be2d0232cc6ad02ba19644f147c1a0be21cc3fb88690f8e26144b8894720d2531c7d79051018640223c7c57b0c051dae3e987c70c6e4eba3b4c0030d562a440b48bbd1616269c9f486628cbf109c61546599cae281a2dec7c1156d05a6001878f073e16f432c812102d2328c56089d716661bd4172954282d3196409086730b7a1e3c1cf87110cbe1da43b58169084e364a3e0c9cb23f62ca232fc39f0b7a000c3b482db2582197c3ca46598b7a19641cf8cb28cb31da416d85bd0cb2000c3c7839f0f2a4b0419045bd8b7a15dc3c795fc8b7b16f409086ab0f82564c58547c180062a422dec663244621a43ee839f11560ddc16d92c1052a096c1a385bc8f6b29449db8b3a8cb31e3c00187b50cb22e643e187c08cb31ed43c7839f0cb218823dac0030f630e7c3cac593157d1e3e1a38003073e1e543d8839f0f1e35d43da92350f822a9c54d8a5f129e476490a47b58f1e1ec46ba87c30f6a1f060f0934f18b51ed65548a9f15220f9ca778ac68f631ec41cf8abf18ce2fb459847b1873e1e3c33d83970b26109c3888f89193a324479683e70ae2318a3c7c39f0f1e1e562ff88aa86f31f1c35683788f1f521c00187c3073e22ac38a82db10d24b043e3881708421e543c78571153d1e564ea8abf23f62cc23c7c5930f86106a2dec5bd0cc51dae16d8377265235cc14a4769873e22aa35ec627213d188e00986bc89df188c27741c98e7e07223a9c6251e4d1cc628689828b17162c448470f8a122dd22ddc3730f690d46001835081c301144c34035806a0382062c0c50b751af60548c0086bb0d744db46b7808a25e2319c0730c651aa64cc89968cdf1be443c40cd819a38aa332c56d08e1198e3558c488643417c4338f2f10d2209c3ee87c70641197e377848b2a362752190cc9f09163e0c07e916d0f22396492a91172b0e44e2106c2692c3a0f541068013002e256c24186df06424522241c3a9100e120a32cc6ab189618b64d38471184518865eb8c9e8c0b417c43487c709161f844ea45ff8dd21af22eac6ef17122de4998897c8b7b3dd4ae5848a8b6b0df4358888e8b271aac54844f38dc213ca039c07300ee166a2c2c1650d5a28822bec56d25050f161e28a288a9f0df416592b08a9732145ce955d15851526358954c8a472dac5488e57134d146e118909e8a27309c5c244ef85f64932263c50922a220fc26344e7a3f251f428484c78fce2dbc087445d88ba181a251cc9b256631c224fcb8925662de224dcc03153d125e5e189ec88e304248f5934d0e2510b660283dd0a0210a608494552a8d10965189547127510867f5928d05ce2b7220dcfbb06164d2c58b44198af2289220bc0fd22d9104e55c857315110fc60a98ab087df11f493d85a3075243d426880b113990f8e1b98269181d0f5e396829c87ab5874024886c879b068c05a439fa2361a1c1cf43c998920f163578a50874f11f493d90f515d2131c0a8439f8b9a1864ab581d4872330c43578a3e86d7119c1b5437993da24ec8fd89fe86e3445c1ad82ed14c10dae358914486cb15e455243598e7e2d0a1abc56d25650d36339911a868b0f9c51c4315862a282a197cc8b137e2e0c55a8b20864b028ca1542f185e248b43138acc83eb1b8c0fa8f248643560c0b3431998461abc51843158d5e2daa189c577135d0c465c884fb12f90bde23390c885df27fc3578b0a85c31a1456a42b1856230e2161c6ab18450aee2d294e88563154c61642ab8ce6436a10ac215149d0aa6a398f5a813709a404d4289899a4a12135c0a100c9097625984e684ab0f8c4ca42379e12311a119c677194d089e1338c3e84470c5420942158d5e311a109c0251bae03a42a8420dac3a0114436420988ca108c27b4205a8da2d4a0ffc025090238720f9c6ad126507be285847d07de45b20f3c4d121e9077e3c7815a83831ab44ff41b3972e1ab4505416b90c605ac79041b1931e06c408d4003868a000a0d8c5c9037e3f420d5cb4515ae2bb20c1c6ab0d5a288a0b5c25b029641120b4c57914d1059651e8c2e82bb1aac3568a0e81370dac05b8236811f0ff4abf4051838a2632006d4c728ee1fc435887dd252e5592001c0032c8e24fc10a861903a90026882847d21e9000e001800906960d343758051001a46941bc808f0e824364786408f9bfe0de4106921f01350036028800d000600241a6834b011e08341bc815c8137082418a810d1f8a41d43d08267013505760ae8d851746) (ReplayFast.packedGroup 6 0x169c39f85ff09d21cbc08987c319e60b6c67680c705ae55cc27041c9862219ec082862903920dc41cb90d1084232ac5638c890aba1ed2210c1c9062218a4082867b06e20e5c86889c71fb621a435686370f8e27b49d789fe86e30dc41bc89de86e30c4433d8629072e0dc4794842701f50de63ed8caa86e33f6c43486ad0f8e27b421289fe83930414188867b0ce618a42d3873f03921ba45d7822509d20ff4a2c87ad15fa39520e4c1c9072a04142d38baf062219ec314839706f221a47ed8d75084e579a0e4c395020a0c4433d8629044a13a42d38675039217541bc886910fe3f6c6bf9157071253b20e4c5a722d611f43e18d750a9607245ae91088623000c24a8311158e0dc42da8b3a86e30c4424a837709f604142d485ff158e521c59d8ba308421c54b0580fd10d207dc31887dd104e41cc8a882db09fa144c14a959b04b6052c1b844fb892a13ec2a48311020a153c29385b591fa582a2a7c5a7240a48a436a86d1067d15261888c71290e277c08484208a4f25ac3068471163513ee1888ac6892b0c441ca44918d5a27b20e4c1c9139910060438401244111fe92a85492439106e23e83a90d1e1b74354433f84d2446440382df07310c460018310834711f428590d107fa44acacd81a316ad0c4620d8105067e16a4188847f20be219c79788690fba1f1c377849106ee1254b0582e51f7607dc31880fd10ba0b6c960829504b6572c5c4850522a22e0224ac95315622ae455a92552a2a16d45384491a0be21a435681050b521f1c37789ed147e582c1728fbb0c6203f442e91510a0a28ea20dc31108fe0d565928967165616c427d433f862211fc82f8871107621a441388170fba1f1c1aa849106ee076cb058fbb03ee0b6c96082951c9a2b3a0edc95315622a7c0ed8ab8862311fc082905f10ce3cbc43487dd0dde11f419f841b0a1644acacd85ab02961ce498e837d0d62223c352825b06e20c4220dc33f08fe0d54082847d20be21a440b87c7092a1b7428883a905223ca45388acf0835125682f88671e5e21a43ee86ef2b3645040a585ab209e1ce498e837d0d62223c5c8897d14e24ea45bc435592ce298458b8d6d08e10cfe082833f0c3e122c2858494867f04142d1905f10ce3cbc37783a70dba184c31286272b3645042d5873906fa12540e0905f10ce0d542d188690f8e18a43568941036627b49de836f02c6389419f80491fc112560e08491a0be21a43e386ad084a27b20edc56903b647540b7916e88ff041423f84910b4e48a4368873f06ee3cdc24585ff12de417c43488170dde18a416d81130f8633e4127868d25820e5c2108494892304142d3847f245217fc4b78711092112565588387153d1246139862905b6044c3e18cf919da092412b824f0d2e33ac65e8ce9087200b462b448ba4f6450435894b08523417c43487dd23ee0a44ae5447f820a25bc35681050b4e417c43487c710ce1bbc4ff89ed084a17443748baf141504163148104882f09a4aac86c101b904160018104870f0f941ab4105820a1e54355817103ee1c441c3867b1f0e30dc585839720aa157432f41058f2a1aac0828b0b134e2ef49f48c48820b1e543558b0b020a17fc5f68c22870f1e540b881f72c163dd20e6d0b7021d0686233921c82e30e7c1c38165187905a617f86bc82cb000c23f8165070e05a41cf81a102e22f8417c8121070e0e7c455820d25824464571854e82e30e7c1c3816508fe068409087b113aa0734379871510d21f1c4138171172e3e0c07e8c9f2a9245b43c841cd870e0e7c64041a188fe0e7c0d0839f070e11fc0e68b9702ca04841c3839f091627545608c8305ce1bcc7f5871501fa21a48b692d90fba209c64a84fd0dba054c2c3835b08ce096c35341cd8dde11fc090871502ca105c1c3839f039a124424a83210f2912561cf8387172d12464338f2f10d21f744a789bb12f62ddc57c92790296424c4e1448b870e0e7c0b8447f800607341cf841702ca1d3c1cf838719660e7c1c38a0316621e542458c8108fe3964a278c9288ff45b41aa80fd0f8a4e12190c86910e61f1c3ee87f71cad07361cf838702ca05c63888b4b22010596001816482cf22149b04165882e059c3d8839f070e05c4293847f02ca32cc1068121070e0e7c190416582421abc5208205037e417c0ac81cd10d221c4449837d0f361f1c413883b05f20404987830b02fe052c3658491092a0d9c90e85f70e5a537c0b24527870e0e7c23f88ab041a2cc45cb852386fe276a0b8c16723f203f41cf8387082e1e540b88121115632cc106935b172d05c68fc80fd070e0e7c59881e102e222ac106848a82cf149c2918121073e0e1c3d888ab02ce18146594523882e1abc2914527870e0e7c31087948a470e1c1cf87110a4611fc293879518ce2cc488081090ada551c0b883970f8e2e5c3f892c10596109ca3d8d848a4f0e1c1cf8a468a470e1c1cf847f0f62148c084928f1661148e1c3839f18cd11fe1c3839f13a9105e0b4839f070e2f821bdc03106f50fb61f3852685e30bc48fc438780060fb41c3839f0e9d0e1e33186ad0a460fb43558769024205a482f87c110d2219c43888730f8e1f74797883b0fee196423f84170b420e1c72b8bbc870f1bbc5a088d911b62d9c5b281bf26663f0492a916f1eae0e1c2b981d8882f048482f88730fee21a441387dd0f8e)) (q (ReplayFast.packedGroup 6 0x320a310c139027636720c1c183168d183e876844687df0794001821c874f168c1f783a68957452436f83a8808f0ffc2e6861926a643d486480a709c612ac02392a88b733d94ae2947f095105ee1b9861902f609a499087531c36503416381c8846700c40db829c81db03b42d48509107e000c087928681db000c55d85092a7a0f7494385f1194216a441f90d10dd2007c07685b913a22cb48fd87cb108608cc0fb81fb0c1e2912119c91d1cf6329c1198a2e8c1f4a1c2d48509107e434401885b9165a000c55d89d123f61f1481f80eb01da17c4a9e92e5003e1ba448e8e7b074a4524acd8b93181e393465645b98a1216a441f873121a22474a5a85b9035e1b122dcc5090b5220fc398891d0b7118364348867104e3cbc23f403d818e1d0c8438273090a00f221ac57f1e790a7e3f58e23053e2c5409f8d80853f388c14f8d76806700cc54243a3a31210d4ae28bc8826b52b41d18141026a361a111c6eb0445181621a8433014e58ca2fbc29d1155179e2d488aa8bab40e418745d182e23c320a7c171029d16d600f8013043915960908f348a9f1f9c92c454ba2de3f0c8f84549903245520a8c4e90b4e476c40681510bcd0fd6320956b17160fd44bb45278c323b4a291c68729fd146e8b191448a2720944ee44fb8d0e185c30d94fc867b1cc48a7833d2bb113ce30c927a89c3132497744d587f21034a5a44bb9f4e05fa256d1c320d9128e3f39430893f054caa24495892a42640fb829d052a01e412d817f223e431224ac7c50f9a40fc3cf90c502fe096c59f44758fce3912060c2fb01810546053847709ca0542046c58f01f20232212d0c3082a14d2210caf5277d101e17c91188803011c81743f19eca4b2425743a58c4a101a1cccca909aa305a060c203018108ce1198c0c872f2e1c60e439588fa3e849108271002a40ba1bfc6ef27310de617c851a86ab169ca888475016902363ec808d0b1d016e00183fd0fb2163c02d87ac862308740f290b0852311f44cf41e783ce1a82112c47b004907062b887aa82df144425d4167a9a21542082d2c30d4609bc01240fb88ee0e62066c003019a19ec314839702de059c33a91e1020a1c44a43822503820a4418882e501f60dcc13480710ea607dc9d787c50fa2567c1aa8d8501be0c0420b435584e60b941c290bf15f62144a2187c9030a1ac415384bf01865564493874281f703ec3568a3f084e28ec315863707e10c460b780cd02ce478408294850d5a05ac4f64291819a18a40b7816723c2041464886ad02d627fa0e0c225019a19ec314839702ce041423e841b22f60704188829113be0de4638916b1ffa3222148c0fb22121ac49b0885110fe07ec3e38424838304140b3841b0381089606681670cea47840b7810517ca1ab4509816b86e609a403884170ea60d520b3c29106fe1bd4066867b0c5208940b78105072a05ac30f83a502ce148c5c484270c5618dc5c083f18a0a423a0b3c61f24f60afc358825b07e23c840b387df22f63e94aa38c7087e32e8c1c28f33084e45ec2b243a5969e2fac3a2838917a649ec15f86b104b64bfa0b5c16f072a0a441bf80cd0cea04143148d83173a10040b5847d0fbe30a47d2954718d90dfe1bf8a60872b0a44066837f05ca1bd433d8629044a05bc08280bd193a277c4be89910c3e059c4e284270c1e26f20b3c16b02ce49ea1bfc16f12ce2bcc59d89a115b90a46082816f019a19ec314822514c2254c1489485150629c45638ab106fe054ca27842715510a4623e948515060a44563910902cf1f8c358816686ab0c0406f43118d5a106c4f64291950629c40b583f110c503360b7810505220c441d280cd2c1607dc0388394819b05bc1488311074a1bd40b7871510ce1f44172959f0d5a21cc3fb8f2f020a582c0fb80710b92284c457835480e30dcc13492c110da1d4c0388087281a386c5ca80cc874b254c56386f50e2a21cc3fb88671e5e12441398a83118623041aad2f728f64d844d4921a86232cec082816f052229844b38af320be21a443987c70fee07041d2810906e6417c58b841b06aa0c4459243a586160c3c17181f710a90c4607e91f9163e13cc96c429185220c441d286f50e2a21a43e391fa874b05bc37a871510e61fdc43487dd2c1602f44c883b1075e030c4be90fb1e410c46148831112ce2b7459d832120bd0c460b78af2852305bc08293010e2a21a43ee8a6105220e94538886307e2254a148ca8714ca26ac1888291029640f21d2c16b14e10dc64368855010e5032188c757150d072613480dc834716ac476416f8006521c08283110cf6072431491e1072e0dc41d286e90b520ff486881a30ee21084134875302de187c19f86e10db60c04a068537010e3da4436416f8cea521459a8ca5192e276464282e511f644542ae816f2405108608283110cf60724314839706e20e940d190d10bba1dc42108c9b184e32ac88a8c88884319ec314839721a20ff44e38fc9265618d43588f0a880319d4a428cb7166a325c5ce874513b10e9608283110cf6072431491e1072e0dc4210861f074a1004134833f0ea60c04a06808701be21b2200c4210cf618a41cb8401084e3ca2200c71710d218d431b88170946126c7c8849e874b187c2d1841b080211f423c83a522120afc13380250c4613749b284ac884319d45c7437186ee09cc1d584850bd2) (q (ReplayFast.packedGroup 6 0x598a1b1c59106c51fbe0f783d482a30ff486884e923060544407850b2036413472e47eb9ca6373c09e8ebc8fb716a460f471399720e0c5f4464b97062f348c38c8a8afb1fbc4ee455d91aa041c0908c6e8a4b4a742924543a38e05fa0b2c48502c913ce07786dd2481139e910850b12b62364acd44dd868e033224dc4030b4a456c02580ee829b0534187448ba9a6191a209c3e1262106d60a981b4872b1cc4587436b8dd6499a186d599285a4ad2141c00314c10986141830c84371374aac420bac22301a0a8d17b02a1076e2b892b682df08441ea40f981f22a7c2b881db02de03e410581210556521c1ee8ffb0935082e07c81db02de1c64434881709360f7486d824f0b9907be30c83a90416086cb1084810049076e0b7800903de0e7a004c0f906d62ae423e81db02de13cc3588619057e168c3738a9f118a2b1c13083dd081a0fe42108aa90a22538400487b90e12222c37191c50fb50dae8b58aa906d611f40ed929910ce3cbc0b784f30d62168c563864b24fa16ac3f5436b82de11f49678a8922d62aa42798619057e0b042d186e701f22a7c5d79229072a46b41ee834d0af9076e0b780f9153e15b462f92cf06c905be0b78aa901f22a7c2ab929910d2205c90a895282df2afc0b78ab903b60dac1b2842715864e4407c8a9f0ae22afc0b78ab903b60dac1b280f9153e109c561861510d21aac54885a7158e13a443987f7104e205c43386f122d62ac424d850107ba1d1c17184a908ce44442c0814b0b5618248ab81ad1506531c3568a71229227b21b5c0f9153e15b41f2871910d2205c355849b22d62a420edc6b9157d05be1b58abf0d562a44561939110e220ec4348827102e2b1c07c8a9f02de0f743e1932e82df03e454f85690bd205bc0ed436b81f22a7c2b48abf019a0484355871915220dac1ee8871107603e454f85690c3e2b1c209816f1561104e280860c86d703e454f8569157e0334090871910d2205c3558a910936144430f848b158d07be108849681f303e424b81ef0477075455f41ef8b2603e607c81ef0e6208ea0f7c8c506d62afc06684131572139c1fe94970ab903e62098ab9118a0dac55f80cd09ce522c55481ef1562048420580f9292e1c4c43488270a86021c24845439dc2119c78d85bf158d03e607c858e84770dac55f80cd03de2ac446284131572139c554948b024208ec2a194970e26219c40f8099158d150e27385a909d236aa11dc8c506d62afc06694b508262ae4273948b03de2ac42d4861f160608ec2a180ef0b1d150e3858aa90242525c3898ac70a86219a2aec36b157e0334090841315722314273948b0e26219c79781ef15622aa41fe83f7086629ec56386b127f1139e374866728fa142486883f72cc6139a209c36b157e03340f78ab10242254c209871910e220ec8408ac686d710241558ac70be2522c55484090e2a219c7978869104e098455885bf0a0a4fe41b5858083df124420d81ee882717a42ae841321a22aa246cc04526dd21160898cf28ca71bc44228652843b008c00b821c91ab583c562422d817e08b2460c5ab0aa100de6dc80371d5d225e1c185648f0b1e146ca489388a651fa448c5a702e121e63d38d6483db1bc40f6486f88b20d92435ca750bb92186009830122920222428c57b1e81210e2618fca8bbf43fc8bb85de81df044c08780ef0a6120362bd924a8feb33e439747ed82424a523f5d39304c2186415f826f081a18ca30dc61b12ee2d620dad5250f8a3ecc81f9111036a445a3f0d4d716c10f8e3ce879f1f4a1fd41f1830e8fbf16a441a41ff82c607fa3abc1bb0ead1f6e07b8302897704048fd81bb09750bde12d82f70b0d12b62af84ac8e9f12647a08ea921761044ad4924322d91cce91a80cd2c210b1686984dc845f0b1478f8ed283db1bfc37b8b3c81bb08bc0f680dc8d7b0054ae046b9824203322eacb3908e30334598442d8af617720eac7ff0c3255a412181d485670acc25f90850e661ae21f1c27f07650d964ce86bd0e9e305c1b2817117de1aac3578c11042228721b2c74f182e0f8c5fb842d06ca11c2216c74f182e0f8c0908aff290e10b21f1c3e31822102415583e3182210242d4874f182e17340fb85f10a722ff407e86f30ba91f069ae8f82885b2fdc08483e318221d3c60b928d03c219cc5fa8bf321b645ac21644178c324c843738373083609a488e83a91b62386ca06961522920cfcac184171e56598a1f1c74f182e03340908c1920be1ab44348867143a1aa47978bf70f82302c1f18c091fda1ac42d585ff11da2eac60283210b7e2d6c5fe837305f2026c8fc43e38e9e305c0668c190242417c43486a917ee1ab450e837d0bfe101c1f147c18e9e305c0668c190242417c4338f2f0d5a287437787c106fa101c5658b5a8f831d3c60b8c091fda1ac42d585b111da30123a7c74f0f820d2457f47c1933a30649f486bc8f6b1a2ca6543e397560e0c5ad43d58c3209a42e683e3057e0f523d8c6fb065252947e747ab85ca0e14a204769838a3f5a3abc56b0a951d3e1a78baa8e8b185c34187031d191b06aa88f3e8d7b000c54446a9902e1f1c4174675820206eca8f426b802209aa337c7f70f9e1f8c72b465f8436082c01246598dae1b7ca7b42b18562309231ac3890cdd18c615192a08c571cb49a14623809e100c1f7457f973e033421ac4350afe) (ReplayFast.packedGroup 6 0xbf4232c71106a1117637082e3061603f4722881128190dc626386c510e61fdc3e3806704d211743a9837106e6106c2d484c704d201bc03681f7061e0c2407e82e32292446405b837d07620ebc165877d11924d4429b84a1026239ba22ec7c70d8a0bf41ea88671e5e019c22e817103ee4f3418482e3229244640b1837d14121ac4604846488bb0bf422e87b983ee05c222ec7c70d8a0f5441383090d9611743cec06b00de161c48a43d587aa07dc187830901fa0b8c3ed875f8fde375232cc8b722422222004c41b0006196400482fc8d8b243c001806b0f3601a436288c28e1f05c417e45d185fa4d4c2f889010ada2442263c2fd0e1e131c490875f0199131e17e870f098e245c2e8905f125d174600188c305fa01ac0378121069a0aac46b81f7042222bc9d786af0f8a24247d984090ba11a6600188b2898f0bf43ce88d711ea033449086e7098e0dbc38783591e76246a263c0030d320bf43ce80cd00d601b449088e5098e0e7a3cec70f05fa1d7e462892e8e1f23d4387875e8cb31f743cd806b00d24bcc32c478991a64ebc45f478591c222fa335c8270fba01ac03786310f0a4bcc3354785904e1f7446e92f30c611d7e17e84dd12411c3e00188690f8e0d1c461869b11ad1b1689088988d37238c9d7469981f20bf2335d11111bd18c6035806f0c61149e13484170a4d196689088868c6322e488888bc8c07044c37495bc85fb0bf447a82fb113224ac0358069037204040bb879d1f4a47ec1a488d68ba34444487458d8d56234a28ac269229244642c6837d241a1a92263c1f7265912ce357890a8963227435788cc894f041c3d5448f8d5e2422064c067016a01ac0368df5221a032419b8d8c88cb2494355890a80eb01d41d4445d8d5624221e7c45d12ad0cd643188b285fb0d3c49542fb8006230a11ec2690d1e12ac62a86a48467445478e814b08ce12aa113c01103a108264b48ab8817b587c32f8227004902be21380af029e02f4066823c817b08cc2ff82090806000c05790d1029e32c40b881f72bfe1e542bb80bd20aa25ea11ec209080643447864233815e08960a78350817b3e24584928f02022692057c0310a121ba43828423015e080c8e282951e9a1e82057c03104120fcc2028003069e053c734943b0e4a45440e8870508a6115421190d10dd2043c10981cf1f1a03aca5188e9015e1ee434c869f187e08fc05e40af839e178c057823d0d8602f61d08621006627cc0d580bd03761e12104c0030cce457c112804b021e03a4213917721a20934127860304123dfc5748f590d4108968758725287643440b8923d1e19066e36186a0829f066c04d82fd0006043c0a741a980ee08920cdc14f009a012c022947d033643442d48ee1096211dc119419b8692026c0a7804b0dbe49042e8414fa2da026c0a786df263e142440886030d42457c02785c702e223ec78641878d46066c353414f81361b7caf9809b05f6495c3af809a824702fc1518f850c61026e1a3809b23f248b43128627035e1c3401885090dd2457c8618187024606a48f18171004a10140e7861909e20d242398749025e053a0d4d1dd231d061e04d91f9068e073c8af922d074a115414f414f87323ae204dd22d0136186403a8509009a012ca9e897881370d1c091922d00321c3430c809b0e1e196204dc66702460bf428486e90e1a489c8bb84cd01361b1433592db0681026e04d82fd0a1214c4916953d22ee048c3868603244e1334333915f0692073c0188427029e1a940c381a9232a018c23284a70c420cd40908f8908e632d43c4848e830f048c17e80310e1a0d04a848247053a129c232414fa5ba1a6ca84829481371424a9e8349049e174200cc34702461c34075818727e2131c001811307fa180c00c83cf08a6563428a84b30aa2007c213809b2b1e053a04dc70d0006563407593f102460bf4018809b130654240b8857c9307433489a86a4830f131c00f89830006044c374852f0806563c0188349068e061a4c1c4c70006044c1fe840312f11e163c287898c9e1e224bcc17106923c32263c2fd0006044c29781af098d188673f862112f1260629c804314d925fe29c803f01dd216686384cd21ce1a2442c49799b16050c732407b80f612ea3bdc77b2b5242ec4bc448f9d3a37f42478e9e92f71aac598497992f253023bdc50922be1dec2a8487b90f60222218c7e7022610c4a6585091b5d25e60098017296e049a223d47f088d25d626790f292e3000c55444a3894610ba307c60f06c919de33b836480b70ff402d496b80061afa02dd45900b605424b4cf83172125660018ab8929f093c86d494d800623540808c9d13b91e163c28e5e8f13367c3c48e66928f41445c847e193fa033450045278c321a8c2938ae90fc1065e524819692831b1c49fc1210e2903be077853892670c6c97d476d8eda3eea3f7d61f0fdd065e0cb8ddc8eaf040c3ab43f5ac3e0fd227dd35309f50e9630f83a486f3189c1bc47dbac821f6a19ed64106791afe07c8ac480831afc020491d83ae3bb2483c4391d2d23fe2ab8dec801b1bec006470f8cce1c3a03ac61f00e90c5e18b8c1291fb10e450c43d387a61b2ca30462fa39a21fc317916691f758bc8a84759805a1d6431848e383ee0e7a462c12120bd19963328c6091172b6c203480f977e2e420e4c3730391164637485090856)))) (q (q (ReplayFast.packedGroup 6 0x1ce0398e8689df00f475244c7928e2ae2256c1bb02a612b21c0c6192c4209a4864838122e10cd606384b7066912ce11c94d52bc512c625984b105f2131a268c6af0c59131e373870b21de148a258c4fb096200f443487c7098e0e7c0fb905116d5131e258803d10d21f1c1cf81f720a2131c259881716f22e047cc8364898f12c41cf824309a216a426344d1807a21a43e381f7062b414418a44c7896612c401e88690f8e0e7c0fb830f01fa185ca74868729f912ce121803d10d21f1c1cf81f709620c24365868526a6205c9fa90db07ba12cc18c8d910a4112ce34290db07ba4d4c35783c9063253bc51d44b1800613ec1e2c243092d00f6090905f007a522449f403d807a053c090905f14a20f14090905f23510f1601e85f1007a053c090905f078a048482f8ba6891f15cc630403d927e1bc4090905f196e048438c905f18e215b42138c188013002401e445d80124c5a0f1c00903c500d6004803484830024120444780125142062c0090189076600481d887df0024ae343d5801240521e6c00921050f06004945286e300243a64361801246f204fc009013d0d6e0048772866b002482d400f8012003a18dc0090e850c4626883c0825341ec058812885ef40fc7d9815305ee445a183c82d17d50bf63f195ca85f72e541e042c987120bb437d84ff0b6e414c2a9862e85671aac4d14279991e09de9d48c5884db000c5464255947e1ab464941ff820e4c0a0f7c1ef04f209f469e41ef9a3609dc68e41e9953a1ba47b4419b8e461cac1e190a882f72a7418d944882d358440908732820b1b2c41140f1a0aa0bba064c4c50799026e37d9306812315bc1b2408984d207fc8a4406f84aa33c2036c61f057d01ae223836480d311ac08940678812436a004c06900ce0bf400488690fb624fc37889270de6048438c88c5122617442594069820a019e17e800910d21f6c46288b105fa002443487db127e1bc449386f302421c644628913029e24442b684271201002600180c901120bf400481f701e2019c03488c5127e0be448886f30136244a034c00903ee032403382fd02e2131c1d5807080cf1f74263806b00ce01a419a88b480d3019c00481f701121f7417e92f311961bd438a834d019a1e12033c00903ee03c406480890fba0bf4462893f0de6019c97988ee80cf22e40a788ba8013022417e806900ce002406487c700de01b404888b3119a0f542c640918f8e0024037806d00ce032404482fd0dea4ebc38a8673019a22fc30c87ef29f6120a036c8b9275e233a033c06d00de03243e384c707560bf4033817b019a1e22037c0890f8e0bf4462893f1e46231a036c08905fa01a603487dd0f8e131c035809080d301b449f400981e203243cd806700d601a4037800902d207bc0cd86ab117e448444a419b80d601a432c416980121f740b487850d5622dc97988da82d303c410880c880130024064406f80de01ac41391110a3a02243e382fd0c6224649d788c511a103c6037806b104e444428e80c90112131c1d582fd0e1e00243358919118a01c2064c6c5000603c406488af118607ec49040c981e20324082c6ad124103c61cf81f700060324357833d1211032604487c705fa226c9d7830912822272048c09110c64bcc34c4091916a4ebc465406d8fba1f1c035806d0d8e0d6c18488b481130bec04487dd25e62392044c6c5104e1f1c035806f06e2022404880f103ee0c3c18480fd0d96256c06486af0b0e240a064c06b00de0322078c0890e1d024604483710d8a02441cf80f10d5a1aac450409187ba0bf418287c703ee07a49d7810501e2100c25893df091e227c452856101220bf4090864300d23882082c2fd0f8e0c2436493af10821ab431e8121113903c645486af120902261b882fd060a1b143e3806900da02240fb93af01e2102c20483fd06220fbc13692f50242093c70740f18d8a1f1c04481f7061e03f472283090d96019c2d483710a6e256c287897701e1022636285a906e21f1c044840b0b9a3f84082847d01e3209c035806f01e104162d487c708163f84413806b00de3b84022895b01e31e7435680c98b0e229a044c6c50e62019c3e386c505fa11742d483710fba4bcc413884100d601bc034819b0d921b2c172808904de3c9406492a7106a09b41ee83fd02420b24078800b060e18f47048df3122a1a741b085891c1a0acc70340f18b52019c044826f106a3c94035806f01e2128471683071d110326033845d011209bc01282e500d601bc07580e90192413481481051d0a254409b8d8e820b1ba434f839f294609b4386876e8193019c137802501d6131c1d582fd0e22219434f835116064f7cad3408985ca1b240338169019202246fa80eb004a0e7c082826c8193019c035806f00da3a2c35380eb20e902260338477094217341368105004a03ac044900506da0294064426d89de0bf20b4c2e50d9216a417e8067254e05a413684a1106a0414277c0cd11a509b6037806d1d820c1c71d416980d201b470283070015041617e812100ce007c0b4862709de041410f89270d62194a0cdc6c50f8e019c18580fd254e066c792837905fa0334490419b8d8a1f1c18580fd218503c6033826f004a128413686e9098e0bf4037924506c203c495d92bd0fb60484b31819b0dae0d041248ee51de60eb475a419b814e066a3edc4c70756) (ReplayFast.packedGroup 6 0xbc11c806f087204ec153823f0192035cb06884f0ec643dc3368d268277193401c802f00de08e405fc43901ae583437280bf01931a04066867c817f20f43df82d507560d42049c23f1a4101be37386e906ca0ef42258d51201619b420895ef009e35842428cdf009a348201cc02f0dce1ba401c8365077a332420895ef201619b42428cbb009e334c660804d854e1cea01ccccf0dca1ba42138092805f1b9c37286e9027600e4037816d005e333c067804d084e2d2c658404d8276035c01c867302da00bc06782590dce1b94064402f807219cc037816d027600bc06b86e70dca01346a38d1d1a8618e40a18761109a096405f80c9833232c205fc4390dce1ba43268427169619fa026c0390ce604ec06b825900de10e409d816d005e02fc01c805f0ec22134026864d08721a0433e82390199013601c81990dca0134037816d23c204ec37486d301920af478f8c5304ba024a064c6e50dce32c406b86d10e561ba43758295149e51e40648d1f046e127435341998da204841178782809b01bc21c813b02da00bc05f803900be1d84426874b1a46354c31c804d03321b9c3728cb12cda048478f8d3e833310e4326867c82db1144037c0390dce1b9409d86e90dd605b4208817102d2044c037416d8276035c01c86730dca1b9c12c812f0cda00e41b286730276035c39581992bd605b42b7829d199e57bc38741998ce61b442bc8ccf0d421264387416d86ca00e4339813b01ae1b94af58a4f0ade348c6678d4704fa1c3c2528ce0819f330431c8cc88193035c0f78cdd19ae09d466d404d807219cc09d80c88073013401c84571ac900e602680cf08ae00e4394872b0e4658243fa90710f11033e6688457009b04ec06b86e70dca066434b864d009a3314660822d1992130c32e866119a6330cb0187770f5232ec40180cf2b6613d40b68cca845b330466780d7198a0d94373872b0dca1ba420884a5053a32ec13e88fc809b04ec1b2822d1a46110c68f8773009a1d0a116c3650dce1b940cc86970c9a197433082850986035c6a38d671a6a24743bb87a919c2200c06795b32bde13d46ab8d5302db12140b6419999a208b46b24181849233420a1c43901ae1bac02f8143033234340a086b719d900e601c813b0dce1ba4169845706ca06046608d230886347c1e58eb30e85060601c813b05a6115c0c08365050b1b9437485790509060606b803902760b4c22b865d0cc219346678d471a9a359c69a8053017e0a9492e87770f52410c8068ce11006033cad995ef1086355c6a98485078e12f4236836106b611742bd8d63030234142a6908c85a733446b2822d2bea109c3a68d25005a035c6a480bf0872017c3ad87670e521cac39184e905a60d140a087f4868b1bcc30092f91ad214f468342d38e521cac39196090fea0b4c63d86f285a7349406b8d490dce1cac374829d19c609f44198345145508b6394872b0e460d942268773009a02eeb0487f4807302ec09d803919a2349406b8d491aca3d2422682d312ea08b46a042d381ae33446a48d251a9e35a46b580bf005a0a940ca84bf0799066606b80bf01723372064c0d704b102ee36895f3098a04ec06b8f49005e00e46aa8cd11a92349405f80bb01b23d5430084f70872121402f875b0ece1fec4198ce3098235641e383eb0e521cac39186eb1aca147c35b87f48177035c01c8d4919a204ec69280bf1e9200bc68b80c90ec21d2c05d82588193017c0a1870e8177035c6a48d4f075a0a9436a872b25be0b4c05d8d4104e6338c15e8f39019e03241b340398dce1b9422b8696805f00bc6648039198104ee3c2813b0ede1ba43758199022633d20ccc6e70dca1ba4375816882771dbc22086e70dca1ba4375813b0e2a05a465e413b81ae1b9c374813b033208fc54e817b01d209cc67f8cfd05461e720ccc143028204ec6728ce703321f6c37386e50dd2314c2748f0c8fb70484af3842702591e763ce87bf0eba442c09d8d008f3b02fc168476f88821ca439587230dd2115c6688d650ede1fd454e80e90f1304ec683476f8882115c66881411ac91106127836508821dbc66844418f120d9422284408f13093c1b28cc9089a354a3c2c04f0ee71b9c3748451201511062208cce8edf1c3c226c44d08863552387cd53088a3592017c02f005a347a1dec445087a333206bc2530dce1b9437486eb01ae0944387811302d2339c65e814319e9035e12286e5077a0d4406b86cf0daa437c7b183408e9b1b9437488788e87582467447338dce1ba46f1471983f632c238ac6e90dd6044a387cd6519a21bce0a18d168bc3357c66883650bc210fc6aa429984c6535c14c46f1a79e4e1c98746c58372485491d921a8d3f526455c469991c6582a167cf6525de187c62640bb817609f4167466b819a327a332cab90cca272a32cc03d10d21f1c07c90510365194e00180f90f864d3a31ec24d04ae191a158c87d0d5e0ac2318c217073d18be17f88ea81e307dc00180f1092d18b651886ad18cd123e2b6848e862b07dc18a45d1a1d23c6c628458da1d23c6c5b84545903e04742a24589800603e21cbc6d70db64b041349583100e2962158c3970561161e3ca9051055d15ce0b881f70f8e1e548288b968ac3033438880f90baa1aec4ea453782e207dc3ca90550a4725ec5844315862a125a28ed383092d13ee4f288ff13cd)) (q (ReplayFast.packedGroup 6 0x1cea037c1d72c021ea43d192ae80d3035c6718d491a4a34e40698d0680c7001406b86cf0daa0c7c09088770681017e01480050e521cac391805300c621d402f952b04ae02ea031c005005a093406b872b0dca1ba43d387332bd20a7414a84cf0582443202fc00508b221d2029c0050e521b9c37481210d7242a459b857910de455a014c005005a034435885ab033a014c7e480292639014e06b872b000a00b412680d1033a17b414a86e90dce014c62186b900be095c067405f8ae228d2029c0d70e560014016824d01a206742f682950dce351c6918d3f04ea095c52586b91ac900be51a810713dd00b637486b10dd600b42d5802f00a64c74234405380a600b400280d723c204840318f5d0335014e017802d0b561ac437383652c12014c7e48bf080a700bcb048039800a095c6b2402f805e00e2026c6e70dd257b201cc00501ae496c12681650e2a33b40058ce9048e33ac151873a805f1c5467a86e70dd200bcaf386b9084e2d2a017c715000a1ca43958723009900b6002802d08b21c54016802f0dd21bac01c805300be356c68a87e518c1017e374851f1ab9014e38a8cf5000a1ca4373872b0e461ba459b86b9009b116c3fa403980720134b048cf0809b11540024039800a1b9c6ad8d531a2a11846b281210cd500b601786e9000a1b9c1b2848f005a00e4af88d5280731ba424786e70dd6356c68a843d18c20f94332402d805a0012017c7290e46182a016c0d5229900ae00286e70dd257c2014c2c52bcd001601486e50dd61afc06b802f01265834026806f00721b9c39587230dd200b4151805307560d1c1e182d50baa0df43df82e50eba410c87b805f000a00acb0093670dfe1f143e8832b026e044c673405380de00bc01c804d012600a401682a30dca1bac35f86e921520c7c3ac809700d2014c5f48bc5007a041c9a040698dce1cac39186e90dd634241278d170242584c673936902f609cc03484f92cb2343a029c6e50dd61afc15180530dd203141d6809d0fda4f14638409d8dca1ca439181c50c2232a204bc6e51a22348409b824f1a06357c19b81211a960eb45f4402d81ae58346998d0b012e00b402f87610e96216c69690a9066e04dc67e40979a160d9406b872b0e460eac1e191e1005a017c3b087630e96204c16a92fd10be027469d8d3709be3d7486685e9084e2c4a014c0d7005e024cb06804d00de00e437386e500520eac1a383b70baa025c13980bf1a5a0a9416a87bf0eba017c016c02b005902fe37386eb05460b543df875d21ee017c015871519d233bc2da83232042339204bc0d72c1a014c16b87bf0f761d7402f802b005a0a8c38a8cf319de0c8c1208ce519ee1534529402d8dd21bac05f4029835a035c01780932c1a01341b2806f0072025c12c86730d1a0324014805f18ae56543b18d33013a0a9c150881309b634ec694869d091234c2014c6eb005600a40168ce90d6e335a064c0c901ea1b9437586bf0dce1ba427786ad10d221cc6338be119661f1c3fb921b0eb25082064c27f1a31025e1278039012e34e437486eb21520484b0980bf822633aa04bc0d7005e024cb06804d00de0a8c05f82d10f7e1d7482180c9012d02fe03781ad0dca024c0268365005e1b9c09d8c7905461b9c09080bf019a193c5f08cb31ee62cc209dc6e70dd609cc2da821d0dca1afc12787290d9e1cac39186e90da61ab4633892303d2041c3fa40f58dca1b9c63c409381261c5465e40c9863e42a2049d609199d0136037803901ae1b9c3728439009a330c0498cc90192096466086970c9a1ddcaf78cba819310e437386e9009a024c66483cb278d024e017804d199a10ec667404d805e013404996051ab5024e02684390dce1ba4208802f007234cc0378729079657bc9e3962d19be34843268776809b10e403780390dce1ba421f844b012634e469784112bde03d42e3848519b234640268d3a8127024c12789b2812701bc22484390072035c37386e504b21a5c691864d089210fc21c96030f521d9c6a986e70dd2104424288332bde3382037c0d7198a035c38a8ced0282351a01cc039005e1b9c37286eb00de09246af88d50332024c38c80d7005e00e437386e500de09246af823f0e561ba437580c9052a3c7c2ae884480df035c01c86d50e561bac11f824900de09cc09d8f1f1e720d1c5c6833b06ce050c6a48d2504fa338c46c819704bd050e37386e50dd21bac0cc855d0dce1b9437486eb196251e40898ce8827709cc12486e70dca033c0cc91a4819f035c6a48d2504ea3502037c249047e035c03780390dce1b9437486eb019e3c7c5c6833b027606642ae8143219633a20a1c6e70dca18dc658413b81ae00bcb0680531a9234946a78d07005a0a940c883c11ad61a742f08d59087212d41e640cf849208fc06b802f00de583401c872b052a03246a48d2521f63502064c6e50332293a037c23f0072092466881990dca1b9c06b8cc5005e333465889290dd62354063872b1982033ca3c81fb053a0a54afd8f1f19962e3419d84b5198e32fc1528191063500e60378039005e0324330866d1abe35ac09d823f1a4904ee15386e70dd204ec21c843f1aaa1044af784850e76338a09dc02d054e09fcaca40c980720602037c03901ae19846a44039847e035c01c8cc5005e3514225864d1a3a50243b08239109a032201cc0390c9a) (q (ReplayFast.packedGroup 6 0x21c441d8f2f10d2209c659809f8b62545492a863f22de50041c7838d2b42135c1f7809f0f5e406485291390b06141c23740c9819a033c43487c717a23e0c0f08039019a2ca456c94070b620dbc36582e32285031e1a580cd0192031a067cfdb1691032639f8c350192033477340c9800a16845d740bf819a02fc1a580c7a6ee1582062cb330d76275a05fc0050e7e0ddc05d80cd06ca17fc39783590b4e224401c81f7017e1bbc06289b128322692062c0050e7e0ddc397889103ee17fc05d80cd06ca592c63340bf93ae31ac620856d082502ee066834b157d01ce2e9815f00e502760b58807223a0a6436140938aea0d9203fc2e7009901f682f88730fee219c79788690fba2ddc7d7815924f241a444b818f055a030c25f904680e309ecae54069870a1f143e38f2f0fe24bdc47c83b080a70f941b2404d90e61fdc43487dd298e41a4b2d94ae807301a4001804d06ca01c403e8039011a05c40fb849b00a6270c55793c1007900e60388039278a316203ec09300e2013464d8365000601a4066803d10d221cc3cd87f700fa252c0dc922f14d601fc04687bd152e04cc0bf85710296027203fc26d00fb01341b2800300d201f403f808d056501fe038807d278a26b203ec071019a013401e88690f8e0d940018069278a040418781f702e2023462c404d809a01c603e8c9880bb4b041b9826900e24e3452c404d938a00e408087f90af2013404981b927060e2c83787170d76546ca8c81f7054a21a4433887105d20bac0b2879b103e1e2c0a38149028a368c02e819102ee056c3c9879720321dfc3f4809f023e0e4c2e29280809b15e43fc89c50072040402680cd0cf600f42d9886910e21e6c3e386ad25121e2c07f81f703fa059403f81b917a501fe0a4814500ba05fc0bc807f0316077c3b240b58e7605fa04ec04d000629f43fc871710e61fdc1d8837d20de4db41408a5b24c227a203ec9c5012600e41a48c9b27d22c92037c0c3063501a60348c8f00062ac45c482e7009a2f4c4e281bf19360cc41c186c1230e1fc43e48c7701fa04243ee81f706f63164a57915f04b609ec9438a3f0f22103c61f4069991e000c5588c9b00fa2714037804d00d21a445e982e5037e0e143e4809783ee446a034cc93012601f417289c500d201340df83850f921ab43c881f700e228fa049c04d17a501f60348b2480df01340348b25004e3262034c06906923262034c06904aa001402687110e8201a44e28003224a1e4464780f90b5209da034c0031562326c02689c504f2323c01e887110762f4c30c81bf27be457463b4063800a47f2026c3470099017e0ff8836809b0d3c0268c9900a70334649404d869e326401c804d02e207dc592960b0ce6559c1c8404d80722c9434c82ab069a10241ff81f718b20d942b690548073000c558403582a2163a016c1f3134900ae0b881f7007a219c7978869104e1f1c01582050306161423f86cb0a0a2a2a015c373080e09a4241839d0736008486b40298c4e007c13782ff0c5e0afc9c44027863e1192005c0c303120c6a004c0c7038617e2002c6e90dd6044c0028027005210e4004800b0e521cac391960919f633c4126824704ae33a46758c4f0fe900a60028455004f002c00286e70da21b3c372802d00520014013952b00121ca439587230175009e00580050da21b3c01680270055002601680090016001437386d10d9e1b943748d6525a633d412386711299002600580050dce1b4436786e5001200b46b28029825e009e1238670801300b401380091a26067400280d10dca1bac6b286bf23c201643738455099a02d401a894d029209343c3878d005206348ff403580161b4436795268013002c6b380d71a8e10e46828055054e00140c2845508b2354c6ad84b903b2124c0048ce0805f00bc0a44027800a009c06a86cf0da6154422c8bfe805700ac1b287290dce1b94374812f22e635542548bde804f002c06b87230d9e1ca436886d50da6359c6a38d050aa2181c6b18d5b054e12fc02a8193066a20c43b88ae50456569a005c005049a002c013961280531b9c37280351a45002e0148027000a1b9c372800b005a348c6b28455006b00e46a9402f83fe1e1a016c2570009002e00282570dd21bac08980d70e5600b414e80270dca002c527402d8dca009c373802d005e00d438a8ce9007318e46584035800a00a4394872b0e461ba437587f50d6e4b4c68b81391a0d00be00280290dd21bac67886b725a6343c09c8d00805b001422a80288017035c6748ced04fa002a014c027000a035c39586e50dd21bac126925b053a584438a820b19d208d46764027800a035c394872b0e461ba4375802d035a09340148027007200d47bb925b04ae0a746718d491a4a1fd413e802e80731ba400280590dce1bac09086b900a631ac5608b33020e05243c693ec806b00140138257005200d46b286e90e521c8c30381c0806b1164002402780be00e4013805f0d623ccc002802d049a1b9c37286e90dd6048435c90a9006a013435b816919e9013606b872b053a0eac06b86e70dca1bac6a38ce1054a09f403e87e10d7627aa01ac005049a348a013c6b100be3ccc1be8005005a093406883651eee019492d8013004e010c12b824700c6408406680690cf2013469180d700de350c67f8ced1a560f7c01a406f854a01bc6978cd907c2) (ReplayFast.packedGroup 6 0xc143e1415d8b120c143e18589019a00f443488170f8e0574630882f06264d3a0aec589019a00f443492890e2212140ae89b518a6068c1a38bc482bb4e842c4415589d2169c23d8ae0826716a49f14073802611f440c8073055202141aa40b5807a219c79781210aca3fb499c86b1032d002626e800880ff165c01c4019a5a200e2004c6ad0c52046c066803d0c52000c00486590366124403f8a508013033401e88730fee21c441d81210c521ab400c85c9023622b4a0d8577104a0024898923f096e0a940ca831a803318a400c81b10d56033401e88730fee21a43cd86ad142224e41d883b3054a000c55c8101016a4a22081c5c1054e0c6a016c47702c9006606682f902aa1c3401691f928fa199c00c810f019e45a4178402d805a00e4066803d10d2205c2e486ad03b628c2016c15527e2052c0df916b019a00f4434879b0c521aac50f815d005a040c09941bfa2d6070a0aac62902aa07048f281c3000606fa0e1c50b0c5205c49e68003039a4b620e0c0030d5a0554066803d10d21f1c3148491038205c40fb830f0d56040401641c1807200d450d8485019a00f40e18937038224f20e1c03d10d2040494481a31796070450b41a3807a21cc3fb88690f3604840d141c190ce207c04c41bf88ea00d428589c109cd0556356800302aa24c4066803d10d2048449d86a909f5068e40581b90307060c1d941a18e220ac20cece1702e1066e01a88aa83331d040a14197834600e20c9cbd9101e328a0c8c3e106c9063e2aa836481f7223c13486a505be03ea0c6c505277e386443f814b104e0684255418b837204042a141878212196a0c1c3ad0f0106062d380da82ff396c3084005800a42e20bdc00506c505e60028f7c82ef00141a1416d800a598a0b4c0051039059600289ce82bf0014798415b800a3dba0acc00507690546002882a829300146f04147800a2eba0a1c0050e5d050600282b48277001499e411f800a4ee207fc005296503e600294e081eb001496640f1800a4c8a070c0052249036e002922881af00148c640d5800a0eea067c00507a102e600285fa811f0014371405b86a2016c2be8121007a219c79780b90ae2023a05ccbc5037249e44dc408f9c921afa02dc05b178a2f042be837f011e25b40818942811f048490586be80b718a402d86bf1f06461c3e687cf103621cc01e864b18e648544f0405bac2205a40ac8468806b000c02d803480c3196c5c84035800a00d42c787d90db21b74ade804b0a1e1af407085a907fa25fc1a7806121a20c3428686e109fa03f48bd858b011e3b84269846700ce3ffc34487270172087c33682452bc20a7479c81cf007228b40678ab90b5e44fc2af8aa8819f00e406782e51f761f143e880d501ae1bec64440d78fa23ecc01c832906fa4fcc1b340d58e020cb2067ca5d280627dc58e40b9acfe096414d80da80cf1a5483f40358006019c03090d100b600d40668c5d22f6364c001803907fa16a42bf871710d21f1c41380b880cf0ff42d4853109e6163a01ad0d100b600d48bd80391742277465484ad190d00d68bd83fd00ce163c01a91830e620dcc3d6895d0a1e033c070406780c20d440018066819f16a4a8980291599019e2d48067019e0ff42c780ef0096011499491a480cf1a4c03340cf80c203341fe917b21a2190441c80390b5210d46c980cf10d21f1c41380030173364c2de8f9d09a612a423385811e361b2c5539543137502367a18fb10465020e2898ca880c3023401e8871107621a43e381210b520ff4a89800321a2018426984eb09c613a42738347010600e4060888b0172000c1fe85a90412131c07e81f7106a26040438b10817325844c489c70bf1020e046806109d2134c478803d10e220ec1a381b11fa615dc2fc4061a1a20ff42d484a908f6544c047808300c236aa041c6e1296a011495a4061800a16a41fe95130d1a0d1c3858239095259fc30f808f0dc6143c05c81f500c2020c04381dc817324cc2c7408d80060ff4273858f011a000c1fe85a921a202e402280ee8173569c257408d800a000c2c786bd08ea43442d483fd2a260d1c1a4831f0872193430f870b04722c0c149808d0bba2e7c025804508e6073c6cd8ea31d36380c05c8228817f0be43af407180e2000c06b80f1017e169406a840f188903c63f382ba81ab01c405f80d50c32035c07880f522da061a07ad61f0b4a079453640f1800a035405f80f500e2000c078861903ee03f4ade86ed0a3903d60388211017d03c62bc836481af02fc03882110832035407880be81ab0cf403840d387e2130ca0540d19ef219a4264914481930b845fd40c78ada4a7c1ab406d800a0e9c036927b04de206432b40c5954226e49b58b7c817f0e7c03840bb8b4600e204fc6c70dde1bd41848a6280e303340388027166101c61b280bb017e01c42bc80cd019e21a40ff862c80e30d942bc80bb00e203340624071800a027c2d280c70072033405f80bb1fb621a443387c70fba207c06481e1275e03f48fc8baf1f4628e40388b7e81931f1c06680050b4a2ebc4b29384813f1c442ea8365019a02ec05f80c700724ddc06480cf10e220ec43387d11e5e21a441386f505ca567c06880d3196616c47f3809e81a71f1c9d787dd194629040388b9081a30d9406680bb018e00e49bb80c9193e0d4c17286f5019a033c43387d12b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc00481d5000601c405785ff1b2614da036c09f03aa01b204fc589278a027a05ac0090a45027e0048c6680db030404f8c61018a01b41cf81f70b1215dc82a409f8ae20314036839f03ee41542c4406d818a01b41a68217040e07dc06081210c3247842c4809f18c22c6c4fa86ef016a0c2436580d70e2e219c30686af1e5e00e42a48b04816b01b40908b1b13ea030406287110f9e21cc3578fdb160a23cc57b409f818a01b415583dd01820484388809f0f9a1f3c40d887316a215a457b89fb11e62c1a04fc0c500da0d340fb82ab07ba04842c48003013e0c2418786cb02122dcc0368121018215a44b1406d818a0e7c06280f900da00f443488170f8e03042c481f7016a0fd432088f307ba0c2436581a10a4102d60fb80f900da00f443488170f8e16241b2856d016a0f7497140b5929e0312036cc710182318401e8867103e031418c86192c3e0d1c05a88f301fe18c45e2838306ca123c07181f70b9a446c06a84d502be2de4081806d007103e658b80c5073e07dc060858912ce04249d4830f26b22cba063c8f305dd030609280c50b12051c82f88690f8e1a6c092814720be21a43e3811f018a16240a680c100720e7c06386190c62587c0fb820706120b8c0a884b1174a169c47985b8818f0e7c17788f306ca031c1ee894e81830534092814720be21a43e380c50c62587c2c480030b3e05742d5816501f20e7c0fb8977272603020b2c023004218ca07cc0c50c3218c4b0f80f909620e9c5d2415d829a04940a3905f10d21f1c06286190c62587c08f8589263a1ac4a61839f03ee0c3c084896701f226f20a6c11f0aae1624092814720be21a440b8c8d0a76219c40f80c50c32259c49d84d109620e9c4ec8fe30071051e092811f018a16241a681f70dde2ea207fc6170d0e12c407f861a824b16240628125023e0e7c0fb939713bd0496062811f0ada0d9447983c8823f31c406280d711c6038a081cc6d1fc63142071c5890dde000c5dc40d78af20d9406288f30631035606281210b1253e41bc825b1f5e2de2062c0c50c5903362d38142818b15c432940c3801230f2054c17101c602a2023c467008d03069d79051029901f6004803d10e220ec4c7807d029e364c21a85f5032501f6004898f00722cdc03e40b98b4e051a055c009196502a60048b96814305cc0aa94b48113023c40383a907b20dcc1d48269023d01f6b2e916f032501ce01a807080bb002438889d50d7e0c845f0404da09600e2004c6ab001100b606b816c801300b400484dd17790026004802d1891002635c80090b12417c173804d29390026004802d16d500261d586b9005a01743888009044a09a406682f9080e45241be87ed1e6a1ac43d0911d0d4a1b74039807d00724ce4a26407d85f258dc04493cd02e101ce2d28ad080bb0334355807300ba01f4050802d055d02863778009007a219c7978869104e00b417c840704d245241be814b0aca1fb435885ab0f421a942339111007214540b181710c6608642c986a9134d01f6016866280e7000c1a9803d10d21f1c01686290f72161a02ec02d0585016e2d49513106900b60168009041e0334060816506ca048401e88690b1207dc93b83e507ba4a2407e87c720a2016c5bc88e70fbd016e0b28365019a048401e88690b1200b40fb927707ca0f7494480fd10e61fdc004827306e60be426e841b04d245242038039016e0df479592b5178a31c41d883af0aca1fb42e180c3121a040a016c165019a0024016814f00b658dc1b982f904d221b405b8085059d016e26e8589060a0334004802d029e059409086290e22016c05080a9015602b4869826b044e072c919869704bd016e26e805b0b1200b4066805d0026002406085a9007a21a43e38f8301fa29b202ec589060a00b423a80cd0012030401e88690f8e0094205805d1f0603f4ae1405d89ba016e0b283650af21624066803d10e61fdc434879b024212145a7897d020206e44058183251100b600491e109ba0594066862902ba169c02d802d00ba11e4148405d8b120c140b28365019a00f443488170f8e21cc090800904e600e41c38bc516f241447c181f908d201f4337888c805b0be41cb802d00b9016e00491e109ba0574272805d09da05941b28589060a033401e8869104e205c3ee81210e22030402d807304b6098ca3980d50172119c23e8039070e2f140628faf294e163206ac031024a175c14e95851eb2021c0af40b98e220024066812102ca0574276858909ba016c039825b060a4784272805d007a21a440b87c7282602e414e87c30b763e0c0ca40b982ca0d94066812124b6519405c82590472241a05cc1650c521c44767869680e70d943a98297010e496c43d849d28ca504c35387491d25016e00491e109ca01742d38365060a00f443987f710d2209c40b871105b201cc393837b050e477c233847d00720e1c06a860b0b56016c2c6407380120b648f084e500ba02e4039829b093a477a039c00905b20b2c06085a723c200f443987f710d2205c3ee812104b6065c01c847d00e623b48b591410b3646e47a686e10965065e1828387178a03141d98faf037225ca06ac1ad059603541d98bc482cb059401a80cd007a21a42c4928903ee1f1c7c1815d0b4e21cc3fb800906161b2436582e30d8e18ec8248b79028e21545e24195905e2de20b2c0350b12) (ReplayFast.packedGroup 6 0x30406a40f781ea169c39f814306de03dc89381ae81ef077407b40c183da1f4401e93b51f6e00b401a81f30182077410a40c18a0a151205cc11700cb01941a780a880cb000c1a786bf020a03d439f812100ca3eec18580b900c60d1c06040b980061afc1a3803c80cb000c35f837701ea1cfc3e287cd207e1e7c0bc8181034604a405c816f00c904861a3834f00061afc07a81210f8a05b2090c34f020a000c35f80f50e7e05b409081a302f105b67dd802a824340fc1bb87cd0f3e02e402e816f02d902e624f93051fe101b61a780030d7e0d3c05c80b5069e04140db834700560ddc2d580f50e7e17fc0bc81a30bfa0f0c1be8fbb0f8a1f34797881b02423f3c03641218a0204841f69569001106de1a7814701730d3c1a3802b00060d3c1a385ab01ea02e435f81a70f8a01c44af805c835f02a4a8f805c834f00f41854121812206442944117869e051a082c1050c324ab2082c34f05b6049207ac34f01ea000c0ae40ff820a3a0a07bc1a100fd03d62d28375069e03fa078c60311f503963398f4901ee1c0cabc822b08a203c426281210ce603dc7a487032af2478439080e509e21d3c39285e503d20fdc404850911f603d408b40f1824219cc07b8f490e0655e48f083cb2b62142447d82131e960394078901281eb058c07a41218ce603dc7a487032af2101420584f081ef03dc2048f490486051a07bc00901ee3d248f086370242049424c84a50c3e1a9c0d3818104b601c402e896b2942030a07bcf4923c208ac261823500fa13c40db80030b52126420584a50d7e56c428481250c3e1a9c2c881af0efa099c18180f700ba02a433a81de846b08ac10f423380fa3c7406a41b1836201fa118c34f273508be2af85b7070a0f4a116cddb110108ae2018e6c845303f4113c0d7036214ca10fc035025108767ba8522843749ac03485bf1f762aa206cc60101b2262c00c421983ba02ec13881df00fe007cad54217829600e210ac0d700fd082e05d81dd03c1081e21c83e8840b113c1b24203887e0d920fdc44b06c907e621e836483eb11141b241f38ac60d920f7c55b06c907ae2b3836483d315ec2f140398b3200e20f0c59b0071077e2ce803883bb11f401c416182c200e20edc59500710766240803883af174c01c41cd8bb200e20e1c5db007107062e7803882c7058c01c41bf8a2e00e20d9c519007106c62d080388347167c01c41a18a2200e206ec1eb01b903460688dca833b434c10d41998aa6108206ec23101b9065e2d48394832b58ec19f409fac3e105a016c06d013e0e2401641938226073c4c792351c6500160029250807b0b9c172803c830741fc307406180c22ae203bd3a50419016e1b9802900ee021c250802500b603ac430417f8d6206320b8d61f070105b63558009801232c20b2c009065d020e004808282bf0024389415d801258420adc009196903b600480ec82a3002498d414d80120e620a3c009042904a60048f0c824b00248d24121801231a208fc00918f10426004857c8207002423940ff80121eca07cc0092991038e004892c81ab002464340c5801231fa061c00917d103060048b0c816b002462340ab80122742054c00913b9027e0048b18811b0024527407d801232a2039c009165901c60048cb880db0024639406580122db202ec009174100f60048ade805b00245bd402b80122ce2013cc6f001301b401e807100da002419e802b05f200f4004802700da05c44518207042e186479293df005a2fea01ec0c10013009c0048a4700ba009c0368073013e046c2c4803d10d21e6c004818b13a9017601388aa8057009c036802b00e201cc47888aa805701b4015833d013e00f40138003015601740d9402b807a21a43e380c5004f000c004806502e208440158027007a15cc4344027813e01940b88211004e02d2015c0a900da16840468625013e01940b8821100fa01b43888225004e000c0158470811b00e404f806502e20844004807d04d20dcc0368711044a009c1078e1b06fa2f74aff808d2672320a054c07d06e6027c388819880fb01f40328171041e080c03680030b4a47845788a6d216a03ac8a4407d80fa01b4038803d10d21f1c03281710422000c054879480fb027c032817100da01c43888225041e080c1b996391e4a030ca3f807d0a61030e036806502e2083c101837300e258e479282f9005901f604f806d00ca1c440b88211044a01c401e887110760d942d285a12bfe1dc4a0080c280cb0194036803506ca01cc2bc820f0242000c127824d00fa39fc7c687ea80fb01b40398035029e16a404f80031492128a032c06d0b5201cc01a814f07e2000c03680e30b5203bc07c806501c203540398035013e05fc97a8c2900f903e6036873100e600d40a790c081c701b40398035029e16a404383f080cb01b403980f9047258f4071840b07ee52d4393819d0242027c001806501fe14b47c695e31ec6040c1298620820708e40ad825881ff01b40398035029e58f4071840b07ee52d407c823900ca1c9c0ce80d5013e109428781292bc63d8c14f406580da038c2058727033a00d403240f980da16a401a8073029e16e2071c06d00e600d40a785a91eca12a439890c081af142c01c40d5867a01b2062c003062a05c204fc347013d0306478806c813f027c03688f100e1027e04f806d00e622aa04fc06d068e)) (q (ReplayFast.packedGroup 6 0x1afc05486a90fe201e41d881ad020613a4010860900ba07040a9818680f30df4203815f00b9011e4b580790152009c044804700ba054c0af8186808f011c03c802081130224023803100f202ec894808b00420172045c1a10152009c0af8741030e070410b40478112011c02e861902da022a03cc0a9004e022400186bf02ba01e4023808d00ba1864173808b0a02054c17b87990f8a09840be4079868e060400186bf00f24c4a04fc07d01aa009c00186bf02ba461204cc6bf02ba1f02044c6190112009c06a84ff013e169c05280ad0c9201c42df80990d624ba443f88270b02119c257840109510266044802701aa027c05280710b7e186435084670ba220a44108b9b031e0262056c089004e035404f80a507ba0ffc0c78f97102a3ecc056846726fe01c2056c0d507ba009c1ff818f1f2e20547978089013e02948a286b125d201c2052c5a70c32587c0ee88f3014a01c48a286a7031e0f741fc840d0df21ac412d8f97102a3cbc81f87350e6e16ac105807f029606cc012826f00ba057c88b896f0d7d027e06a8027011201f404f81dd228a1ac405283dd033201c2052c1dd0c3202ec32480af080212ba04fc7a7004e1864479809f07ba0324322409f80fa03542d68f97102a03040b74089ac3e009c04f80030152017404486be814716ac2d8804c8117068410c4089811206d405d40898c324c84a9281b50f8a077481f86a704b6099c88b814b0103045c0ef81b3004901d67b284a90053034c278402181460d4417c9149080e09a48f08339004203ac07b804502d2076c03a402186a20be48a4826906e64f4c8f08029002600840b180810116029c0904081a3c20d442038269010a2b6c23b84cf0d4900a61348373010200a43a9815681030be41b98269271a101c19b83390112441c83a808103960a7a051c86d04961df204ec26910a60bfc180888f0d1e132c1b9836923c202740518161014a021c0d440a58116005c4aa40a384d2214c180888f0d1e132c1b98369033a56d47a681dd16c10276134885306020dcc1b480a30d1d01de13491e106e6029436f83010d4e02b41b4809d00ee028e05180812b6a0764a06409d84d21b7c351880723c20dcc3be8f4d05ba027436f82690d4e06743c78160815b09a405286df0d4e47841b9948106be0d7400c8077013a1e3a03bc05b00ed0296134837303924464ac180a523220b1c5b0877d0d4a016e23d805a810704440798126808f02b44b5801d02a202a401580470106023205ecfbb0e4e1cb403480708107030c7dd87cd0f3e062a023c36f008e1cfc0668146808f023408f896b028e02b4015801d02a23eec3e28fb300fa009c03880830eda4cfc02381ea815f02ec0ee84a8815b25ac182801d02ba0d1c046896b0152030c0dc83e30315020e09281470c3201340ee80bb0386073440490c903ce1c240bd407b809a07742d5851a803b01ec057801d017a04bc384814f0a1202b42d4928701fa03a41a586bf2ba200b401585511f7603b42d587cd012620ec04140bd80f602bc06880bd01be083c81280e906960344127824d017a00c42d4846b2ba20efc31040df803a03c405e80e9015e0d2c01880d1029e093412780ad0b5211d48eb92a508d6056406f8f8f21c20efc0758367006e00ac038838900b903c605e801d00ca0892068c003003a053c074802d017a1afc994807980f2034205ec01d00f60492056c07b003a04a203dc07b223602f48b08211015901ee05e9151017a01ec321915e80f701ec05e9161003a02d203dc10b01d203c400e80bd000647e40a7802b0d7e01ec994808c80f701ec03e410b803a02a2078c0bd22be02f4396872522c2053c2079219271636ccb0c83c3041a400a074c01d029e0d4205ec5f1003a051c10880bc81a300ac03e84bb015102f606880bd01e202bc875958507f64c94a6540d1817a03c487583fb0a1202bc72580d12a1502f68a780bd006202b205ec10b0812103c07483fb017a00740858409028d042e87580f1815e053c29780f10c92172c36b861d0c2e4784566843081e3438407885a9015903c605785410a5e4c6205bc01f05fe3e4c0f280b72b6902be0578035015b051c00ec01d22a21c9447d943b0d1602b200ec01d021604340789076821b042c0018705029e43ac218872523e903c628485a9107e54f4382800302160074078855125ca043a078c7310216532c34587050e6204342d4810b0bbe142441f8003074a03c2086c14f0e0a042c39e95790f6a2ab2085c01d015e066a056d28722be0074382814f0ef500760bc817f003a454447d915f0e5a439420783fb0c8602b4a49401d82fe05e42c587050a12043408593fb011e0bd418b801d24a505fe0bc858b0e0a053c218869111f505e62f8858b0e0a1a0c30b842b11f64904322864704460744441414f8692053c2f88178829f053c0a340cf819e153a0bcc349029e04920b7c15b0dfa3eaa0b6c0a9036a009a011c01f0046189c012826f1da21a9c2658954824325548ef4117837e07640ef40f786e602dc7c080f581d656d2060cfb31e5e187c03e80d50466119c35086b1277e01c205cc07d2ab205fc038406d8346036a01ec0b1014e02b4270402d80060d3c35f80b9068e169c39f814306de01941a7806d01ea069c01e87c50fa200ac07b80c102b603549da8fb7005a041661081248183) (q (ReplayFast.packedGroup 6 0x3e60178ad281ef50ec00440f3a5da0022078c02f140903b6ac6800881d700bca4040e9a7fa0022071c02f22f1037e7ff800881b71c8400440d98e3e002206ac73d0011034e38e800881a31c6c00440cf8e0e0022066c705001103263818008818b00bc5e540c3805e2f12060c02f11ed02fe0178bbc817b00bc4a140b9805e264205ac02f074102ce0178be0815b00bc54340ab805e2f92054c02f15e502960178a12814300bc5ed409f805e2faa04dc02f169d02663bc8c88812700bc5e3407180e226d2046c02f039d022e01781d2811300bc549949a810f024454f408580e22522040c0910126318203fd40d04ca214a023c0b1014e02cc262804680570074747802a80fb004c00e947f1b8901ce00480350b161e52018cac7003a2aa40178a8300e606e403e85ab0b7e00c203ed26b00120d245304079805e2a0a039c07900e601f4017801d074501f603c8073003a1a7c2788ab9155216dc0f791891e2101e61e2879480e700241a48009005e01cc001858b150200d4118407380e6000c004858b006a297c3558a5680e70024009801d00e6000c55c873d02ea16acadb807d035a03f410d807880fb002400985390e7a0f3a03cc009005e004c39e91db01b2182a039d26f0b5616c400c8227029603f43784071801201c41a48b1680e300bc5e2806d27d231c2036c003153d019e004802f0e0a1cf40d181a103820ada032c34900110176051926a80b7436c455404f8d2a0022024c6910011011e80f800c808301040fd81f91b8101066e481f51e0500be1a78008805b041c017402195522a0c563822f14c1005e0099599285a14ca009c0090e4a16a42d280130e421b64010802d002e22aa016c0090e4a004c39086d9004216a400e8041005a162c455404180121c9400987210db216a436b863d004222aa009c0090d2a00243488012807b1a2c00440138bce004c020850d003a010a009c5a90a56071cad490bb00260ae2010c0130082002429785a5003a0d3c0e7803d0d2a1a4412b8021053d00f600485a5069214bc2d4801d007a1dd4004834f039e0c94096829e807b002439287210dae1c0c023802d007a4a12023d107049a18aa020c009003a14c4a9e87250006153c02080430e421c0c0c191070c55010e00486950d1610ca020c009049a093c39087030305005e004858b09e1004e004801d002e20fc39280131ffe101429a803f00cd004e004883f0e4a005c00e80130a6a00fc86084330d1600b2009c83f0b4a00540088013032e13c441f804f00920f5c0218725003a094c016c0090e421c0c0354021801216a420a95a90256000c3838333019d0026001800900da0084084402b9eca0032013c6f90e7216ac2df8018801300b4004801d068e016c013802b02ca0312015c0710082009c1a3802b00e60e2442b80aa805700ac55a80a88083016c02e40278012019402d8347004e00240208009003a053403e805d00e2035401581ef0c690106020804680b7009c004806d00f216a401a91d7006a187c1348807075206543a982df281a016c0a0813280f301b401391e10c3e0ea4004820d003a035405c81d90252588432f406d804e00240828146804f0024013806591e2087a023c5a9003a035c0ee886b0063077400640278012007421980270c4a10740138625001200746d3402780120074ad3400d81ae06c2004c009028e000c023800900ca030c010805d025201c4013802b001a040c0d186bf0062057406a80bd00f1009e01380d5000600c600480710df20194010805d01860e0c09486190d7e05743e08f8304b61f14a1486a2804f0024032802100ba04a430c8027008e00c40d0943f0d7e01b40d180798116050a036c02100ba030c038807d17c602a2032c3470012011c036807d016a009c0158065032207ac1a586bf05ca30cc0544065801255a4094404792d60024032804700b9019603280270a02002405a812923c20ddc3af8171017e149c05482f300561a1435f819108510196010805d12d60024023c16d0251002603280470012009c092805300f20d2c0c086bf18ca01fc02e80850152318c015407f80ca011c004812500f20604632834b0d7e009c02985eb015101e60018047024a0084054805d02be0194004802700a61afc0ae81870bd62acc0a5818f18ca02ec0ee81e103820352032c065008e002401380d5024a01c403f802b010a017404f85a701b602040af8078810b0d1c0104081808e077405d806501aa1be409280e301b613a40aa8173014200847ad80c300ba0e0c05480810d6206e4a3b408181c61e843528081004a096c147828d01d60c7404c407f81aa01c437c84ff01c6021c05d81dd00fe036c27480211eb6030c02e808505da022488486a502b6096c17e86cc81130bb43589361013621fc0a5885d03c2184c0eb85ed0d4d01fe0ee80bb00e2035403e82c900ba008407d83a90d1e1b74188807e810f0c7c038808700fa0b2402e8021031a1ac407d408780e2169c06d802101f2017403cc8570151019600186bf008e049401880790056021c2d38065019a0084061805d01520574246808a810f01c4023812501c6107c03e808904d2008416f82db0efa021c21181bc8113011c09280790056000c35f808905b601741c48031015205740dd84948113030c054815d278501e61a380030186011c09280270012) (ReplayFast.packedGroup 6 0x2852011c00700220fcc202806500061c940688029020600bc011853303a2503430f808e8047001c00883f3080a00d439386e10a1e035ca678023004900a6003801107e6101400187270e4a036477b940f26de089c2998a6d016e232403f80dd020a0962008c007006a23c4393872501b2035429c802900222bf4022804b064a0ee480785f680531c9400180ee802b17bc0304007802a496c123801d00061c9406c807d07e2001c145803f20ee03ba00ac07d000e0054014801d00ca005c03b872501b20354068801d053e188483b85310252035c020812d013100a600e872501aa475c01480a720f500a639280d500e9005600e872501aa00a2003c0d9003a23c494594fb021900060328015000201240034021838a15ac02f85f4802b0054032800100422cc40ea80c6804300040314015802a000403282830d6207548a2911b21b607dc1ee82ef0812077458b85010122041c292401580020194003c063166100060018007000201e2003c0150002000c0038273004200741c28a9f0122015455c803b2932014202ac0ed0922002a010c001000600541c2831f00422aa455c811d03e603fc6ed85ab0b7e1fcc0d183b1035a02e200ac0010006001c0278015001e01cc54f401584e603b455c803b092d001e0008007000627b411d8015157200ec2c94015802a00c4038403b863e071402e8020802b03b4007caa90d8a254a003c001000e000c005c049157d001e1c28001063e1acc35a86f70d621854007800b00aa01bc3f89073000d002e30a8673070a0c7c37b801500160cac17680078006093c4f6800714e1005602b8326801f185400086b30d6a1b2c33983850dee003c19587d70016211c02b8654801f13f40698055023205242d5853f0aa225c2000c6b30d6a1bdc17280010c2a0054007867301a600ec1c2813300ae002c8a98119029201bc2d587f110ba13f429f8551028100ee007801500021854172831f0dee1ac401d95f710ba1f143e980a5012e0cac12b824f0232001c7dd80b501fa04d201dc00f0c9a13f401d80c3003a004c44985308077003c000804f00a60b940488088801f025400a86b1012e025401d864f002a000417286f70d6203043e9887f0656003c062809b0a7e1ce204dc0950d62000400a803b0c9e030443f86f705ca1f4c195800f018a1854afb87c51f760c2407e863b1f9e121c2df8751044e030a007c01d01da030c04d800f2bee028e3e2944a8137007406183e7017e02840518fce801f0074061850301ce088402b861505ca0c7c08881f703fa041c007830b0f6e1f140cf903f2b960294003809a822320149d740c18002025437b82e50c2a21743e38fbb01fa030400e80c50a0a089a060c1070185025601d8057002a000430a82e50d661ad437b83850016454c08c814900de16ac3f8885d09fa14fc0a080cd0aa100ee00082e500763e6c3b581328077000401d8677002a185417286f70d6219544248755012e0ca201dc0010c2a0b9437b80c106521f4c42e8095018613fc06280ed01421ec4051803a81830054358809786fa0294447811e812b00d401dc6ab017d00563568001800202cc02480010d62559412d869b0f8a40fcae5809b002a18648a280c107b6122c01d80c5019a04ea01dc64d0a76569a000c0010092025417287c51f4a1f4401d8f9a812b025c9d7400180020b9437b81110ca202548a9803b1f4a212c098926d0a7e4fa4a2589bb003a26c2098c001022200ec7d293ee80771bdc35a86b30002015c3288221012a454c327838505ca1fcc44083b1075e4bdc0c482cd03c61ff4357827f05020c243e587c510021d1c29f80e7026204dc7e6813906e2111c10285010a0e081c01d83d4812b0e1404a4111870a0b947cd80958fa61f543e387f32775001e960888f223a09a408886df2b05000600080b303aa0292000c2e50d6a1bdc1c2814300aa000400380952b3e2bec3ea82010fe61e94a9083ae8287051c0a180cd070a0b9435986b50dee002c7cd91530ca204640a485ab00de1fc442e84fd0aa101be1d8806f075d051e17286b30d6a1bdc0a34149a4d601bc9364147870a05240ea88ad028d05261c2891f028f002c7db4143947607546404141818a4fa44de406f830a01ba005c7550faa22143f987390762002c1d741338c2a0b941c286f706521f5c42386548203019402791a081e70fcc00e80ad086e3d2487380f31ef502b601e80ac81c324d463e40ad8192036c03bc0d50119018e3568629000601944ff8a61043a018c59580a912ce04040f88add00ee02b43ab8b16817708740318b2b0152259c08081f115ba01dc0708b170eae02ea031c0a901aa018c56e89a112cd020e0d280830169045e08b8c9e81c70dcc07140a7814e02c4167412f80a650d208bc0b313aa2cc464092c7196502e606a860a806300c44a940ad83ba045a045c053011330cc05c401f81d6022a00dc08914aa02b200ac01f0036005483a826f0d4504b62d685bf195504ae06480da8253004c29884cd0dc2151c0a44127899a00be009801d086e42bc5af4021805e008203bc02f00ed020e0178082824b00bc0c94121805e05aa08fc02f060d046e01782fa801321640044117805e08f2088c02f2321043e7c5800881bb00bc06e410d8e8a0022085c02f03910426017811a820b00bc7b04103805e2e5207dc02f0355)))) (q (q (ReplayFast.packedGroup 5 0x260038009001a004c3d58c6101da3142009c007001231c2006c0071f761f143e8811d22a629dc4dc40099f761f3440d91f125d6003400480d5034601a4644400d9f761f1479787cd1076206c8f893c909fa1f4418f80cd01da036c392800d002216ac9328caa802303340b38038801b03348a992f702322302004c0e1094e3222003c007002204ac00b8009003a008c00a95b123050026004800d003a1812004c0190026005429980070022036c06786db107e23c4004802726de497c01240278012001c1b54025803a00c408b86ad147624ec4ff8a731485006600a80130a62004400380db019e040c01a801d023614cc41f800326de006440686d721e9003603e800d002a004400e80130a6600940139284804b00540098533001a0094013c0b101ea004400380db019e040c05886db002a004c298800901c60db40498623020100960068015002614c442880070022036c36b803509ee2ba4350400d803a0094ad3800c804b004400e802f008e01ac008801d0511005e0568015003a004c29880f328fd0056008800701d10046027803d00f900260328009002217a404640118022005400380df024d00560088009016a007400b80250bde00540194025802200d401240158026001c231845f2906036a008c0070052007400485e9016a0044013802b085a00542f74027802200ac12b8009003a03e40f785ad0bd210b475d80271ca204f46e640278012007407c81ef2b32095c73e81371b9900460698013001217a405a801d0a621b8406b8257085a004407c81ef0b5a3734783820302ee3c42008c1770bdd002600880fb0b4a009c0048022804f004407d85a5000e00dc01f4011804e004401fc0ad00f9004601f80110b4a002201fc023002300740088c7c804f007400888f1006a009c01f802309b100fe0098007006f007407985310db2143402180da804f02d40278013000e007406d86d90a6614c4acc80f301ca117c01b40118022009c22b8013000e036c36c84510a61009e0088027000e00a606d80c900f9009e00e80d30026005429886e102ed005600e95b0801302e4003801d2b622f3c00440118022005405685a5000e049c3034015802202b47bd802e8023008c4ac8023016a0c140088029002a32ac2df80271df63ab443f87c7027e082200ac0130046001c00e814b002a03f4a1885390a6603a4a798453016210ba014c0230032089c0a580fd0029008e00395328023007421685ab060a32ac37c873910fe1f1c1148208800f019401180b5000e0044079801d002e00a422a8032805301940038035004600964788f950d5603c2011c02304a20934003803511e2) (ReplayFast.packedGroup 4 0x4412882d90496042c43686df06023b4c08a80ad013a020c14f4011801e09a41b980650efa00440878b6101d60272008c00f25820934001806500221df4134837323c2019404e80eb02062d8409090888023001c1b9888f0106007c089829e801f000c0068009157227b456380790d5e2a44032803b05050036032800901da001c001806d05062b1c00780788013003400480650151003600480170026035400a8011001a00240328b1f0032075405d401993fe259c90a8fb5031500560048014802f002400a8011001a00243b48065163d00560038065162d00460068009002a005c00381c500ca2c5c2b580210a9616ac0084017800e00540e280ed00120c140408065162e07fc0168787106e01640a285f90226023408c81fb04bd0056076800900270194595400d8012019459d40098012027c0038009018600340514011834203dc3928010801b001c37d80090186207c006801301da031408e91c88027001c0068f2f0df6002406182e503fe1db49da91e9106e03141ee80130ffe005405f86ab0165005602680af0b56134c2f980a08027016c03d8108801b001c00480c30ab215ac06280ed014100267dd87c50f8e1f443f88009001a002400985590ad632ac0768c888027001c0048fbb0f8e1fc43e287d118e200368a983850195)) (q (ReplayFast.packedGroup 3 0x1c006804f0022001417280010186022c059400185ca0004659812f001500060008944801b013c048800b800e01c2002c007000a004c0434005801200f4561800b158e019400d8009016a00f406980130002001477f400b8012094c127800b002a001c0088124801700240058007001200f40328ac7002e0a0c5618a9f001a000400791b710fe205c9598066802f001c00980530109005696084908027013c00440118092002600180070f860022007cac715862aa4000811d045a46da006c283070a01e2004c0090006019400780b5003600340038ab90226023471881c5037602f2007c007001e000c032837304d2) (q (ReplayFast.packedGroup 1 0x2cd2004c001001200f40554007807a0022000c009000e0044032800504ae094c124824f001a00045988b17020e1ab40898e3f1c6e35ec0918e388003) (ReplayFast.packedGroup 0 0x600240008005000e01944ec8cb727d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33445 : (runProg 6 (evenMask 217) (s33445,get4 s33445 0) p33445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5220,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1751,Z5680,Z1751,Z1751⟩,⟨Z2489,(R Z6942 u108 108),Z2489,Z2489⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R u54 Z1092 54),Z5346,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u117 Z1914 117),(R (R Z5804 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7295,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4511 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1280 121),Z5452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z6202,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7808 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,(R (R Z4978 u78 78) u127 127),Z705,Z705⟩,⟨Z1556,(R (R Z5556 u56 56) u120 120),Z1556,Z1556⟩,⟨(R (R Z2316 u46 46) u61 61),Z6749,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5260,Z932,Z932⟩,⟨(R u99 Z1794 99),Z5711,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2547 121),(R Z7032 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4211,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5381 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z5841,Z1957,Z1957⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7419 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z531,(R (R Z4683 u56 56) u120 120),Z531,Z531⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨(R (R Z2157 u46 46) u58 58),Z6382,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u71 Z745 71),(R Z5002 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),(R (R Z5584 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2380 126),Z6798,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),Z5292,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1832,(R Z5742 u127 127),Z1832,Z1832⟩,⟨Z2596,Z7137,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4301 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5407 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5974,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2864 117),Z7506,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4938 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1393,Z5510,Z1393,Z1393⟩,⟨(R Z2210 u35 35),Z6486,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u12 Z775 12),(R Z5029 u78 78),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1652,Z5608,Z1652,Z1652⟩,⟨Z2415,Z6860,Z2415,Z2415⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3840,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1049 u53 53),(R (R Z5324 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1860,(R (R Z5771 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u99 Z2649 99),Z7193,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u1 Z389 1),Z4399,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R Z5430 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2056 u56 56),(R Z6086 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2963 121),(R Z7708 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,(R Z4958 u78 78),Z641,Z641⟩,⟨Z1487,Z5532,Z1487,Z1487⟩,⟨Z2250,Z6686,Z2250,Z2250⟩,Z3357⟩,⟨⟨(R u1 Z827 1),(R (R Z5056 u78 78) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,(R (R Z5640 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2450 u127 127),Z6892,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z5229,Z895,Z895⟩,⟨Z1755,Z5687,Z1755,Z1755⟩,⟨(R Z2502 u108 108),Z6953,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4079 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R (R Z5360 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u54 Z1927 54),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2700,Z7314,Z2700,Z2700⟩⟩,⟨⟨Z459,(R (R Z4543 u56 56) u120 120),Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5458,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7813 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4982 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,(R (R Z5563 u56 56) u120 120),Z1566,Z1566⟩,⟨(R Z2321 u61 61),(R Z6760 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5267 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1802 99),Z5718,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2560,Z7051,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5387 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u118 118),(R (R Z5850 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7456,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4721 u56 56) u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1363 u28 28),Z5488,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6402,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z751 71),(R Z5010 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),Z5590,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2391 126),(R Z6814 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5301,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1836,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1836,Z1836⟩,⟨(R Z2611 u118 118),(R Z7148 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4312 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z5417 u127 127),Z1177,Z1177⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5998,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2946 57),(R Z7562 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4942 u78 78),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5514,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u99 Z2230 99),Z6526,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3325⟩,⟨⟨Z794,(R (R Z5035 u78 78) u127 127),Z794,Z794⟩,⟨(R u1 Z1669 1),(R Z5616 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2424,Z6875,Z2424,Z2424⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z5330,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1876,Z5777,Z1876,Z1876⟩,⟨(R u99 Z2656 99),(R Z7211 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u65 Z415 65),Z4413,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5434,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z6114,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7727 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4964 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1497 u125 125),Z5536,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2254,Z6702,Z2254,Z2254⟩,Z3375⟩,⟨⟨(R u65 Z847 65),Z5200,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1733,(R (R Z5650 u56 56) u120 120),Z1733,Z1733⟩,⟨Z2454,(R Z6897 u108 108),Z2454,Z2454⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z5240,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1759,(R (R Z5695 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2506 u108 108),(R Z6988 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4091 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1116,(R (R Z5370 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u54 Z1934 54),Z5821,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u84 Z2707 84),(R Z7384 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4587 u127 127),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u92 Z1315 92),Z5464,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u121 Z2121 121),Z6330,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z7843 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R (R Z5569 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2334,(R Z6775 u108 108),Z2334,Z2334⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R (R Z5274 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5729 u56 56) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u54 Z2567 54),Z7073,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4251 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u118 118),(R (R Z5860 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2825,(R Z7464 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z547 12),(R Z4921 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u92 Z1369 92),(R (R Z5496 u56 56) u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2183 u108 108),Z6426,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3230⟩,⟨⟨Z761,(R Z5015 u78 78),Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5598,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z6835 u108 108),Z2404,Z2404⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u99 Z1845 99),(R (R Z5758 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2626,(R Z7167 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z365 71),Z4339,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5421,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z6022,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z7608 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z605,(R Z4947 u78 78),Z605,Z605⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5519,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R Z2238 u108 108),Z6610,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3334⟩,⟨⟨(R Z808 u78 78),(R Z5040 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1695 65),Z5626,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,(R Z6880 u108 108),Z2429,Z2429⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z5337 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1895 u53 53),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2661,(R Z7244 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),(R Z4420 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5438,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2077 u120 120),Z6138,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z7774,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4968 u78 78),Z654,Z654⟩,⟨(R u126 Z1533 126),Z5542,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u12 Z2258 12),(R Z6727 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3384⟩,⟨⟨(R u65 Z854 65),Z5208,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨Z2472,(R Z6913 u108 108),Z2472,Z2472⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,Z5248,Z907,Z907⟩,⟨Z1763,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7026,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),Z5375,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1951,(R (R Z5835 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u117 Z2757 117),(R Z7407 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z493,(R Z4647 u127 127),Z493,Z493⟩,⟨(R u92 Z1326 92),Z5471,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7851 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4995 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,Z5575,Z1582,Z1582⟩,⟨(R Z2344 u125 125),(R Z6789 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5279,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2576,(R Z7103 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),Z4275,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5400 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7481,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4930 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u92 Z1374 92),(R (R Z5506 u56 56) u120 120),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2188 u108 108),Z6442,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u12 Z770 12),(R (R Z5020 u78 78) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u92 Z1639 92),Z5602,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2409,Z6854,Z2409,Z2409⟩,Z3522⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u84 Z1019 84),Z5317,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1851 99),(R (R Z5765 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2642 99),Z7182,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u71 Z369 71),Z4377,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),Z5425,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z7658,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R Z4952 u78 78),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5526,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),Z6666,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3351⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z6887,Z2438,Z2438⟩,Z3579⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨Z1902,Z5794,Z1902,Z1902⟩,⟨Z2674,(R Z7268 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),Z4461,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5446,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),Z6162,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3030 57),Z7789,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4972 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R (R Z5548 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u12 Z2262 12),Z6739,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3390⟩,⟨⟨Z873,Z5214,Z873,Z873⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨(R (R Z2480 u46 46) u64 64),Z6926,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R Z5221 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1752,Z5681,Z1752,Z1752⟩,⟨Z2495,Z6943,Z2495,Z2495⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨(R u54 Z1095 54),(R (R Z5349 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1919,(R Z5806 u127 127),Z1919,Z1919⟩,⟨Z2694,Z7298,Z2694,Z2694⟩⟩,⟨⟨(R u12 Z453 12),Z4523,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1282,(R Z5453 u127 127),Z1282,Z1282⟩,⟨(R u57 Z2091 57),Z6214,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7809,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4979 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z5557,Z1557,Z1557⟩,⟨(R (R Z2318 u46 46) u61 61),Z6750,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5261,Z935,Z935⟩,⟨(R u99 Z1796 99),(R (R Z5714 u56 56) u120 120),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u121 Z2548 121),Z7038,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4212,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5382,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,(R Z5842 u127 127),Z1961,Z1961⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7420,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z535,(R (R Z4684 u56 56) u120 120),Z535,Z535⟩,⟨Z1358,(R Z5480 u127 127),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6386 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z746 71),(R Z5004 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2382 126),(R Z6802 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1833,(R (R Z5744 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2602,(R Z7141 u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4303 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5409 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5978,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7535 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4939 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u92 Z1421 92),Z5511,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2212,Z6502,Z2212,Z2212⟩,Z3318⟩,⟨⟨(R u12 Z776 12),(R Z5030 u78 78),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1656,Z5609,Z1656,Z1656⟩,⟨Z2417,Z6861,Z2417,Z2417⟩,Z3551⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3841,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1053 117),(R Z5326 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1863,Z5772,Z1863,Z1863⟩,⟨(R u99 Z2651 99),(R Z7198 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4409 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨Z2057,Z6094,Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7719 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z644,(R Z4959 u78 78),Z644,Z644⟩,⟨Z1490,Z5533,Z1490,Z1490⟩,⟨(R u12 Z2251 12),(R Z6690 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3359⟩,⟨⟨(R u65 Z840 65),Z5197,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R Z5642 u127 127),Z1724,Z1724⟩,⟨(R Z2451 u127 127),Z6893,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5232 u56 56) u120 120),Z897,Z897⟩,⟨Z1756,(R (R Z5690 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2503 u108 108),(R Z6955 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4080 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,Z5364,Z1107,Z1107⟩,⟨Z1928,(R Z5816 u127 127),Z1928,Z1928⟩,⟨(R u84 Z2701 84),Z7337,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z476,(R Z4551 u127 127),Z476,Z476⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5461 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7814 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4983 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,Z5564,Z1568,Z1568⟩,⟨Z2325,Z6762,Z2325,Z2325⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z5268,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1805 99),(R (R Z5722 u56 56) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u54 Z2561 54),Z7059,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5389 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u118 118),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7457 u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4723 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1364 u28 28),(R (R Z5491 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2167,Z6406,Z2167,Z2167⟩,(R u126 Z3206 126)⟩,⟨⟨Z754,(R (R Z5011 u78 78) u127 127),Z754,Z754⟩,⟨Z1606,(R (R Z5595 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5302 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1837,(R Z5752 u127 127),Z1837,Z1837⟩,⟨(R Z2612 u118 118),Z7158,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4315,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5418,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z7601 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4944 u78 78),Z599,Z599⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5515,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u99 Z2232 99),Z6582,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3326⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5036 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5622 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2426,Z6876,Z2426,Z2426⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),Z5332,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1882,(R Z5778 u127 127),Z1882,Z1882⟩,⟨Z2657,(R Z7223 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z418 65),Z4415,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5435,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2069,Z6118,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7728 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4965 u78 78) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1498 u125 125),(R (R Z5539 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u12 Z2255 12),Z6710,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3378⟩,⟨⟨(R u65 Z849 65),Z5202,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1734,Z1734⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R Z5244 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨Z2507,(R Z7005 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),(R Z4093 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1119,Z5371,Z1119,Z1119⟩,⟨Z1937,(R (R Z5825 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u84 Z2708 84),(R Z7388 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4619 u127 127),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u92 Z1316 92),Z5465,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u121 Z2123 121),(R Z6334 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7844 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4989 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,Z5570,Z1579,Z1579⟩,⟨Z2336,Z6779,Z2336,Z2336⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),Z5275,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5731 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2570,(R Z7078 u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z4255,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5395,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1977,Z1977⟩,⟨Z2842,(R Z7475 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u12 Z548 12),(R Z4926 u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u92 Z1370 92),(R Z5498 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2185 u108 108),Z6430,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3231⟩,⟨⟨(R u12 Z764 12),(R Z5016 u78 78),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5599,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z6838,Z2405,Z2405⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5313,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u99 Z1847 99),Z5759,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2635,(R Z7168 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z366 71),Z4347,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),Z5422,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z7623 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,(R (R (R Z4949 u56 56) u78 78) u120 120),Z609,Z609⟩,⟨Z1447,(R Z5520 u127 127),Z1447,Z1447⟩,⟨Z2243,(R Z6614 u108 108),Z2243,Z2243⟩,Z3337⟩,⟨⟨(R Z809 u76 76),(R (R Z5041 u78 78) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5629 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2431,Z6884,Z2431,Z2431⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R Z1897 u53 53),(R Z5788 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2666,(R Z7261 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z4428,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5440 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z6150,Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z7785,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,(R Z4969 u78 78),Z657,Z657⟩,⟨(R u126 Z1535 126),Z5543,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2259,Z6731,Z2259,Z2259⟩,Z3385⟩,⟨⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,Z5663,Z1740,Z1740⟩,⟨(R (R Z2475 u46 46) u64 64),Z6918,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z5249,Z909,Z909⟩,⟨Z1764,(R Z5707 u127 127),Z1764,Z1764⟩,⟨(R u121 Z2541 121),(R Z7027 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4191,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),Z5376,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1952,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1952,Z1952⟩,⟨(R u117 Z2758 117),Z7408,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4663 u56 56) u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u92 Z1328 92),(R Z5472 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2131,Z6354,Z2131,Z2131⟩,(R u92 Z3104 92)⟩,⟨⟨(R u71 Z739 71),(R Z4996 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R Z5576 u127 127),Z1590,Z1590⟩,⟨(R Z2345 u125 125),Z6790,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3452⟩⟩,⟨⟨⟨Z61,Z3762,Z61,Z61⟩,⟨Z958,(R (R Z5282 u56 56) u120 120),Z958,Z958⟩,⟨Z1829,(R Z5737 u127 127),Z1829,Z1829⟩,⟨(R u54 Z2579 54),Z7112,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4279,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5401,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z5954,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u56 56),(R Z7483 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u92 Z1375 92),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u12 Z771 12),(R Z5023 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1646,Z5603,Z1646,Z1646⟩,⟨Z2411,Z6855,Z2411,Z2411⟩,Z3545⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3833,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u99 Z1854 99),Z5766,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2644,(R Z7184 u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),Z4379,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),Z5426,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2053 u56 56),Z6054,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),(R Z7701 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,(R Z4953 u78 78),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5529 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2247,(R Z6674 u108 108),Z2247,Z2247⟩,Z3352⟩,⟨⟨(R u1 Z821 1),(R (R Z5050 u78 78) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),(R (R Z5635 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6888,Z2440,Z2440⟩,Z3589⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R u54 Z1083 54),Z5342,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u117 Z1903 117),Z5796,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,(R Z7283 u108 108),Z2680,Z2680⟩⟩,⟨⟨Z436,Z4464,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z6166,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3031 57),(R Z7791 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4973 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1547 u78 78),Z5549,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2295,(R Z6744 u108 108),Z2295,Z2295⟩,Z3422⟩,⟨⟨Z882,Z5215,Z882,Z882⟩,⟨Z1746,Z5673,Z1746,Z1746⟩,⟨Z2482,(R Z6928 u108 108),Z2482,Z2482⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5222,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,(R (R Z5684 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2500,Z6947,Z2500,Z2500⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨Z1103,Z5350,Z1103,Z1103⟩,⟨Z1924,(R (R Z5808 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2695,Z7301,Z2695,Z2695⟩⟩,⟨⟨(R u12 Z454 12),Z4531,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1288,Z5454,Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z6218 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7810,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4980 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5558 u127 127),Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z6753,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3430⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3733,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z938 u20 20),(R (R Z5265 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1797 99),Z5715,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7044,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4219,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5383,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R (R Z5844 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7440 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z538,(R Z4691 u127 127),Z538,Z538⟩,⟨Z1361,(R (R Z5485 u56 56) u120 120),Z1361,Z1361⟩,⟨(R Z2160 u58 58),Z6394,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z748 71),(R Z5006 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),(R Z5586 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2386 126),Z6810,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5296,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1834,(R Z5746 u127 127),Z1834,Z1834⟩,⟨(R Z2607 u118 118),Z7142,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4304 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R Z5415 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5986,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z7537,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4940 u78 78),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5512,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2213 u35 35),Z6514,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3319⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1659,(R (R Z5614 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2418,(R Z6870 u108 108),Z2418,Z2418⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3854,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1054,Z5327,Z1054,Z1054⟩,⟨(R Z1870 u108 108),(R Z5773 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2652,Z7200,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4411 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,Z6102,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7721,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4960 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1495 u125 125),Z5534,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u12 Z2252 12),(R Z6694 u108 108),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3372⟩,⟨⟨(R u65 Z843 65),Z5198,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R (R Z5644 u56 56) u120 120),Z1726,Z1726⟩,⟨(R Z2452 u127 127),Z6895,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R Z5234 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨Z2504,Z6958,Z2504,Z2504⟩⟩,⟨⟨Z296,(R Z4081 u78 78),Z296,Z296⟩,⟨Z1108,Z5365,Z1108,Z1108⟩,⟨(R u54 Z1930 54),Z5817,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u84 Z2702 84),(R Z7349 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z486,(R (R Z4577 u56 56) u120 120),Z486,Z486⟩,⟨(R (R Z1312 u28 28) u58 58),Z5462,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),Z6306,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z7833 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4984 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R Z5565 u127 127),Z1571,Z1571⟩,⟨Z2330,Z6767,Z2330,Z2330⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5270,Z943,Z943⟩,⟨(R u99 Z1808 99),Z5723,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2564,Z7062,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4241 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5390,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u118 118),(R Z5852 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7458,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4724 u56 56) u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1365 u28 28),Z5492,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,Z6414,Z2171,Z2171⟩,(R u126 Z3209 126)⟩,⟨⟨Z758,(R Z5013 u78 78),Z758,Z758⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨Z2402,Z6831,Z2402,Z2402⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5304 u56 56) u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1838,Z5754,Z1838,Z1838⟩,⟨Z2613,(R Z7159 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z4327,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z5419,Z1196,Z1196⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6010,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7603,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z602,(R Z4945 u78 78),Z602,Z602⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5516,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u99 Z2233 99),(R Z6586 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3328⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5037 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),Z5623,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,(R Z6878 u108 108),Z2427,Z2427⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),Z5333,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,(R (R Z5780 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u99 Z2658 99),Z7225,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4417 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5436,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z6126,Z2071,Z2071⟩,⟨Z3018,(R Z7729 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z651,(R Z4966 u78 78),Z651,Z651⟩,⟨(R Z1499 u125 125),Z5540,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,Z6713,Z2256,Z2256⟩,Z3380⟩,⟨⟨(R u65 Z851 65),(R (R Z5205 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5652 u127 127),Z1735,Z1735⟩,⟨Z2461,Z6899,Z2461,Z2461⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z5245,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1761,(R (R Z5699 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z7007,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4099 u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1124 u118 118),(R Z5372 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1940 54),(R Z5827 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u84 Z2712 84),(R Z7392 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z490 u76 76),Z4627,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u92 Z1317 92),Z5466,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2125 121),Z6338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7845 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4990 u78 78) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R Z5571 u127 127),Z1580,Z1580⟩,⟨Z2339,Z6780,Z2339,Z2339⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z5276 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5732,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u54 Z2572 54),Z7080,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4259,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),(R Z5396 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z7477,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z550 12),(R Z4927 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u92 Z1372 92),(R (R Z5500 u56 56) u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2186 u108 108),(R Z6434 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z768,(R (R (R Z5018 u56 56) u78 78) u120 120),Z768,Z768⟩,⟨(R u92 Z1633 92),Z5600,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2406,Z6848,Z2406,Z2406⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),Z5314,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 Z1848 99),(R Z5760 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2637 u35 35),(R Z7169 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4357 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5423,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z7629 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z615,(R Z4950 u78 78),Z615,Z615⟩,⟨Z1461,Z5524,Z1461,Z1461⟩,⟨Z2244,Z6622,Z2244,Z2244⟩,Z3339⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z5044 u56 56) u78 78) u120 120),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5630,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2432,Z6885,Z2432,Z2432⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5339 u127 127),Z1077,Z1077⟩,⟨Z1899,Z5790,Z1899,Z1899⟩,⟨Z2668,Z7262,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4459 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5441,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u120 120),(R Z6154 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),(R Z7787 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R Z4970 u78 78),Z663,Z663⟩,⟨(R u126 Z1539 126),Z5544,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u12 Z2260 12),Z6732,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3386⟩,⟨⟨Z859,Z5212,Z859,Z859⟩,⟨Z1741,Z5665,Z1741,Z1741⟩,⟨(R (R Z2477 u46 46) u64 64),Z6920,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R (R Z5255 u56 56) u120 120),Z915,Z915⟩,⟨(R u99 Z1792 99),Z5708,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u121 Z2542 121),Z7030,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),Z5377,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1954,(R Z5837 u127 127),Z1954,Z1954⟩,⟨(R u117 Z2761 117),Z7415,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z503 12),Z4668,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1339,Z5475,Z1339,Z1339⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,(R u92 Z3106 92)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R (R Z5578 u56 56) u120 120),Z1591,Z1591⟩,⟨(R Z2346 u125 125),Z6791,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u67 67),Z5286,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1830,(R (R Z5740 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2584 u58 58),(R Z7114 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4283,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5402 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z5958,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u53 53),(R Z7484 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4936 u78 78) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u92 Z1377 92),(R Z5508 u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,(R u126 Z3302 126)⟩,⟨⟨Z772,(R (R (R Z5026 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨(R u92 Z1649 92),(R (R Z5605 u56 56) u120 120),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2412,Z6858,Z2412,Z2412⟩,Z3546⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3835,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1044,Z5320,Z1044,Z1044⟩,⟨Z1856,(R Z5767 u127 127),Z1856,Z1856⟩,⟨(R u99 Z2645 99),Z7188,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z386,Z4383,Z386,Z386⟩,⟨(R u84 Z1220 84),(R (R Z5428 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2054 u56 56),Z6058,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),Z7703,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z637,(R Z4955 u78 78),Z637,Z637⟩,⟨Z1484,Z5530,Z1484,Z1484⟩,⟨Z2248,Z6678,Z2248,Z2248⟩,Z3353⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R Z2448 u127 127),Z6889,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3591⟩⟩,⟨⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1088,Z5344,Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R (R Z5799 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7287 u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z440,(R (R Z4501 u56 56) u120 120),Z440,Z440⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7792 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4976 u56 56) u78 78) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5550 u127 127),Z1553,Z1553⟩,⟨Z2308,Z6746,Z2308,Z2308⟩,Z3424⟩,⟨⟨Z884,Z5216,Z884,Z884⟩,⟨Z1749,(R (R Z5677 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2484,Z6933,Z2484,Z2484⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z894 84),Z5224,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,(R Z5686 u127 127),Z1754,Z1754⟩,⟨(R Z2501 u108 108),Z6950,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z292,(R Z4067 u78 78),Z292,Z292⟩,⟨Z1104,(R Z5351 u127 127),Z1104,Z1104⟩,⟨Z1925,(R (R Z5814 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u84 Z2696 84),(R Z7303 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u12 Z456 12),Z4532,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1296,Z5457,Z1296,Z1296⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),(R Z7812 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4981 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,Z5559,Z1563,Z1563⟩,⟨(R (R Z2320 u46 46) u61 61),Z6755,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z940 u20 20),Z5266,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1799 99),(R Z5716 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7049 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5384,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,Z5845,Z1965,Z1965⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7453,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4699 u56 56) u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1362 u28 28),(R Z5487 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6398,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z5588,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),Z6813,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5300 u56 56) u120 120),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1835,(R (R Z5750 u56 56) u120 120),Z1835,Z1835⟩,⟨(R Z2608 u118 118),Z7143,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4311 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z5994,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R Z7561 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4941 u78 78),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5513,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u99 Z2226 99),(R Z6518 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3321⟩,⟨⟨Z778,(R Z5034 u78 78),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5615,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R Z6874 u108 108),Z2423,Z2423⟩,Z3564⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R u117 Z1056 117),Z5329,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R (R Z5776 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u99 Z2655 99),Z7201,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4412 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),Z5433,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z6110,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7723 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1496 u125 125),Z5535,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2253,(R Z6698 u108 108),Z2253,Z2253⟩,Z3373⟩,⟨⟨(R u65 Z845 65),Z5199,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5646 u127 127),Z1729,Z1729⟩,⟨(R Z2453 u127 127),Z6896,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z5236,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,Z5693,Z1758,Z1758⟩,⟨(R Z2505 u108 108),Z6980,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4089 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1110,Z5366,Z1110,Z1110⟩,⟨Z1931,(R (R Z5820 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2706,(R Z7366 u108 108),Z2706,Z2706⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4579 u56 56) u120 120),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5463 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6318,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),(R Z7839 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4985 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1572,Z5566,Z1572,Z1572⟩,⟨Z2332,Z6773,Z2332,Z2332⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),Z5271,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5726,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u54 Z2566 54),(R Z7064 u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4243 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5391,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u118 118),(R (R Z5854 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7459,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z545 u67 67),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1366 u28 28),(R Z5493 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2180,Z6418,Z2180,Z2180⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u12 Z759 12),(R Z5014 u78 78),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5597 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6834,Z2403,Z2403⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5310 u56 56) u120 120),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1843 u35 35),Z5755,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2620,(R Z7163 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z364 71),Z4331,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z5420,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6014 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2949 121),Z7607,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z603,(R Z4946 u78 78),Z603,Z603⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5518 u56 56) u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u99 Z2235 99),Z6594,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3333⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z5039 u56 56) u78 78) u120 120),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),(R Z5624 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,(R Z6879 u108 108),Z2428,Z2428⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z5334,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),(R (R Z5786 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u99 Z2659 99),Z7232,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4419 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z5437,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2074,Z6134,Z2074,Z2074⟩,⟨(R u57 Z3019 57),(R Z7772 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,(R Z4967 u78 78),Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z5541 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u12 Z2257 12),Z6716,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3382⟩,⟨⟨(R u65 Z853 65),(R Z5207 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1737,(R (R Z5660 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z5246 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1762,(R (R Z5705 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u121 Z2535 121),Z7022,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4100 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1125 u118 118),Z5374,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1943 54),(R (R Z5829 u56 56) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2713 u120 120),(R Z7394 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4639 u56 56) u120 120),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1322,(R (R Z5470 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u121 Z2126 121),Z6342,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7850 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4992 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1581,(R (R Z5574 u56 56) u120 120),Z1581,Z1581⟩,⟨(R Z2342 u125 125),Z6784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z5278,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5735 u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u54 Z2573 54),(R Z7091 u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z334,Z4271,Z334,Z334⟩,⟨(R u71 Z1161 71),Z5397,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7479 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4928 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u92 Z1373 92),(R Z5502 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2187,Z6438,Z2187,Z2187⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u12 Z769 12),(R Z5019 u78 78),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u92 Z1638 92),Z5601,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2407,(R Z6852 u108 108),Z2407,Z2407⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5316,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u99 Z1850 99),Z5761,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2640,Z7176,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4359 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5424,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z7656 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,(R (R Z4951 u78 78) u127 127),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5525,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2245,(R Z6658 u108 108),Z2245,Z2245⟩,Z3341⟩,⟨⟨(R u1 Z814 1),(R (R Z5046 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5631 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2434,Z6886,Z2434,Z2434⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨(R u117 Z1900 117),(R (R Z5793 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2669,Z7263,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4460 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5444,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u120 120),Z6158,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),Z7788,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4971 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),Z5545,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u12 Z2261 12),Z6733,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3388⟩,⟨⟨Z864,Z5213,Z864,Z864⟩,⟨Z1743,(R (R Z5669 u56 56) u120 120),Z1743,Z1743⟩,⟨(R (R Z2478 u46 46) u64 64),Z6923,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5258,Z917,Z917⟩,⟨(R u99 Z1793 99),Z5710,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7031 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4207,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5379 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1955,(R (R Z5840 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u117 Z2764 117),Z7417,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z519,(R (R Z4681 u56 56) u120 120),Z519,Z519⟩,⟨Z1341,(R (R Z5478 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2151,Z6370,Z2151,Z2151⟩,(R u92 Z3115 92)⟩,⟨⟨(R u71 Z742 71),(R (R Z5001 u78 78) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,(R Z5580 u127 127),Z1600,Z1600⟩,⟨(R u126 Z2377 126),Z6792,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5289 u56 56) u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨Z2589,(R Z7124 u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5405 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5962,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2863 117),(R Z7485 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4937 u78 78),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1384,Z5509,Z1384,Z1384⟩,⟨Z2202,(R Z6478 u108 108),Z2202,Z2202⟩,(R u126 Z3306 126)⟩,⟨⟨Z774,(R Z5027 u78 78),Z774,Z774⟩,⟨(R u92 Z1651 92),Z5606,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2413,(R Z6859 u108 108),Z2413,Z2413⟩,Z3547⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3837,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1046 u53 53),Z5321,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1857,Z5768,Z1857,Z1857⟩,⟨(R u99 Z2647 99),Z7189,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z387,Z4391,Z387,Z387⟩,⟨Z1222,Z5429,Z1222,Z1222⟩,⟨(R Z2055 u56 56),Z6082,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),Z7707,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,(R Z4956 u78 78),Z638,Z638⟩,⟨Z1485,(R Z5531 u127 127),Z1485,Z1485⟩,⟨(R u12 Z2249 12),Z6682,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3355⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1714,(R Z5637 u127 127),Z1714,Z1714⟩,⟨Z2449,Z6890,Z2449,Z2449⟩,Z3593⟩⟩,⟨⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R u54 Z1089 54),Z5345,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u117 Z1911 117),Z5800,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2690 u20 20),(R Z7288 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z446,(R (R Z4503 u56 56) u120 120),Z446,Z446⟩,⟨(R u121 Z1279 121),(R (R Z5451 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6190,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7793 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4977 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,Z5553,Z1554,Z1554⟩,⟨Z2310,Z6748,Z2310,Z2310⟩,Z3425⟩,⟨⟨(R Z885 u20 20),(R (R Z5219 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,Z5678,Z1750,Z1750⟩,⟨Z2488,Z6937,Z2488,Z2488⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33445 ok33445)
