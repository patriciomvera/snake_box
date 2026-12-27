import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24633 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85765799510040) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 7114358842) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436448837) (lf 6493947545257412608012) (lf 5436448837) (lf 5436448837)) (lf 3260685)) (node (node (lf 79174032212100) (lf 774704905868115996) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 116556286427220) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 7231916391796985692180) (lf 1728707) (lf 1728707)) (lf 3342661)) (node (node (lf 10403094675) (lf 864785693569187884) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1103489672657010736) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393488019486) (lf 101165808435226) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 85771235328024)) (node (node (lf 86322065875085) (lf 963869283015376948) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 891800696276959240) (lf 1597507) (lf 1597507)) (node (lf 811059) (lf 8191246172719034187814) (lf 811059) (lf 811059)) (lf 98965107179572))) (node (node (node (lf 1204359) (lf 918833285130780696) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 954868680830386240) (lf 1400875) (lf 1400875)) (node (lf 990906280989720716) (lf 855785093665898508) (lf 990906280989720716) (lf 990906280989720716)) (lf 3408153)) (node (node (lf 112711552868493) (lf 954848888547131420) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8053932132) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 7453376399873705295892) (lf 52232641470487) (lf 52232641470487)) (lf 3211601)) (node (node (lf 83418980840614172431630340) (lf 94565114347564) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1414164371814629402) (lf 1103503968053215306) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305041) (lf 936838893184614436) (lf 15101305041) (lf 15101305041)) (lf 9060515864)) (node (node (lf 4228112411) (lf 100062672142390) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 8121147495) (lf 891817192172601406) (lf 8121147495) (lf 8121147495)) (lf 7114014731))) (node (node (node (lf 4630618117) (lf 7114014744) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 954875276826345544) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 828747003763834900) (lf 13893198023) (lf 13893198023)) (lf 3227943)) (node (node (lf 1433745) (lf 954848890023739420) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1103489669972656136) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 936836693490270230) (lf 122609976533143) (lf 122609976533143)) (lf 3391845)) (node (node (lf 47830836387863) (lf 864790088797077556) (lf 47830836387863) (lf 47830836387863)) (node (lf 96111964126363120197550110) (lf 720657313366704136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 56631493189671) (lf 891820489096872004) (lf 56631493189671) (lf 56631493189671)) (lf 85770967498780)) (node (node (lf 2885984291) (lf 963870382661222454) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 7305766411889671651336) (lf 56629748359235) (lf 56629748359235)) (node (lf 2105533) (lf 8191291226307494019142) (lf 2105533) (lf 2105533)) (lf 112159515033676))) (node (node (node (lf 188423) (lf 116555346771992) (lf 188423) (lf 188423)) (node (lf 846773498580074636) (lf 8456585288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 7674584206371291693076) (lf 14027448525) (lf 14027448525)) (lf 3522871)) (node (node (lf 11879456909) (lf 7822230229749414133804) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 1103489670912180246) (lf 30239992635415) (lf 30239992635415)) (node (lf 122059885199514) (lf 882806692101259286) (lf 122059885199514) (lf 122059885199514)) (lf 3539321)) (node (node (lf 85231410240267290920763402) (lf 954862082686779444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 7010438362724686807048) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 6494019617145101828134) (lf 1957999) (lf 1957999)) (lf 94567328989228)) (node (node (lf 10773348927598900822020) (lf 117653516124218) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 828743704692031500) (lf 44535120453641) (lf 44535120453641)) (lf 3252619) (lf 9060532324)))) (node (node (node (node (lf 155659) (lf 85769960259608) (lf 155659) (lf 155659)) (node (lf 1450151) (lf 8053932090) (lf 1450151) (lf 1450151)) (node (lf 121510062301387) (lf 891800696545394700) (lf 121510062301387) (lf 121510062301387)) (lf 3211535)) (node (node (lf 614411) (lf 810733701679185948) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 117654590095446) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647172) (lf 882806691967041556) (lf 186922681647172) (lf 186922681647172)) (lf 3260743)) (node (node (lf 12013723795) (lf 94565114118188) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 134703329247300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038159) (lf 6272640667264605274138) (lf 14967038159) (lf 14967038159)) (lf 98965375057944)) (node (node (lf 121506840682645) (lf 98964100382772) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570617411) (lf 1071944681372106760) (lf 5570617411) (lf 5570617411)) (node (lf 2007251) (lf 891813892698193962) (lf 2007251) (lf 2007251)) (lf 100064618414134))) (node (node (node (lf 1335435) (lf 98964099989528) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 963875880085143616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 936849886958714892) (lf 6376005711) (lf 6376005711)) (lf 3162395)) (node (node (lf 112711552966797) (lf 7527136358968959959068) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460881) (lf 8456700006) (lf 12953460881) (lf 12953460881)) (node (lf 12618104419007622332438) (lf 8191291198819703324692) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391829)) (node (node (lf 117108525670533) (lf 94566456573996) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 5682227753418909384712) (lf 12953559197) (lf 12953559197)) (node (lf 15101206689) (lf 936839992696242214) (lf 15101206689) (lf 15101206689)) (lf 9060679704)) (node (node (lf 6375858207) (lf 864791191127326774) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 828759097586614280) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523800663) (lf 909834889216999492) (lf 8523800663) (lf 8523800663)) (lf 105562176553024))) (node (node (node (lf 9463472261) (lf 105561572507672) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 116555346772040) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 765699907515662356) (lf 16040714439) (lf 16040714439)) (lf 3195179)) (node (node (lf 1695879) (lf 963856089278496796) (lf 1695879) (lf 1695879)) (node (lf 169328347856916) (lf 1103503963624030216) (lf 169328347856916) (lf 169328347856916)) (node (lf 15034138836) (lf 7305649325995941199894) (lf 15034138836) (lf 15034138836)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 98962892079156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565935550638) (lf 828743704423596040) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 909835987118014534) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 810742499986800684)) (node (node (lf 12013838499) (lf 100064014663734) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 7453376393276635529224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753864720572) (lf 116557293224020))) (node (node (node (lf 1237127) (lf 123152013983768) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 954875279242330188) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 7010510426915794632724) (lf 14027432081) (lf 14027432081)) (lf 3162431)) (node (node (lf 14026940553) (lf 819749694074175532) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 16443179168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810589) (lf 999900282413105174) (lf 1810589) (lf 1810589)) (lf 3359103)) (node (node (lf 10537361555) (lf 98964502806580) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744801) (lf 8191029983444245594120) (lf 141300197744801) (lf 141300197744801)) (node (lf 13503584176538449985582) (lf 855785095410728998) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 819754097556504628)) (node (node (lf 11611185285) (lf 8456306746) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142137864) (lf 7453151215494289850380) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3514795) (lf 9060679780)))) (node (node (node (node (lf 548883) (lf 918828887084204056) (lf 548883) (lf 548883)) (node (lf 1450149) (lf 105559827742784) (lf 1450149) (lf 1450149)) (node (lf 121510062301381) (lf 7305658327697637818380) (lf 121510062301381) (lf 121510062301381)) (lf 3326223)) (node (node (lf 1663115) (lf 7084369465202851627036) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 117656200724566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916741) (lf 999900282278887444) (lf 14295916741) (lf 14295916741)) (lf 3457353)) (node (node (lf 7748434236364146507923) (lf 918828890037256236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1103490773108179006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623114846) (lf 909828290133966874) (lf 23623114846) (lf 23623114846)) (lf 9328607256)) (node (node (lf 121506572181645) (lf 98964503199796) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 828752500516749320) (lf 14161584323) (lf 14161584323)) (node (lf 2023603) (lf 882806693846089776) (lf 2023603) (lf 2023603)) (lf 100064887128118))) (node (node (node (lf 1597603) (lf 100060390408216) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 105559962189888) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 6124994653782087483412) (lf 7449731147) (lf 7449731147)) (lf 3293467)) (node (node (lf 7527046286980976582794) (lf 864776898818342940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1103464381204840456) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 7305604289999667413014) (lf 14430134423) (lf 14430134423)) (lf 3211615)) (node (node (lf 954848892909928580) (lf 819754093060210740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044384964764) (lf 6272523563778688778248) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913040483) (lf 882802294725836848) (lf 6913040483) (lf 6913040483)) (lf 810733703893778460)) (node (node (lf 123708011454609) (lf 100062672257078) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 855785093397463048) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986667575) (lf 936857586492899398) (lf 7986667575) (lf 7986667575)) (lf 112159246352456))) (node (node (node (lf 10000375941) (lf 7114129432) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 117655797940296) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 891800697082265620) (lf 53331750412361) (lf 53331750412361)) (lf 3244337)) (node (node (lf 1140957193) (lf 85769021325340) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 134700913033236) (lf 103916265447573) (lf 103916265447573)) (node (lf 1835220) (lf 7305658333195195957270) (lf 1835220) (lf 1835220)) (lf 3391859)) (node (node (lf 117657878806662) (lf 864790089333997620) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819284142) (lf 7674512142180183867400) (lf 12819284142) (lf 12819284142)) (node (lf 7181262891) (lf 936859783905542218) (lf 7181262891) (lf 7181262891)) (lf 94567328596012)) (node (node (lf 15235080355) (lf 100064014827574) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8781650052977196253192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1720444884563509310) (lf 117657073172566))) (node (node (node (lf 40133852209157) (lf 7114375192) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449468971) (lf 112158239916108) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 7674593213570546450452) (lf 5839167571) (lf 5839167571)) (lf 3375425)) (node (node (lf 7674638256168252833928) (lf 819749698637578284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 134705073881182) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 7674728322658879438870) (lf 14832804045) (lf 14832804045)) (lf 9059893259)) (node (node (lf 156132597514260) (lf 918833287144243252) (lf 156132597514260) (lf 156132597514260)) (node (lf 141300197695649) (lf 7305604282303086018568) (lf 141300197695649) (lf 141300197695649)) (node (lf 1958065) (lf 936849888703545382) (lf 1958065) (lf 1958065)) (lf 918833289358835764)) (node (node (lf 1368103) (lf 112158239719482) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 720658413146783756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3211529) (lf 7114375179)))) (node (node (node (node (lf 1138821) (lf 94566053412888) (lf 1138821) (lf 1138821)) (node (lf 1515697) (lf 918839883811356736) (lf 1515697) (lf 1515697)) (node (lf 990906280989769924) (lf 7674611223571009454092) (lf 990906280989769924) (lf 990906280989769924)) (lf 3227927)) (node (node (lf 81000834017446539126980612) (lf 819740902544556060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 123153758847072) (lf 11879702701) (lf 11879702701)) (node (lf 14832803989) (lf 7305793440084505690132) (lf 14832803989) (lf 14832803989)) (lf 3260747)) (node (node (lf 46731190542357) (lf 963864884968865836) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 1103503967650562116) (lf 12953526453) (lf 12953526453)) (node (lf 15101321425) (lf 7674728324857902694426) (lf 15101321425) (lf 15101321425)) (lf 116557292929048)) (node (node (lf 8117414157133615939724) (lf 954863182198292534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (node (lf 2007253) (lf 7674728336952530599984) (lf 2007253) (lf 2007253)) (lf 116557561364538))) (node (node (node (lf 2483101701) (lf 105557411708952) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 105560230641728) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 7305586274501646270484) (lf 14027448523) (lf 14027448523)) (lf 3195173)) (node (node (lf 647199) (lf 918820092602056732) (lf 647199) (lf 647199)) (node (lf 12282405043) (lf 1103475376321282056) (lf 12282405043) (lf 12282405043)) (node (lf 16577650887) (lf 792721505414152214) (lf 16577650887) (lf 16577650887)) (lf 3408225)) (node (node (lf 954862087519248516) (lf 819754094939258932) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356211743) (lf 7305541231908302716936) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 107764488863812) (lf 7181459523) (lf 7181459523)) (lf 85770967253020)) (node (node (lf 1008911880453062800) (lf 8265096208204882935862) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 116561454579844) (lf 936849886690279432) (lf 116561454579844) (lf 116561454579844)) (node (lf 25233924214) (lf 7305793463174249873470) (lf 25233924214) (lf 25233924214)) (lf 9060515912))) (node (node (node (lf 13221666949) (lf 112157300195352) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123812) (lf 8053882952) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396576851988690042896) (lf 1071944682177413140) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3424565)) (node (node (lf 5435957257) (lf 85769960898588) (lf 5435957257) (lf 5435957257)) (node (lf 9002839869819446395028) (lf 1103490770289606676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060556353738) (lf 828759098526138390) (lf 122060556353738) (lf 122060556353738)) (lf 3424633)) (node (node (lf 153933305790484) (lf 864790091615698996) (lf 153933305790484) (lf 153933305790484)) (node (lf 175926223028272) (lf 6051207670890045292552) (lf 175926223028272) (lf 175926223028272)) (node (lf 876589) (lf 936849888569327652) (lf 876589) (lf 876589)) (lf 954857688331354156)) (node (node (lf 1351717) (lf 105561169854522) (lf 1351717) (lf 1351717)) (node (lf 117661570228358) (lf 6051198665889813790732) (lf 117661570228358) (lf 117661570228358)) (lf 3162371) (lf 123154631262304))) (node (node (node (lf 9740205138888510980100) (lf 7527046286976412385308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 112158642733132) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 7010528441314304147476) (lf 14295916691) (lf 14295916691)) (lf 3522881)) (node (node (lf 1812127763) (lf 94565114003500) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 134702523793446) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 8191246163922941165590) (lf 69825498701911) (lf 69825498701911)) (lf 9060286475)) (node (node (lf 88521223397525) (lf 954862083894837300) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 792721504474628104) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140753461969072) (lf 7305793449980110340134) (lf 140753461969072) (lf 140753461969072)) (lf 98962757812235)) (node (node (lf 10847144912193109417990) (lf 116556688949306) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 828744804203675660) (lf 1679437) (lf 1679437)) (lf 3326217) (lf 9329115242))))) (node (node (node (node (node (lf 155653) (lf 85768618082328) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 8053882938) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 765699906978791436) (lf 44535388872717) (lf 44535388872717)) (lf 3293453)) (node (node (lf 106507) (lf 6715425576528734748700) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 116556689080404) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 7305703368091958116372) (lf 1728659) (lf 1728659)) (lf 3162439)) (node (node (lf 12013707411) (lf 918828887084433452) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1103490772168654896) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913288357932668928030) (lf 882793498230161434) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 94567060045848)) (node (node (lf 103914386186389) (lf 963869283418030132) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 909815094786473992) (lf 4765294659) (lf 4765294659)) (node (lf 679987) (lf 828759099868315690) (lf 679987) (lf 679987)) (lf 98965375615028))) (node (node (node (lf 1335431) (lf 98962757812248) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 954868681233039424) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 882806691430170636) (lf 1695823) (lf 1695823)) (lf 3424537)) (node (node (lf 95118293049477) (lf 85768618328092) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450157) (lf 8456585316) (lf 1450157) (lf 1450157)) (node (lf 52232641372183) (lf 7674737328758622568468) (lf 52232641372183) (lf 52232641372183)) (lf 3244369)) (node (node (lf 99516339626131) (lf 94566053871660) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414162721943142426) (lf 1103503968455868496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304993) (lf 101166211137574) (lf 15101304993) (lf 15101304993)) (lf 9060532248)) (node (node (lf 6375596059) (lf 100063611666486) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 828755799051681800) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121147479) (lf 936853188446388286) (lf 8121147479) (lf 8121147479)) (lf 9329000506))) (node (node (node (lf 2483200005) (lf 8456192024) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 112156897542216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7305604288900155785236) (lf 14966972619) (lf 14966972619)) (lf 3260711)) (node (node (lf 1695889) (lf 954848890963263516) (lf 1695889) (lf 1695889)) (node (lf 819754100241744018) (lf 1103490769484300296) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9076798001593970114710) (lf 999887088273571862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457383)) (node (node (lf 47832447000599) (lf 98960878813236) (lf 47832447000599) (lf 47832447000599)) (node (lf 96114251527134608588390430) (lf 6051198663690790535176) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 936856485370658884) (lf 61029808136231) (lf 61029808136231)) (lf 85770967531548)) (node (node (lf 2886000675) (lf 100062404050998) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 8191210127429340741640) (lf 56630151028807) (lf 56630151028807)) (lf 2007261) (lf 1008922873824018516))) (node (node (node (lf 319495) (lf 116556286296088) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 8456699976) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 6272640663966070390804) (lf 15101206735) (lf 15101206735)) (lf 3359035)) (node (node (lf 14026940557) (lf 810742497637990444) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1103496267982045206) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 891813891356016662) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 10404098780955983101962) (lf 963869282075738164) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 7231799291609604079624) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438324327) (lf 828755801064947750) (lf 69826438324327) (lf 69826438324327)) (lf 94567060668460)) (node (node (lf 11611185315) (lf 6711476282) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 7010429357724455305228) (lf 44535120437257) (lf 44535120437257)) (lf 3260675) (lf 6845923339)))) (node (node (node (node (lf 286731) (lf 85770362912792) (lf 286731) (lf 286731)) (node (lf 1515687) (lf 8456585274) (lf 1515687) (lf 1515687)) (node (lf 114912724082829) (lf 936836692819181580) (lf 114912724082829) (lf 114912724082829)) (lf 3244303)) (node (node (lf 1155211) (lf 810733701947621404) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 117654858530902) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647124) (lf 891813891221798932) (lf 186922681647124) (lf 186922681647124)) (lf 3293511)) (node (node (lf 14161207443) (lf 7822338316140471222316) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 134703463465030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269340878) (lf 828753601236353050) (lf 123160269340878) (lf 123160269340878)) (lf 100064618266648)) (node (node (lf 103914654638221) (lf 98964503035956) (lf 103914654638221) (lf 103914654638221)) (node (lf 6644359235) (lf 6125057697579801018376) (lf 6644359235) (lf 6644359235)) (node (lf 2007219) (lf 909828291207708714) (lf 2007219) (lf 2007219)) (lf 954863185621057590))) (node (node (node (lf 1597579) (lf 98964502642712) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 963875880487796800) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 7674728317161321299980) (lf 7449747535) (lf 7449747535)) (lf 3195163)) (node (node (lf 6346382602072256233604) (lf 864776897073512476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1581233) (lf 8456700010) (lf 1581233) (lf 1581233)) (node (lf 12618104422856248573974) (lf 720660612841160726) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3490133)) (node (node (lf 117110136348821) (lf 94566456688684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 720652915320127496) (lf 12685058221) (lf 12685058221)) (node (lf 17248821409) (lf 101166479573034) (lf 17248821409) (lf 17248821409)) (lf 9329115160)) (node (node (lf 106113677893777) (lf 864791192066850870) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 7231916385199915925512) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523800631) (lf 936856486981271620) (lf 8523800631) (lf 8523800631)) (lf 963875882433953856))) (node (node (node (lf 10000343173) (lf 117653516124184) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 116556688949320) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 792721505279934484) (lf 16040845519) (lf 16040845519)) (lf 3309867)) (node (node (lf 1695919) (lf 1008892085149630492) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 1103512759717183496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034138836) (lf 7674584207470803320854) (lf 15034138836) (lf 15034138836)) (lf 3309935)) (node (node (lf 84023517546408279781031942) (lf 98963160514612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12886466742) (lf 7231790284410349322248) (lf 12886466742) (lf 12886466742)) (node (lf 13208400238163494748198) (lf 936857584882286662) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 810742500255236140)) (node (node (lf 15235063971) (lf 100064014680118) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 7674737322161552801800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438225983) (lf 116557561659476))) (node (node (node (lf 1368199) (lf 7114358808) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 1008918473428697164) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 7231871355800711905300) (lf 15101206673) (lf 15101206673)) (lf 3211583)) (node (node (lf 11879587985) (lf 819749695013699628) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 134703329050692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1071957876451164182) (lf 15101305045) (lf 15101305045)) (lf 3383707)) (node (node (lf 85772310036618) (lf 7822338320538517733428) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115557171361) (lf 720660611901636616) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040706222) (lf 882806693175001126) (lf 16040706222) (lf 16040706222)) (lf 98965106671668)) (node (node (lf 12148056197) (lf 954875276826345530) (lf 12148056197) (lf 12148056197)) (node (lf 12175202411205714526218) (lf 7674512144379207122956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3547567) (lf 8053882891)))) (node (node (node (node (lf 548899) (lf 954857684640038936) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 105560230395968) (lf 12416491657) (lf 12416491657)) (node (lf 114912724033677) (lf 6494019602851450667020) (lf 114912724033677) (lf 114912724033677)) (lf 3195157)) (node (node (lf 1155085) (lf 8264961085922410414108) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 117655798104150) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916693) (lf 1071957876316946452) (lf 14295916693) (lf 14295916693)) (lf 3162443)) (node (node (lf 1220629) (lf 918828890439909420) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1103496270666399806) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818512) (lf 936849887898239002) (lf 193520556818512) (lf 193520556818512)) (lf 105562176487448)) (node (node (lf 6936696433977169445004) (lf 864791188308705334) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235326147) (lf 7305649318299359805448) (lf 15235326147) (lf 15235326147)) (node (lf 1859763) (lf 891813893100847152) (lf 1859763) (lf 1859763)) (lf 100064618807350))) (node (node (node (lf 7158066364012550996100) (lf 100062269456408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 105560230625344) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 6272568606372032331796) (lf 6375989319) (lf 6375989319)) (lf 3326235)) (node (node (lf 253969) (lf 918820090991411228) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 134700912934920) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 738678309885607958) (lf 14967038151) (lf 14967038151)) (lf 3277151)) (node (node (lf 954862087519248530) (lf 7527091336166825705524) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 891809493980594224) (lf 7181475939) (lf 7181475939)) (lf 810733704162213916)) (node (node (lf 105563922071696) (lf 100063611781174) (lf 105563922071696) (lf 105563922071696)) (node (lf 116561924366530) (lf 882806691161735176) (lf 116561924366530) (lf 116561924366530)) (node (lf 16577650871) (lf 999907981276201030) (lf 16577650871) (lf 16577650871)) (lf 116557292929096))) (node (node (node (lf 11074117765) (lf 8456306712) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 117656200593480) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 909815095591780372) (lf 53331750395977) (lf 53331750395977)) (lf 3309873)) (node (node (lf 3288473613) (lf 85769960849436) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1103475377126588436) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967087307) (lf 7674593214670058078230) (lf 14967087307) (lf 14967087307)) (lf 3252619)) (node (node (lf 963870385950048390) (lf 7527136372163099492404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 8191020976244990836744) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 828753601907441700) (lf 61030076604459) (lf 61030076604459)) (lf 94567060275244)) (node (node (lf 12013887651) (lf 918839882200645690) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 5534689831825006821388) (lf 963883583311200390) (lf 963883583311200390)) (lf 2105569) (lf 117656804851798))) (node (node (node (lf 40133852274697) (lf 8053932056) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243495) (lf 112158642569292) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 8781397857995132813332) (lf 14430150867) (lf 14430150867)) (lf 3408193)) (node (node (lf 1204243) (lf 94562832302124) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 134706147623022) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 8781532967083465801750) (lf 14832803997) (lf 14832803997)) (lf 94567060045835)) (node (node (lf 156132597514252) (lf 918833288083767348) (lf 156132597514252) (lf 156132597514252)) (node (lf 141300197630113) (lf 738678308946083848) (lf 141300197630113) (lf 141300197630113)) (node (lf 2105553) (lf 999900283486847014) (lf 2105553) (lf 2105553)) (lf 954862086109429812)) (node (node (lf 56628540137507) (lf 112158642372666) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893214411) (lf 6051207673089068548108) (lf 13893214411) (lf 13893214411)) (lf 3227913) (lf 9060679782)))) (node (node (node (node (lf 1204357) (lf 819754091852234776) (lf 1204357) (lf 1204357)) (node (lf 1450121) (lf 918839884214009920) (lf 1450121) (lf 1450121)) (node (lf 936861435992506508) (lf 828759097855049740) (lf 936861435992506508) (lf 936861435992506508)) (lf 3277079)) (node (node (lf 95117487743109) (lf 864776894657544220) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450159) (lf 123153356243040) (lf 1450159) (lf 1450159)) (node (lf 14295802005) (lf 7453367392674450538516) (lf 14295802005) (lf 14295802005)) (lf 3293515)) (node (node (lf 46732801155093) (lf 963864885371519020) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897460) (lf 1103496271203270726) (lf 105565532897460) (lf 105565532897460)) (node (lf 17248821471) (lf 101166076919844) (lf 17248821471) (lf 17248821471)) (lf 116557561364504)) (node (node (lf 8117414155484147122316) (lf 963870381587251254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 7231871349203642138632) (lf 14161633475) (lf 14161633475)) (node (lf 2007221) (lf 7674737344151785357360) (lf 2007221) (lf 2007221)) (lf 123154362794042))) (node (node (node (lf 4630585349) (lf 4832313368) (lf 4630585349) (lf 4630585349)) (node (lf 3288703019) (lf 105561170198592) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 7674521155976508391444) (lf 14027448519) (lf 14027448519)) (lf 3227941)) (node (node (lf 81605370723245044590002182) (lf 918820094346887196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 1103478674856214536) (lf 12148170915) (lf 12148170915)) (node (lf 14430036119) (lf 101165808402454) (lf 14430036119) (lf 14430036119)) (lf 3440993)) (node (node (lf 1237015) (lf 819754095073476660) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 7674476113383164837896) (lf 69823350956087) (lf 69823350956087)) (node (lf 15235301538) (lf 108864000491590) (lf 15235301538) (lf 15235301538)) (lf 954848891969896476)) (node (node (lf 123158188531856) (lf 954863183272247350) (lf 123158188531856) (lf 123158188531856)) (node (lf 116561924366468) (lf 999900281473581064) (lf 116561924366468) (lf 116561924366468)) (node (lf 3080313) (lf 7674737355146901635140) (lf 3080313) (lf 3080313)) (lf 9060532296))) (node (node (node (lf 13221798021) (lf 112158642372632) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 8456536136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 6272631656766815633428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3506485)) (node (node (lf 5436219409) (lf 85770363551772) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 1103496267847827476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122060556353690) (lf 7305703369191469744150) (lf 122060556353690) (lf 122060556353690)) (lf 3449251)) (node (node (lf 153933305790472) (lf 864790092555223092) (lf 153933305790472) (lf 153933305790472)) (node (lf 21475369008) (lf 6124994647185017716744) (lf 21475369008) (lf 21475369008)) (node (lf 827469) (lf 7305766427282834440228) (lf 827469) (lf 827469)) (lf 963864887317676076)) (node (node (lf 55528894341157) (lf 105561572507706) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 6124985642184786214924) (lf 963883583311200390) (lf 963883583311200390)) (lf 3187075) (lf 123154362843232))) (node (node (node (lf 9740205143286557491204) (lf 7822194192156302082076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702695) (lf 1008922871475208276) (lf 11879702695) (lf 11879702695)) (node (lf 1761491) (lf 7231889370199221420052) (lf 1761491) (lf 1761491)) (lf 3547567)) (node (node (lf 3422740499) (lf 94566053527596) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 1103489671985922086) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701855) (lf 8191264178321450680342) (lf 69825498701855) (lf 69825498701855)) (lf 112159246352395)) (node (node (lf 88521223397517) (lf 954862084163272756) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 101165808287752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 974931) (lf 7674728331454972461094) (lf 974931) (lf 974931)) (lf 98965375451188)) (node (node (lf 88859811120685952352403462) (lf 117654858416186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 7305586270103599759372) (lf 44535388921925) (lf 44535388921925)) (lf 3178765) (lf 9060728952))))) (node (node (node (node (node (lf 286725) (lf 85768752300056) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 8456536122) (lf 1368229) (lf 1368229)) (node (lf 5436448781) (lf 101165808320524) (lf 5436448781) (lf 5436448781)) (lf 3326221)) (node (node (lf 221195) (lf 7527082315773431414812) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 116556286476372) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 7674638249566820237332) (lf 1744981) (lf 1744981)) (lf 3211591)) (node (node (lf 14161191059) (lf 963864884029227052) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 1103492971191943216) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321431) (lf 891800697484918810) (lf 15101321431) (lf 15101321431)) (lf 94567328481304)) (node (node (lf 88521223348365) (lf 1008905279289163828) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 936836692550746120) (lf 5033730115) (lf 5033730115)) (node (lf 1666396739890462770) (lf 7010555475006696325162) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965107228724))) (node (node (node (lf 1597575) (lf 98962892029976) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 954868682172563520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 891813890684928012) (lf 5436465227) (lf 5436465227)) (lf 3490073)) (node (node (lf 112710479093893) (lf 85769020981276) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 8456700004) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672326) (lf 8191246162823429537812) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3342673)) (node (node (lf 117110136283283) (lf 94566456524844) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 5460866824533992112136) (lf 12953559221) (lf 12953559221)) (node (lf 123709890896033) (lf 882796797167697958) (lf 123709890896033) (lf 123709890896033)) (lf 9060565016)) (node (node (lf 4228112407) (lf 7822284278442500816950) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 7305676339897124077576) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121147447) (lf 1071961177267748926) (lf 8121147447) (lf 8121147447)) (lf 9060679738))) (node (node (node (lf 4630683653) (lf 105559827677208) (lf 4630683653) (lf 4630683653)) (node (lf 3288703013) (lf 112157300195400) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 738678309751390228) (lf 16040714443) (lf 16040714443)) (lf 3309863)) (node (node (lf 1695883) (lf 954848891365916700) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 1103492968507588616) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 6272631657866327261206) (lf 15101255893) (lf 15101255893)) (lf 3162479)) (node (node (lf 84022336846697872777953286) (lf 918833285130829876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 6124985639985762959368) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 65427854647335) (lf 999906880153960516) (lf 65427854647335) (lf 65427854647335)) (lf 85771235967004)) (node (node (lf 11208532131) (lf 100062672486454) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 7674728314962298044424) (lf 56630687899719) (lf 56630687899719)) (lf 2007229) (lf 116557293076564))) (node (node (node (lf 581639) (lf 116556688949272) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8265096220299510841420) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 6494001592850987663380) (lf 15101206733) (lf 15101206733)) (lf 3391803)) (node (node (lf 10805715081) (lf 810742498040643628) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161687) (lf 134701181567012) (lf 65425170161687) (lf 65425170161687)) (node (lf 1810645) (lf 909828289865531414) (lf 1810645) (lf 1810645)) (lf 3219847)) (node (node (lf 10404224882845128286218) (lf 98962757976116) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 141300197744825) (lf 7305586267904576503816) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076833839) (lf 828759099599880230) (lf 61030076833839) (lf 61030076833839)) (lf 94567329103916)) (node (node (lf 12148056227) (lf 7114129466) (lf 12148056227) (lf 12148056227)) (node (lf 1477224663142154308) (lf 7231790286609372577804) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3318163) (lf 9329000548)))) (node (node (node (node (lf 548875) (lf 810742494416699416) (lf 548875) (lf 548875)) (node (lf 1368201) (lf 8456699962) (lf 1368201) (lf 1368201)) (node (lf 112713566560397) (lf 6272640659568023879692) (lf 112713566560397) (lf 112713566560397)) (lf 3260687)) (node (node (lf 1269899) (lf 810733702887145500) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 117655798054998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 909828289731313684) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3342663)) (node (node (lf 12013756563) (lf 918828888695078956) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 134704134553680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 6494019610548032061466) (lf 1843297) (lf 1843297)) (lf 100064886702104)) (node (node (lf 121506840682637) (lf 98964100431924) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 6272631650169745866760) (lf 13356277955) (lf 13356277955)) (node (lf 2023651) (lf 936849888971980842) (lf 2023651) (lf 2023651)) (lf 1008906381149601846))) (node (node (node (lf 1335443) (lf 100059450884120) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 1008911876358930496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 5682272796012252938260) (lf 5302214727) (lf 5302214727)) (lf 3244315)) (node (node (lf 7526974222789667537028) (lf 864776897476165660) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450129) (lf 1103458883646619656) (lf 1450129) (lf 1450129)) (node (lf 14967038163) (lf 6272586621870053474326) (lf 14967038163) (lf 14967038163)) (lf 3539285)) (node (node (lf 117110136283269) (lf 819754092120686644) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 6051162634893771505672) (lf 12685058205) (lf 12685058205)) (node (lf 141302345375905) (lf 891806195445710890) (lf 141302345375905) (lf 141302345375905)) (lf 774704906874748956)) (node (node (lf 123705863938193) (lf 954863182198407222) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 7305703361494888349704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798679) (lf 1071964475802632260) (lf 7986798679) (lf 7986798679)) (lf 1008911878707740736))) (node (node (node (lf 11074084997) (lf 123151745351704) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 117654455763016) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 101165808386068) (lf 1712209) (lf 1712209)) (lf 3178801)) (node (node (lf 927837190414745734) (lf 1008892086894460956) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 169328347742228) (lf 1103463281961631756) (lf 169328347742228) (lf 169328347742228)) (node (lf 1753300) (lf 828753600967917590) (lf 1753300) (lf 1753300)) (lf 3482023)) (node (node (lf 118209782145171) (lf 98964100038708) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886466734) (lf 7305577260705321746440) (lf 12886466734) (lf 12886466734)) (node (lf 7181459531) (lf 999907979665588294) (lf 7181459531) (lf 7181459531)) (lf 819749699509993516)) (node (node (lf 11476983971) (lf 100063612059702) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8191246156226359771144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1720444884563640414) (lf 1008923973335646294))) (node (node (node (lf 1630343) (lf 8053882904) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 112157031956556) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 7305658332095684329492) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309887)) (node (node (lf 14027071633) (lf 819749696892747820) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 134703463268422) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7305766419586253045782) (lf 15101305037) (lf 15101305037)) (lf 3506559)) (node (node (lf 1286173) (lf 7896125296833490157620) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 828747002958528520) (lf 106115557105825) (lf 106115557105825)) (node (lf 2105583) (lf 891813892429758502) (lf 2105583) (lf 2105583)) (lf 98965375107124)) (node (node (lf 99517413499013) (lf 112156897542202) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 8191020978444014092300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3383707) (lf 9329115236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564711235608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 105561169920064) (lf 1515685) (lf 1515685)) (node (lf 121510062301325) (lf 828755799320117260) (lf 121510062301325) (lf 121510062301325)) (lf 3162391)) (node (node (lf 80999653353768227677749252) (lf 819740900799725596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227842879504) (lf 123152416669792) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 7305766418486741418004) (lf 117112149942421) (lf 117112149942421)) (lf 3195211)) (node (node (lf 29139004465171) (lf 954857685714108460) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 1103490773510832196) (lf 12416639157) (lf 12416639157)) (node (lf 23623114832) (lf 999900282681540634) (lf 23623114832) (lf 23623114832)) (lf 9060286488)) (node (node (lf 8117288054694580748428) (lf 100060390441014) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624729795) (lf 6272640657369000624136) (lf 13624729795) (lf 13624729795)) (node (lf 1728691) (lf 936849889374634032) (lf 1728691) (lf 1728691)) (lf 100064887242806))) (node (node (node (lf 872488965) (lf 100062672109592) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 105561170149440) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 828744804740546580) (lf 7449731143) (lf 7449731143)) (lf 3391773)) (node (node (lf 647185) (lf 85768618442780) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 1103472077786349576) (lf 3959857203) (lf 3959857203)) (node (lf 16577716439) (lf 747685509140365334) (lf 16577716439) (lf 16577716439)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 7822239241346715402292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 828739306377019400) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 936845490254381104) (lf 7181492323) (lf 7181492323)) (lf 819740903416971292)) (node (node (lf 123156108116112) (lf 100064014434358) (lf 123156108116112) (lf 123156108116112)) (node (lf 954875284410613892) (lf 891813890416492552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 25233924214) (lf 1071965575314260038) (lf 25233924214) (lf 25233924214)) (lf 117656804573256))) (node (node (node (lf 13221601413) (lf 954875276826345496) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 123152416637000) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 936836693356052500) (lf 53331750363153) (lf 53331750363153)) (lf 3375413)) (node (node (lf 5435957261) (lf 85770363502620) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 134702523645972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087259) (lf 6494019608349008805910) (lf 14967087259) (lf 14967087259)) (lf 3375481)) (node (node (lf 117659959222406) (lf 864790091213045812) (lf 117659959222406) (lf 117659959222406)) (node (lf 175926223028272) (lf 8781316786604770230280) (lf 175926223028272) (lf 175926223028272)) (node (lf 876645) (lf 7305658340891777351716) (lf 876645) (lf 876645)) (lf 918828891312324652)) (node (node (lf 15235113123) (lf 105559827677242) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 5682263784414951669772) (lf 113263053914246) (lf 113263053914246)) (lf 2105537) (lf 117657073287254))) (node (node (node (lf 9739988966106397196292) (lf 8456585240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 112158239965260) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 6494019607249497178132) (lf 1745107) (lf 1745107)) (lf 3440961)) (node (node (lf 1543675923) (lf 918828887084318764) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 134702523777060) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 7453376400973216923670) (lf 14832738461) (lf 14832738461)) (lf 100064618266635)) (node (node (lf 1279038238836817932) (lf 918833288486420532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7121298999747529801888) (lf 747685508200841224) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2105521) (lf 1071957877524906022) (lf 2105521) (lf 2105521)) (lf 954862086377865268)) (node (node (lf 10846928735012479320070) (lf 116554944118842) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980291) (lf 6272568601973985820684) (lf 13758980291) (lf 13758980291)) (lf 3260681) (lf 9060679786)))) (node (node (node (node (lf 1335429) (lf 98959939239960) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 918839885153534016) (lf 1515657) (lf 1515657)) (node (lf 990906280989769868) (lf 7010555458514021908492) (lf 990906280989769868) (lf 990906280989769868)) (lf 3293463)) (node (node (lf 95118293082253) (lf 85766739279900) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 8053899364) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 7674728321559367811092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3342667)) (node (node (lf 46732801187861) (lf 1008900881242652716) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 1103503967784779846) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 882795697656070180) (lf 15101321377) (lf 15101321377)) (lf 117656804573208)) (node (node (lf 8117414157133615890572) (lf 100062269489206) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 7305658325498614562824) (lf 15235375299) (lf 15235375299)) (node (lf 2023543) (lf 8191246178216592326704) (lf 2023543) (lf 2023543)) (lf 6711361547))) (node (node (node (lf 1409392645) (lf 116553870163992) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 105561572851776) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 6051225691885624573972) (lf 14966989007) (lf 14966989007)) (lf 3162407)) (node (node (lf 1187979) (lf 954848889621086236) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 134702523547656) (lf 12148170899) (lf 12148170899)) (node (lf 16577650839) (lf 882793497961725974) (lf 16577650839) (lf 16577650839)) (lf 3490145)) (node (node (lf 30238247673875) (lf 819754095341912116) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576148527) (lf 5534689829625983565832) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778560549) (lf 114361558630480) (lf 6778560549) (lf 6778560549)) (lf 954848892238331932)) (node (node (lf 1335331) (lf 954863183674900534) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1071957875511640072) (lf 1630279) (lf 1630279)) (node (lf 2105589) (lf 8191246189211708604484) (lf 2105589) (lf 2105589)) (lf 9060679752))) (node (node (node (lf 1105927) (lf 116554944118808) (lf 1105927) (lf 1105927)) (node (lf 846773498580123788) (lf 7114375240) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 6493992585651732906004) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3522869)) (node (node (lf 9731940489) (lf 85770363666460) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 134700913049622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122060556288154) (lf 7674638250666331865110) (lf 122060556288154) (lf 122060556288154)) (lf 3473785)) (node (node (lf 153933305774088) (lf 864790092957876276) (lf 153933305774088) (lf 153933305774088)) (node (lf 106115691421881) (lf 6493929528659879837704) (lf 106115691421881) (lf 106115691421881)) (node (lf 827437) (lf 7674728330355460833316) (lf 827437) (lf 827437)) (lf 94567060504620)) (node (node (lf 10773132750418740527108) (lf 112155286896698) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 6272559594774731063308) (lf 44535120453701) (lf 44535120453701)) (lf 3195139) (lf 123154362990688))) (node (node (node (lf 9740205143287027277830) (lf 774704904525938716) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819243183) (lf 1008922873220038740) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 828759098391920660) (lf 14430134467) (lf 14430134467)) (lf 3195205)) (node (node (lf 5570224147) (lf 94566456180780) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 1103496269055787046) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418639) (lf 747685509408800794) (lf 69825364418639) (lf 69825364418639)) (lf 117656804573195)) (node (node (lf 103914654638235) (lf 954862085102796852) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933327044768) (lf 855771899257929736) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 974899) (lf 7453376409769309945894) (lf 974899) (lf 974899)) (lf 98965107032116)) (node (node (lf 12282290339) (lf 123152013983802) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 7674521151578461880332) (lf 44535388921869) (lf 44535388921869)) (lf 3195149) (lf 9329164408))))) (node (node (node (node (node (lf 548869) (lf 85769020735512) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 8053899322) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082885) (lf 882793497290637324) (lf 114912724082885) (lf 114912724082885)) (lf 3162383)) (node (node (lf 352267) (lf 810733701544968220) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 116556689129556) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 855785094202769428) (lf 46734814781461) (lf 46734814781461)) (lf 3227975)) (node (node (lf 10403111059) (lf 94564711465004) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1103496269726875696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321423) (lf 6272631660065350516762) (lf 15101321423) (lf 15101321423)) (lf 98965106622488)) (node (node (lf 103914654638229) (lf 98963160858676) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033746499) (lf 999887087334047752) (lf 5033746499) (lf 5033746499)) (node (lf 2023669) (lf 882806693443436586) (lf 2023669) (lf 2023669)) (lf 100064886734902))) (node (node (node (lf 1204363) (lf 98963160465432) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 954868682575216704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 909828289194442764) (lf 5436465223) (lf 5436465223)) (lf 3522841)) (node (node (lf 112711552835717) (lf 85769960505372) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 8053932134) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 7674755343157132083220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375445)) (node (node (lf 99516339626117) (lf 94566053920812) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 5534653800828964536328) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 891803996422455334) (lf 17248821457) (lf 17248821457)) (lf 9329000472)) (node (node (lf 6375596055) (lf 864791190724673590) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 7674611221371986198536) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523800679) (lf 891820490707484740) (lf 8523800679) (lf 8523800679)) (lf 9329115194))) (node (node (node (lf 4630814725) (lf 105560230330392) (lf 4630814725) (lf 4630814725)) (node (lf 3288702989) (lf 116554944118856) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 747685509006147604) (lf 14966972615) (lf 14966972615)) (lf 3326247)) (node (node (lf 1433735) (lf 963856088875843612) (lf 1433735) (lf 1433735)) (node (lf 169328347856932) (lf 1103496267042521096) (lf 169328347856932) (lf 169328347856932)) (node (lf 15034138836) (lf 6493992586751244533782) (lf 15034138836) (lf 15034138836)) (lf 3244399)) (node (node (lf 84023517438318590189256710) (lf 98962757861428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691372719) (lf 6493920521460625080328) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219142) (lf 1071964474192019524) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85771236081692)) (node (node (lf 11476967587) (lf 100063612010550) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 8191237149027105013768) (lf 56630687883331) (lf 56630687883331)) (lf 1810621) (lf 116557561544788))) (node (node (node (lf 1122439) (lf 117654858416152) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 954875277900152908) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 828753600833699860) (lf 123709085556881) (lf 123709085556881)) (lf 3440955)) (node (node (lf 11879456905) (lf 810742498980167724) (lf 11879456905) (lf 11879456905)) (node (lf 65424633159703) (lf 134701986873392) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810637) (lf 936849887629803542) (lf 1810637) (lf 1810637)) (lf 3416479)) (node (node (lf 10404224882845061103626) (lf 98964100153396) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691323553) (lf 7674521149379438624776) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503516619794991923246) (lf 7305703377987562766374) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 819754097288069172)) (node (node (lf 12148121765) (lf 8053653562) (lf 12148121765) (lf 12148121765)) (node (lf 1477220814650114056) (lf 7305577262904345001996) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3449251) (lf 8053882887)))) (node (node (node (node (lf 286739) (lf 94562832187416) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 963875879145504832) (lf 12416589989) (lf 12416589989)) (node (lf 121509793849485) (lf 828753600296828940) (lf 121509793849485) (lf 121509793849485)) (lf 3293455)) (node (node (lf 1400971) (lf 810733703289798684) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 117656200708182) (lf 1450033) (lf 1450033)) (node (lf 186922681532436) (lf 936849887495585812) (lf 186922681532436) (lf 186922681532436)) (lf 3424585)) (node (node (lf 14161240211) (lf 918828889097732140) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 134706147819630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 7010528444612839030810) (lf 193520556818512) (lf 193520556818512)) (lf 9060171800)) (node (node (lf 103914386137229) (lf 98964503085108) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 6493992579054663139336) (lf 13624713411) (lf 13624713411)) (node (lf 2023635) (lf 8781505956480817807402) (lf 2023635) (lf 2023635)) (lf 100064618659894))) (node (node (node (lf 1597587) (lf 864791188308672536) (lf 1597587) (lf 1597587)) (node (lf 95669055742090) (lf 1008911876761583680) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 720658413683654676) (lf 6375989323) (lf 6375989323)) (lf 3277083)) (node (node (lf 7527046280383705464964) (lf 864776898415689756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 1103463281693196296) (lf 12953460881) (lf 12953460881)) (node (lf 14430134471) (lf 828747003898052630) (lf 14430134471) (lf 14430134471)) (lf 3359063)) (node (node (lf 810733704834072708) (lf 7084369478396991160372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992669) (lf 6124949611188743929864) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005126304) (lf 101166882226224) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 774704907143184412)) (node (node (lf 123708011454621) (lf 100062269603894) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 7674638242969750470664) (lf 117111747289283) (lf 117111747289283)) (node (lf 7986798647) (lf 909835988728627270) (lf 7986798647) (lf 7986798647)) (lf 105562445217856))) (node (node (node (lf 13221568645) (lf 6711476248) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 117654589980744) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 882793497827508244) (lf 44535523156041) (lf 44535523156041)) (lf 3211569)) (node (node (lf 1187857) (lf 85768752889884) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 134702523580428) (lf 101716973740181) (lf 101716973740181)) (node (lf 1835222) (lf 7231871356900223533078) (lf 1835222) (lf 1835222)) (lf 3359091)) (node (node (lf 100065692762246) (lf 98964502691892) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565935550638) (lf 7453151213295266594824) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181459499) (lf 1071965573703647302) (lf 7181459499) (lf 7181459499)) (lf 94567060160556)) (node (node (lf 12013854883) (lf 100064014712886) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 8191291192222633558024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1720444884563640382) (lf 117656804704342))) (node (node (node (lf 1122313) (lf 8456536088) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 112157300392012) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 7453232284685629177876) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 14027202705) (lf 819749697295401004) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 134704134357072) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 7305793441184017317910) (lf 15101304989) (lf 15101304989)) (lf 3539327)) (node (node (lf 15944730714125) (lf 918833286741590068) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 7231817306008113594376) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958097) (lf 909828290939273254) (lf 1958097) (lf 1958097)) (lf 98965106786356)) (node (node (lf 810742502000967812) (lf 112157300195386) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175328513094859710474) (lf 8781316788803793485836) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 3178761) (lf 9329164388)))) (node (node (node (node (lf 1106053) (lf 94565113888792) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 105561572573248) (lf 1351817) (lf 1351817)) (node (lf 121509793800333) (lf 7010528436916257636364) (lf 121509793800333) (lf 121509793800333)) (lf 3211543)) (node (node (lf 81000833945388945089052676) (lf 819740901202378780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474381430800) (lf 123153356193888) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832804037) (lf 7674701299961603538964) (lf 14832804037) (lf 14832804037)) (lf 3244363)) (node (node (lf 29139004497941) (lf 954857686116761644) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526455) (lf 1103496271069052996) (lf 12953526455) (lf 12953526455)) (node (lf 15101321437) (lf 7305793443383040573466) (lf 15101321437) (lf 15101321437)) (lf 112159246352408)) (node (node (lf 8117414157133615939732) (lf 918834384642457654) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161600707) (lf 6494001586253917896712) (lf 14161600707) (lf 14161600707)) (node (lf 1108019663920054450) (lf 7305766433879904206896) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 9060286522))) (node (node (node (lf 1409359877) (lf 100064014286872) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 105561572802624) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7010438369321756573716) (lf 7449862223) (lf 7449862223)) (lf 3490077)) (node (node (lf 385055) (lf 85769021095964) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 1103473177297993736) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 765699907649880086) (lf 14967038103) (lf 14967038103)) (lf 3342687)) (node (node (lf 7822230220957683957892) (lf 7896026217641687826484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956091) (lf 7231754255613330292744) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024067) (lf 104465953980478) (lf 6913024067) (lf 6913024067)) (lf 85771235573788)) (node (node (lf 123158188531868) (lf 918834387998048310) (lf 123158188531868) (lf 123158188531868)) (node (lf 112163408068740) (lf 909828288926007304) (lf 112163408068740) (lf 112163408068740)) (node (lf 25233924214) (lf 936859785516154954) (lf 25233924214) (lf 25233924214)) (lf 123154362794056))) (node (node (node (lf 11074183301) (lf 112156897542168) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 7114358856) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 999887088139354132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3391797)) (node (node (lf 3288473609) (lf 85769021341724) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759956) (lf 1103489670777962516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966939803) (lf 828755799991205910) (lf 14966939803) (lf 14966939803)) (lf 3408249)) (node (node (lf 13745439023113) (lf 864790091347263540) (lf 13745439023113) (lf 13745439023113)) (node (lf 21475369022) (lf 720658412878348296) (lf 21475369022) (lf 21475369022)) (node (lf 876621) (lf 828755800930730020) (lf 876621) (lf 876621)) (lf 954857688062918700)) (node (node (lf 8338730055520019054755) (lf 105560230330426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117661100425350) (lf 720657313635139596) (lf 117661100425350) (lf 117661100425350)) (lf 17248821441) (lf 123154362826848))) (node (node (node (lf 79791760533807327459983364) (lf 6641602571436743295004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 112158642618444) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 828755799856988180) (lf 14295916739) (lf 14295916739)) (lf 3506497)) (node (node (lf 1812111379) (lf 94564711350316) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1103496268921569316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 9060171787)) (node (node (lf 156132597465100) (lf 954862083760619572) (lf 156132597465100) (lf 156132597465100)) (node (lf 9445602264933595545776) (lf 765699906710355976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1712305) (lf 7305766428382346068006) (lf 1712305) (lf 1712305)) (lf 963869285364187188)) (node (node (lf 10847144907794593103878) (lf 116555346772026) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 6493929530858903093260) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293449) (lf 8053932043)))) (node (node (node (node (lf 1597573) (lf 98960878764056) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 918839885556187200) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990904631520952460) (lf 7674638245168773726220) (lf 990904631520952460) (lf 990904631520952460)) (lf 3326231)) (node (node (lf 112710479126669) (lf 918820090991296540) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 8456552548) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 8781532965983954173972) (lf 1761367) (lf 1761367)) (lf 3178833)) (node (node (lf 83418980732527781374738436) (lf 94564845912108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 1103496271471706186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025113761) (lf 891802896910827556) (lf 123710025113761) (lf 123710025113761)) (lf 123154362794008)) (node (node (lf 2080595991) (lf 100062403706934) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 7674593206973476683784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523817079) (lf 882809992917844030) (lf 8523817079) (lf 8523817079)) (lf 9328951354))) (node (node (node (lf 2483134469) (lf 6711361560) (lf 2483134469) (lf 2483134469)) (node (lf 3020251173) (lf 105561572966464) (lf 3020251173) (lf 3020251173)) (node (lf 16040730831) (lf 6493947549655459119124) (lf 16040730831) (lf 16040730831)) (lf 3211559)) (node (node (lf 1187975) (lf 954848889755303964) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1103486371437723656) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 891800697216483350) (lf 122609976631495) (lf 122609976631495)) (lf 3514795)) (node (node (lf 30238650343447) (lf 819754096684089396) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705591) (lf 5682263782215928414216) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 122058140024926) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85770967482396)) (node (node (lf 2617548835) (lf 954863185017077814) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 7231979435594699227144) (lf 47833655337027) (lf 47833655337027)) (node (lf 2105565) (lf 8191291225207982391364) (lf 2105565) (lf 2105565)) (lf 9060728904))) (node (node (node (lf 73735) (lf 116555078336536) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 8053932104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573325) (lf 7305649324896429572116) (lf 123709085573325) (lf 123709085573325)) (lf 3359031)) (node (node (lf 10805715085) (lf 7527082324569524437036) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 134702523662358) (lf 1499191) (lf 1499191)) (node (lf 120960373571738) (lf 855785094336987158) (lf 120960373571738) (lf 120960373571738)) (lf 3506553)) (node (node (lf 1269787) (lf 918833285130944564) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 828744803935240200) (lf 106115691421857) (lf 106115691421857)) (node (lf 630829) (lf 7674737337554715590692) (lf 630829) (lf 630829)) (lf 94567060553772)) (node (node (lf 10773348923200854310916) (lf 116553870278714) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 6493920523659648335884) (lf 40136939708425) (lf 40136939708425)) (lf 3227907) (lf 123154363039840))) (node (node (node (lf 9731907717) (lf 774704904928591900) (lf 9731907717) (lf 9731907717)) (node (lf 16040468655) (lf 116555346903124) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 7010555462912068419604) (lf 14430134419) (lf 14430134419)) (lf 3227973)) (node (node (lf 10134659219) (lf 864785693166534700) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 134702523875376) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418591) (lf 765699907918315546) (lf 69825364418591) (lf 69825364418591)) (lf 85770966892568)) (node (node (lf 121506840682651) (lf 954862085505450036) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602263833815416992) (lf 882793497022201864) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 811091) (lf 7674737338654227218470) (lf 811091) (lf 811091)) (lf 98965375500340)) (node (node (lf 12282355879) (lf 123152416636986) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 774704900767711256))))))
set_option maxRecDepth 524288 in
private def p24633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c6f74dc380d6370a751c28b1d71396e0348e5a832b035c751414f80d2053a0c9c1950b8e064a73ec3710b91192673e86489e4714740da4ed18a3a06da1edc06d07b519b635a866c86fb16fc2e3837686eb0df42e083748d3b19bc34e46298dc618a2722c26701a6391411c8ed09e43023478b4f1f80d60bd40a74f1d889615aa75aceb50451375e0478dd69e37013c6f04f19809203746f641f780c607da306c529036902ee30680ba9e2f03bc78ac43d01993c4e74c80989e23112c3434f0980da3c22717c6830bdd181e05d8e2f0c0d3c3e1c38eee9ceb39d405d4f0d84da3912785c6850d2b1b9434a4f0989760542780c0eb036939de05d8e77028d1a1e145856a8c1702ec303860b0dc61b4c2f786871e020f22783c2ff06a13c16035827b01993c0e1f184569dff06840428efe9e03001c03c4e5985c6396277fc0f91dfb0b8c7574efb841215e277cc03501313bde02f83e107953ac61368eb09c9f393c05d4ef5850a15aa308c61101753bce05d86070dc617bc03c4ef189361342777c55307e13bb62f986a29dd7181c05d4ee9846a0a52725ce4b03ed1b4637386d10b093b4604a86459da21912772c05f1dc93b9e2f9865080fb017c03e4ee5807201d2741c05f1c81396602f8e830d6a19140fa800f000a3962741c05f0bee18747414e759cea07e21a1c5cb0685398600a80bb1cc21772325c6b50c9539960478e649dbb071c76e4ee380d212dc0a8467f8da619fa770c1c704b91a36337868c9d333a6405d46098c1202ea731c31d0176398c0b04ecd811e3b3276fcecf06b53b76047824b04613b6e2f985fe844b0c741124ed984fa0d3276bc08704493b5619b83548ccb1b9c3324ed38d4a19bc3024ed18d6a180a767c6d90ce93b360e6828104652186403882712f604644454807900e045c08d88c0900f218408e88069c3f382c28846639c3e198a36cc6db0db1183e30780ba8d531b9c3544ecb856a0b22338c6710cc53b2671882c69d8f11942bc4ec58b5213e42e84ec3856a0b1a760c65d0cf61b846e54ebf8b3e3a9a75ec2ab06ed3aee15b833f064138fe06f8e3e8c27184c37285f09d7310fc0664e7181ba39c275bc06905e6053a756c2b51d593ad605d8e610c913ace0e1854303f53ac605d8e751c89190636986408be71b4c2f94ea380c63a8a757c061017639dc0a545db8176181c2ed864d052d3ab616381d106411b1e37586628bc319042f086c70acd3aae18b83509d530b1c753ce310b6d17f62fe8e7d05293a960258dee9d4700dc03a4ea1856a38ce71985b69d1b1b942fe4227810e018c0e18e8d044e18fc74fc6e50c9139d673a86409d3b06bc1bf4e9b80c63a3274cc6070dc617ea74bc0d304860a52738c08b009202aa31ec0490096066a2f2c63d0c8a176c2f285ef0d1639c274ac60b017539c673880789d271b4c3434e918c8a1ad43454e8f8ca60a52746c1c303ed3a2e0c281b29d130e1c25183d09d0f03b429481ba9d0b02ec30385db0c9a0a52741c07500060512740c095052239fe2fe8e7d8dca193a73dc0911cf310e40664e739ce602ea30cc6d30c3139de30c8e758da6182a739c60d1bf20512329c5e50ca539c600383ca9c7f022c0c28e3e8c2b1b8c30a4e4180ea02ec72085ee9cdf0d4c14b462f8d9218ba736c2df0695395672a863c9cd7067c0a24e698dc618f2315c6e50c55399e12e8261011e0a0c732c1c704651a0e37186829cc718ac730c6e50c11397e13e8e5d86ce0d32727ce4f0c1d396e07f814e8c37186c36486429cb3051403a8e578c2a395637185ee9ca71b94309408180920202728c2ab06fd39260478e489c9f07d4726c5e50c89392e32280bb0bca183a724c283045d391e1b1834a9c8b070c0fa4e43852202ec3268e418dc6181a71fc051015538f606083509ba7167c6e9466185160d322f5c5eb0cc1387616481d19c3a198a0e7c1cf03a2165a71dc5ed1c411ba62cf8e350bdb17b43744e39813e108271bc5a10b6938d62cf85d09c2b38543314e33859238c636b86578dce195a715c59b1c55179e36c85e70cea0d522f6c5ed0daa16e2717c5db0d3e1162716c471091512962d683c5094938ae15c82d69c53044c1644e278b060b22712c59f0b71388e6fb80328ce317b433845e98d7a17a433b83569c4316ac2e84e1f8bda19c41ab465f8dd6197a32cc65906ae179c33a4e1d8dd6195270dc2b30591386627385c89c2f050c17546258bd2189270ac6eb0da91a9e35386af8dd61aba709c6db0cb10abe157829d01993846016802f0a7508ae141822a9c1f0a041164e0d8a1e382e36c86db0d7538262388488897f130425f81109c0f13ac0da4e0589da06d2701c0ff025d380614a863d0dc61932334c6e30cd137fe19385c89bfb030c0da4dfb8d1237e6364861a9bef07240e5859687a701b422083d28103019c07680809beb03940d94df3889603326f8c0e5036937be0728ded80ce02026f5c0ff026137a627684208a5b02fc0dc45258a5a14942e44de788763796036838d07a9378e033843b07a9378603380e90101377e21d83d29bbb13d419785c89bb716241948dd989ea17226ebc285045d1b0637386c09bab13b42e44dd38b6e173c6e8c6d51b9f1bac3744dcd8b4616e26e5c5a50b71372623b84790065371e2dc857d058d371615b8335063d370e0e682810401) (q (ReplayFast.packedGroup 6 0x150c1e8501581f239da809c3f72023139c7ea500f811210bc35e500d84e606a474a500b81a62caa804c1bf03b9401e070824d015d40162d385cea00703ac0665001991e0f8c6444fff88920f627fecd3b1b2636847fdc27d06ce0d226e3c36f06c6365a1e3c0f9033e01843048e951d5e177432083c703f519d61ab86730cea195c36c8dc69ff33edc6e54ff781da037c5f54ff584ce09ac6394ff3806a0ff404b4ff18bf602520b0c19f01f205827f7c0771fdb3bb422c4f139e2617fa7b3cedb01293d8606880351ec2147c236816d1ecd3fae047828301993fa62ee85f09cef018473b4ed780b600ca324c2650522192476b45fd848617f404c4fe7820e054a7f2c4b3088e0f627e9c4411fa53f8e15c832d05ad3f8614183489fbf13141da4fdd9c2619d21bcc3790312172271dc33f1c753f6e27a80a903391bb627c8ec50a221adc3764fd9853e0dfa7ebc4eb0b913f5623d84da827304040b541338272006c0994fd3872a0f521ddc0a904c10ece1d9801f07753f4607180ae9f9f10341c783b49f9b11d424e4fcb8b66130a7e4c4f90a213f1e19285c89f8b0ae416c46678cce384c7654fc389ee136a7e0c5d30b913efe0d783789ca317547284fbd8baa17227ddc4890742108422685149f7311d426c4fb79d9e0d5a0d6c1ad01991fc609582da82eb04740ba47e38fc615543f84fb5856a0c8a7d9c1c704593ec614f83769f5f199c36c85b89f5b0a0c1a84fab80c61a2c7498e4d1d2a002c0fb4fa9811210c435e4fa78116037c0664fa58b8e10627d1c4e709bd3e8602a80ac868b0c741a24f6181da3d82342ce8d0d09307e06c80d101ae307a7cfc3cb1c5e01e25b0cf9f16c206a45b44f9f834a069c5e14f1581da3c52365c06109461b2c6fd814a9f3b18542fd4049809202b27cdc107029d1426284847b09b13e66083816a9f2f37c47c781509f2b04340b54f93896213627c8c1a505c605127c7c47b09c6141426c4f51871a13047a84e8f81aa01042018098821f05ac08784d88c3b034c747861c9f1b06240c38f309c9f021403182730342393a7c5c36703753e262918f309f0f062c2e44f858a76165a7c1c18d03163cc27c0c4f30b913dfe1cc83970b2d3df634683c89cc7021c1378e629ef70cb416a4eb5810e09bc18e8eb49ef313b420c4f77882a0634056436d86e60db42e44f7588760f527b9c13509e606627b8c1bf1dca395672a81f49edf0ae416a4f6d806a0f8c20180771ed73b6c04b436186c20d222f0c5e11d353cde13681c3010e018c74a86411e6d3da603480cc9ecf0fe404b4f6584e23a527b1c0cb08d93d8628f81b89ebf13c42e44f5d8a5213427adc31d0342058278bc27d1e2d3d661c183c89d4701a47514f57805e0f6a7aaceef077137ce1458df29ea7111c26083d89ea3111c1ed4f4f856a0c7a7a6c403012d00560a38df900293d2e0c68f469e9310ec2364f478ae617220c8c0e303221054056436586ca17227a2c38d07693d0e01883b69e83128c0a54f3f805a07ba79ec4b702a93cee1c683da9e730b7c7574f3783ea0b7c1a44f359bee07ba799c5f300f13cc629585c884af014c06f82571e5f062c0554f2d9e1a186c7354f2b85160d22794c35306913c9e2f9807c9e2717cc03a4f0f871a0ee2781ce8f0bed3bfe07681b49caf395c03a4ef98cf20d5a77bc4ed03713bbe1c983910b2d3bae21584589d67099c722c0d3007e090c7224e8981da11b2740c4bb07b137d60698267007e06fc12181f50c7e39a4746864d012a0a440b683531be939d62d983089c9739f40dd430f8c8207d2183c3070b220c3a722c0831d01381e0418e449c0b020c78946eb80c6392a373c0631ce91b960258dec8bcb01942f24225810e0892371c0d91e051b6e0448eee8da7022478746cf84e63bfa366c0651d651b2e2178e888d9313d470246c589e6381a361c4271ded1afe0418ef8844f09b4113407980be01e203ac05f00e901ee02f807a80ef017c03b4161810a05820fac06303e90266041809882c702140b14167810a059a1e6c06507990f2e03283ca812b020c04a43ed81120fb21e4c06507910f4603283d0879f01941e74165810a05920fdc06303f507e603181f8829701840a5414780c2051a0a4c06102910516030814487d702241f543ef81120fba04bc083012d08a6043822887e302241f8468f8db61a3a311c6db0c4518d637386348bbf1b4c2ef463b8da618ea35ec6e31dd5176637185d88d271b8c362467b8dc61a4a33cc67b0cf1197633d865c8c4f19ec31346b78d7e1af2355c6bf0d5518de35f86368d6b1b3436146918d9a1a422c2c6eb0b0919be33786b68d4b19bc35246818cde1a02359c6b50d9519f636486b28bbb1b942ee46398dca19f22f1c6e50c7116163678584802b178c00a45df8bbe00522eec5dd002917662ec801486830c740d0826f06813c9614182329e1b018c7864e6b81f201847354e0f811e383a115c08f0455377e0368dde815f022c05742d98b360b6216dc59b05b50fde04883f6840301ac1004233811e08ca116c08f045908be047822e8463023c11843d580da0f520aac06902a902b604580ac8157022c05540b1811602c20a9c06902a505460348150893b166424e42d78b360b5a16ec59b05b90b562cd82d482d702340b543d780da0f5a1ecc06d07b10f4e1ca83d29d73) (ReplayFast.packedGroup 6 0x1d0e32b82c68e5b126c24b872d0b3217245bb873f8e7e15543a14b77817e06e424d806b00d2019c02e80211b5a08d40b58dff1b1609541288b7516ae2ddc5b58b79010e09b40cf8e849bff019c5a046a78d4e16ea6d6c0bf00ce008400b80ab02d636b2396c5990b9202fc0338021002e0dac1938329015605ac3968dad9682362e595816f16d51cb6396855d0e7d35861ee83e10b3211442298455017e01ac034806700ba008400b8b9916be2ecc24d84971692343c6b085d50ae217241938329015605ac59a8b6d007a05bc04b819f1d31361605f81bb1859358603380bf03762dea687c0670106022437d8b35081a2eda686c6f11ced2ef6033806916be067c5b68b7b02fa14b22b8c27504ce2ef42b88ba89a1330f45da4d078cb23b2a67fc013000a3e7a65bc3e319dd32b62738fc698ff019c5d94c7980da31e41f083e3193131e60368067169a0f745a54c3f827e04f47304c3d87c20f8c6d34c378d0a025a619c11b091d30b60348c1700ce2dea60ec021002e04c41968134982f31340ab8cba8efb07ec30d814a8e831df43988740982b055c6734c13817e30360dd83290369300e05f81bb036a0ca4064846d0d923d1a5e1c067170d2da6034806716d20b8c5e14c01977633a40ab8c9095a70cbc7ed48bd8cae0b22392c5550e491ff670986ba8c27047c30980748e630cb46ec470f8e0e3b0c38747198e621c623fcc4e90b911f960368d3a8e2b1c8c38a83c50e391f4608d8e2c8f9717d434483e10792001c03b47c784ce3eaa3e0c2670dd517962f281f68f4f13a40ce47a3837e1e6613a81f68f23115c3c3cf330d451e0e22483d48eff0a1c783477584d6034c74a469b87da159c359869a8ee7067c07c814a8edb01840d3860e8ed311f43b2c39d0b2d1d86081801d057604ba3acc26d03f51d560d2814a8ea3139c1f985088bc3150c2a985e08e9b3edc2dd474b8362119c29741ad835a1cd239dc73b0e96200c08d88bc8e97045c08e885c8e77208c443811912ed1c6637f8719023a1c1a398c74b0e62046c39d474b8232045c3b9474780d2054401380cc8e8b11cc39ec5b30b2d1cde2eb8dfe8afb15ec2be90328e6b13bc297473388f613647e984c28e5f0cbc054825c8e570cec1ab47279b5a2ef41ef8db48e232e646b583df1ad91c366b18d6f0aa635d2253c4a70e221d42253c4a70eca15643fc470984863052382c26d0d79153e27687748a9b13d420e44a7894e15642ae87e4894f129c3a682b70b4a024404785b90dae1cac3aa87050da21d842a6854f1b151c16048808d08de3e8a353c6d70cae3b2a253c6a7094e1c9c813874d06321cbc38284f30e191c163a58705056e1d6408d87088e5f0c643a58705056e16943978759023638ca397c3190b321c341948e7d1ee51c3618c874b0e0a0adc386872e8e57155c3b04727894e409c3a847018566045c16444a78d4e129c38087868e370ca4045808d0e791c462ac87a28e030c64388876d05661c0439b870d822e1c2676082c88e031db41598711011602341948dcb0dae195c16481130236066c2798798894f1a9c80f84a7204a0c641948f7306de0d8c384808b011e1c04386820b0e36090c5fa82e318191c6e66a82e31ac11c36045808f1b0a090c60b47018632156438047098116088c386831d0f4e1c22386c2230f061c263c887018efe3b0476144a78632407c05e8027003204bc253836f06c60dac0da90290e021c343fe87090b3213ac73e470d804e0064097808b063a1c9c5f1823918fd1c0605e81b506d60d8c1b78027003204bc04787010ed21c3408b8ad309c639f2380c027003204bc045808f011a1c043e5872717ba090c38d47278e561c2238dc71b18f2316c171820318c51c065ff8cad1a1a343c17182431a12080c68344a786321a9c80f84a70e6a1c0411187448e031ccc3808ec11d951c0638080bd0032023c65b81571bda2dda253c3190f82009c00c812f0e8e088c048808d2046137c26e872b0fa211bc27b87c70f22129c39347c1804e0064097874704461f023fec08b011a2f5411c823d187e083c61e47c189ce157c3e047d589c606d23e5c08b011e304c0b78c748f4f08f411b8c1c8f2b1b5c32b8ec28f07022c046823d046e30023bac0910116119420e4747811e33fc3a3816f18911d1e045808f18051cf627781af03311cae048808d09ca40b238dc72b185e0d8c61b47098e7a1d1c384811d0e351d1e08c81170ee91cf6380873302361cf2395cc33063a30b22d8c5b11c2d1a9e3d38795206e1d1c35384e50f961e0c15b8091011a047416486550cb6373c3558e2d0faa11ec3fe84e1067e40aa353d0370e8e1e54048808d2046137426f87d509ee11bc23a87cb0e56129e2d881430232129c353848aa06f0ca404580270032023418c8f7306e213a40cd8135206b16642e45033891640c6164865d0d593dce0458027003202347b98192a05f022c047825ca05b11d426f478386321e0a815c4f71c41409e193902699ff023c0468cfea05315643a250278116023c14f825c8bd70bac2f586e09f8f166c7e350258ab21e42811c091011a408623d84dea03f009c0a74fd9864e3f62124c5c706fd075632b82490599074e0e981d50b2d407604382650c1d3f467e8832f0159406e216838707a23c2c1f850198a3a142a2ecc063037e176280bc431070e))) (q (ReplayFast.packedGroup 6 0x166c2cc81348a2f060c28d851705ce1e6c063806b00ce0174010801700462b1c5cf8bb90fb6126c5e285c905a204bc0b6832f047e063c11682df16762e9c02082191c0e2eba3edc067158e146c28b87da96a71e6c033806d03062f3428e8b808f37060c036879b07c60f7c5a9806d0a3214a46a64b539b8214746a5479b85ce1e6c0c14ad99a7a0f8469d47e59a820f846a147cd89361f32347c68f1b7d1f6e60e85c88faf009400b87cd81fa0ed23cdc025002e1e6c3e1c49b07711e6e036879b07c236f428e8d408f371e6c6df851d1a851e6e28c868f8a5235121c4c2151ab9060e26882e7093216640c187dd0fb616842da86d51b9e144c3d687df0ba20cdc3cd42e78d1e0b9c03683891946322c63c8ad9017e1cc6268849718a2304c725468f85ce01b4652851d18a112965df8c78871301b41738ca50a320e221c5c4131fa23d1a1c4c18305ce113406480bf08da1f5c3ed87dd0b4216d436e86d50d221abc1f283a107521f0c278849d08de11cc25287cc85cf0b9c1ef818307120e2c34d864487170f8405f806b00d230ec6478c7118aa06ec1b18317192e0b8c3c6438985ce0f841c485190a3a31521c4cca90a52315a173c06716a6060c03382e700ce01ac5a2871f0fba1f6c2a285b50dbe18940ae42e78a3a2d02170c54304ea3a5474983d100220e2c1c48eaf05ce0b84311c5b50b0a1b520c1c50d0305144e01080170baa17247e38329025d060e0c187210a261aec311815d0db218762dd87288a8301ac0338ef1173503f60108017026a04c42cd873081f7099c02e86090c1e1f042ee8e4d0a8a150407d80fd03ea161461f86d50b6a1ca20c1c7210fca1a3c635861d07be00e426884990b323bc403580690042005c615856f0aee3d1c62c82d11a8e34946988cbd025e10d413a81bf01ae063c11f8183180e0b7c6818083078d30ae05f806b1a8635ec61881b506de06146cc835302da3acc615461d89a212642cc806d0c3a31be62c8d4a8c3b134424c8599099e127c036806b00d2008400b856f0aee3d1c62c82d11a9e32fc6938d33025e09d40c7823f0306302416f8d05048618743b94c6b8d1e1f9463583df042a134424c859900da316468f4c6b8d1e134424c85991de231ac62c8d1c98d708543f24c658d2a18fa631c2731cb1318660981bb18bf10447de4c599862314e6098fbc8e93195c166468f8fca1c843a48c531c1a1fa428786bb0d1e14f41f24c5380da317a3a4c7e50e420f7c34d8645193a134424b87491893085463047499892314c70683190e91314e19385c906e23152624cc55186302fc0dd475f8432321234dc025002e16641dc8ad68c8b032405f846d0ade1d7c0358c6b193e150c13a843507f2031c011864519360e1c34d8553046631ea322c06b18d615dc64080d7193e09d41fc80c7004610242058f4717ca30c41168c7b04723a6c32286be8ebf0fe42bb8407082610447a3875f1862304c6244c31817e08d419783270372312c06b8267052a193c74686bf17ad1d7e05f806b00d201740108c65186231bc5ed80d71fea10b401a875f046a0cbc1938e0502d606e40cf8cfc8ebf01ac6398c6f018e008c1168c630472154c3af4c4998b2314c2a18275086a031c01183870d36154c1168c488fcb1c8406480c7017e01b403580230fca323c6458c6708da0f7c1fc8c89080e15bc6468c93085a0e1c13a85430d36154c1198c768fcb1c843f2806d09a2126c2cc8c031bfd1f963f283df09a2126c69c4e138e52383670685ba9bff36c46dcc3df1b551f1e3e3800d07a1345e0c780aa8e4301b4033823b0e422ed461e8d171de2322a68bc23b00ce01b43908bb500d2338c0ab845498bf085462f4bd182d634140b78c08977f009400b83b68e4311441f1823b00da1c845df8ef11a812efe05f81b5182606ec0c48371206a13423c7cdb90d9e345a390c23b08a21154392872109a11c960368069197e055c62847218b3202fc0da8c130f1d1156392872088a301b411d806700d62e740348b6508a2115405f84cf093e2e040da81bb06c62f040d282e304e61b3c5b8817b02f22ce45a6808301ea3aba5c4c0a908412dae1b181ba96d306fc3e0478f837613cc73e423b899e114c22883e1047617542b68b6b0f1e02fc035806703762dd23c7c47b0f1e135c5c4478f818e01b4034806717a2130c2a185b3069e2da43c74b89893e02fc03381bb17122e0c1c390171e160faa5b7c3371c692dae22a845107c20f7411d85bf0baa15b4064806716de142c24f80bf00d2019c0dd8bbf1bfe09d45ab8bbf00ce2dac0638067010a03e40cf86cf1d5e0b7c1a78b7c9bff019c5c44bbf80d6019c5ba4b6f978e136c7ea8491098d08ee1ee83e108a21154033823b176613440338ac100d22d8c0358b9b018e11d4272849d099e127c6ff8b6f0d9e2efc2e4835d069937fe0338ac10042005c2e482d1030604ba6d6c38707d535860cf901496ef009400b83b88477009400b823b07711cb6063872c8feb08642bc472d86ba0d3a11fc2d106520c6a11dc4971ac20f842cc845108aa031c03380230b921cb4197822d0432085411d874f048a08fc5d0474f8eba15543af47498ec61e040ed87e88477019c5c7806700460cbc063822d171a08ec36b85bb0f4a1d8c11187f48477019c011832f018e08b45c6832d0cae08ec3a48ec30e9d) (q (ReplayFast.packedGroup 6 0x19c11f875f05a21cc40238b810dfa2d32023c73105a2019c0238b4b0dfa2dfa023c0670f8214a4023821916f1011e03380690f8214a45ab84a31682057429384330e620b4413385c9042a1d5c28b900b008d1f061ee873105a2019c16986fd17091e3e041826701a618423afc1f301fa01b40338bb517662dec1ee852917711d7629385c88eaf301c3cd47318042005c29084eb09de04c4169469b80d2019c5b183dd16cd0b4e0338c7916a10b460338021002e166c2cc8135155d011e033805d00420e0c169832f06560b440b58b43164a2cfc0df804701060f1c61f901485a71d6c262875707521d7211fc1f301fa060c036806b00d2019c5ce8b9916b62d145cd84a307ba2e7c2908527047e30746038215098a1e6c10c875b0a2e2e5a11fc06700d62adc2e441f3830613dc036806b03e60b4c1f1823f1ada31b46bf86450a52349a11fc2d3007607cc34d87310a4214a4293823e85a3008400b812e847f031c036805d0042005c0118c511a762bb42e482d1180e04bc3cd821902da08fc6048d33045a0b7c7038d2c8e631a6c0f980fd030613dc398806d0ebe1914628475f819202fc2b9846d037606d426886451bb613d424e473183e601b45858c031a751a6e16983e303e603f40368db11946304434d8c6f00da352c37ecb871e611a6e0108017093204c427784d08c4f3f0462c44a58bde01d2170c24301310b4e0f980fd030601b46d38c99162a0b4c1708d41170e3e221c4c5d30a5d0b860368dbb08520364267849f0fca01b40358d7900d233bc05f81bb036a0d8c0bc878e85a701b407e81f31b4e32640c184f70c8a03f40f9806d0a5235020f9c0fd00da0f7c1f0862703e612946ff41f38c4e0e2403983e107be060c21980fd00d601a41708cf11af632740d384a305a61bf410a821903e50b86313846505c1189e1f083df01fa060c27b869b0c4e1f6c05f86451a862e1c62a8e4a8c8b1914267469b80da37fc5848c031a710e261f083df030610cc07e806d00d6019c02e8389034e128c34d8dff1ad615bc2bb87271b22150c06b87c700051a6e0c180fd07be0f8417083890946069c21984f70e3a1a6c23282d319391a6e378806b00ba189c34d8d7b000608646cc469b8e3a19163ed806d00d2134424984990986144c7a385b305a20c6a313c69b0c8a32721c4c06919e201a40358ccf0ade33cc2a1872285c30e2438a80fd07be0f841c484cf00d20b84678852919790b8603983890c4e133c1f083df030610cc07e806b034e128c37e87d3042a08641708d7b03e735746cc81bf03e50b86035805d0ade14a469282e11a8d189e1f083df01fa032405f806d1bfe11b4252c5291a710e261f083df01fa0e2434d8c9d0c8a14a4627438987c20f7c07e84a51b560b4c615838885a70f841ef80fd00d635ec6d5849f0042005c2628131026a0b4c6ae81bf1a86060c1f083df01fa01a467881a71b5601ac6bd843302f2061410c8d19183e366404281f383e60f043e044a58fb6032405f846d0a42131460e8f4681fb009400b83b7004a005c3e180fc82bb01a403381a716ad03f60ae84a500ce03f42328b5081fb31cc0c180fd02ba129439884a3034e10cc03582190c4e1d7c209840d18e232146538089070e07ca3afcbeb0a522f5a313c3f90e62069c10c86270a52085462580d1006a01ac02e8c4707863112313c62719091cc60348c3b0a5230ba252c15d00ce03f417383a1030601a425284a3167a191461d44a582ba060c07e843318e60b9c1d0806b00d212943228c3b18e2069c3988beb081a329c1c38219190a02240f9c26701ae01740018e9500e23a4c07d83d1001e07cc757473185ce0e8432283f90ebe189e068803500d631c402e83c318911296033843300d22d4459e84a5080e104c0d38b4f164a019c0358b4500ba15bc2bb8b55168e405c7498774894b020c0448b25081a2d3a0aec0fd07c2019c0c18069167a128c01280170772125c03382e716823164262871d0fa6057431386e10b7503f663982e7030602fc03687d701fa328c252850d0e6130e624b85c8894b01b4628806d00ce2d3464080691872069c21480d905ce13dc05f805d188618443378501093e133426784eb092214ac26d84a51baa322e1b5817d0365320e0df81f4988702fc0368017010602240428be71942310c0bd840d01593206035806d18da099c10c8c8281fb009400b849b076a03f42e98ef08faf32042938c8b09361f5a645c06d0a523142640c18309ee032405f846d080e2ddc208849109b131ce0128017077231cc173849b189a31ee2948c0298e701b40338b77093631ae5a48c8b07c2323a62bc5950b22130a62ac0bf031206d2001c0d704ce1af473b85ef000601d2608cb1b07c62c52603c021002e0cac197812e978b070c3754ba781ae01b40358d55182200e41218f130d7d2e1e010801705a2061c0974b5389da0ed23e6c16b16e10f0e13381bf04860f0a3cdc0bf002e345a1e1ce0501320f0c2ff864103ed145e0638067004608d41168517165a08dc598451b8b4a3a9c70d45178472090c5c642e7804a005c2cc83b88307060c033879b05ce14642948b8681fb126c07e42e78f36060c1738067004a005c5a98517179e0f745e3849b076a03f42958b868a2f0b9c0c1879b16a6147428d851707ba009400b87cd00ce2dfa3edc021002e) (ReplayFast.packedGroup 6 0x364c13381950bde093e35e808701063624612821f049e08aa309c07301fa011c034806d19c6055c07a803707460ce46d880d9071636cc0d384290a6e02fc1b381b902da2ddc24286128a6f01a40368ce300d635b402e83071b4209cc17186f51ce50e2e039806d01fa011c01b83a300d2338c0ab83391b6201ac6b684f70e421f741c5853706660b8c183878c8a6f01b46c98da106ce1eb41ac8ecf0b750e2e07e804700d201b40398ce302ae00dc1d183391b6213dc39087dd01b203d40358d6d00ce0a3c13381950bde17c42fb821f0c2a394c32981d916ee3e4424281210cea0a5a19cc06900da338c06480bf00ba14a408a846d0ade309420385771b6a020c0688daf00ea364c13584310bde17c42fb86bd1d1a194c0d382971b660d4c7b041e1817e009400b80ad076a05b43e0411585ce02fc00b8f77071501ce3e382e7008e03f41d18219006e01b40348c7b042a04540ab807319ee336c66481e119da14dc5fd83e5067205ec07b8cb08a6f01a4036806b02ae334401b80bf00ba020c121844f02da045c791900919f218ec214900c889f090c0df82671c8a077c1a985ff0c76190480481f5058a0b7c18d433980d201b40358cd104ce0b9c63d8cf7017e017400b83e502f60ce465886310c5e02140d086530176109414a8cf5046a103405743e5817e005c0d981b50156148c39b433980d201b40b6817b196206840b141e180d201b40358cd1042a33240df826705ce02fc1b18aaf03660b7c0b681f50c7e3a340ef86fb17f5077e1218094822b03f402383a3043201b43e3803700d20f9406c80750bde18540ef811519b603d47c88dc71b2e30c4557851d05be36740d3814483bf01b410a8219006e01ac0348cd11ace03d4034806d00d6334406c86f100ba01d42f7861503be35dc13481a50d7a113c2128717174e10346be41df80d201b40358cd106c62abc61882df0a3a05140d38d80822b0364394803704ce06542f785f10bee185473485e30ca6085438382df0b4a16d436e86e10d6a19e45578b37022a0d5c14b41159cd2099c0df81f70de201b4034805d05c60ce42a385370a6217640ef81e101ee090c08a8cb117f605ec37f4339852e10ac19c86bc966f01b40348cc91ab603d47c84aaf818e1f361b183488e0f01b4034870b1ee207d418b83151992003c38987071f2219d21f2c0fd074601b43e382e718f61ca41d0821900d635fc6cd83e504ce035c34886dd042a16d46af85a51ee11f1e1d18047022602fc3e384d1036a07ce26784f303e51f1e07e806d008e0e8c3e387cd02ae304405f85230a5617241b581b30df60cbc6f487030abe1c5a3e6c06d00d232dc67b47c78fae1f1c2b9836b0f991f5e2cc8f5c8f9b032405f85c90a4a11b427884d08f8f14a46184725817e13d477b46fb817e30c47c181b2874701b469d83a3043234ca1d1c04700da34ec07e8021074605b45e8804701fa01b469d83a302da044c392806b1a4e06542fb865304ce035c05f80171dd202aa1d1c06d00d232fc07a81130e4a01ac69381950bde17c47298e8d01ae00dc08f84850f8e352c3e68d41074a0e8c04b8c09042a347c2ec80890df6102c6a447cd80da009400b83b507f2104c04b8c088f8f01b40128017089a0f8c1dc87e48f83121408f479b892e0ed23c7c4e708391d762738f4686df14843ae40fd80da019c0238bb501fa0dbc5c0464588ca3f42313c0bf002e093c05544d3810e070c2ee436f80da019c0348b6501ea2b0c06480bf0f1e19146188c1306e20dbc5e58dd908d90dbe618806700da01a45b28363178206940358b9d06de2eb413382e30f1e036c2698eaf0d9e020c5b8817b1671134e609806700da2b0c2148425179a2f2426986268c8b01b4033852900d22d9428e8bcd034e2f2c214852b01ea1e3c0d784ef00d62e743cd8b71010a191410c8bad01b61b3c7578e6d17811916033806d179601ac5ce8ac304e62f041a582df0c891e6e033806d158605f42e4478f80d601b40338b9d00d22d9405f80211e4606cc0da8bcd06de0d8c2948bad17822f2c06d84290d9e1f32382c03d02de047a0c1c02102fa05aa0aec025002e13ac5a940fd80ce01b40ae8bcb01fa01a45b28bb51586060c0a181411702148c295851d179a10a4322c5c900d601b40338b9d018e02fc02e802306d606cc0c5832f167208b404180d51d622e920c8c7050bf5060e07e81830a4614ac035806d00ce2e740348b65176a2b0c06380bf004617241b581b3065a0cbc0be831b045a2dc416f8f2d1749060e033806d17010576033806d01fa14a45c040fd893e133a023c18301fa011c0ae8191019202fc23684f70c8a1d7e2688757899e178627881f388e612720c8c0c9008e02fc0ae846d03e603f40c1806d00d601a4033805d002e2af45a48bb517322d7c5d98433034e128c1c1856f0aee15c43938ba90a860f44346878f166a06442058f47176e1e6c2f08251174505760f980fd00da019c0ae8bb517660f745dc415d81fa07cc0ae854180da019c169cb7f170a0f745c0415d830613dc03481f300ce03f41698047017e06ec1b18b61036a06140b6836f06a601ac10a815d08660b4437e823f0a821cc61ee8b9e8dfb2cec1ee8b3685a32eac1ee8bae847f020c02e826701a6145c721415d80da01ac0338b9d175a2ce47598b92808f07cc07e818300da)))) (q (q (ReplayFast.packedGroup 6 0x9400b83b707c2019c0358b7516ee125c06a803d0126113402e83f90ba614bc10c8b79042a2dcc0f084d701f907860df826705c20f0c2ff813f061d065610a8b72832701ac033805d0bba064c0ca81c303822e2a0cac06b00ce2e540df8b8c8327031c01182510459064616f8fe0824301ac0338731173504561738114816f0f7c1f0803701ea01b4035805d0fca34a40908c0b0106034410a8d21037e02dc77283bf1fd1048609082151a4104860358d29006e01740df8bbf081a08646a88d3501120e1c7f48194816f06fc04180d11dca17bc30a8e690bb2051c1e080b703ed03f608980671b16064c37f4099808e044c04c8c2d00ce01cc03480fd16be2b7c1ef83e119c2078460a40fd808e044c04c8c2d00e6019c0ab812101fa127c2518bbb0a3a133a090c067157a011c0898099185a01cc63f83dd18f62ee207ec12100ce02640238157157a044c6168073017e07845dc842701fa36140d9815d0a5614745dd81a704760fe468785c902da01ac0338b99018e0174011818b065e2cd411680d5012e06445d1423b8a3a14ac0ae8067157a009400b83b5092217240be84da81fb009400b80fd04960ed424b823a81fb0d4c0338099008e055c0898c2d157a07845dc80fd00e6109c0358b9902ba14740d78bbb07ca069c59a836d047e2ea2125c099008e044c61680bf036a13d411dc099008e044c6168c1300ce055c55e8fbc83c3032405f852918c211b207ec0670132011c0ab80fd166a020c090806b1732044c6168073017e01740128017084e03545bb83b707f207846c281b30a3a13140b68bbb0f561f4c04b81a70b7617ec37086bd0cf2099c139835883c32ddc24b80670132011c0ab8abd022630b46298017004614ac39b8fc703dd03f60338099008e055c55e8113185a02fc07e412180ce02640238157157a044c61680bf007a01140218b3517662e4407ec12104ae172429585d503750266039804700d2019c07e8b5f01ea02645dc84270476069c251824b1752078403380fd008e01a45af8099177201cc1ee8bb30476128c12786171ca609545bb806700d22d7c07a80bf090a047c0b681b5098a1c72125c06700d22d7c0358b9904ce036c686423b84aa03f4033807301322ee403580691776147411d87dd07161e34183833304950e2e3ee806700d22d7c0358b9905c6092a127c25501fa019c03980991772011c0348b5f01ea01ac5cc8f91028a2eec28e823b0fba092e37487de83c3010c1088b908133019c07e809903c2187c3468b7b00e6019c5d9838300d22d7c0358b99019201b42b78727086a150c12783d083c3032405f82550a5211b4039806700da026407e82550a5215bc3938435017e15dc5d4806b173215c40348b5f008e03d47c88bb11766011455e805d07f2092c59a808303c2034c2048f4706be2ef40dc86bd02da17ec04b424b882a092a12ac06701fa2dea125c5291e8e062c1af852c83c3019c07e8099157a024c20f85c70eb90266023806700d203f45af80f5157a01cc08a8b35007a07841fc840708222edc1c38b7b0132185c12a819f16da060c7a34099810601ac0338b99018e01740118e8d0bba134c0df8ba3172208b411a824b0132034c5d4425581fa019c023806916be01cc5bd80f50192051c127c49f094640645dd41e1819202fc012801708da0ed4262806700d203f45af80730e3a128c28c8bba822b032405f8017082611b47e885d302ba172207ec0fd01ae034403983e107be07846ca8d911836045469741e18aee03f4068807307c202fc03680171bfe2c346148ad9024215d42e482551e5d04860128017082e1e6a07ec047006e01d42f880fd0242093c023807307c201a467380f51ca63a3401b80250042005c1d183b503c21214614811f0e0a05b41c543a380420fe42068c29012e05b40b7838b82d6344a127c04700e60f840348ce701ea01ac6b885f11ca617bc01b805d004a005c6db8089070e17642698d591b1a2ddc2428497076e047c0b686270839048607e824f0be23a342f78693008e00dc03980c9018e02fc0358069004604540908ccd17f214a4236856f07f2101c2bb8ceb0132339466c84350a8609ac2b38553046a08b466b412185ce17c472985ef0c2a011c03980c9017e03d4294846d080e10442bb8f470242051c05c819f0716060c688438b87f217bc33d8dac8243011c07a803700d6019c00b8023093e131c242811f024205b4162852d064e0ce60f7821e849f093c03983e11a79093e034807307c20ce438f8cbb049e13dc709433980d2146465d824f808e17bc30a807301ea34fc0a2c1a70946051a07ec07307be01ac6b583e11b5617dc32985ef1cd2031c0368067004615bc2bb87271b22150c13582951d3608d41168d8680e7011c06480bf00da01ac03480fd006e0e8c0398b0b1ada338c0ab8145187a36c4294846d0ade0fe42bb8db51b2609ac06b81950be217dc7468653052e0d4c0dc872502da3d1c04b818b18490516023806900da01cc67180fd02ae0e8c01b83391b620364252807301fa011c034806d19c6055c07a803707460ce46d880d9071614746d981a7085214dc1998615028a0b7c7fe806d00d635b4033805d00460a3c133824e871703f4039806d008e00dc1d1806919c6055c19c8db101b203d40358d6d00ce0174011838b1b66069c21485370c26) (q (ReplayFast.packedGroup 6 0x38ea2eec1a11cc517660d08eb48b9b111480945ad81b21f2a2c4c0830ee915d6031900c8ae3069c365434584de0d122b3c0e90dc90b860758f8a807f00fc17045458346059a2a0c5990e8914de06a8f4c8a4f09f4801452181aa3db2112c26f0449145e21886da89a710b4369427184e21b320efc42503bd114627a8b88889f17547ec4415820e3c22204c33b1c410fa60718fd087cb034435f43c787ee11d41c7849c87870efc3ce43c18a860c3a1dfc085010e3ed21d1c44b050a03321c5c44709663cea1b8c1af0e690dbe06f8f2e86b31654186430f99fe179217ec1c30eb10b9e2d685a30b522aa2168c5b307ad064e01a819284a306fc13981f480930374024424f88ea136a07ec59f01f9092e1c68dde847717542bc41df870a0fec1f541dd839a383a0c9c0d11ece01d20bfc0df1d1505760bf87d4824313bc1978fc0822b0244034830505fa073c2cb839d006503ee02a80aa816f013c6f64099836a1cdc0d940738a861e62023c06900ce02dc04c80730242011c08a8ab116ae31ec11d80fb1872134208ac069019202fc012801707be0f840ee811508da03ec66083b5047630e208ac3df03ba0f8408a8f4707be0f8408a81dd00d2093c6604115817e01a427a8115036a330208ac1dd00d231ec2088cbc808f048405b807300d2019c609804707be2d5a023c0990242304c0348067016e01cc0238b57182601a41f08cc1006e171403480c9017e01ac2368c7b07f2057408a8cb517e2086410a80d11972092c659415d80d2171463d8cbc824302dc04c8073008e04840c9815c83bb01a41738ae083270f7c01b85190a52064c059806900d6008465e8cb51986045410c821503462fc465c8cb3195605ac0b6844e83270f7c01b85190a5201a4035805d197a32d46618115043210cc5f88cb90106034413386090d7a3a342f185ef00ea085465981bf0486077c08b81dc82bb0484294806900ce02dc5ab412180d202dc033812100e603ec173815d017e174c2e481930e6e0cbc0d98b56832702dc090807301f60b9c0ae806900ce026410c8b5d042a2d642e985c9004a005c1288b2704861d8c38181930eb613141dc4251817e01a403380170156062c5ab41938b4616d436f862502b5048603980b701f601a404c8047006e0f84660806902ba0b9c10a852b1996086466e80d700d201ac66980bf0b920dac0d986fb02da113c5fe40fb80d21a6c1ef83e119e102de039806d016e03ec1ef83e1024209443f2851d0d1e069c0c9425180e603ec1f0804702ae187436f86b704a1048609087d718f5095e2cc84d08243011c05b8113019202fc09084cf08da09562f084d083c313c424e4121808e03ec0ab86f100e60f7c05b80990a3204820c9c50d008e03ec0ab807301ea10cc25181450c3e19bc280412180d601746a28d25034e10cc2518219000634c207dc0b7008e03d404c8073017e019c00b80fb024214a42938521156608645bc85c90c8a019c2948ab3032504860238113016e03ec0f0806d00d2150428e8121047f16242c384c28243019c03980b7008e026407d85410a3a08fc291852b022603d40f0849f024108fe5e383dd179d048621981a7024202fc03385c904320dac16881b30df6099c19686fd0636020c0698f3883c313342758fcc832b05ec05641939656402c0ca40fb899e044c06480bf09a211cc24e84f309e206d42368540816f026417380b703c208fc07d83a1008e055c1f486910dba01ac1738c7b00ce2e7c039851d179e128c0c984c50f9e1f4c2a285b4832714ac0ae80fb0742011c0ab83e90d221b74035809905ce31ec0338b9f00e602fc0128017076a064c2e4854506d616d40d987c9065a046c3c041e181320b9c05b8c7b01f6031c05f80230e521c8c2d085b50dae1b7c37086570d6e19e4128815d0a5617241b581b30df61c4c197832d0e0608b4387835b046e090c60c40b7813203ec1d08073008e009400b81e10e521c5439185a10b6a1b7436f86910d6e0fa41288fdf016e101c7c742518a2a1c7a0f0c2e701ea032405f806b00ce01740ab8b75170a045410c8b2b16f200f4805819508da0fe40f0419580ce01ac5ba826701060dbc28c8bc3034e10cc2518eaf05be0b8c3968b7c83271f1408d81190e8103f62f685cc81f701cc1f0809900ce03f40c98251165608645bc8bbf07f210345c18089070e065403983e100ce01ac5ba80db0132109c02380f5008606fc2ec80fb0d3e069c228845a84a30b9c11fc0bf004a005c0da8c13047608fc61c83b4847f0b9c6ec419381fa01cc1f08099008e05740c9852b05ce085421380bf00d6019c2e4821906d606cc37d832f065a05f45978b2d16660c6c28b8b29008606fc06d826705be1bcc1e34193804a005c1db83e100ce064c02181948327019c1f08b2b081a2e0c1c383f905ce057421380f50112019c10c8b7901b614342e9845b0b921a8410a819281fb2ddc07e823e849f08ec2e4423f892e009400b83b70126113420e40fd808e01cc04c8b77092e035401e83e105ce01ac03380fd177e0fe411f8c1316ea086410a8b7916e6092e13385fc847f03541f085c90476086410a806716f201ac5ba809300ba2dcc130823e83c307840ca423b86e230c207ec09916ee124424b80fd0a56147411d423f84860784381423b85ce02fc26d8c8b0b9103f602380730132) (ReplayFast.packedGroup 6 0x13e43bb47418b3a1d043ae47818cca1a3a063c7270eba031c2ce87408e53047470d46f7877e1bda38cc2b318851a3e15a8320818f1d7406380470d1d13e627c87848e17057c75d468f8f6a13e43df4587865205aa063c7270b66031c32280470b3a1e24159868f0b0e2d442f04587818e011c2c387b10abe1d4c19385d518d91a3e2c38bbf008e13c43dc855d0d1e1d4a063c5b30e161fcc3c087c90042005c394813502361e4c3fd80c700da01ac3d283511d960cfc32a8c69192a373c2a190048e1719142d987190f162cac38547198b3a16e436b86570e320ca42c38c7389d23ef238cc7191c3531c66b684a31ae531be2c9858d061931b627285c898c302b41304c59850a31560e982328b5b109c2d6434583420d12091c4e902452e460548b9086e3175c1b8403f81a600fa609c4e318252e1e2748b8698a703fc0a84c5180c239ca1bcc32906f1313e2a190171d2207e2625c3e3007601da5b1c0851ac127162ae89c48fa31f4415a8b6298930cac2e44c47855e15e21dac0590769311615a8c43822e38ca61fc27d0eb130ee13f900296cb2d945e54c398116024420f4c31811a024426f4c2f9fa63dd420c4c2b865206bc7284c1b89d2306a60fc33712850c2e186830b03fe0d3260ec62b0be120b619b882c983714240664c19818206ea5e6c05902692a465e68a3e88fb02fc064846c873f11f41cf419383262ec2173c2e71521305e5d78578982b097c13082990465304e2828fd49823305c5bd4c0b846e3d3a384cd830e12355a5fdc09117f523a619d833711d130265d6873c980710f42854123865a048c0b4819a970f05a45c34bfd84f208ba39ec47b0e7914de020853697f70e3c0194bf989ee1ba25f8c0f5028d2f46792837a979f2ef44734bbb82a20c325adcb5b09bd24ae5dd892a979b283419a89d097970cdc1ab4bc985721cf25e3cad916f52e9e5ae84de8bd7167c2f58e24972f2e5c5d34bc38216165a5e0c0c106992ef64a6822313192eee5558223141912b625684b51bed0af615d82bd00652eb615f8bac971301ac0638b88976f12f42588596975f0304061856a971711ec5c54bad858200ca5d5c43d08d9000e0318002974f276419f89aa88a7114c28a4a079412158c50342dd82560b7223fc5b308fe0b042cb4ba589de3f025cfc0a90a992e762ca830897370cdc18f4843866a210a5cbc33b066e268a081c103020a165a5cac0c303752e4e1608308972313d420f4b8b89d213620e8cec3066e07423cac7951c492e26034834d060d2e1e24184da952316845484b859352211c0a18a2a970707f41864b81871a0f5a5bfc5d71f8d2df60f282d48d431a5435047638aba1d8a22fc46708be0332489c55b12252dde2ea82af06fd2dd61d7849c83d7175475e41e583ca07ac0194b738ab228ca5b8c9230ab22a82493c55d0aaa249a311c5a50c452d9e159811b05912d967ee82c88c43195c3104b63823640c25b0c0550335293e2d38a4e96bb110c1fb42e9856616941744b5b8886142a4e5c59f0b4a16844e54b59817a06ec7b94b57811a022c0cd4197832e066c06f81ba96ab0e3c1fb4b4f88de160c5a74b5388920f6a5a8c1131c652d3e714849c969b167c2d289ce969723bc3808816968f1574480429b8536087a052c4f1014a0ec42104b4588a6143a5a1c535155d2d060d98388967f016c59ec0570939179e2f385b696770a3c1ad4b3989ea38e259bc11b091512261d48488965f016c1dc46238566188a595c11b0af92ca62ad8986964f2a8c2ad8a7695bf037c055482b823220aa557c3c50b721b7435a854694df155453745af856616bc2c24917922e2abc2ae8a7e955f156448bc9150aaa245a53ac8d90ab22202487c90f0aaa29d2487c90f11a12aa60ed875b8eb6372a53ac55d10fd29be2ac88fe921f156443e480b812605da3efc2ab04751f76232852e8f9f1f3c3e9c8e50aba261a3e7c5550ab2238a3e5c5610af11d9615982c687370e6c3b247c7888a03323e0c7c10f8e15742ad890e8f8f24842af8a6e8f83155c2aa85591219014e02980ac8f6f0a3c12c45fd823a15f62be85fc8cb30cec32c479b8f362a823d6c5570aaa29c21cec39d0a751bd608e857d0de91eae1fb8439088a15e23d4c96f0aae261a246ce2709191e762ad8a1a8f37156c53a47998aae28623bac7750f23261c2ad89708f1b0e5422083f68eeb155c2aa896e8ebb011c3db475b85663b223acc28b0af11a4e19386928deb1bd42dc47459c6216ea3a0c5111c1616d2398c317060d1cb619a8ff88e4f011c3de4725808e1ea2391c33b1ff11c860af8fb48e3f00bc00f81348e271c4c2dd42cb85660b2a38ecedf0b711c5e15182608b9f16ac19d85ce8e2b044c0af819a8e2713d436b86df0d521adc7dd470f81da066237dc4650ba61bea0e8c1d11e9d1c1e19b8e251c2a3d3a382cebf1d9517f62dc86d70cae1aa42fe46598cb2386a381d00116911bf608e811b10151bee15185788deb1d2436b46f38aaa2882378c461088a08ea36dce0b0b751b4e7da81d11d851b362b18dd28d970cdc50146bf8752382234dc6ab0dbe3892349c29f04c11a3e1938fbc8ceb0a9411d466f8b3e3eba322c0470edd18ee73282608c63011c3d946278aaa288a30ec0c1046600b40b54613854209822fece27091517b62aa89548bcb03643c845e38b56))) (q (ReplayFast.packedGroup 6 0x2f5a182cd51060a347c5f743059aa2098c079802d1ab210fc224844b088a2fac5f38bed17d2080416f8d5b060a2f4c25184f91bf614b2182c02d1aa2098c1008acd02160c1417f8be318b235326adc3e11a6935661318021004e00b4066823317ba09946abc2ad17bd355624f8f3b17cd35465ed826d17ba098c6a7c02d04650bce0d48bf305e62f8a6a6c26f17b9352635284569a8f036469a4d45803e37b26a1c3dd1eb1350621b842f17de2fa41ca87829a7f15bc5f74d3d81ae34d647e8b249a5b370c5ee4d2984d60a5a693c435086e10c45f38bed19622fa268fc26b1a3d081e1038be09a4b3cec5f24d2181b2181a68fc20917bd34765ef877d84322f820fdc1a500c20b8c3be8e951d5e190400781fa8efb0024005877c9a3312cc5f64d1784ca34125e1c1091785344e0a78bd28523099411b8f290521054e24f84a302a5340e01682871a0608021b0c36117c1084e1098bd89a230f8428c8bea996f10fc28c850a944b3bbc76b43cb837e099c06d844b088a2fb45f48bd70112109c0328d0d07961a2c7498e4d1d2a07d40d381a305be28945e947879a1a01945ef80db007201e42f786831cd21e1c5ed8267037e33dc0fa8bef05be112c2228bed17d2403c29681a70346127c5e98fe717a91e1e6868bdf01b600e403c85ef0d06108c65c8bef089611145f68be9011214b424f84a317a632dc47a82ff17aa2f8c0d087868e8f03947fb8b251a1a00e4687415382a62f4a1e5c387085a14b41e5874717de150c1068bda8e8f127c6888d130e8e2f4a689c49f01ca128c5f68eb90a3a3c8c26484f31f991d1e072815111ea05543a3801b17aa0b7c13f828b050a0a246f08bdf17c62f745ed8beb01b6070c7274d11893e112c5f684a317a6054400d8dee9a1f036403c4d0d87c20f745928eb917c9341611b829485eb0bd45f04d0385e22f82680c3d317cd2f160438bc499ff3f845ee4cfd99ba33de06d827507c20f02679c40717c93376592821384262f82663c20317c132e65ef826b01b60f841e08c9597b62fde1058be097e7053c083815517aa068c548c4b717d928967cd8bd4922701cc5f348fd843a2f82333c6670d1d23c628e84c291d3156c4ba4811902220542af885690f7157448948118aba156c40847ff90f61ffa470c2a319b921ee2ae873a90931b2c51a484391d223c419a88fc906f20ac4218848905720ac41b4877972e2a42432c865047a08dc5fb486597e608e46634813944a22bc08e895a901b1bf443247ff8ffe203443d811b10ed203608b811911c11ffe40987ff023a20324fccc9518991e1e13486068d3703643c3869a917f01542cc8fce8d370fec34d488f971e097a444ced308b120be02a8cb8905b00441e44805900a22fc08d8888905720b441746fd8dfa20ac44749bf937e27e419a8a26949f16a45274cf19f8e0ca409948eb8aba23aa5abc12b065a13cc5ab4cef9b9638546e24b8f803200a45c74c5d8baa3f1a5c7c2a303dd2d9611e823918b92cce0ab8c8696630ad45b24b2d96622e3c596823716652e3e11c823d171d088e111870899db127c0a84ba1864e3ec25c6c6c70d1d2cc65988b8d04862e82270c47b09c133ae7e98f7508393396018802f05853386017848102d63e8a66ec32b03ce0962253d027094d336e2cc84cc99af03d40d381468e8705b461b453f8d821d0c2c0853e99a7036406b8b06829303d40a44cd18a7e16041634ccf80f6332e717852c9483156c5204cc984ce07da661c215157933062098fa0986f035429683fd186d32fe7468096997b080410f4cbb834a2fc2625c0d9189532e62cc8f0e9187230c08d888c996f053c65ac02d0401176e06d85da8f6f0cd46e2835504421eda659c599065e3e02658c4b307a532ae09c8fa2995300747a14c3b889630ea148c2911dc931b62cc8c6c994f171c12e4ca5867e0adc18f4c95992a3012651c24301a63802082c101020a136a650c4f30939327e18a8f6e993b11947bc4b9d8b1e2e721e0c4350781326e068807899330a141194c978b0612a264ac16f1a013236016812e991703e40a34c8586520662640c1d3045931e62038c7885233b9c1484c7f84e61af263dc03500ed31e621c8b5498d305ac60ec01b183930b615b832097ff021c0428bfe8bb709ac2ed4649838208dc3244c1d805e0eda47ac10702a122f600d8dec801b00343fdc0130dd51fce1c78b5c8f930c9c14f82588f633c6410f47ad823622f23d2c0d71e0601e23cdcc4511e91a6e21284588917016c0f7447188e21a6c24546b182563f8a280c50102c618ac35844fd89fa02ea3c5c3250f151e4e2b0867486270c4c715478b86263dba3c2c327054a17541bd478180b62fea3bbc7ad0f351dae04680ed1cf11d9e0da81b309da0db23a0c18d1f0d1bfe0bd816b00423e9a37bc0db08b1181e02f8ef28b3b058c60e80768a5b10b41c383c886d30da41af85c889f3069c7a044cb8f0219ca127c4e5049d04de19485991f01032606b8078818f13dc288405d8e4e031c39284f9018e008400b805d09ca13a409b852d019230b418d85b30995032602386ff0bfa1eca02ec74109f216743ae85b90dc219e41ad86df0d6e145406d805d06ae09a40d484290b1e13dc36b86650dee136402380c9004a181c1fc83f689f31d043ae84f90ece372c370867906ae0cd43b544f98b66) (q (ReplayFast.packedGroup 6 0x34f40b3c0b517a6069c1f78be709460c14016800d0a862fbc0b3808719322f720b3c0b517a60c140d38be107de2f9c25180f31d5e0b7c17184bf17ad00367d5800d07a101ce0b3807317de0084013827f0a06084c066827b81d62f5a109c07317de02d45e9819f010a0fbc5f38061060a108c222844b087e18445f48bed17d61a341c384a31ab60f220b3c0b517a62fdc5ed821317c20b8c5f182df02ce0d24138c36317ad084e0b383ef17ce0084013821317be09c45f18d3d00e62fbc05a8bd3033e02141f78be7060a03cc01080271d5e127c2518bed089637cc65b901911fa03c2138c1671a7a00b4138834118b109c61f78be70042009c109c423084e1fea0b3c07317de2fdc5ed80b517a6067c18280f305160a145f18bdd063a09ec0b3407397ee2f6c05a8bd3033e0fbc5f383050a8610d4039821317be34f42e682e30a8a2f8a109c07307de2f9c5fb8bdb016a2f4c0cf80f304f209f45ee8be3063a0b8c140827080e70fbc5f38bf717b6150c05a8bd30ae201cc69e855117be083e171836117c501ce1f78be7086a2fdc5ed8543016a2f4c0cf808500c20c1430786111c9a1a342e6820f17be084c0398b25002600141e881431c81083e05a8bd317ee2f6c5f083ef17ce10d40cf8305010a01843078e4d0a86083c3d18bd88b9b0fbc5f38435016a2f4c0cf8305010a2fdc5ed85430dcd15c61f78be7086a2fdc5ed8543016a2f4c0cf8085060a0b7c373855187de2f9c05a8bd301e6008401380cf1a8e03345f5843d08722fb42b88be886830fbc5f380b517a602140cf80f3060a3abc2518bed00c2183c33686090c563d6c1a0816d06a63b445eb454584fa0a0c5ef8bdd1a7a2f1225fc4bf17c503be05a8bd30042009c07743ef805e0fbc1ea44c19bf217d403d40ef9e2e03bc5f18f0505c62f6a25fc3631e550fbe1f782df016a2f4c01680cb04022f6c1718be317c2391c5eb43ef816a2f4c18280f3005e13042118447088210ec5f68be917d6069c0448d471d5e127c1eb407987de01e21f8c0c907df00140fa43db8c360bf213dc62d0c82070c083c2e303e902d605a827b17de0a245ed83db050a2f7413f8bdf05162f8c7868be105be041c5ea831d1a7a08545ec825b046e210c32443db816a09ec5f7810717aa0a2c5f1828517ba0c741f780f305030f6c31f427b897e18fc05a828117be09ec5ed827917ba070c1f88912898300bc1ea44bf820e2f5405a828117be09f45f1827917ba0c741f780f307b718ac0b3428185020fc45f3428187b62f6c47e8b2500be041c5ea80b5050e2f8c1408bdd1a7a0fbc0608085060a03cc21a860f0bba194c0b684bf06a606cc5eb44bf9a7a34a21edcd3d07b62fb421b84be842734f42a18b69042512fe1f78063020e2f5404283051d2a3a4c3078e4d07e22f9c2a180730dce004c16f83d1093e05521f8c0b501963a021edc4bf1a7a0fbc0838bd5010a0c1405a80cb005e0f6c5f3854307e10fbe05a80cb0182041c5ea810b060a00bc01080270166068c0d08bed17ae2f8c6f988fd0a4e0a1c5f78b2517be2f6c1ed8be7078233dc1ef8d1117d62f945d584071f450f6e26083da816b0fbc5f380b517d212ec1e943ef8aa22fbc013802107de033465a8bdb060a2f5c06788fd1fee053668683c1164902d605a8be30a8a05341a845458a8a2f9c1f78f568a8b15445f78cb517b6150c2a2455187de02d43438be28a8b009c01083ef019a033c65a8bdb060a10b45eb88fd1fee34341878b2487e31b9c16f8f3c87df32d45ed85cd1a9e2f742118063020e2f54042830507e22f9c223844108922fb45f48bef0346154c308869d07dd0fc62ec8beb196a2f6c2e68d4f17ba108c031810717aa0214182854517de112c2228bed17d2068c1c386110d3a15441f845458386108c0838bd5060a006c03985430c8e2f1434681a30a8a2fb41c3844317d117662e68d4f17ba108c06180b517c632d45ed810717aa0c14013843b1d4610f45f38bef17da150c0d18bc48b9b02d45f18d4717d623f459280d717be2f5c1b38e868a8b030c3618ded16490fbe211802f00360fc41f7838507f20edc5f240b5820e2f54079802d016a19f431785cd089615145f645cd805e02d4281810717aa021418281a1196a2f6c0318027004203342e6860f0c9600b41198bdd038608942ac85d88a8b151418e8c589a9b0fdc27384da8b9b35345f68433085e2f9c5f485cd16a535366a68be7084e2fac6a8842d17d135462348b5c9a9b13045a9467d816a140c0838bd5034232d45ed8063010a0c1401780bb0cfa2fb46a68427084a2f9c5f484c107a5353605a810717aa06840428305196a2f6c03185030176009c01084230ff7033434ccff717ad19f6219878317cd140e0108027019e351c066843f17d502d60838bd5034203cc0108027005a2fbc3fd80cf1a8e03345f5843b087a10e45f38bed17d2172c05a869909a6316205acd4717d610f45f680b50c5e19f40b1850302da14346fe8bd68ff72fbc0838bd5034232d45ed8063010a0c1425f8e951d26353424f84bb17ce150c3fd83d09a9b32d45ed802f1a9a150c1eb8be69a9b041c5ea81a1196a2f6c182802d04662f745e284bf8212041c0178437085610d45f68beb17ce12fc6ef4cb585ea32d268fc20d164a082465c4c5984662f72285c4f902962fb424f850b0a3a) (ReplayFast.packedGroup 6 0x2fbc06585530bb608a42b48353066e3cdc5f1418380760f8c68740758ade00145f3843b00da23f45928d1d17ee2f6c69e822b03f23fac5ee8de717ca00ec0c186970be6190403a813f1e19060e0028be708760f541c0818317d22fbc036822b03f23fac28b8bdc845734745fb8bdb04ce34f40c18be911fa2c9402f8bef1f5219341158bd683f32f8c0d281a917a63d4c5f64183800a3f4c5f34141800a2f9c0a08d4117d905066938bef000a2f9c03cc4b31ffd00360028be700e63c22002c073001a02e4002400d80e6050416f8d13001a050413e8be311fa2c9468e8bf717b6099c03c8beb029634f418781a717da2f5c5f08d1116d504fe16f8073027e344a0a0c00d00f22fac47e8b251a3a34f45fb8bdb04ce052c2b78bef061e0f7c5f281830282313c63c8be8828301cc24f81410501060e5fb8bdb00f22fac0a588fd164a347413381f91cd217bc323868d001a34f40398075000e0f445eb849f02a22f4c0d38bed087a4062006c073000b0014676800c8297150c69f400d801a10b42198be902962fb2006c07917d634745fb8bdb04ce34f40068d3e829701e45f5843d11fa2c940a583df1a2233cc236414b80f22fac68e8bf717b6099c47e8b251a7a0f0469f400597a634745fb8bdb04ce23f45928d3d00be052c5f78543086a00343f186eb0dce1af400281430949052e03c856f17d501e61de8d1d17ee2f6c13388fd164a34f467b807907c2109c5f7814b17ba023c14280cd00d22f4c0c186f900fb017c35e8e950c0e182c2f78641000a01f40a181f4830706940c18be282972fdc5ed88fd164a347467b8bef077a01e4039827f17c60a2c143818317a63da40468bd50346052a0c1c28b159a067c0d38bd517da2f5c04680cd0ada060c26a85c8850f2fdc5ed81c3010e109c47e8b2507c234741338d3d00be01cc35e8e950c1617bc320849f00fa07d40a1828084ff2fdc5ed81c3010e109c47e8b2507c234741338d3d00be01cc13f8e950c16190424f81f505c60a060a88bd284ff109c47e8b2507c234745fb8bdb04ce01cc0d28bd304fa07d43238e690bde03240038151093e3df213ec1a517a60b7c5f9422b84d639bc74341fb83f62f82109c23503b907ee17981a717a5054e01d815282cf0f84687415387c61a6a0a6c2e31a25052e7718bec816b1754623407997ce2f6c03c8bd902962fbc67b8d3480f3099c0328d47084601cc67e8bef088a112c5f48bed01120e1c6ad80b50c1e1af474a8e4d0bde3a4c1e4815305be01e466e40b580e6069c5e988fd016a2c94296868b0d1a39342fc80ef00f1052e14780cb07962c943c38bd681df0b7c0a740bb871a1e0a05acced00e70fbc5f3807317aa02d4219842d06c22fb205ac021004e059c5f680ef02962fbc22580cd0d322f5c077814b17de0a040b38bed042608ac05d8bdb07de2f9c05a8bd300c20c14010802711fa30ec6868b2517be182c0a6868b0d1a39342fc83f1027e01f20a6c3ef17ce34340b38bed045601cc5ea852d06c1052e077816717da00840398bd502962f7c7908beb07de2f9c05d8bdb04260c145eb88fd0299052e1f78be701762f6c0b38bed01de00840138bd711fa3c545928cf717d503be11580bb17b6059c5f6807317aa02d45e9830501e6135c5f4808901de052c5f7828b17c6069477e414b81de01cc5ea816717da135c5f4822b01762f6c1f78be7016a2f4c182854303f6406c5f1855305062f72077c0cb0456059c5f680b517a603cc0598d471a7a2fac5ef80ef04fe09e40a58bef17ba185c34a827c845702ec5ed816717da0fbc5f3822b1a8e34f41098beb17be032c077827f04f22fbc5ee854305fa319413e422b87de2f9c05a8bd3093e02ec5ed816717da0084013822b034a2f5c5f188fd0a3a12fc5928bef050e3c545f58cf717be400c1b38b94850f032c80c422b887e02d45e984d302860b7c1438be307de2f9c03083051d2a17cc28180bb17b602d45e98061060a00b45e286eb17ba06fc1158fe117b23b7411a83531c862f7a281c3c500fa34d2269c49f02ce2fb42698bef097e2f5a143c3ef17ce02d45e980bb17b6018418282e3050e0a0474a85f30c82140c1e2825100f233745ec4503860a02ec3738bda89a702ec5ed83ef17ce0c142a1843f0dcd0a1e0b38bed00e62f541ed80bb17b602d45e98061060a3a54320828717de0a147868bdc850f0fbc5f383050a8607e205dc0bb17ad09f60398bd507de2f9c26b84d317d102ee05d80c102ce2fb40398bd502d23c8a05dc16717da02d45e9830501e600b410980bb0502080416f8eaf034a340c5f140bb84fa0fbc5f380bb1a3e2fba05dc0b517a60a1c0a0814302ce2fb410983ef17ce018418280f30502112c05d8df90a150a1e69a83ef17ce02d45e9849f04fa059c5f68213060a03cc016843f050e06945eb8be3097e2fbc72e8cb8897f112c80c443f82ce2fb40398bd507b702241b0c4d717d10d062868456850f314416f820084fb059c5f68021004e2fac78a8bd68427008401380cf1a8e033421e8bea841f0a1c1004167992a084c5ef83ef17ce0d045f7854304fa02d45e98167041e154213ec3ef17ce02d45e980f304f209f45ee8be305c60f6c27c434184262f7c05a8bd3034e0fbc5f384a3060a03cc13f850305023abc107c2df041d0a06016808718b100362a1800c8427))))) (q (q (q (ReplayFast.packedGroup 6 0x16c20a6c98d131e05344ac84d31c4905364c78e250dae18d41b5888b165225c40a68983098a209c4bd811902e2057c609436b894a06bc25f41f78b3207da0a6c88b131e05344bd84bd08e1053625284af0ba61194276849f0b3213540fc82f70af215846e9833308ea136c7dc88f512960cc419f874b06d624f40a6830689ab174c4a584d504a2256226acdcd1d9e2f2a269c6e10cf22f2c4a544bf895e1e4225ec119104d12be2e984ed0fb9129628c85d3094a15e415187d2894b263427b856101fa263a22cc5310a8d111e19385d51f6110fe2aa8b46886b14d42b185488847289c08e88b0821f043c26e42f389360bca1f8c5291d110fbe02c87c285e30bc44328bf487b703ac0dd43cf99ca3dfa1e6c20f043d0f2e2aa8908838f0ccc0e343c1856e1b421dec42708b10dee37783638cf22f2a1b0c3371d890c7e15785d500150c3e25b88f4860b112c14584e9060a1984194830f011a3aac5bb431385520dfa187c4e90cc20ca40ce84e90fb6144a182cc8506990bf60b3853b1c22007409742f781d61d9a17ac5a11d510bce02c871f07710bc60498865198a090c66a42ed803a00b40984291818206ca143c96512be0eac4b04281900a0a0408c811d10490a0642f811712f102c606f80b084ff01547aa427d89ce108213dc0bd037109c62ad8557154509461938c6c845704e4810422981be084e02880ac840f045c0ac86211c35080e5cb89d083f700c411841f98ba637520fbc5d31fad07d60f48716839b0ec40f04127824e0b6a0e3c221063d07162dd81590c4a1b7a0e1c32b03ce327a0c8c3330e99059e017801f025d0536048806b05121f1a0a5c091088603320a0cce7191e055c5dc413f8bae0ca47df40f189ce03be2cd8c4881930cb43f8407d8aaa27fa03ac33f056e050c2f5407385661eb436b8dcc80e3038c0554013885206a435e400f85160332006c82b106e0cec19f883880170ca41bd4007885203541fe81630c6618bc34e860107d6001c04b4009864a0c4a002c4b1097a073a000cc9517c20004133821917bd0006002800100122f9c5eb8ff70852002a004c005084e1a62000c00917b6000400280c117c22f5c17887cc80173f945f6400980022f8413888fd164a002c5ec81bf000a033c0608001001a17bc73481f505be00243be8bdf052233fa004c00b17b206fc00685ef1cd207d45f08001000a033c47e8b2500be04fc5eb86bd06c60022006c00b17b223f45928039000a030c5eb8ff70306059c03a8be4801708545f04009810e002c5ee819103e900060028d57000a033c47e8b2500be00345e98be3034a000474a86410c321af42f780c300122f940098bdb05c6318c1f88107019201c400781671aaa1d52009c00d17a62f8c0d288fd164a017c00280cf00021af42f7800917ca2f5c5f0820300fa2f62000cbe3001a2f4c00280bf00e6021c044800b17ba2fa40008bd9038e1e045f280090bde39a40838cc717b5002600288fd164a060c34c400181122fa4004800d17a62f8c0028bd700022f6c17182510c8639a46fc85ef0eaa1d1c24f8d00800300040438d2c80032f8c002800117b6004c0778be50d3201cc0438bdd039a02245f48005017e1e045ec808517aa002416f800d17a6030c47e844d040e03c403e85ef0c2a1d5424f8f3b17ce13e426b8bec80fb0014061807c81df00146ab8013010e2f740028699000a033c07785f70ca6084c14a40ef91fa060c5924013801a2f4c0d28005019e23f4592805f0d7a17bc064801303062f92064c6990009004e0068bd3034a23f4592805f000a033c35e85ef018602fc05e8073159a113410380f117c20bb417b801317b201f63a380759bca2f9a009c1c51449000616f800d17a62f8c0d28005019e030c47e8b2517ae3fdc0758bdf002601d45f28f3b17ce0f8403e80010016395406440758076060c1f186070bde002c73481f4802700140068bd317ae07c45f181a5019e01cc24f85b30d9e0c445ea859502d613a400984b30e65004e47e8b25000a3fdc0068bd3019e2f9c7e583e107b601f2006c00504f6070c0a68bdf00ea2f6c13381c3093e05042f786831cd20034077814b03ee004c1e640ef8386127c0a085ef0d0600345ef807517b6099c734807317d6109c1e4801301de07d2006c1410bde01d45ed81c3093e23f459283e117d6052c25b800d17d90506039814f17be01d45ed81c3093e0b7c548826711fa2c94002843317ae3fdc686816707e2001c7be864680eb01cc17a814e801b10cc341800511fa2c941e783e10d3100160028be70282003422381fb17d900360028be71a3a2fdc5ed8141001a2f4c0d28be300da3fac5ee82671a7a01d42fb86531a0a2f8410a8bd8838701cc0a84075838601d45f5800517ce23f459281831a49070e0a0800517ce070c5e981a71a31070e002814d89762f9a0a0c07517d605040028be700da34745fb8bdb04ce23f45928d3d00e6070c5ee81f917ca00ec1f181830c0e17bc044800b1cd22fa40fa844105be3fac0a68be283f300145f3838d000a2f9c1ea800517ce0f5c68e8bf717b6099c69e88fd164a017c0a0800517ce11045f480891d0a08d406581c317ba2b3425784b91901070e03a8beb028200145f38d1d17ee2f6c13388fd164a34f402f80870386407474a864b0d6617cc0c18be5071a3f4c3c183d517d2) (q (ReplayFast.packedGroup 6 0x1c9c39280470d6601ac0348191060d1ace35987888d8701a40338c1108a91ace023869b8e5a1e5a34cc05916c11a2e3b187e88d0b295c2ac89068cfb27b42af88f68cdf0ff41f2466d9ef20122335c08d01990a1e1438977074a25ba2edc42b0bb5192e2de85c506fd18ae6e4849c8907120c67a842f19f1120e219842d19f50d160d08345063a19ac31581648903120c240803288bb10ac22e446b88d615e2324cb33176118fe2f586851d1d0e8e04783a28c4f16647af45cf9b9637442e7462196ca0002307c08704ca3a52305c3191855182620e80fb083116ae4938b7086f7057c1bd450f946a155451d450b8aaa2182282c6271441132e0bb8269084700fc73f8e96858705342aa82c28813156c4af437b89960d5a1a6c08b04b50cee61f834c866b1bf440688c5022e25fa185c027025d0b96501855514110a862aa8a12845715540a6420980b63c3a0f4c1e303d200ca101c2031186046408b897c8407218c404811d10510786427855510a10036104800c821b155453b41058cde18ca006c00d08f60cbc2e38fd51f323f2c7e984d8801b0034197832b064e041408681e104560cd419b8899137e04742be820284570c9c195832f001a04140f082b5021a11ec2e383570ce619dc32b86650d6e0b24347815f1826136c27b8511045604744668103112508ae53e810313710786086832706560cbc0068105069608ac49f8337110624d4099831b03c2206a115c10d064e0cac197800d020a0cd47fc810d064e0cac197800d020a0cd41a5813310522234115897c821b0c9c195810d12b60cac193810d125e2574197800d020a16ac19f85c70dd216e427b86d71faa1994385422b8636078608c8c86821b0c9c195832f001a041423d85c7021a0c9c195832f001a04141048a3f172e0782104c00d0a0a13420f0c327001a0cbc195881313560ad42e38fd502be3874616410d821a22442fe89a4821b16942dc8ea10dae1b5421186651b9e0cfc75d861b1c4104162e38643020a276c4c985ab1282226c159883918862762082c34b063604344968999134604142be410d821a253c391894c821b04cc1598105186a321c172833b0c122832082c1051142046c4004105823a045c41e410386f61022006c5c7065e08ac00685b308f60c9c081820909be169c321810c8207171c197822b001a181c23d85c50206169c016853b08fd040e081822b08f60a8c0f087510b8210342038579042a3bd412d410384560cbc2e3860707de190c262800d06560c9c0818555020a0b0c3a282a0858718fc4a342a182260b2415882fd0a8104163058aa4820708ac23d832f0b8e301c089800d0b66181c618832b0b8a053439982fd09ee1cf460482b1014e0b24210865b0cba113435b86e10a1e16ec54d400d86560c9c18d8327045611ec19785c7020632ac26f8f8f03c23e640db810518220032082cf191e361e3a081c32704560cbc26281b70b8e190c23d85c1020607840e68407001a30446f682a1182d00361a5800d1a6d040e19785c702063f54082816a820711ec197832b0b8a12d417e81030b2e1d84161410d821a0c2a104c5c7065e1714303860f0b6611ec61883270c9608241608b89039a00ca104c5c50b8e0cbc23d85b30c0e30c41f78c070c421924019850b014e0824151821e84130824766825a8c9717141ce85968c931714323ce1108fd183e2d9847b057e073c321830c845711ec19785c70456044c24e867d0b8e11ec1158113093a0cbc1c78b5d08f6044c24e838f076e006c0b58fd4845708ac259878d0ad108ae2e3832706560cbc30786470c961924321847b1f9619b424e822b02ce2d72336c5c7065e11ec336867d983a169a336c5c7064e0cac197860f0c86191c325864908f61fcc7e5464b943e254c38289d28c9319244ba8933128a0cdc7fc46498c9227cc32c89968c930ad43828e330b4a26da323c97313e228745988a7884df09cc1378d628c3b187412d46218b8e159c78c84208c1f183c197832b0aae156c3104643896e3e647ea463f8c7e262a310c8d1029a2a842fe8a7e8c1f0cbc19583270b8e183a30dc15f1f85183e2ad8557098a183c0a688d514b621bc08b8a051d962a643fe84528c1f13142ad860b0b3e186c30784f71faa057c31089470c7f11c44aa46218ab6389436b86df0cca1adc310863308a6278a319c3370d1d18862ad84531421186e4fe88cb130a3114434460b91a621b430581171311183e2ad86e91c4a1b7c35b860f168a0cdc508460f8ab6278c5a289fc8c17280c51a88491a0e26222c5c5910b16165462a46099c66253a2d3c16b09bd0d0e0d48342886b169c21a410784e6041a303c3f519c1180621586f68bef2d5c5ac45f5885a36b2128c5d504a117ae2138d428bb313c45ba45cd8396122a2b8c0d118f515b601a8c9a8ad313947dc4229830a08a22a9c08317fd15460718cc08a8f168c55745458b362f22173c59f05cd0e5e1c683970939145e21d83f08a27037c7d0419581be0652285c0571c45140e0cf8c8a89f301840d2860e89ab01541c7840d076d0d0e13b8342850b0a147d943598b1e0d62269cd091b6112fe36d851088e32f2c7678e24829b263c0a6895908e205344ac874d13190dae19a836a897b0cdc376414d930e05342ea855d11ca0c9c63684d0894b0ca42ea8c6c88e30cdc4a5436b856e) (ReplayFast.packedGroup 6 0x37c12e46eb8dd6240c2ab89088dd715642af8a448c47044c0bb42eb88e6139426f8f9505d5178e4d389c908e22672298c5590299136627185a689030eec3cc4365890213621aec35d06c91406275844b1681128619881f688d3014c12e446188d21184066443f924a157c53944099172157c43e43c7922a157c53343c18ab2247a1d5c8150ab221aa1b8c4e30b910cfe127844302010c4e2c28c69049d040623a84e50b4e040426f42eb8b3211d42cb42b780961272154c27114e50a9e09682a684ff106413f841c844f10fc11342a7824a00ca150c1b1062e0aa41ba422796e623fa0c8c1b1062504f605183b681e301cc03440759c7a06d2039c725054e04f41538725054201cc03a80f109a2389436b86651d76057c2d285e309ee064427184db08de0f04298853314b9064632b8a470e52138c5bf896481e301cc1508725054e01d471286d70d52195c4f189df0e52250c2ae88f30baa20ec08c848f075603c44ee40758baa22d444e855b116632b4273822680e70a8403982a700ea04f60c88e250e2e1b5203ac9af04a223aa039c4d1054201cc39282a70e72389436a865f0dae169427781af0a1a05b43748dd309ee10dc1b884af08c6131419f82b705d60f1c305807510a2212c40f85330942188a03ac1a70cca01d409e89630a021a3a1e3c84f00ea293219fc83b13c216c415989430ad204ac1e342a78e62296a039c2a10e4e01cc153873f035e178c27b84af0c16290471286d70cca0cfc2d284090dd61e545548f4f03b2203c11087c88e7f291c2d2884f0dd6182c4b242a793c61ce40d786e909ee0a9a039c9e91496214c39c82b70c1625a4039811b14a60b24609865502be2e32393c2a10e4e265239cc3330556002a393c9b50b3e1c9c3058930854f12bc15342a183221c9439c873f08e20a8239fc47114211ce64f4872d142d1cc62aa8a608e4b1c944d74727935a1bac41847258aaa26c238bc33f1b9e1b1c71084f7185a0ba60af824e8017175c0d7800a844f0cfc2cf8e250dd21b5c36a84f70cca197c75d8ca502be136c23783c10a6214cc0a68aa9044e0ba2034c06914b11c2e08b86a68dfb030c0d946f985f2087a37bc6f70df20ff41fd8c228df336a42018c268def30a46db83ff1b551bb624e8473099d01b6197806c8db702dc10f46d981ce37b2315c1d905460eea00bc0170c550e8e00b83a28cd7005c3354481802e12020f4c01703d1052e00b814a835b005c0d6431f802e0c7a361c0171cf51aee00b8a24801f005c00746b9802e1daa05ac01701691a6e00b8c3a8d17005c60d4685802e2fea15ec0170579117e00b845e8c8b005c5d641e5802e0792318c0171fd5149e00b85268bd3005c7d3457b802e37ca157c017055d033600b80cc8067005c0194489802e372223ec2110af1115607787c080d7156c035436f822e341a1aac35504420a3c39742cb83b23ab2153c55b13b90a6634282078aba0f2a0c8c9e30aaa279205fc05506dd01b6054825e80cf019c521806b8aaa2912034c55514bd019e2ad855714ad017600b8b7c808f17a428a4025802e02a41dd8299054e13d40cd866b08c20fcc5cf402397860542010c3830759005e0c882ab0046064400b832900421bb403384d08043064400b832900460094393863100ce131402e4017804a064400b80470e4e1154322873f0b760c5c36b87890cae1c0200bc02300d2005c0128021025e1b0a034c0bf0c190096011802503220c9418c85d706fe166c292402583220c94011802500cf0644359847c804b064418c869b00461a2c3ae844d0a2a1aec36c86b90d5238dc2da87bb0fc21f142bd848880471be40118727098a13ac012805d832201ac033804708aa19143da805d0f120c5c10f87bf0f2e07643ca405d9b9a1b5432f85a3008e06442eb82b30e32050c2d88739040e0ccc005402596fe0642011c6f90322008c0238727062e0c643c484cf0c8a169423982b316a2011c0c883170f12169422a83190c8a1c6439c8ca1004a2efc1dd87b915521d3a012c191008e0c5c3c483190db61912011c6f900da01ac03480670596133c23986f700ba130c10f86c3017e009400b8023181a06d43628ca109160edc0548b9f09ae066a37bc69b008e1bda359c5d50c4d0b2e39384cf008e044c0358067043e076435987891b961b5c32b82cb0c8a1a6c37b46f98e4e18c437c81910042005c26886ed026118c60c880470c620c5c18c84550f121dbc2d2811b1d421e5a359c19100d601a439886b306662fe43df46f989a21c9c0c8806b00ce1bb402387b30e72087c37c81d90dea1dba37cc1910bae01b4034832505ae0dfc2ca859111e21332376c5d706523a72375c11b1d411b3e1ef8d4a8d3706440358067053e1b3a103c191035e081c39c458589ca3f320c8c191008e1c942c283150f121a6c3de4585808e1eec22a86450dd61bb408b87390b0a01742e98cb30def1ee42ae874e8b0b011c3de85a10b721b5436b86570dee1e5c76182b509e616642d08047004a005c3dc853103b616143a98b4f065e07e41db46f7808e1ef42d085b90dbe1adc03680690eba133c23980c709851bb602387bb0f7a16842dc86d70cae191476587968dd7011c3de864508aa2cac31846e7865e096236dc1d90eb50eee19783ba816702cc03b46cf83ce087a359c06d00d601a41ac8fca8323))) (q (ReplayFast.packedGroup 6 0x11561d383a914d110d603785aa87cf03bc03743c187be34ea073c0e704c10c960d38d1486332d6c26d42a78aaa21b2077c3250b360a9c07784ef0bae1722077c0ef054e0c6435884d081df0a9c30582a706320f042ea80ef054a113c223818d1f5a329a1e0c4d1064a175431387c086a3192466f431f94f60e94535430d874e0ea453242a787820c6418f832506a21e2c2d982b9098a0a9c102830c86a30c9418c83c10556175c1bf859b04e60c941e083190bae0ddc3ac8350878313441e084f118b90f3605e81b487830aac2ea84d10782002424c8454878b0f8467143c1864a175418c837f05d20d441bb436b8af608ea195c02f077109d613a8b98863f133c266832503ed0bd6278841e84eb35b41f08d7084e7149477f423d9aa6303c11e8d6284db09b413a82731b1d0ba606081b485c700dc01a800085b70f341bb41918bae064216ac4d305aa36e45dc41bf837e16c466442d78aaa271a16acc3d07ba2eca15ec0cb06a10a9e16a82d700ae37aa098c05907de00bc09842478926165a09cc47502720e3c26f41f1877601b413c8c5483cf168c5a14173848e0d6a0adc08f0116223c12e415981b201da0a1c5110c3605c209cc475174e093a064c555104501ce2288685173d01be03780731352273c23889a080e7178c037c0c900de1c8c153406f844e0324037815900e6056c09c81e7001a16943918a8711b621d408c85b88273056c0f3807302b201bc00682a3205e16940648173028604e416d81130e4616e446d41738b4a03240ac85b50dc219e43958b2680e70564037800d0546169406485b50dc219e436b866502b6079c1dd87b700e5056e037800d0b4a03242da86d70cae05343b281d903e105662d280c90b6a1b5c354884702b222b4519815b1446046424783a91425056e037800d0546032442385a50b6a1b5c32b8159115a1c040a681e704c2024c31a8755145e12fc27b82e902e50566064806f14660a8c0068a3902b2079c1dd879c82b305340f882b303b20bd2064c53302b6079c2aa815900de003406482a3057a0b8c6e586e10cf216942dc872b023221ba171c8cf0b9e235215ec3bb0aae29cc2e78a6c82b303242d28555108a16d436e86d50dbe1ad46e78625057a28c418f88ab023228dc2b18435200a0b8c0ac431f83ce0a8c24042bd8b4a16d436b8657108a2d9c4aa41f18636050a064c0c903e2155439689f483e31bcc064c1f1057a032422c42bd8192089a12dc55713d903262aa80c90b4a16d437086790dae19940f3832b0f6e1c8c50240c98aaa1d542d285b5019222ac3d786df0d6e1b5c31a81e7065628b4508845314320a8c0a182610272024c31182da81931ebc0f382bd019204e43cc41f18a66056e03785a50b6a1b5c32b831b02b615540f8872d128d07c6006876503b2050a0adc06f001a16942da86d70cae0c6c0a181d90aaa1d144aa41438546151a039ca010ab627ba037c4cd02b601bc2c0873e80df01cc18f806f028615545188a290a6a2abc2b18a3680df12ac18d8479078214d42d7815b09e60c7c2da86e10cf21b5432f86dd0d6a1a4436b865709520f142a581f10aaa0dac3b2825b03b20e841f3806f1676087a1b5c82306d6251a254c555095112ae0ad832d0a9112a62ac8918878311e42d78555078111e62d7831f0b6a11e436a865f10d62a2c1b58a0082870c7c2da86d50d5e197c4238b85145628e41e28143095212ac2bf8aaf0b9628f22d7c15b0b030cbc2cc8ba5099d15260fb84ce8a8f09641308dc30f61096e36b86570daa2d3c2d7415b82b61cfc0ad825b0a6729bc22cc5550e5a0b762ac88f684b7056c113872d11f21574500415b899e1d74151831f01e2056c12d82dd08b2155c2998555106514ce2e9831f188a310c4cf89971336160423287cb0a8d11662e98939127624dc299855b0a8e1d8449942dd8aaa225212dc14d112e20d462289a082b703c43ae831b05460c7c2da86d50cbe0b7422c815b03b2155432e8947130225541b5882282b7056c2ca8555107e1cb4422415b8b6a155c15186df0c4a1b7435a87190a6a15240f8821f00de3c6412d82210bda33bc40e874d05c6056a2a4c5d30a9615241e285611d8e25b238cc9570e5a252222cc5551006231c455836b11450b762e985b50daa197c36e86b50dae195c0a687530a361c643a882dd078a156c42c84590ec311943e5475d899e1d5619581f68ea72344435870102991d4646b811710e11c664648613822e219a012c32f004911ae2e9846a88bb036c22e45d988ca37a223bc4770bb116c61338ca28b2b169438c40078346001a285c5c119e111e62dd86d50cbe1574480881711de246c1b588f887ef142c39d433f969621fa16ec117119222b41b588a4859f20cc08b88948143028430942a7939e28f43968a0a8273165416782a6820304041fb8139067d0b662ca847908ee079416c42bd865a0b7215dc74d146d0a9e2ec82bb054e073415e41438286325c2d8471d8b8209622e7c5630b9d16e62dc871d0dae0a3c31a880b04c11d3e08985848e97099c3d2465d8e8a197437087478b7216942d089c28e8b3b0c3b2899c8bc715542f147399932078e00e81e318c111a619384690f910c7e2d0873880fb01f44fe41ab8182030c0d58351063d1cfe39f88ed0aaa23ba39fc55913891ce62d185a513811c9e23482588e4b) (q (ReplayFast.packedGroup 6 0x71c52644bf8592160c59b41c794a627840e3847114a1071e4f082b514a6293c5078a5101e216dc3ca855d0dae076448283170cca0c9c0f581c70f9112ae0148962817b006405e41d1911a237445381d1115d124e60f895085c70b8c03b405381be014a235c2671905070e02d81c288c310941fd86e2877b0f741de44538cf6077a21fc6150d06128c219882d0289107e1ed819c8657006c195440981823d8a0b3c16707ad0dfe6128b3507c230a21b5c05f00ca2ed218cc4e90631092636285bf049102ae05584cf08120d1c18b82ab0bae0dfc2e3849306d51026055835f099e175c2918cdb0b910fce6b684331ae502ae26684cf09d60c5c09f80aa856f37b405b82b687cf0c9c1b383898e4a1c9a1b5c0cd08c60dac1c4439783de122c59e431388c2108217ac4610de2106a000c0010c42090c63a42af98a61e9a0b3c167072d04064408117103102ae01480ab0201008e0118e1102a10a860b38476821f13cc0948699194102ae2eb8ba1054200a408780cd055e07fc1ba8307173a0c4c7cc802d00360bd405581ef0a3e1b6c6f4410f8a0e0fcc08743c791ea0c6219fc4e5067d0d3623080cd0de2182219fc47506310cee02b81ee864b023c1a6431f805a0afc0fe8bba860b0964766821e8567002c03741ab9db615b2005c0290566002c0d583290d650af615e8325195d0af60cf81a319d1027e06d80d71771002e26882b3035606bc25784650e360aac3ef800b0af6027c18241ab835609443e041ab89a21f0415982a5001630ac194815b03560af410a82a5001618c43e442b380de00a42aa831f029a236c4e782b3169a310c43a431f8aaa00a40a6833b063e389436b86650cae0cfc394875b03b21f241108ca504a227da19fc5fd04a226f219dc897063e053471286d70cca1d6c0ec87c904423294452431f8052389436b86570aaa05342ae833e85cf015c79f812e855332a4245428780520a1c098896f02620a1c45c89ed0e16215a098c131050e155c1548471140104c60148131050e25544558845022e1a9c4ea4287850e156c08642878ab604c471286e10cf2155450d81e3979627ba0eac11d059a14f4246419191aa27242d282b3188621ba098c1310552078c12881910262243445c802912de389436b88110c6a045c0ea81768323064412881e2832306440988e250abe1b7c48e86b708a6241a098c2e7050e0c7c2ad819111760a7c193885b0b2a26dc3498259062e04c218fc43f050f0b9c0f1855d04a2167c14342e783c600a4128841e83c713440c8c33b0f1606440f184c5078e0c7c17388110cfa311420443c787ce0cec0f184c503220b9c2ae82878ab620443cd887883c70cec0c883170f1604cc0f1873b076632241e3828683c70cec0c8878b078e0f9a0c8c2ab062e175c3e48327174206440f18f24878f1ffc2be83c687cf0cec18b878b11d2107c34983e70f91107e2ae855b11bd0cee3e087c908d615844e585b506760ccc255433b8dae199432b82210052374c19d841f0aaa3d3c50544ab864e0aac3c281b10e7111ae19382ab0cea11ac0f185d70a522f4209cc4e5027112a62e3850a892b00a479a4469854a11a220fc02911d10cee43788d513161c044e44131889e111c6fe80df0c61040623a810102620cea1f3c4470506113c22385e90666118c3c98dd2863f238c2af896e861b0c3418f439b811a024426e437186521fe21b2c68506c90cee0808584862b0ba46fe8e8909010c4e183816b18260542080c16702010c262e9837085eb138c26d42ed813a1c3a16cceef04fd0b5e0a8831084ff37dc7c241e5818e093a0e1c055182900a601482d7038616aa05ec0bd1bd904c61898c1d09b104b64248aa4824b2a347168a8080e332a4777853a805300a40e183e680bb188462d402987ce0ae418a87c1026209fc02e8029005614ec2a0405d8d6213c42d982b90b360b64096812500ba159c03881e5075e1da420f41e5806607940fe84a880bb0b64092812d09e21ac42d982b901de017401883af05ea108464f80ab040a2f04184405d8b660ae4077803300ba07f42e0833b06110b6623b82d884ff0f9c09887c1062a13442d982b901de174c232827f1ef611f43308205061109fe2a784ed08ca0ae42cd827f05da0e6a13fc5b30572166c16c876904fd0b662cd8fc50c8e0792098c7c107ce0c5426686b1099e0b640968131092a176216cc4f107ce0c543588465055a18242e980ef1f8a0b64102847d081a1404343856b060e0a4447a89f9121d079e5518a9f03ce2a3a17ac59b025a049417a44a98aee087a156c2ad0925125605580e109250a361468f68887f21ec21f448f8b823bea1cdc6070a761cf217ac5c705ea14ec0198597092a30e217ac3af07360bd40388fa4886b168c2d08a88862b03bc18a806e85cb11943fa42d781de01bc43b848f05ae12a411088e112550b5e24780ef00de21dc172843511c2088403783570ce6199465282d6886b03bc21a42e581de01bc172448f81de123a254ca0d13a2198c6e24493975e11aa169c2d30fca0f8c367448f80de143a178c2f102ae2cb216bc2d7139912062b5857885b330e416c4131893604c216cc2d909390c4e3f9831288f32de469983df1a610f065bd83c11a710d3e065834e88b3281c50644558aaa2a9a1e3c3c70ab6157448543a588aa2a041d283a914e1) (ReplayFast.packedGroup 6 0x35c405880411ae2126c6b580c5090a001c067884d0dca2e6401d8c4b0bde17c430a863900420eb46b68011070a35bc1e98cb110a6127c25d8d7309f6051c66640c5819e0f8c3728b988163126c2008d6a8083033c02080b1175615a2058c041019e10e423640418082033c6918c0d0c4d010627885c10081001e69180cf000e35c429481b51a46001c6b88af90162061c0c48f468163348c0038d710a522be47438329036602c462f8e88816302c45cc8c6702ae33340038d71018a10f421c8b8b02ab02ac0aa41b39a46001c6b881a18a520132058c0071ae2026669180cf1e36159c294860d009b07cc268404195f23d1a004cd23019e1832003c0070012348c06787d4800f01342868009008235b42138007089a348c0678af902fe2e6413a80d9013238fc0588adf18ce0fe400d805502ae115c6b58ccd0d460e0c0a88e93093e0f2204ccaf9019e348c004809882ff0264738404d8012348c06781b4801301046b68427000e113469180cf030a05ec0c68c671a1601345cc827502ae00dc6668009037602540d18d7302cb3b8c25b810b078d02565cc808515f20da41b68d691aca09a46904009800e348c0c5818d0011013678c80068083001c78c8007089a348c0678af9173201040268c670452061471f8095081e026209fc051030a05fc0778e02812b08a43648418809b2e640208d6b07c603640ab8ccd0976054401783d316a635bc6ba83fb03be1a847754041807e319c0ab8041199900fe1c683ee800f00fc6b5804d000e333469180cf15f202dc5cc815718ce02540d98f8d07b502560678d23007e35ac0268007012a333405b8b9902ae319c7fd849b02ca04fc1a24165809a348c1b98007199a2be4067803f1ad6025405b8b9902ae319c7fd8379036902561838e5f1a45002657c8f30800f013401f8d6b181e03542268d230012314c0aa815111ea319c16f802d004e342c01e841502de001c6b6806501fe09d40e384cf0a3a35cc0d181a1060635a404a81648343397c5c940ff9d72348a003c00918a6319c60788f51a1605bc0a880f3007e35ac7a883d31ae6001c6b740098976303c6918009009a053c013841501aa35b40328d231cb6319c01e8f9b1a1605bc0a780f3005a03fc6b481a10bba358c04ac279012903fe0a7802706ce0d3c2934009981e00fc6b5804d01fe00240b68c67007a127c06a8083089a348c06780b71732017c25d84b1096e35b413a8d7307e630dc6b78091071e08240c18d6906f606a4137805b0d7a08f47f8418385c213140c183f9076508260b68c0f18ce00f42d98d2315f209e40e98e5d1ad206a404a400998ce348c0678af91e0206cc26280090406084417b828683572e6401a8059093e11341c88393071e0e342a28d6f1ada09d43a18e0281ff00fc6b5802901fe1372026c03f1ad6348c75c804c81bf03544448096809b00fc6b5821f00b62e640268029181e348c06782f318ce055c66680411ada109c0c183f907fa037c1db4183806a343c2f88e8d01aa025c2f2816d0a1a06d2020c38d0081013622680cf016e2e6413a821f071a082424d8c6702ae3334020c4bb07ad00fe60780d5019e100c02083dd07c635b45cc82171bda086c6a9801f1aca090c01f87830c0635d4329826b05290106607840300820e84226804d047206ac0c180911ade106c1c283ad0052121401380190ee204d408d8c6683072e6420180d51a4610547f68182835701345cc8c0f0d0206aa11cc04d173235946078549080617fc35183e5007e180411a82391aa635d41428d62809b303c2a3801f009a10ac6a944c982a23332215c4030082035410d8d65007e17fc3028e930cfe1a943008d750f0635b421380210bd6115c242849f0a1a132220ac42b085235d434d8d72849b033c05b8d6b11ea127c20a8217043635b478c8d531aca303c121863e845b09e4126822c868b00a409941659ac609bc0b24095810608b464c82351aea025413b8e98863b0f4c6b741ab8bf215b20b2c31d010a05941a2862f09f9037e1c78d6e819f14d406f8c0f0a6635c42888d6d084e2e6406783f90356037c60785331ae20ff46b784030fe635aa288cfe5035714cc6b880c3018235cc2148d2301ca17a45cc8c0f0356033e28885331ae2033c7f6856c835706ac6b680c1018614cc6b88d230bd2303c1fc83fd0f1a35ba0d5c0c1018635cc69185e9181e157c6b7854b0182030c69185e9181e03ac6b2853d0182030c69185e9181e03945cc851103560f922afc5331ae2348c0758d650182030c2f48c0f01ca2e64214838707fa157c33785fb0cf60faa2afc0c10a79152e2998d7101860fe42018b551ad515262f9856c81bf037c691453d846a090c11c8d531f66358a288c53d018614442998d7107c614d45cc45479bde348a29ec53304ea14d60728d228a6703b46914525896e3332288cde51ad50dde73383768a1f066c110872082231bf4148866b1ed204421bdc6451ce90d561bd81131d96195432b86c70ce60d547a7437b89ea02a4197837b0335142e19b80a9179619cc32b86651d961c543474507862e3f6222ac4551539140639d82b3040513be014814c89db10f406644dd89362f32178c4910771017617880018002017226cc01d1919021e0438f6489a700cc3228b82897f302c2f344ab8cae1aa425f41d58d52195c0ea41c78956)))) (q (q (ReplayFast.packedGroup 6 0x8b460740818042319c07a8d23001e35bc0448007019e2be4079841308223d1c0498c0f01a239dc5b181a51a1635a40be8369037100fe03d8b99002233346b68d23093e128c6b9851d007e300c13a403f8042319c01b800f1ade35b42168007007e35c406c8fee807f35b40078d6f000e00fc20985f5181e1a5c2f9857080f700846338b99006e00440078d6f1ada001c38885f50d2e17cc03d403f9a46033c07940118042319c66680f5001e35bc6b6842d1a46001c04a8d71007e35ac1ff8c0f01022e6438880111ae6147c06a849f180503560228f5901671a243468df90bf202cc5f840818102348a01fcccd012a35c41fc8d6d1a46037c607803f01a903ce28f8baa807f03440108c6701ea003c6b7842d1a46022400380cf0a522eac01f8d73034e024c73b40df999a02546b88d2315f215440c6818b1e8d02561fc800f1ade348c1fe83fb181e35ac02a8513032a05b40c68d0b012a036406aceb9173102560cf844d0042319c0078d6f1ada10b40328d230112001c75c8b9904ea00dc03b809502c217ba05ccf49015a0fa45d240938aee15bc10440878aee359201dc4bb0495003e691803b181e003c21c840b07e1003e6b880b901f2001c0078d6b01262e6462585f90d4a17cc06c805f017200ec60780d5199a054447a801b1a16021404381a31ae6110c80c4087884e003c6b58091019e3a5413180cd088a35d4043826b1ac60ef46b283f9200d035621380b9018a001c0078d6b01262e6462585ef0c2a17cc06c805f019e05146b984d70296342c1318085033e3a52062c02118ce03cc07a84c88173003c6b58007017217bc6258093173102e624f800f1ad61a0c30a85eb1ada12cc0588d72812700ec020cf19181d00ee0078d6b0042037c24f803b008235b40498d71007a035420185eb084e0f740b68e930d460d046f84093887214a412a83f08083037c2598d73012603540208d708127033c06f84bb199a12cc6b98441093e0084633811f02da05bc3068d0b1ae210a4057403b81be127c04980830042319c00380cf1732034401d816f1a1602e42208395096612ec3358d73199a098c07a81a71cee10dc3c18d7481732e6424f800f1ad6008463380071ada1c4417185ef0d0618547ac80b907e62fc4292403b973203440108c67001e35ac0228007007a14a408f87110076031208fc03d01be0084633800f1ad6011428b84b307f235cc04b8f9d0161037e0108c6701be342c0b780ff807a14a426740df81060084633800711ea333407a84d71ae6069c06f86b904c60f4c6b683f3094639dc06880d31732086c6b240df91ea333426b8d730042319c07a800f1ad6001c6b880df01f30f4c6b640df87ba109c008c1450946187c3468f58801f0084633800709aa303c00783d31ada00446b8803d01aa05bc6918d0b1d722e6413a82e30bde23d4666843f01f1010627b80411a461ae428b840b181e034c6b2829d1d0d01061ca804080b3332c03b403d9ae20084633803d019e016407f811f1ada037c05b8d6a81bf109c06f411f81aa0084633803d000e12cc25d8d73199a02c407a86171d1a394c29b8097023e35ac1fc8485009e3d1207fc0591ae203540108c67007a051c6b683d31ade0ff404b85fb0cf603fc1e98d6f1ae2077c6b541479ae20084633803d084e051c6b580df88060f7406f414781fe01666b8802118ce00f40038b9900b2101406240599ae2001c5cc85211ad6035413a8059071635bc6b98ff30bfe18645c080b18042319c003849f0976335c666400f80b2003c6b880118872101c1f88d22801f003c07f8b98801f348c24f8d6d01620354003802118ce00f403b84270bde1a0c1e48011028e333425b8d7300ca020c04880cf02f21114066800f04c6004c6b441799ada109c003802118ce00f406a80770bde01940418d7502f235a413b801282f3001c0108c67007a035403b85f90d4a17cc06781831aca11742c484fb10a5051e00385ad1bf2140c0a28d0b01f3135c6b940b1889a033c05b827480b332c46b980590f1a0f4c24f8441080e10346b88c0f01aa10a405784bb199902be041802118ce001c06780f5034e39dc131866a80b332c41c780418882404c1e9403f819e3d245d58c70806b312c7768460804300d4010803f1ad5008601081b3006a033c3728b99008210a42128d73196235ba01ac0cf00421b945cc850d1ada01646b88275084e03640208d6b093600d41fc845701621a8a01ac0411ad6036401a80210a1a001c0678fa1076a303c1c785711ade17e41fe8d4880b3061c0104041806a008428680070082312c77686e2806b2be40108035181e033c0288059006a303c010818f15f207e202cc121015d00d66918213173200d40f98d6b00b205b4010800702f206bc68580f9199a396c62985291ae206ac0a380c507f23f7a0a3c4bb04e903e629480f9033e2e64068805f0106001c6b882290c2a05840a38427084a127c18e8d6c845335c45cc803501a2001c2fd85ef1fe6025c2b88d6f07f209d41c78fdf07a505860cf80070c2a18a435e8e6b02c2098c19e82df069235a2109c1f301fe35aa104cd7504d635920f9c02102da001c06786e5173214840d9cd71030f14a469140c58ae203447b540b19732001c7934041819e0fe42018213181d008601084d08077033c1fc83ff08121b0c6b740218082) (q (ReplayFast.packedGroup 6 0x14409484bb001a0364130813f196615cc169806680af0034151830480a31394321403f807e161408982b9057e0b0401f805100ae0ac403e405789e230e402b85e1006604bc1ca8b9080fb1ddc2dd86d70cae0b243ba4051810201f418b8219043a08541778c5709ee16cc2398081007e131402882b9056200342cc825918aa10243a780de810300fc16082bf0b2613c461c805700660fd41cf407d807e131416082bf0572164c2d9800d08e61664151807d1e320c1478c800d02b607a41cf80410812022203ec2a3182a097410b8c550812010616a8066807f0ae417982b90582010404582a3098a020415f80331e320ebc34280510b260ac42d9800d09ca0bac06280950a1231b404e803f02be13dc06681ff0136085438e82210eee16ec36b86df0cca1adc0518087064601f45a289ec814715542ad822b1f6a27ba02cc45508b21b4c02c409b860e304410f8333006a0b2c0364041857e020415c800d0936305402084770c8a2e3c81740418b32003424b80510936067415f82c1057205ac60a85c903b20ac42ea82a304ba0884020821513f1020615f800d0385014615f80d500ae131400681c303ea014404d80a301020ba42c5846880af003423980a7039a015c60a40d5801a166406a8fd701c2035465981b681c3003406a8627062e32cc174858b07ce2e8206ac4c5001a0354322902f06e6038206ac5d5001a06dc073818501a9039e2df81b7001a11dc0cb819501ab06ec1ed80c101a903862fb827a81bf0b4c06f8a1513ce259c5988a6281bf16ec71882c912d2124c37440d99e32039c6f6404183a216ec02086d70ab6195c163888681ab162c12e40d187720154130406380c631fa064c3270b8232cc0db80c90a521bf41298291090103262e08cb3064e0a4437e81b70192147412740cf84320b52064c66b0dfe03ac30e40c588ea161426a84de817300a418d40b3891a044c01281d919a101b6036883e8163168c2da86df0d6e3f22057c39105e1026619782ec807300e4741409786521e9a04ac39b06c9024e2e982e4811b045c0b84087810e278a044c0e30d85021e0448a5b14b21c1404388b5022e213a043ca5b14b2167c07885b70dae19943ca81d9011a284414c85d50f9208847a78333010d023652d8a590b3e16dc37086790dae19943ca81d9066e1c1c76a84bf04420a3c3738906811300a44b24087862e2e82040c04d036d01ee0558a3480ef0fe4098406d8aaa2102032c55d0aaa205a02cc14d0ac62642024c2d50dd5010645d8885113e1c1c454403f91ea0c3c7c9403d81c2305a01dc467167100de2cc81f8806b03240a6402796562a0a010c4f5065e02a4287806c802b00c400f81ee80230cdc6e9400f865a049a004c873150a046446c400780222e64004800f1ade02240108c67000e00546b58027093e00d46b9842f006e0f8c6b884bb199a03d40d380930aee39dc06b8d64806f00d46b980270042319c0088b99006e002400384c1016100d601384b30011009e00483d9002a35ac0088b990012003c6b78007087635c462584530bdd00560048015093e2e0200ac02118ce00445cc80370012001c00a8d7101b2009c1c58d731cae02c2013cb810011005600480cf002a061c7a4401580120fe400a803b1999005657c80cf00120054607843b001e35bc05d8d75086200445cc8d23004e35cc28f8080804f00445cc80d10042319c01b8007034e02bc5f88d0b0c2e05bc65f40158826015405c40118132348c007802118ce001c0678eb91e32303c37b841b005200f4410816f023a342c42a847502ba0ada004cd230042002401380111e360682008c027001205b469180110042319c0678af9173200dc00a87110a523a1c2b78c0d06a635d401a8f4b181e00fc1fc8411012e05940cd83690bf635cc7cd8d690cd20b7c1a1403f9a4600240138b99002a1c447438573026e0eca01ac0d7010d00560108c67006e00540078d6f1ada001c6674027802a35b40078d6f0042319c0038d71004e14b434685f9006a2e6401b8158806b00240b6803d0081009e0048d2302da00f4607818b031a05ec13a863d1bdd002600a8d6d1a46003c6b7802118ce001c0048d71004e37c45cc8275006e036402c4027801235c46918011001e008463380cf15f214340138035181e00f40b7824d1a1500d6024817f082e19b2013c0091ae2003c6b78d6d085a2e6413a8d23001e35bc0108c67000e00dc06c803500ee35ac2fc86a508ae0fe41fe8513181d005600a849f1a46004401080cf02a2009c085810902aa044200ac49f1a4600440108c67000e05b400a8b99006e054406288f50216342c18c851d0a5235cc6b88275034603642ce4015893e004406788bd02a100466b68d23019e333400a8011093e128c6b98f2302da3c6469180ff181d0046008800f1ade35b401f86170d2a17d201fc00f1ade35b46668011070e10b400a802118ce03d40328089000e05240a2850319760b7c6b98d0b1ad2085c6a98043007e0fb434b85df03823eb46b1403f819e02342bd800f1f5a1c3200acccd1ada003c6b7802118ce001c5cc8037007e0054059852c802b00fc03d802118ce2e6401b8011199a03d40078d6f1ada0e1c21680651a46022400382750a5215bc6ba80811ae6069c0a280150c2e187c0de86950d1a0fb41e8870d0aca39dc06b80d11aca) (ReplayFast.packedGroup 6 0x1260028610807f00142ef4011805208ac033803f03b600a439883cb00220c5c00040118df615542b089e50022284a01fc029007e1b5c2dd403f8cae08ac2aa8ec313c900c6267803d09a100ae257857b1d8d008608d84aa803b3dd40748d4480370a9c439401982260082002c005003238dc3f140198dae1994014801b0cca155400c401b87861de200cc14d077e1e8200ac6711da900163f585550fed0006000801b003a001400a8c2b09a20ca40f58c2b05561754279803f099e189c37682a90df2015a00ac0050002006c0188019099e0f3400e82ab0baa00542f08314802b007400a864702d60ba423985b31bfa125c0da85e901da04e40e68477083a0da41bd811509a500660188001003600740028015098a13ac29480ab02ce1cdc00c802b0a9e0edc02440318002006c00e8005002a0aac1fb8c7d00962d2406b805f09a20b7c1a985230a5214742668737191e324424f864702d631040188c35097631ac034404b9692035c02f84d105be0d4c29185290a3a133439b8c8f1922127c323816b18820714018c0850852069c3b985db0c32324c3078dd718ed00562cc85c515aa095c0f58c2b0666080c14088610d9a0cd2002c0010036007402580050b32140456a4005809603c425380010036007415585d506a600140d8801500a2148c294851d013e1cdc0a08c01085200c4262816705aa03ec1bf8083009a098c14b86530eda0f145af404d85560d3465482a9197900c6280870318d60ecc6f284491d8d00560aa814f1c2204245db40058096006c1748dfd00020074155835309a2133c239804d0b8e0c9c1af849d045e02fc6f2836b002a087c100802d006206f40028ca9039e05ac1a8805d07f212d415e8d4d1802014413482930c9e193474f8e8d009e2e8c1128b6c809f035c1f2900f184d00566fe8473093a3794174822f040a00541cb85cd000e00b40de81c9095a05ac5db82bd1a9a154c2b5835104da013c028cc7d19b2055c5d4404f86d6013c06980d71669013e14b86510c9a190435e81070905013603a81ea8097000400d801d05561754615832909a20134313803f19520aa416d401d803a012c1af804f1856062412b83690095013e15585d509b204cc16d8f250c4e014c19d404b855617540f584470652136419d821f0402032c14482e9091e3b1c1f8401d85561754025801d03d6111c1be8379095238fc26c82fd0676087c0ff804f015611fc26284dd06260c52027c0190615012e2cc81331856134200ec35f05560da42ea818904e604cc2bc8baf0491006e00082ab0baa192c7288fd906ea0ca400d84d909520bf419d821f041e0c0417c82468037304400d82ff05f60c0c10f8023002a12c413f401b829e00b400d877f0671000615582171e321a4c025801d1ca20dd419483331c92013c143805100b234ac4fc8001179e057c47d81010ccd013e02780599c7a1b92027c04f1c7a02da027cf19009d007678c80e51d4a02dc00e804f8bb21d7a00ec2171e321a4c0728ded003a08c405b8ea5009603c4155804f050e014400088e71222248c08083a7191100063848001022e2ef2028c8d91102088c453404f9d4a01f2025c20d042e0aac02c801d0036007c027804b00fe14ec03880cb00a21114225807f003602f405584e10d1605aa03ecc2b00990146155805103d60dd46068463047501460658f19017a0aac17a869300fa394404b8587050e014203ec0bd055602ac78c82df000e175403e82fb176e2b3c57f8df515e901f62d980cb017a0d642bc8de309da130a038c2171e321a4c1558059003a08c403f80bd041a01c403e8347019901f6146830680e30aac02c804f003e006c78c820d0baa15bc13e87ab0d0e07ac1ba830706523e5a02cc0bd1bc237b406180e506ea1a1c05a405193f229d2006c05109e6003402c819b015211cc09c8ca080b300f402c803f0695016601f849b098a0034279805108e6043c02c812b022600f42cc80b900de21dc6cf8bb100e20f8c1ef8da31b4202647a4843b097212cc1e78d4d172101c650a8a63136619644b340599d4a37b406e819880a30a8c0288181001a0984020825d04a200f405c81d91fc204ac0af806f0442326443b80591b490146128803d1f3601c401e806f09e61314006887700a202a4569841f183218ec3974051807a0d2c05c8473194205b411a83b700a2013c6108351032501c603784770eed014e1528389089d01067708260807f1754659403d807a08542cc84730b6600fc01e82d9008a15046fb839d172213cc13f8399001a085c7a38040808b00f401f85b308e61664029854104fe0b641cc84c500e200a417e8217036e08d41028211000e0f0469c8b7b189a34bc022874a80e3085401e405381de00f401f85b308e616642a082d905fa00f40068473093a17842df8507062e0a7c029837680a304f4650403d801a00fc02882a304b209842d984730b3215040e9853b003e3bbc23b8ca1093a02b42df80e30079015e2d9859900e21502028c03f0b6611cc2cc854100ae01440e7853a80a301442d9803f062215046378057001a11cc2cc84990b920d7429d81d300f9015e01f854100a200342d98599006212642e4805718de0c441ae8f2500fb3b6438e40578b32126400685c91d9a0a8c38e40518936014402b84510aee0eea02bc00d00a204a406c80570432))) (q (q (ReplayFast.packedGroup 6 0x1b8433c86d70c6a1d34265835a803b108473882d4802b06bc2eb8507005e007c3bb400f807e0074007804700cd003e5018067056a00fc51a8a97003616ac00788d3022e0b2400a865b04a229c431b86ab0d6e2a040bb8c330806145200ec01d1469010e1938050807f0d4c0968a03001e234c033836f10d9003e2d5803f003a28d4552805f001d00fe5528a8d140616a400e8a35066e00fc03585d0807f00a44c482b5003a28d419b85a909d205b43f384f709fe015432b866505920b1c5cd832101ee010c0e0815f02c6136c316846f007e1b4429c8aa080ab007451a83370ce60d5a028c5d50091011e023886d11a6045c3f68aa514063b2c32a86570e2e19cc4e38bcb098a01ea023c86d11a6045c5408aa509c6280c76587d10caa196c32b8a8d0d8e18dc3398c131796057c51a8fb502ea01441208922802b0ad408b82c90cb61adc3558637152e02340af8015018e404200aca9703ca0492007c777140600542d986cb152e02a41aa89890572003c023844d08f6015409180730396018a00ac9c7140600a43658353020613a423d84f709b600543bb406b9df21bba00ac98902be280c51a801506aa3ab4122892280d304743334015802a18ca033c0291311014e5c3809480333b0c76581d90031000e00180528047000c011406580060c22031c00303e10186001864680bf000c090405d80061aea02ac0030e7901460018736809f000c0e9404d80063d1a025c0031bed012600185c88073000c2cb401f803e01ba010c003167e125200fc0ef003e00e4024800b0756000c00587470dae00844dd85d50a360dc428040498016007c3a386d70cae0124765851b1339012600587470dae007c0058657094a064402486d51c49012602782cf0e2e064201cc01f003a012414381d9001600e414381d90016389436b865700961bd43b282511375012e14381d90eb62252024c3270006139c7de40398eb62722017c0030bae377200fc0ef0016007c29888e2803f03bc005814d00060c9c2ea85571c3225ba00ec003065231ca002c271021a29ca001c0050006007410b821d19b608345878007097600bc2a18b0a803b007400280630b7a019c2bc401d803a166425984cc803b000c00f8cdb003a08fa017c00300c63c6457a8aff000e06fc567401f800a018c2de8578800b001410e80028027099c211400584ae15bc00185c30b7a001458587831fca007c6f7852e800b000c0088b0d07ba2c2475c8ae880070014001859900262b0c008802f15820f7401c8ac6805f00140018599065600bc7718ab0805f16641d9800500c62aec2de802f0826015445f8579158e0ee40388cc300d22ad4562842500c62aec001804903f62ae468b8f110ca6013455f40498006018c2e280a107460962017c0050b320ecc1fc806315762ab40178acb04d6108c6618ab4805f2ab42cc83b307f2018c55d85c30b8a15bc20e838f165e014455a842304ce099455b81dd1571001600280138006166400984b30a32131a009c00300c616f403c8578800b004400184f70b32001400983e307be0e9458d85191c1a0c32009c0110b320ecc0018039005d001600280128073146426840138b321344001851d15d90016008800307c2095c232851d15dd000e2cc8005000601741d940058006004c3eb80490022001403185990b36012c1ef825708c62bb4573806501ae15bc56e8af3034e09ac21b821515ca00e40ab83d50e3e2b4202ec46509a1012e3eb8aea8093000c3eb8af08027000c2cc8f5d15d10016001859909a214a4559400380262af40098cdb00062ac425d8ac3158e001456083dd00210016009800315622b1c564842900e2166426883b3065614341fc8eb708b63c7c55f869f156e06a4002401399b6000c03185bd0af2166402f8cd30092012c00883e107c601841d9832b01760fe402e8b1d1606134475b84290a1a2c44009845a809712ec58d8011164610cc5868063160e334c2cc83df162e0cac78f8eb7029e2bf458982df00961904235821515ed018625d802e80932b8c11f801101760f8c57040138d3e09a400940038006336a017cb15162e0f845604003827608fc7e98075005e000c0d38b231592054c590402f80c62c1c55d81531609000e031813b047e3f4c2de857900ea1e0c1c0801f005e127c008806100062b1c5648ac500e20fec024806984ce01a455b40498852012434e83ea800716642cd83e316462c7c217806b15fa000c0ab813515b501d603185bd0af204ec11f8783003e00bc05d849f162e2b045808b190852069c03a800315f6082c58440758b32166c0ab813515ad01c60318cd301b62aea035c20b161901a61058abc80cf166426884cd0a3208fa032c59909761332031c21b0432170c2cc8abd0aee2c3400883e307c22c2458583b31fa620bc20e405d961a0f84585400f83da003a02cc55509dd00460348059010e00441594059810e01a415980290b761b5c36f86b700d6081c2aa8a5514c2053402c88b703aa292401e8fc9038d0166014814d0b761b5c35486570d8202a402e8a490afa0164389405d94c20acc01e80b1038d016624380b2802300440f04057922e2cac03283aa80a7117c0d68735088a1d042a64051965e0342027c83f133a1c044514005800a018a01cc0050071013600284f8802700140094003800a000a025c0050ae9) (ReplayFast.packedGroup 6 0x50a009c005002a001c274832f0032002c28584ee801f017c00584ef000e001400a8337002e004c403836300d21ab40af8c131c5a0032000c001001d006e000801a80130004004401980021dda00bc00111b100560008a3a80270004542401180022a6a006c0011525002e0008a08800f000455540058002000c19385d50092139c3bb40038b56000600a8003001a0a1c00884f1000a000401482a1004206dc00580170762001c5bd801315b2379467580c301f5004e0018001002a003414384f1000a00a4198804c800f000c0068d1b00ee001473886d9041a30146978013000d005e00a8003001a0a1c00081b700520a8400884f1000a1d7c617801d0ace0f02005c003002a00341438029054213c400b8c2f000600341438017000200840db800b0b761b8433c86df0d6e1b5c0088005043a086423c82d3089a1d7c08985150032091448e401780060054006828700520a8400f83b100460244322820b002a000c0068287003e008426785b30b761b546e784f10c861ccc18884f7066638d400b4023802a000c00682870762008400f84f1099e02bc03085a6804300540018029000a0004250400d800a000c000801500521284006801e8033195c31a8001001600140018029059a221c4aa88e302e605da006c005000600a4173800d0052001424582bf0b9a016c05784cf0b6600e2006c0150eae1f04002c003000a005400f80310df615840018045001610d40068627003203f427b803e8033002c001802911aa28144c58c4510dd005e000800b057500360068015003e000c02284ce801b00542e081f6800700d4001832f01520034397821104bd0036001802b002a005c659800d04661244027400d802a007c01a801707620ebc04786450032000c054832f001a00ac0ff8283062214ac1574003800600d400a8017076203046f6801f03fe00ac27980af00420a6c00c8015098a000c01a8017075e007c0ff83b1004a1914015802306220a2c0494003802a007c01a801707620ebc0128645003200ac2628003091200e400a8035002e0ebc29d40038ba60c7c0498f1d0005009601e8019805a156400580190fb200cc48e4019806a16ec36b86650cae0004014800b006e00944aa801911fd009601b802509ee002c2dd86d51b9e2dbc4928001006a0054006802e806f000400a800b11ee0cbc2fb8033806a02a41978015001a007c00b83b1075e191401582a30776010419f816900b900b60058a950b76009427b8e1e804b00ac00a803508ea13cc00b83b100a6012c031800b004a00d400a84750056005c1d884f300a6012c031824f02be00040058029005a1f3c2ac8227020a2492016c001001616ec37086790dae199432b8029146605344908ec31f6a08dc1ad402b805600d400a801f002e0ebc168858d0b220ec42a7805f03ee174c23282ad1bda00b4049848f0af211f45fe81d700662e1c008851d178d00b600a803503ee002c00f85b30b1e005c1d7801109e6158401684f701fa079a016c4650ba6017c2a784af000602fc0be80cb1a9a1072015c01f0b66133a00bc015006a005c2f08113001a002c02386a70049005e2678015006a007c00884f3007a174c23285d9193a00dc01d80a51e32063c0c583d3002e033c650802b005a07f415f858f05ad00f62a78035802a1f04013c00d00be133a000c01f004e00a418b800100160eaa013c027003d0016014828703b20012013c015007a00a4005802703b200d43cf877b0f2a1fba01ac015007a02aa013c29f064a02aa00ac0150016009c422886f08e220fa013c043006a002c0134043802a00d45958042802b134402b80150052002c02a805110b9015e02b803480ab002c014873b0afa00d2023c0290f9d00d60148047006a01460008317003d011e01482c28087002c4fa84710a0900fe06484ae805f16ec36a8dcf0dae199432b8029001600644c5895506c22602002c00b0f5200143ca825b1401009616e8a008017156c0128555005e002c01f8251143500fe012810d1c4a1b8433c80250aaa078a017c2b3005200fc02185bb0dae07642aa8657029a2cac0174043807e0764012855b0b761b5c32b896b1d8627aa01fc00b004a0a1c1978065006100be761806c804b004402c85bb0dae199432b800b004a1554017801913f6003431589f7075214fa017c02f0aaa009402c82c5056616ec36b8657001622944648ecb007a2182017c55509ce016415985bb0dae1b84005802f007a07540218a86805f01642aa80250b761b5c32b89fb0c263b2a012c555005e01642dd86d70cae002c01287491d9600fa012c02f0b761b5c35480110d7e016432b800b022600947618050804b044c023802f0016076401288da808f00bc2dd86d70d52004435f80590cca195c0058047022615540288019118211c412888ac80a327dc01f8585074214fa023c02f0b761b5c02c865700161d247658555007f18ac452402f8b761b5c35480110d7e139c02c86570dc20fe4005803f0aaa010c0238113005e1d22021c9f706c6010c282404780b215542dd86d70cae0fe40058585074214fc023802f9d96094401789d6808f016401f85bb0aaa1b84005811700da0d8c1288846807f00fc2aa8a0a807f155402c870b10e9002e01f800b0aaa157401483170002205a01fc5bb0dc215542ae822712520d8c47c402f8b76)) (q (ReplayFast.packedGroup 1 0xcdc0018017005205341b7801a8007002401380028013000c0028015001e00440098017000e0064273800b179612f43398677001a18d435b847b0012) (ReplayFast.packedGroup 0 0xc2aa80008007001c00280150016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24633 : (runProg 6 (evenMask 217) (s24633,get4 s24633 0) p24633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h109 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24633 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4737 u76 76) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u115 115),(R (R (R Z5573 u93 93) u114 114) u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u54 Z1936 54),Z6921,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3376⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4935 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z5777 u114 114) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7120,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3641⟩,⟨⟨(R u65 Z418 65),(R Z5243 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z6502,Z1385,Z1385⟩,⟨(R Z2423 u45 45),(R (R Z7297 u16 16) u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R Z3976 u76 76)⟩,⟨⟨Z683,(R Z5384 u114 114),Z683,Z683⟩,⟨Z1659,(R Z6786 u16 16),Z1659,Z1659⟩,⟨(R u57 Z2946 57),Z7615,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4788 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5611 u114 114),Z1023,Z1023⟩,⟨(R Z1976 u118 118),(R Z6992 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3433⟩,⟨⟨Z289,(R Z4969 u93 93),Z289,Z289⟩,⟨(R u84 Z1220 84),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2202,Z7152,Z2202,Z2202⟩,Z3690⟩,⟨⟨Z464,(R (R Z5299 u114 114) u117 117),Z464,Z464⟩,⟨(R (R Z1470 u30 30) u61 61),Z6662,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2491 108),(R Z7406 u16 16),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u7 Z719 7),(R (R Z5427 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R u57 Z3020 57),(R Z7734 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u54 Z1086 54),(R Z5653 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2016 71),(R Z7058 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501⟩,⟨⟨(R u71 Z321 71),(R Z5017 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R Z7197 u16 16),Z2233,Z2233⟩,Z3776⟩,⟨⟨Z500,(R Z5327 u93 93),Z500,Z500⟩,⟨Z1574,(R Z6733 u16 16),Z1574,Z1574⟩,⟨Z2629,(R Z7461 u16 16),Z2629,Z2629⟩,(R Z4102 u115 115)⟩,⟨⟨(R u1 Z817 1),(R Z5476 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z6849,Z1768,Z1768⟩,⟨(R u126 Z3203 126),Z7824,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4864 u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2059 120),Z7090,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3579⟩,⟨⟨(R u71 Z363 71),Z5198,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,Z6202,Z1355,Z1355⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7249 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3864⟩,⟨⟨Z620,(R Z5353 u100 100),Z620,Z620⟩,⟨Z1637,Z6755,Z1637,Z1637⟩,⟨Z2825,Z7567,Z2825,Z2825⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z888 u20 20),(R (R Z5523 u93 93) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1825,(R Z6891 u28 28),Z1825,Z1825⟩,Z3322,(R (R Z4674 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4749 u76 76) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1952,(R Z6939 u16 16),Z1952,Z1952⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4947 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5802 u114 114) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7129 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3647⟩,⟨⟨(R u65 Z427 65),(R (R Z5254 u100 100) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z6538 u28 28),Z1389,Z1389⟩,⟨(R u109 Z2438 109),Z7320,(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R Z3988 u76 76)⟩,⟨⟨Z691,(R (R Z5406 u114 114) u124 124),Z691,Z691⟩,⟨(R u1 Z1674 1),(R Z6792 u16 16),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2952 121),(R Z7645 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4797 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5619 u114 114),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z6996 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3441⟩,⟨⟨Z293,Z4980,Z293,Z293⟩,⟨(R u84 Z1225 84),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2213 u44 44),Z7164,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3708⟩,⟨⟨Z484,(R (R Z5309 u117 117) u127 127),Z484,Z484⟩,⟨(R u126 Z1542 126),Z6715,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2498 108),(R Z7418 u16 16),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5439 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z6829 u28 28),Z1726,Z1726⟩,⟨(R u57 Z3030 57),(R Z7742 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4837 u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1095 54),(R (R Z5668 u100 100) u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2022 71),(R Z7070 u16 16),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3519⟩,⟨⟨(R u71 Z329 71),(R Z5025 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6018,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7208,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3823⟩,⟨⟨Z517,(R (R Z5335 u93 93) u115 115),Z517,Z517⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z6738 u28 28),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2635 u52 52),(R Z7468 u16 16),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4190⟩,⟨⟨(R u65 Z845 65),(R (R Z5498 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6863,Z1787,Z1787⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4883 u76 76) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5715 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2072 120),Z7098,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3606⟩,⟨⟨(R u71 Z367 71),(R Z5208 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R Z6310 u16 16) u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7254 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3880⟩,⟨⟨(R u109 Z632 109),(R (R Z5362 u100 100) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1642,Z6761,Z1642,Z1642⟩,⟨(R Z2849 u56 56),(R Z7588 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4256⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6895,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3337,(R (R Z4686 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4773 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5592 u100 100) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1961,Z6964,Z1961,Z1961⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4953,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5810 u115 115) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2164 108),(R Z7134 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3656⟩,⟨⟨Z436,(R Z5266 u124 124),Z436,Z436⟩,⟨Z1393,Z6574,Z1393,Z1393⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7356 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z696,(R (R Z5417 u124 124) u127 127),Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z6796 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2957 121),(R Z7689 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4801 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5638 u114 114) u115 115),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z7040,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3447⟩,⟨⟨Z297,(R Z4990 u127 127),Z297,Z297⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,⟨(R u108 Z2219 108),Z7181,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3752⟩,⟨⟨(R Z488 u76 76),(R Z5315 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1547 u93 93),Z6719,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2509 57),(R Z7436 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4058⟩,⟨⟨Z804,(R (R Z5450 u100 100) u117 117),Z804,Z804⟩,⟨Z1756,(R Z6839 u28 28),Z1756,Z1756⟩,⟨(R u57 Z3034 57),(R Z7749 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R (R Z5678 u100 100) u124 124),Z1110,Z1110⟩,⟨Z2035,(R Z7075 u16 16),Z2035,Z2035⟩,Z3547⟩,⟨⟨(R u7 Z335 7),(R (R Z5043 u114 114) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1326,(R Z6110 u16 16),Z1326,Z1326⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z7220,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,Z3835⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5340 u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6743,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u54 Z2729 54),(R Z7474 u16 16),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5508 u124 124) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6882,Z1791,Z1791⟩,(R (R Z3234 u61 61) u64 64),(R Z4608 u117 117)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4894 u76 76) u115 115) u117 117),Z156,Z156⟩,⟨(R u7 Z1145 7),(R (R Z5741 u114 114) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z7102,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3614⟩,⟨⟨Z386,(R Z5221 u127 127),Z386,Z386⟩,⟨Z1372,(R Z6338 u16 16),Z1372,Z1372⟩,⟨(R u126 Z2391 126),Z7267,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5369 u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1651,Z6772,Z1651,Z1651⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7592 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4272⟩,⟨⟨Z917,(R (R Z5540 u93 93) u124 124),Z917,Z917⟩,⟨(R Z1897 u45 45),(R Z6902 u16 16),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3352,(R (R Z4695 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4782 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5602 u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1971 u118 118),Z6977,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3425⟩,⟨⟨Z270,(R Z4965 u127 127),Z270,Z270⟩,⟨(R u120 Z1212 120),(R (R Z5842 u114 114) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2175 108),Z7145,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3666⟩,⟨⟨Z453,(R Z5279 u114 114),Z453,Z453⟩,⟨(R u84 Z1431 84),Z6618,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2485 108),Z7372,(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z4010 u76 76)⟩,⟨⟨Z702,(R Z5421 u93 93),Z702,Z702⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7707,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4813 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5643 u115 115) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z7046,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3489⟩,⟨⟨(R u7 Z315 7),(R Z5006 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1265 121),Z5982,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2223 108),(R Z7191 u16 16),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3759⟩,⟨⟨(R Z492 u76 76),(R Z5321 u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1559,Z6724,Z1559,Z1559⟩,⟨(R u57 Z2524 57),(R (R Z7445 u16 16) u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4074 u100 100)⟩,⟨⟨(R Z808 u79 79),Z5466,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6843 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7769,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4855 u76 76) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u56 56),(R Z7081 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3566⟩,⟨⟨(R u7 Z341 7),(R (R Z5052 u117 117) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1338,Z6142,Z1338,Z1338⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7238 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3860⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5348 u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6750,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7526 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4216⟩,⟨⟨Z864,(R (R Z5519 u93 93) u124 124),Z864,Z864⟩,⟨(R (R Z1816 u100 100) u115 115),Z6887,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3317,(R Z4652 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4926,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5752 u124 124) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z7109,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3619⟩,⟨⟨(R u1 Z398 1),(R (R Z5231 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z6410 u28 28),Z1378,Z1378⟩,⟨Z2407,Z7275,Z2407,Z2407⟩,(R Z3927 u100 100)⟩,⟨⟨Z679,(R Z5377 u115 115),Z679,Z679⟩,⟨Z1655,(R Z6782 u16 16),Z1655,Z1655⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7605,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4291 u114 114)⟩,⟨⟨(R Z942 u20 20),(R (R Z5550 u93 93) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,(R Z6907 u28 28),Z1924,Z1924⟩,Z3359,(R (R Z4716 u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4745 u76 76) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,(R Z6934 u16 16),Z1937,Z1937⟩,Z3378⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4937,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5778 u114 114) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7121,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3642⟩,⟨⟨(R u65 Z421 65),(R Z5247 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z6506,Z1386,Z1386⟩,⟨(R Z2425 u45 45),(R Z7299 u16 16),(R Z2425 u45 45),(R Z2425 u45 45)⟩,(R Z3982 u76 76)⟩,⟨⟨Z684,(R Z5386 u117 117),Z684,Z684⟩,⟨(R u1 Z1663 1),(R Z6787 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2947 57),(R Z7633 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4793 u76 76) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5613 u117 117),Z1032,Z1032⟩,⟨Z1977,(R Z6993 u28 28),Z1977,Z1977⟩,Z3434⟩,⟨⟨Z290,(R (R Z4973 u93 93) u114 114),Z290,Z290⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2207,Z7153,Z2207,Z2207⟩,Z3691⟩,⟨⟨Z472,(R (R Z5301 u114 114) u124 124),Z472,Z472⟩,⟨(R (R Z1472 u30 30) u61 61),Z6678,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2493 108),(R (R Z7413 u16 16) u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨(R u7 Z720 7),(R (R Z5429 u93 93) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R Z6819 u28 28),Z1714,Z1714⟩,⟨(R u57 Z3021 57),(R Z7736 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R (R Z5657 u100 100) u114 114),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z7061,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3503⟩,⟨⟨(R u71 Z322 71),(R Z5019 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u93 93),Z6002,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2241,(R Z7199 u16 16),Z2241,Z2241⟩,Z3789⟩,⟨⟨Z503,(R (R Z5328 u93 93) u100 100),Z503,Z503⟩,⟨Z1578,Z6734,Z1578,Z1578⟩,⟨Z2632,(R Z7463 u16 16),Z2632,Z2632⟩,(R Z4106 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5494 u114 114) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6853,Z1771,Z1771⟩,(R u126 Z3205 126),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4866 u76 76) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1129,Z1129⟩,⟨(R u120 Z2064 120),Z7095,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3589⟩,⟨⟨(R u71 Z364 71),(R Z5202 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z6214,Z1358,Z1358⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7250 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3866⟩,⟨⟨(R Z621 u45 45),(R Z5354 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1638,Z6756,Z1638,Z1638⟩,⟨Z2836,(R Z7568 u28 28),Z2836,Z2836⟩,(R Z4246 u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,Z6892,Z1831,Z1831⟩,Z3323,(R (R Z4675 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4750 u76 76) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1954,(R Z6941 u16 16),Z1954,Z1954⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4948 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5803 u114 114) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7130 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3649⟩,⟨⟨(R u65 Z428 65),Z5258,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z6542 u28 28),Z1390,Z1390⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7322 u28 28),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,(R Z3990 u76 76)⟩,⟨⟨Z692,(R (R Z5407 u114 114) u127 127),Z692,Z692⟩,⟨(R u1 Z1675 1),Z6793,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2953 121),(R Z7646 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4798 u76 76) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),(R Z5621 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z7011,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3443⟩,⟨⟨Z294,(R Z4985 u114 114),Z294,Z294⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2214 u44 44),(R Z7173 u16 16),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3713⟩,⟨⟨Z485,(R (R Z5312 u124 124) u127 127),Z485,Z485⟩,⟨(R u126 Z1544 126),(R Z6716 u16 16),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2499 108),(R (R Z7424 u16 16) u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z798,(R Z5441 u124 124),Z798,Z798⟩,⟨Z1729,Z6831,Z1729,Z1729⟩,⟨(R u57 Z3031 57),(R Z7743 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4840 u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5671 u100 100) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z7071 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z5036 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6026,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z7210,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3824⟩,⟨⟨Z519,(R (R Z5336 u93 93) u117 117),Z519,Z519⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6740,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R Z7469 u16 16),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4192⟩,⟨⟨(R u65 Z847 65),(R (R Z5502 u115 115) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6864,Z1788,Z1788⟩,Z3231,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5732 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2076 120),Z7099,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3608⟩,⟨⟨(R u71 Z368 71),(R Z5210 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z6318 u16 16),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7256 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3881⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5363,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1644,(R Z6764 u16 16),Z1644,Z1644⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z7589 u28 28),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,(R Z4258 u93 93)⟩,⟨⟨(R u84 Z904 84),(R Z5532 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u45 45),Z6896,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3339,(R (R Z4687 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4774 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1963,Z6971,Z1963,Z1963⟩,Z3413⟩,⟨⟨Z247,Z4959,Z247,Z247⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5812 u117 117) u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u108 Z2166 108),(R Z7136 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3661⟩,⟨⟨Z440,(R Z5267 u127 127),Z440,Z440⟩,⟨Z1421,Z6582,Z1421,Z1421⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7357 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,(R Z3998 u76 76)⟩,⟨⟨Z699,(R Z5418 u93 93),Z699,Z699⟩,⟨(R u65 Z1695 65),Z6799,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2962 121),(R Z7690 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4807 u76 76) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5639 u114 114) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z7041,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3449⟩,⟨⟨(R u7 Z304 7),(R Z4991 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5970 u16 16),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2220 108),(R Z7188 u16 16),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3754⟩,⟨⟨(R Z489 u76 76),Z5316,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7437 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4060⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5452 u100 100) u124 124),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6840 u28 28),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z3060 121),(R Z7751 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R (R Z5679 u100 100) u127 127),Z1113,Z1113⟩,⟨Z2041,(R Z7076 u16 16),Z2041,Z2041⟩,Z3550⟩,⟨⟨(R u7 Z337 7),(R (R Z5045 u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,Z6122,Z1328,Z1328⟩,⟨(R u109 Z2323 109),Z7222,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3854⟩,⟨⟨(R Z543 u76 76),Z5341,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1606,Z6745,Z1606,Z1606⟩,⟨Z2735,(R Z7491 u28 28),Z2735,Z2735⟩,(R Z4206 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5510 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z6884,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4614 u124 124)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4899 u76 76) u117 117) u124 124),Z159,Z159⟩,⟨(R u7 Z1146 7),(R (R Z5742 u114 114) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z7106,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3615⟩,⟨⟨Z387,(R (R Z5223 u93 93) u100 100),Z387,Z387⟩,⟨Z1373,(R Z6346 u16 16),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z7271,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3907⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5371 u124 124),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1652,(R Z6779 u16 16),Z1652,Z1652⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4274⟩,⟨⟨Z932,(R (R Z5541 u93 93) u127 127),Z932,Z932⟩,⟨(R u109 Z1899 109),Z6903,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3353,(R (R Z4702 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4784 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5604 u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1973 u118 118),(R Z6982 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3427⟩,⟨⟨Z285,(R Z4966 u93 93),Z285,Z285⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5848 u117 117) u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2177 108),Z7146,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3668⟩,⟨⟨Z456,(R Z5281 u117 117),Z456,Z456⟩,⟨(R (R Z1443 u76 76) u124 124),Z6634,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u108 Z2486 108),(R (R Z7401 u16 16) u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R Z4012 u76 76)⟩,⟨⟨Z703,(R Z5422 u93 93),Z703,Z703⟩,⟨(R u65 Z1703 65),Z6810,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7713,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1080 54),(R (R Z5648 u117 117) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2010 71),Z7048,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3491⟩,⟨⟨(R u7 Z317 7),(R Z5011 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),Z5986,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2224 108),(R (R Z7192 u16 16) u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3760⟩,⟨⟨Z493,(R Z5322 u115 115),Z493,Z493⟩,⟨Z1560,Z6726,Z1560,Z1560⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R Z7446 u16 16) u28 28),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z4082⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5467 u114 114),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6845 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7798,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4858 u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),Z7083,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3569⟩,⟨⟨(R u7 Z344 7),(R (R Z5053 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1339,Z6150,Z1339,Z1339⟩,⟨(R (R u109 Z2344 109) u125 125),Z7241,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3861⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5350 u124 124),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6751,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7532,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4218⟩,⟨⟨Z882,(R (R Z5520 u93 93) u127 127),Z882,Z882⟩,⟨(R Z1817 u115 115),Z6888,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3318,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4927,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1161 71),(R Z5768 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7110,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3620⟩,⟨⟨(R u1 Z401 1),(R (R Z5233 u93 93) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,Z6418,Z1379,Z1379⟩,⟨Z2411,Z7280,Z2411,Z2411⟩,Z3931⟩,⟨⟨Z680,(R Z5378 u117 117),Z680,Z680⟩,⟨Z1656,(R (R Z6783 u16 16) u28 28),Z1656,Z1656⟩,⟨(R u57 Z2940 57),Z7607,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4292 u114 114)⟩,⟨⟨Z943,(R (R Z5555 u93 93) u117 117),Z943,Z943⟩,⟨Z1925,Z6910,Z1925,Z1925⟩,Z3372,(R (R Z4730 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4746 u76 76) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u54 Z1940 54),(R (R Z6936 u16 16) u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3380⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4941,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5784 u117 117) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z7123,Z2136,Z2136⟩,Z3644⟩,⟨⟨(R u65 Z422 65),(R Z5249 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z6510,Z1387,Z1387⟩,⟨(R u109 Z2428 109),(R Z7300 u16 16),(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R Z3984 u76 76)⟩,⟨⟨Z689,(R Z5397 u114 114),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z6788 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7634,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4794 u76 76) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5615 u124 124),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z6994 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3437⟩,⟨⟨Z291,(R (R Z4975 u93 93) u117 117),Z291,Z291⟩,⟨(R u120 Z1223 120),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2210 u44 44),Z7155,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3696⟩,⟨⟨Z476,(R (R Z5302 u114 114) u127 127),Z476,Z476⟩,⟨(R u126 Z1539 126),Z6713,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2495,(R Z7415 u16 16),Z2495,Z2495⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u7 Z722 7),Z5433,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z6822,Z1723,Z1723⟩,⟨(R u57 Z3022 57),(R Z7740 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4832 u76 76) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u54 Z1089 54),(R (R Z5659 u100 100) u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2019 71),(R Z7068 u16 16),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3505⟩,⟨⟨(R u71 Z326 71),(R Z5020 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u108 Z2269 108),Z7203,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3818⟩,⟨⟨Z514,(R Z5329 u93 93),Z514,Z514⟩,⟨Z1579,Z6735,Z1579,Z1579⟩,⟨Z2633,(R Z7465 u16 16),Z2633,Z2633⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z5495 u114 114) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6858,Z1773,Z1773⟩,(R u126 Z3206 126),(R Z4570 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4867 u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5710,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2070 120),Z7096,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3591⟩,⟨⟨(R u71 Z365 71),(R Z5204 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1360,(R Z6294 u16 16),Z1360,Z1360⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7251 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3868⟩,⟨⟨(R Z623 u45 45),(R (R Z5357 u100 100) u114 114),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1639,Z6757,Z1639,Z1639⟩,⟨Z2838,(R Z7578 u28 28),Z2838,Z2838⟩,(R Z4248 u124 124)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6893,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3326,(R (R Z4680 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4768 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1957,Z6959,Z1957,Z1957⟩,Z3386⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R (R Z5805 u114 114) u124 124),Z1177,Z1177⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7131 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3651⟩,⟨⟨(R u65 Z430 65),(R Z5262 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z6550 u28 28),Z1391,Z1391⟩,⟨Z2454,Z7332,Z2454,Z2454⟩,(R Z3992 u76 76)⟩,⟨⟨Z693,(R (R Z5413 u117 117) u124 124),Z693,Z693⟩,⟨(R u65 Z1689 65),Z6794,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2955 121),(R Z7647 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4799 u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R Z5632 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z7037,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3445⟩,⟨⟨Z295,(R Z4987 u117 117),Z295,Z295⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5954,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2216 108),Z7176,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3715⟩,⟨⟨Z486,(R Z5313 u93 93),Z486,Z486⟩,⟨(R u126 Z1545 126),Z6717,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2500,(R Z7427 u16 16),Z2500,Z2500⟩,Z4054⟩,⟨⟨Z799,(R Z5444 u100 100),Z799,Z799⟩,⟨Z1734,Z6832,Z1734,Z1734⟩,⟨(R u57 Z3032 57),(R Z7747 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4842 u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5674 u100 100) u114 114),Z1105,Z1105⟩,⟨Z2030,(R (R Z7072 u16 16) u28 28),Z2030,Z2030⟩,Z3545⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5041 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6030,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z7217 u28 28),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3830⟩,⟨⟨Z535,(R (R Z5338 u93 93) u124 124),Z535,Z535⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6741,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u54 Z2725 54),(R Z7471 u16 16),(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z4196⟩,⟨⟨(R u65 Z849 65),(R (R Z5504 u117 117) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z6866,Z1789,Z1789⟩,(R (R Z3232 u61 61) u64 64),Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5738 u114 114) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z7100,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3611⟩,⟨⟨(R u71 Z369 71),(R Z5216 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z6322 u16 16),Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z7258,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3885⟩,⟨⟨Z652,Z5364,Z652,Z652⟩,⟨Z1646,(R Z6769 u28 28),Z1646,Z1646⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7590 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4260 u93 93)⟩,⟨⟨Z907,(R (R Z5536 u93 93) u114 114),Z907,Z907⟩,⟨Z1894,Z6898,Z1894,Z1894⟩,Z3341,(R (R Z4688 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4778 u76 76) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5596 u100 100) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1965,(R Z6972 u28 28),Z1965,Z1965⟩,Z3422⟩,⟨⟨Z268,(R Z4960 u114 114),Z268,Z268⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5839 u114 114) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2171,Z7138,Z2171,Z2171⟩,Z3663⟩,⟨⟨Z446,(R Z5271 u114 114),Z446,Z446⟩,⟨(R u84 Z1422 84),Z6602,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7359 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z700,(R (R Z5419 u93 93) u100 100),Z700,Z700⟩,⟨(R u65 Z1698 65),Z6806,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2963 121),(R Z7692 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4809 u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5641 u114 114) u124 124),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z7043 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3452⟩,⟨⟨(R u7 Z306 7),(R (R Z4996 u100 100) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5974,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2221 108),(R Z7189 u16 16),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3756⟩,⟨⟨(R Z490 u76 76),Z5317,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1554,(R Z6721 u28 28),Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7439 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4064⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5453 u100 100) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1760 u100 100),(R Z6841 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7753 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4849 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5689 u100 100) u117 117),Z1116,Z1116⟩,⟨Z2048,(R Z7077 u16 16),Z2048,Z2048⟩,Z3563⟩,⟨⟨(R u7 Z338 7),(R (R Z5046 u114 114) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1336,(R Z6130 u28 28),Z1336,Z1336⟩,⟨(R u109 Z2325 109),Z7227,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3858⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5346 u114 114),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6747,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7494,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4212⟩,⟨⟨(R u65 Z856 65),(R (R Z5515 u93 93) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6885,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5748 u117 117) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7107,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3616⟩,⟨⟨(R u1 Z389 1),(R Z5224 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z6362 u28 28),Z1375,Z1375⟩,⟨(R u126 Z2394 126),Z7272,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3915⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5372 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1653,(R Z6780 u16 16),Z1653,Z1653⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7596 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z4276⟩,⟨⟨(R Z938 u20 20),(R (R Z5545 u93 93) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u109 Z1902 109),Z6905,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3355,(R (R Z4714 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4785 u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5606 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1974 u118 118),Z6983,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3428⟩,⟨⟨Z287,(R (R Z4967 u93 93) u100 100),Z287,Z287⟩,⟨(R u120 Z1217 120),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2187,Z7147,Z2187,Z2187⟩,Z3670⟩,⟨⟨Z459,(R Z5292 u114 114),Z459,Z459⟩,⟨Z1461,Z6642,Z1461,Z1461⟩,⟨(R u108 Z2487 108),(R Z7403 u16 16),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R Z4014 u76 76)⟩,⟨⟨Z704,(R (R Z5425 u93 93) u114 114),Z704,Z704⟩,⟨(R u65 Z1704 65),Z6811,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3018,Z7715,Z3018,Z3018⟩,(R (R Z4399 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4816 u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5649 u117 117) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z7054,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3498⟩,⟨⟨(R u71 Z318 71),(R Z5015 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R Z5990 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2225 108),(R Z7194 u16 16),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3762⟩,⟨⟨Z496,(R Z5323 u117 117),Z496,Z496⟩,⟨Z1564,Z6731,Z1564,Z1564⟩,⟨(R u54 Z2579 54),(R (R Z7448 u16 16) u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4084⟩,⟨⟨Z811,(R Z5469 u117 117),Z811,Z811⟩,⟨Z1765,(R Z6847 u28 28),Z1765,Z1765⟩,⟨(R u126 Z3200 126),Z7800,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4862 u76 76) u114 114),Z88,Z88⟩,⟨(R Z1126 u118 118),(R (R (R Z5698 u100 100) u115 115) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),Z7084,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3570⟩,⟨⟨(R u71 Z361 71),(R (R Z5056 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1340,(R Z6174 u16 16),Z1340,Z1340⟩,⟨(R (R u109 Z2345 109) u125 125),Z7243,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3862⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5351 u127 127),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1633,Z6753,Z1633,Z1633⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7541,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4230 u114 114)⟩,⟨⟨(R Z885 u20 20),(R (R Z5521 u93 93) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,Z3319,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4931 u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5773 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z7118 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3633⟩,⟨⟨(R u1 Z402 1),(R (R Z5234 u93 93) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,Z6430,Z1381,Z1381⟩,⟨Z2418,(R Z7294 u16 16),Z2418,Z2418⟩,Z3939⟩,⟨⟨Z681,(R Z5380 u124 124),Z681,Z681⟩,⟨Z1657,(R Z6784 u16 16),Z1657,Z1657⟩,⟨(R u57 Z2941 57),Z7612,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4294 u115 115)⟩,⟨⟨(R u84 Z945 84),(R (R Z5566 u93 93) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,Z6912,Z1928,Z1928⟩,Z3373,(R (R Z4732 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4747 u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1951,(R Z6938 u16 16),Z1951,Z1951⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z7128 u28 28),Z2145,Z2145⟩,Z3645⟩,⟨⟨(R u65 Z424 65),(R (R Z5252 u100 100) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z6514,Z1388,Z1388⟩,⟨(R u109 Z2429 109),Z7308,(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R Z3986 u76 76)⟩,⟨⟨Z690,(R (R Z5404 u114 114) u117 117),Z690,Z690⟩,⟨(R u1 Z1672 1),(R Z6790 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2949 121),(R Z7644 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4795 u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5616 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z6995 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3439⟩,⟨⟨Z292,(R (R Z4977 u93 93) u124 124),Z292,Z292⟩,⟨(R u120 Z1224 120),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2212 u44 44),Z7158,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3707⟩,⟨⟨Z483,(R (R Z5308 u117 117) u124 124),Z483,Z483⟩,⟨(R u126 Z1541 126),Z6714,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2497 108),(R Z7416 u16 16),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5437 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6824,Z1724,Z1724⟩,⟨(R u57 Z3029 57),(R Z7741 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4834 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1092 54),(R (R Z5666 u100 100) u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2021 71),(R Z7069 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3506⟩,⟨⟨(R u71 Z328 71),(R Z5023 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6010,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z7204,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3821⟩,⟨⟨Z515,(R (R Z5334 u93 93) u114 114),Z515,Z515⟩,⟨Z1584,Z6737,Z1584,Z1584⟩,⟨(R Z2634 u52 52),(R Z7467 u16 16),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5497 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6860,Z1779,Z1779⟩,(R u126 Z3209 126),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4872 u76 76) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5711 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z7097 u28 28),Z2071,Z2071⟩,Z3593⟩,⟨⟨(R u71 Z366 71),(R Z5206 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1361,(R Z6306 u16 16),Z1361,Z1361⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7252 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3875⟩,⟨⟨(R Z625 u45 45),(R (R Z5361 u100 100) u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1640,Z6759,Z1640,Z1640⟩,⟨(R Z2848 u56 56),Z7581,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4254⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6894,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3333,(R (R Z4685 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4772 u76 76) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5589 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1959,(R Z6961 u28 28),Z1959,Z1959⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5806 u114 114) u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7132 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3654⟩,⟨⟨(R u65 Z431 65),(R Z5264 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z6566 u28 28),Z1392,Z1392⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7334,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z695,(R (R Z5414 u117 117) u127 127),Z695,Z695⟩,⟨(R u65 Z1692 65),Z6795,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2956 121),Z7659,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4800 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5634 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z7038 u16 16),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3446⟩,⟨⟨Z296,(R Z4989 u124 124),Z296,Z296⟩,⟨(R u120 Z1228 120),Z5958,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2217 108),(R Z7178 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3716⟩,⟨⟨(R Z487 u76 76),Z5314,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1546 126),Z6718,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2504,(R (R Z7434 u16 16) u28 28),Z2504,Z2504⟩,Z4056⟩,⟨⟨Z800,(R (R Z5448 u100 100) u114 114),Z800,Z800⟩,⟨Z1743,Z6834,Z1743,Z1743⟩,⟨(R u57 Z3033 57),(R Z7748 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5675 u100 100) u115 115),Z1108,Z1108⟩,⟨Z2031,(R Z7074 u16 16),Z2031,Z2031⟩,Z3546⟩,⟨⟨Z334,(R (R Z5042 u114 114) u115 115),Z334,Z334⟩,⟨Z1317,(R Z6062 u28 28),Z1317,Z1317⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z7219,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,Z3833⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5339 u93 93) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6742,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u54 Z2726 54),(R Z7473 u16 16),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4198 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5505 u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6875,Z1790,Z1790⟩,(R (R Z3233 u61 61) u64 64),(R Z4602 u115 115)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4893 u76 76) u114 114) u127 127),Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5739 u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z7101,Z2083,Z2083⟩,Z3613⟩,⟨⟨(R u71 Z370 71),(R Z5218 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z6330 u16 16),Z1370,Z1370⟩,⟨(R u126 Z2390 126),Z7265,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3886⟩,⟨⟨Z657,(R Z5367 u114 114),Z657,Z657⟩,⟨Z1649,Z6771,Z1649,Z1649⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7591 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4266 u100 100)⟩,⟨⟨(R Z915 u114 114),(R (R Z5538 u93 93) u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1895 u45 45),Z6900,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z3351,(R (R Z4692 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4780 u76 76) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5597 u100 100) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1968,Z6973,Z1968,Z1968⟩,Z3424⟩,⟨⟨Z269,(R Z4962 u117 117),Z269,Z269⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5841 u114 114) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2173 108),Z7140,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3665⟩,⟨⟨Z452,(R Z5273 u117 117),Z452,Z452⟩,⟨(R u84 Z1425 84),Z6610,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2481 108),Z7370,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z4006 u76 76)⟩,⟨⟨Z701,(R Z5420 u93 93),Z701,Z701⟩,⟨(R u65 Z1700 65),Z6807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7698,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4812 u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5642 u114 114) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z7044,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3456⟩,⟨⟨(R u7 Z314 7),(R (R Z4998 u100 100) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5978,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2222 108),(R Z7190 u16 16),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3757⟩,⟨⟨Z491,Z5318,Z491,Z491⟩,⟨Z1557,Z6723,Z1557,Z1557⟩,⟨(R u57 Z2521 57),(R (R Z7444 u16 16) u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4068 u93 93)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5463 u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6842 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4853 u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1119,Z1119⟩,⟨Z2052,(R Z7079 u16 16),Z2052,Z2052⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R (R Z5047 u115 115) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1337,Z6138,Z1337,Z1337⟩,⟨(R u109 Z2336 109),(R Z7228 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3859⟩,⟨⟨Z548,(R Z5347 u115 115),Z548,Z548⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6749 u16 16),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7502 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4214⟩,⟨⟨Z859,(R (R Z5517 u93 93) u117 117),Z859,Z859⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6886 u16 16),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u126 Z3306 126),(R Z4650 u114 114)⟩⟩,⟨⟨⟨Z163,Z4921,Z163,Z163⟩,⟨(R u7 Z1149 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z7108 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3618⟩,⟨⟨(R u1 Z392 1),(R (R Z5229 u93 93) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z6382,Z1376,Z1376⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,(R Z3919 u93 93)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5376 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1654,(R Z6781 u16 16),Z1654,Z1654⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7598,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4278⟩,⟨⟨(R Z940 u20 20),(R (R Z5547 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),Z6906,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3357,(R (R Z4715 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4787 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z5607 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u118 118),Z6987,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3430⟩,⟨⟨Z288,(R Z4968 u93 93),Z288,Z288⟩,⟨(R u84 Z1219 84),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,Z7151,Z2189,Z2189⟩,Z3689⟩,⟨⟨Z462,(R (R Z5298 u114 114) u115 115),Z462,Z462⟩,⟨(R (R Z1469 u30 30) u61 61),Z6654,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2489,(R Z7404 u16 16),Z2489,Z2489⟩,(R Z4022 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5426 u93 93) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z6813,Z1706,Z1706⟩,⟨(R u57 Z3019 57),(R Z7733 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4400 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4820 u76 76) u93 93) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u54 Z1083 54),(R (R Z5652 u124 124) u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2013 71),Z7057,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3500⟩,⟨⟨(R u71 Z319 71),(R Z5016 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5994,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R Z7195 u16 16),Z2226,Z2226⟩,Z3763⟩,⟨⟨Z499,(R Z5326 u127 127),Z499,Z499⟩,⟨Z1566,Z6732,Z1566,Z1566⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7450 u16 16) u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4098 u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z5472 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6848,Z1767,Z1767⟩,⟨(R u126 Z3202 126),Z7809,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4863 u76 76) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5703 u100 100) u117 117) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2058,Z7088,Z2058,Z2058⟩,Z3572⟩,⟨⟨(R u71 Z362 71),Z5197,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R Z6194 u28 28),Z1341,Z1341⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7248 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3863⟩,⟨⟨Z599,(R Z5352 u100 100),Z599,Z599⟩,⟨Z1635,(R Z6754 u28 28),Z1635,Z1635⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7547,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4238 u117 117)⟩,⟨⟨(R Z887 u20 20),(R (R Z5522 u93 93) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z6890,Z1822,Z1822⟩,Z3321,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4933 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1165 71),(R (R Z5775 u114 114) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z7119,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3635⟩,⟨⟨(R u65 Z415 65),(R Z5241 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z6494 u28 28),Z1384,Z1384⟩,⟨Z2420,(R Z7295 u16 16),Z2420,Z2420⟩,(R Z3974 u76 76)⟩,⟨⟨Z682,(R Z5381 u127 127),Z682,Z682⟩,⟨Z1658,(R Z6785 u16 16),Z1658,Z1658⟩,⟨(R u57 Z2945 57),Z7613,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u84 Z948 84),(R (R Z5568 u93 93) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,Z3375,(R Z4734 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24633 ok24633)
