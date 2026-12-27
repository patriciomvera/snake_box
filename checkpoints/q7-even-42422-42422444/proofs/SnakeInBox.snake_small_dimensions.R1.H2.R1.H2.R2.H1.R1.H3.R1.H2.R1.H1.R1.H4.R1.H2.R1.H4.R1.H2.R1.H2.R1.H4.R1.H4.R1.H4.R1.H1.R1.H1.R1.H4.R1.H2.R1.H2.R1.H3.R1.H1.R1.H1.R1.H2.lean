import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31947 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043744270026546003992) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 136354877866086) (lf 15637881009) (lf 15637881009)) (node (lf 6510223439) (lf 999917874599149590) (lf 6510223439) (lf 6510223439)) (node (lf 3547567) (lf 127557845958726) (lf 3547567) (lf 3547567))) (node (node (lf 927837191354318982) (lf 128654404042796) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 9372063005305799114848) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 8191291205416773091360) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 12416458905) (lf 8043744285419708792884) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672799) (lf 999900281473581064) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913040483) (lf 8191264187117543702566) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 88521223381137) (lf 128655343566906) (lf 88521223381137) (lf 88521223381137)) (node (lf 5436383241) (lf 936849886958714892) (lf 5436383241) (lf 5436383241)) (node (lf 140203773485263) (lf 127556637884486) (lf 140203773485263) (lf 140203773485263)) (lf 14630469639))) (node (node (node (lf 4630618117) (lf 9150359765465805717532) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 8634103159368411021388) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329751184) (lf 936849887898239002) (lf 123159329751184) (lf 123159329751184)) (node (lf 3260687) (lf 1071978771601277022) (lf 3260687) (lf 3260687))) (node (node (lf 10805715081) (lf 9371909854331165917228) (lf 10805715081) (lf 10805715081)) (node (lf 1499299) (lf 7453115184498247565320) (lf 1499299) (lf 1499299)) (node (lf 53332690034767) (lf 909828290805055524) (lf 53332690034767) (lf 53332690034767)) (lf 3391829)) (node (node (lf 120407194837147) (lf 1053941276368257076) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 1044942874816839688) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 1044939578563608618) (lf 56631493189671) (lf 56631493189671)) (lf 85770966892555)) (node (node (lf 11476983971) (lf 9150639005135377612858) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 1044949472155140108) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 130857454469230) (lf 974947) (lf 974947)) (lf 954875280248963148))) (node (node (node (lf 83572548509830) (lf 8634103132980131954716) (lf 83572548509830) (lf 83572548509830)) (node (lf 3020251173) (lf 1053958868554301524) (lf 3020251173) (lf 3020251173)) (node (lf 1761367) (lf 127557845598234) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 14228553884) (lf 1116987273641852972) (lf 14228553884) (lf 14228553884)) (node (lf 12819308727) (lf 7231844327605877866504) (lf 12819308727) (lf 12819308727)) (node (lf 123710025162959) (lf 8191264186018032074788) (lf 123710025162959) (lf 123710025162959)) (lf 3375457)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 999917873659625480) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016103) (lf 972881984928333872) (lf 16712016103) (lf 16712016103)) (lf 981868290710913048)) (node (node (lf 15369412773) (lf 128657088397396) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 7453277321781414592534) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 8191264200311683235902) (lf 25233924214) (lf 25233924214)) (lf 1053965467167572064))) (node (node (node (lf 112161729937549) (lf 8264961094718503436332) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288719403) (lf 1008926170815397978) (lf 3288719403) (lf 3288719403)) (node (lf 122060220711062) (lf 7453340377673756033056) (lf 122060220711062) (lf 122060220711062)) (lf 3211569)) (node (node (lf 7896026205551489900678) (lf 123157382692916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576050203) (lf 7674593206973476683784) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 936849888703545382) (lf 53332689952801) (lf 53332689952801)) (lf 3441003)) (node (node (lf 12819095703) (lf 8486529194683838267446) (lf 12819095703) (lf 12819095703)) (node (lf 56630151012419) (lf 972867688861040652) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826572574827) (lf 936853188446388286) (lf 69826572574827) (lf 69826572574827)) (lf 1008905281637974068)) (node (node (lf 11879637157) (lf 14630649946) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 7674728322658879438870) (lf 7449731143) (lf 7449731143)) (node (lf 17114718399) (lf 972891881875308612) (lf 17114718399) (lf 17114718399)) (lf 9150404799263056248856)))) (node (node (node (node (lf 548875) (lf 8265123213309972791320) (lf 548875) (lf 548875)) (node (lf 1044936280432230564) (lf 139653681234026) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7583965261) (lf 7453205266386399789082) (lf 7583965261) (lf 7583965261)) (node (lf 3227913) (lf 8191291228506517274698) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 7822338316140471222316) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1053967664647323748) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 828753601907441700) (lf 50033349713947) (lf 50033349713947)) (lf 3293511)) (node (node (lf 14564139161) (lf 8265123228703135580212) (lf 14564139161) (lf 14564139161)) (node (lf 96114251522628260181950494) (lf 7305766411889671651336) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 999917875672891430) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 8264866511433774596240) (lf 7822338323837052616762) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 58829979623499) (lf 7231979437793722482700) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712696983758) (lf 999910180299456586) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 15301640199))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 1144026463994773580) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933395) (lf 8191210137324945391642) (lf 5704933395) (lf 5704933395)) (lf 3277079)) (node (node (lf 14027071633) (lf 981879284283686956) (lf 14027071633) (lf 14027071633)) (node (lf 20669964324) (lf 7305586267904576503816) (lf 20669964324) (lf 20669964324)) (node (lf 69825498701903) (lf 7231979450987862016036) (lf 69825498701903) (lf 69825498701903)) (lf 3359063)) (node (node (lf 119859250954395) (lf 102266795671606) (lf 119859250954395) (lf 119859250954395)) (node (lf 5570617411) (lf 972886380290555912) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 972888581595545642) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 117656804573195)) (node (node (lf 55528894275619) (lf 123158993305676) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053962173263995074) (lf 7010456384819777716246) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523817079) (lf 972885284402790462) (lf 8523817079) (lf 8523817079)) (lf 1026937272333533268))) (node (node (node (lf 614411) (lf 6715425585324827770924) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8412697199984778100822) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 7453250305681208459296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227941)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292311) (lf 972865489569316872) (lf 12819292311) (lf 12819292311)) (node (lf 122610245099679) (lf 8191291207615796346916) (lf 122610245099679) (lf 122610245099679)) (lf 3490145)) (node (node (lf 2080595991) (lf 9150503894947532996662) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 7453160222693544607756) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7674737344151785357360) (lf 61030076604459) (lf 61030076604459)) (lf 1143997877296545816)) (node (node (lf 56628540137507) (lf 119861129461846) (lf 56628540137507) (lf 56628540137507)) (node (lf 114362968260748) (lf 891813891356016662) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712016057) (lf 1044949475510583358) (lf 16712016057) (lf 16712016057)) (lf 1144039658134208523))) (node (node (node (lf 647179) (lf 9371765739143089799212) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 9371972930014716657754) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930391) (lf 7674728328156437577760) (lf 136904298930391) (lf 136904298930391)) (lf 3391797)) (node (node (lf 153933775577110) (lf 12080513076) (lf 153933775577110) (lf 153933775577110)) (node (lf 12550758555) (lf 7231916385199915925512) (lf 12550758555) (lf 12550758555)) (node (lf 193520556703776) (lf 1071957877524906022) (lf 193520556703776) (lf 193520556703776)) (lf 3309935)) (node (node (lf 1318945) (lf 8634112154473037873206) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 7305676342096147333132) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856897103) (lf 1071961177267748926) (lf 62129856897103) (lf 62129856897103)) (lf 954863185621057590)) (node (node (lf 12416589991) (lf 126458870415456) (lf 12416589991) (lf 12416589991)) (node (lf 14966989007) (lf 7674737329858134196246) (lf 14966989007) (lf 14966989007)) (node (lf 2089209) (lf 127557845942340) (lf 2089209) (lf 2089209)) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 1008889886931681304) (lf 1335431) (lf 1335431)) (node (lf 1044936280432214152) (lf 954875278705459276) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7583965201) (lf 7453232287984164061210) (lf 7583965201) (lf 7583965201)) (node (lf 3178765) (lf 1071975472126869578) (lf 3178765) (lf 3178765))) (node (node (lf 5435957257) (lf 8633995055385167888428) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660497424) (lf 1117019159479058534) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1558295504352788506) (lf 7453250307880231714852) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 7969822190145161576584) (lf 9150566944242804670516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551833775) (lf 8191210127429340741640) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603336999258325028) (lf 7305703380186586021930) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 1008894837687255184) (lf 8265096210403906191418) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 120410416455883) (lf 7453367388276404027404) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 999913478834339920) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 15704342539))) (node (node (node (lf 1237127) (lf 119857237147676) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 8486484175180238897236) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1744981) (lf 7453376403172240179226) (lf 1744981) (lf 1744981)) (lf 3490073)) (node (node (lf 5570224147) (lf 1008900882047959084) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 8191029983444245594120) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 7453367401470543560740) (lf 69825364451359) (lf 69825364451359)) (lf 3391835)) (node (node (lf 2214830107) (lf 117659958689846) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 972888579313844232) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 999917875941326890) (lf 128108608413863) (lf 128108608413863)) (lf 9060614155)) (node (node (lf 10773348927599370608674) (lf 13691125836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535388921869) (lf 972865490508840982) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 7453376422963449479230) (lf 8523800679) (lf 8523800679)) (lf 117656804786262))) (node (node (node (lf 81000834017446539126980612) (lf 8043591158634331406380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8486511197877514797142) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 882806692772347936) (lf 122610110881991) (lf 122610110881991)) (lf 3260711)) (node (node (lf 84023517546408279848181766) (lf 819754095744565300) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 7453223270889304653832) (lf 12416639129) (lf 12416639129)) (node (lf 140202699579551) (lf 828755801064947750) (lf 140202699579551) (lf 140202699579551)) (lf 3424613)) (node (node (lf 6375858207) (lf 9371900852629469298742) (lf 6375858207) (lf 6375858207)) (node (lf 125358554316997) (lf 7305604284502109274124) (lf 125358554316997) (lf 125358554316997)) (node (lf 1630361895557480490) (lf 8191264192615101841456) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543085063)) (node (node (lf 10847144912193109417990) (lf 128657222615126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 999900282413105174) (lf 5436465227) (lf 5436465227)) (node (lf 2089087) (lf 1071975471321563198) (lf 2089087) (lf 2089087)) (lf 6641602569237720039448))) (node (node (node (lf 1433745) (lf 9371783753541599313964) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8486529217773582450784) (lf 7449600047) (lf 7449600047)) (node (lf 123709622493337) (lf 8191246169420499304480) (lf 123709622493337) (lf 123709622493337)) (lf 3359031)) (node (node (lf 10268893321) (lf 8043699249423435006004) (lf 10268893321) (lf 10268893321)) (node (lf 483357) (lf 972874285662470152) (lf 483357) (lf 483357)) (node (lf 15101321425) (lf 1044939578295173158) (lf 15101321425) (lf 15101321425)) (lf 3457393)) (node (node (lf 53328528744465) (lf 9372062982216054931510) (lf 53328528744465) (lf 53328528744465)) (node (lf 963883583311200390) (lf 7010555458514021908492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 69826438324303) (lf 118760410644548) (lf 69826438324303) (lf 69826438324303)) (lf 12482723851)) (node (node (lf 15637733513) (lf 139653010145376) (lf 15637733513) (lf 15637733513)) (node (lf 16040714443) (lf 7674755344256643710998) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 8191264204709729747014) (lf 3162371) (lf 3162371)) (lf 126454038577176)))) (node (node (node (node (lf 872488965) (lf 9371972893730832941080) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 981896876469731404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329751244) (lf 855785094605422618) (lf 123159329751244) (lf 123159329751244)) (node (lf 3326221) (lf 1071975472529522768) (lf 3326221) (lf 3326221))) (node (node (lf 9731940489) (lf 9150539918246993887276) (lf 9731940489) (lf 9731940489)) (node (lf 1499317) (lf 9372063010803357253738) (lf 1499317) (lf 1499317)) (node (lf 122060489179290) (lf 7453277329477995986980) (lf 122060489179290) (lf 122060489179290)) (lf 3440973)) (node (node (lf 85232590831888008332066826) (lf 9150593965840568942644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019321196298398) (lf 7453367386077380771848) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15571132580) (lf 118759605223466) (lf 15571132580) (lf 15571132580)) (lf 3441023)) (node (node (lf 2886000675) (lf 8265123232001670463546) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 972888579582279692) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713584) (lf 15571026104) (lf 202317723713584) (lf 202317723713584)) (lf 16643981323))) (node (node (node (lf 1677795333) (lf 128653330300956) (lf 1677795333) (lf 1677795333)) (node (lf 1417261) (lf 9150611997831264501844) (lf 1417261) (lf 1417261)) (node (lf 186922681647172) (lf 1044946174559731738) (lf 186922681647172) (lf 186922681647172)) (lf 3277083)) (node (node (lf 14295670941) (lf 1035922479812231212) (lf 14295670941) (lf 14295670941)) (node (lf 1396180759832092710) (lf 7453178234893030866952) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 123710025195735) (lf 972886382169604132) (lf 123710025195735) (lf 123710025195735)) (lf 3162463)) (node (node (lf 10537361549) (lf 126456051843126) (lf 10537361549) (lf 10537361549)) (node (lf 5704884293) (lf 972891877848776712) (lf 5704884293) (lf 5704884293)) (node (lf 127558852591782) (lf 936849889374634032) (lf 127558852591782) (lf 127558852591782)) (lf 10200743943)) (node (node (lf 15369281699) (lf 119860995244116) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104460) (lf 7453232285785140805654) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798647) (lf 1044943977952362558) (lf 7986798647) (lf 7986798647)) (lf 1053962166686400523))) (node (node (node (lf 112711552868493) (lf 6863008545114027376684) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470540) (lf 1117010363386036310) (lf 96768634470540) (lf 96768634470540)) (node (lf 122060287959238) (lf 118759605141536) (lf 122060287959238) (lf 122060287959238)) (lf 3244331)) (node (node (lf 118209782210711) (lf 112162266251316) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 828753600028393480) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 855785095410728998) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408231)) (node (node (lf 14966595743) (lf 8634040096878999814198) (lf 14966595743) (lf 14966595743)) (node (lf 5839118407) (lf 7453205258689818394636) (lf 5839118407) (lf 5839118407)) (node (lf 130857655943338) (lf 999917876343980080) (lf 130857655943338) (lf 130857655943338)) (lf 12080021511)) (node (node (lf 12282355879) (lf 123159932829786) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 7453340372176197894166) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563640382) (lf 972886384317087812) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 9371720692151699734552))) (node (node (node (lf 1695879) (lf 119858310889516) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 9371981940512506298464) (lf 16040468655) (lf 16040468655)) (node (lf 1008925627905638552) (lf 8191264183819008819232) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211583)) (node (node (lf 101715631349911) (lf 7896161325630509187124) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 891813890416492552) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 7674737338654227218470) (lf 123709622460577) (lf 123709622460577)) (lf 3424627)) (node (node (lf 10625756950164884619280) (lf 119859250413626) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486466157489704943750) (lf 972874285930905612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361574202983892762670) (lf 909835988728627270) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 14227767303)) (node (node (lf 12416491657) (lf 136354743648356) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 8781559988681230073878) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 8191291226307494019142) (lf 3318163) (lf 3318163)) (lf 139648178307096))))) (node (node (node (node (node (lf 286725) (lf 8265105198911463276568) (lf 286725) (lf 286725)) (node (lf 15637815433) (lf 139653412798566) (lf 15637815433) (lf 15637815433)) (node (lf 7583965263) (lf 127557845565462) (lf 7583965263) (lf 7583965263)) (node (lf 3383707) (lf 1071975471858434118) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 11543642156) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8634112179761805312100) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905995) (lf 1044949473497317408) (lf 52232909905995) (lf 52232909905995)) (lf 3547567)) (node (node (lf 14563942553) (lf 8265105214304626065460) (lf 14563942553) (lf 14563942553)) (node (lf 11732412989545260630046) (lf 127555697967112) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 1044946175365038118) (lf 7181475939) (lf 7181475939)) (lf 3424633)) (node (node (lf 123705863938201) (lf 12483166266) (lf 123705863938201) (lf 123705863938201)) (node (lf 180325276237892) (lf 118759604977676) (lf 180325276237892) (lf 180325276237892)) (node (lf 140203773485231) (lf 1071965575314260038) (lf 140203773485231) (lf 140203773485231)) (lf 14630469643))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 1026932872743518284) (lf 129204361732267) (lf 129204361732267)) (node (lf 123159329734800) (lf 118759605092378) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293455) (lf 130857454731374) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 8265123224305089069100) (lf 11879456905) (lf 11879456905)) (node (lf 1532067) (lf 7674476113383164837896) (lf 1532067) (lf 1532067)) (node (lf 69825498701915) (lf 936849888569327652) (lf 69825498701915) (lf 69825498701915)) (lf 3424597)) (node (node (lf 120409073885339) (lf 9150639001836842729524) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 8781532959386884407304) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7453367404769078444074) (lf 61029808136231) (lf 61029808136231)) (lf 1105931)) (node (node (lf 1368227) (lf 116561923440716) (lf 1368227) (lf 1368227)) (node (lf 981897982156300482) (lf 999917873928060940) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 7305793463174249873470) (lf 974931) (lf 974931)) (lf 1008918475777507404))) (node (node (node (lf 106507) (lf 9150611967044938924060) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 9371999948313946046548) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 7453223284083444187168) (lf 47834326425623) (lf 47834326425623)) (lf 3277089)) (node (node (lf 116560313417880) (lf 1144008871808729132) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416639143) (lf 7305631303900850290696) (lf 12416639143) (lf 12416639143)) (node (lf 123710025162911) (lf 1044946175230820388) (lf 123710025162911) (lf 123710025162911)) (lf 3408225)) (node (node (lf 2214846487) (lf 7822338321638029361206) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 127557845450760) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016101) (lf 7453367408067613327408) (lf 16712016101) (lf 16712016101)) (lf 1008889888475185176)) (node (node (lf 125906229502117) (lf 14227996756) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 972874286601994262) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924214) (lf 1044946176975650878) (lf 25233924214) (lf 25233924214)) (lf 123154362925152))) (node (node (node (lf 112161730035853) (lf 8633895976193365557292) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719399) (lf 9150593986731289870426) (lf 3288719399) (lf 3288719399)) (node (lf 123709622509781) (lf 972881983854592032) (lf 123709622509781) (lf 123709622509781)) (lf 3244337)) (node (node (lf 963870386419851398) (lf 125356405981236) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819325099) (lf 972868788104249352) (lf 12819325099) (lf 12819325099)) (node (lf 193520556818512) (lf 118759605190694) (lf 193520556818512) (lf 193520556818512)) (lf 3457387)) (node (node (lf 14966579351) (lf 8634103147273783115830) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 828753600296828940) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929871) (lf 118760007991358) (lf 62129856929871) (lf 62129856929871)) (lf 1116991672695062580)) (node (node (lf 12416508069) (lf 136354072559706) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 972885281718435862) (lf 7449862223) (lf 7449862223)) (node (lf 17114587327) (lf 8191291225207982391364) (lf 17114587327) (lf 17114587327)) (lf 102264782405656)))) (node (node (node (node (lf 286739) (lf 8412697165899917639704) (lf 286739) (lf 286739)) (node (lf 1044931881714614408) (lf 16643981424) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62128917192781) (lf 972865490777276442) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 1044949476315889738) (lf 3260681) (lf 3260681))) (node (node (lf 5435957261) (lf 7896125292435443646508) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 9371999957110039068772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558297154224275530) (lf 7453232293481722200100) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342663)) (node (node (lf 101715631349897) (lf 8412697181293080428596) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911309471) (lf 7453340364479616499720) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 127557845696550) (lf 55531981545509) (lf 55531981545509)) (lf 3539321)) (node (node (lf 1008894837821505688) (lf 7896125300132025040954) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 99739700883462732043010058) (lf 7453340366678639755276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712696983726) (lf 127556906319946) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 15301640203))) (node (node (node (lf 319495) (lf 112160655638556) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 9372062994310682837068) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 1044939577489866778) (lf 6107619411) (lf 6107619411)) (lf 3293463)) (node (node (lf 14027202705) (lf 9150566939844758159404) (lf 14027202705) (lf 14027202705)) (node (lf 1515701) (lf 7453160220494521352200) (lf 1515701) (lf 1515701)) (node (lf 52232909938767) (lf 7453340379872779288612) (lf 52232909938767) (lf 52232909938767)) (lf 3424599)) (node (node (lf 119859250970779) (lf 8633913996089433210934) (lf 119859250970779) (lf 119859250970779)) (node (lf 6644359235) (lf 8191246156226359771144) (lf 6644359235) (lf 6644359235)) (node (lf 13208400238163494748198) (lf 8191264189316566958122) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 119855827861515)) (node (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398212802) (lf 7453178242589612261398) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147495) (lf 8191237178713918963774) (lf 8121147495) (lf 8121147495)) (lf 1008923973335646294))) (node (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 981902374027870294) (lf 3288702989) (lf 3288702989)) (node (lf 12618104422856248672278) (lf 7305703374689027883040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162407)) (node (node (lf 47832447000599) (lf 7896026217641687826484) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282290327) (lf 8191075019440519381000) (lf 12282290327) (lf 12282290327)) (node (lf 140202699612367) (lf 999917875538673700) (lf 140202699612367) (lf 140202699612367)) (lf 3514795)) (node (node (lf 4228112411) (lf 7896161326730020814902) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366530) (lf 972859992279531532) (lf 116561924366530) (lf 116561924366530)) (node (lf 1630363545429098570) (lf 972886382974910512) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 10469212167)) (node (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 909828289865531414) (lf 112713499443340) (lf 112713499443340)) (node (lf 16711884985) (lf 8781587032269226901566) (lf 16711884985) (lf 16711884985)) (lf 1144042956669141003))) (node (node (node (lf 81605370723245044590002182) (lf 102266124582956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1117012562409291866) (lf 4228243499) (lf 4228243499)) (node (lf 123709622509721) (lf 7453376406470775062560) (lf 123709622509721) (lf 123709622509721)) (lf 3424565)) (node (node (lf 153933305790472) (lf 136351522422836) (lf 153933305790472) (lf 153933305790472)) (node (lf 104466155389082) (lf 7305703361494888349704) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025179345) (lf 7231979452087373643814) (lf 123710025179345) (lf 123710025179345)) (lf 3375473)) (node (node (lf 53328528793625) (lf 9371981917422762115126) (lf 53328528793625) (lf 53328528793625)) (node (lf 127007486173379) (lf 7453250294686092181516) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826572574799) (lf 891820490707484740) (lf 69826572574799) (lf 69826572574799)) (lf 963870384875814966)) (node (node (lf 11879637129) (lf 128657893703776) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 972886381230080022) (lf 16040730831) (lf 16040730831)) (node (lf 2089185) (lf 1044957172494745668) (lf 2089185) (lf 2089185)) (lf 119856968712216)))) (node (node (node (node (lf 1597575) (lf 9371954879332323426328) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9150539935839179931724) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 7453250302382673575962) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195149) (lf 8781650089261079969866) (lf 3195149) (lf 3195149))) (node (node (lf 3288604689) (lf 918828889500385324) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1144040757645934694) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 972870989006585892) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 1269787) (lf 9371927873127721943092) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1044939576281907208) (lf 140200551833759) (lf 140200551833759)) (node (lf 195719848296484) (lf 7453277332776530870314) (lf 195719848296484) (lf 195719848296484)) (lf 3359103)) (node (node (lf 1335331) (lf 954865383100809274) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 7453376395475658784780) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372022478413690945710) (lf 127557308973136) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1106032))) (node (node (node (lf 1368199) (lf 123155772080156) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 8486529211176512684116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 186922681647172) (lf 7674755346455666966554) (lf 186922681647172) (lf 186922681647172)) (lf 3162395)) (node (node (lf 12147990681) (lf 9150593961442522431532) (lf 12147990681) (lf 12147990681)) (node (lf 34638307581975) (lf 1044917586049024008) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 7674728330355460833316) (lf 69825364418639) (lf 69825364418639)) (lf 3440987)) (node (node (lf 1946378253) (lf 119858981978166) (lf 1946378253) (lf 1946378253)) (node (lf 111063963566275) (lf 8191264170624869285896) (lf 111063963566275) (lf 111063963566275)) (node (lf 131407143297191) (lf 882806693846089776) (lf 131407143297191) (lf 131407143297191)) (lf 136348502523915)) (node (node (lf 10773348923200854310916) (lf 136353133035596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 7453223278585886048278) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 7674737351848366751806) (lf 8523800663) (lf 8523800663)) (lf 1117010364392734806))) (node (node (node (lf 81000834017453136398098442) (lf 8264952087519248678956) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1008923971792142422) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881943) (lf 891813892027105312) (lf 122610110881943) (lf 122610110881943)) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 102266661453876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 7674584199774221926408) (lf 16711622839) (lf 16711622839)) (node (lf 9371954918371161194702) (lf 7453250308979743342630) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3457381)) (node (node (lf 10805829787) (lf 8265105215404137693238) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 7453178237092054122508) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 1044946176036126768) (lf 131407411765419) (lf 131407411765419)) (lf 11543830572)) (node (node (lf 88859811120685952352403462) (lf 14362214486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 127555698081814) (lf 5436465223) (lf 5436465223)) (node (lf 69826975227999) (lf 1071984267414585406) (lf 69826975227999) (lf 69826975227999)) (lf 94568200896536))) (node (node (node (lf 1695889) (lf 112161729380396) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 9371972933313251541088) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026649) (lf 1044943975939096608) (lf 136903762026649) (lf 136903762026649)) (lf 3408183)) (node (node (lf 12416393367) (lf 8265060178308352278580) (lf 12416393367) (lf 12416393367)) (node (lf 434221) (lf 8191147077034557440008) (lf 434221) (lf 434221)) (node (lf 123710025113761) (lf 7453367402570055188518) (lf 123710025113761) (lf 123710025113761)) (lf 3482023)) (node (node (lf 10625473221738958618640) (lf 112162668904506) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177349128326) (lf 7305703363693911605260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291535) (lf 999906881764573252) (lf 69826438291535) (lf 69826438291535)) (lf 13690830855)) (node (node (lf 12416589989) (lf 126459138850916) (lf 12416589989) (lf 12416589989)) (node (lf 14966972615) (lf 972888580253368342) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 1044946177512521798) (lf 3195139) (lf 3195139)) (lf 128653061865496)))) (node (node (node (node (lf 2483101701) (lf 9150638986443679940632) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 8412724216084984234060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 882806692369694746) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 1044957173300052048) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 8043744281021662281772) (lf 10805715085) (lf 10805715085)) (node (lf 1532085) (lf 1144050653250650224) (lf 1532085) (lf 1532085)) (node (lf 14698496154) (lf 972874287541518372) (lf 14698496154) (lf 14698496154)) (lf 3457357)) (node (node (lf 85232590957989897477251082) (lf 9371954894725486215220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019321196232862) (lf 7674728314962298044424) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 127558718357668) (lf 127555698245674) (lf 127558718357668) (lf 127558718357668)) (lf 3473791)) (node (node (lf 11208532131) (lf 981886980865081402) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 8191264172823892541452) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 130856380727406) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 17046683655))) (node (node (node (lf 1677860873) (lf 10469900316) (lf 1677860873) (lf 1677860873)) (node (lf 26941055131685) (lf 9371972926716181774420) (lf 26941055131685) (lf 26941055131685)) (node (lf 22817710148) (lf 972891879056736282) (lf 22817710148) (lf 22817710148)) (lf 3293467)) (node (node (lf 12080873624) (lf 1053936878321745964) (lf 12080873624) (lf 12080873624)) (node (lf 1396180759832092694) (lf 7674539163777948139528) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 123710025195727) (lf 8191246171619522560036) (lf 123710025195727) (lf 123710025195727)) (lf 3277151)) (node (node (lf 10805813389) (lf 128655075131446) (lf 10805813389) (lf 10805813389)) (node (lf 6778626117) (lf 8191291192222633558024) (lf 6778626117) (lf 6778626117)) (node (lf 130857387475110) (lf 118759605272624) (lf 130857387475110) (lf 130857387475110)) (lf 10201653272)) (node (node (lf 125905692565667) (lf 123159530176596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920055308) (lf 972868789043773462) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986667575) (lf 8781541996272953114686) (lf 7986667575) (lf 7986667575)) (lf 1144034160575987723))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 1144031961552912470) (lf 95119165653132) (lf 95119165653132)) (node (lf 122060287959190) (lf 999900283084193824) (lf 122060287959190) (lf 122060287959190)) (lf 3260715)) (node (node (lf 819742003801809030) (lf 116560312827956) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1116994424628740248) (lf 7231871349203642138632) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9371954918370892693662) (lf 882806693175001126) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3457383)) (node (node (lf 10671579287) (lf 9150548930943806783542) (lf 10671579287) (lf 10671579287)) (node (lf 6912860231) (lf 7010501415318493364236) (lf 6912860231) (lf 6912860231)) (node (lf 15772237994) (lf 882809992917844030) (lf 15772237994) (lf 15772237994)) (lf 12080701492)) (node (node (lf 15503581351) (lf 125358956118106) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 972881983183503382) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563509310) (lf 8191246189211708604484) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 98966247473176))) (node (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1053965465624068192) (lf 11745452199) (lf 11745452199)) (node (lf 1117012018962530456) (lf 1044946174962384928) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3244351)) (node (node (lf 101715094462601) (lf 8265096207105371308084) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148511) (lf 909828288926007304) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272225) (lf 972886382303821862) (lf 15101272225) (lf 15101272225)) (lf 3506547)) (node (node (lf 88521357631641) (lf 123157785346106) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436399685) (lf 882806691430170636) (lf 5436399685) (lf 5436399685)) (node (lf 140203773485287) (lf 936857586492899398) (lf 140203773485287) (lf 140203773485287)) (lf 14227767307)) (node (node (lf 15637880997) (lf 139653278580836) (lf 15637880997) (lf 15637880997)) (node (lf 5436465229) (lf 972891878788300822) (lf 5436465229) (lf 5436465229)) (node (lf 3449251) (lf 1044949476047454278) (lf 3449251) (lf 3449251)) (lf 8265060162915189489688))))) (node (node (node (node (node (lf 155659) (lf 963853890657894424) (lf 155659) (lf 155659)) (node (lf 15637880969) (lf 15704391786) (lf 15637880969) (lf 15637880969)) (node (lf 62128917192783) (lf 1044957169407737878) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178761) (lf 1044957172628963398) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 136350985551916) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1035953266137808996) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905947) (lf 999917875270238240) (lf 52232909905947) (lf 52232909905947)) (lf 3162439)) (node (node (lf 12416393353) (lf 963869283820683316) (lf 12416393353) (lf 12416393353)) (node (lf 11732696719070832476190) (lf 1071957875511640072) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181492323) (lf 972891879862042662) (lf 7181492323) (lf 7181492323)) (lf 3449251)) (node (node (lf 123705863938193) (lf 136351925076026) (lf 123705863938193) (lf 123705863938193)) (node (lf 180325276221448) (lf 127555697999884) (lf 180325276221448) (lf 180325276221448)) (node (lf 140203773452495) (lf 936859785516154954) (lf 140203773452495) (lf 140203773452495)) (lf 15033171975))) (node (node (node (lf 1105927) (lf 9150395794262824747036) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 9150611993433217990732) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 7453340374375221149722) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 1071984269562069086) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 8486484153190006341676) (lf 14026940553) (lf 14026940553)) (node (lf 102266796671138) (lf 828744803935240200) (lf 102266796671138) (lf 102266796671138)) (node (lf 69825498701911) (lf 118759605174308) (lf 69825498701911) (lf 69825498701911)) (lf 3473749)) (node (node (lf 102265185861787) (lf 9371999930721760002100) (lf 102265185861787) (lf 102265185861787)) (node (lf 5033730115) (lf 7453376393276635529224) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 7453376411968333201450) (lf 65427854647335) (lf 65427854647335)) (lf 112159246352395)) (node (node (lf 1400995) (lf 117661435084876) (lf 1400995) (lf 1400995)) (node (lf 1053955576194228418) (lf 127557845483532) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 811091) (lf 7453367415764194721854) (lf 811091) (lf 811091)) (lf 1026932874287022156))) (node (node (node (lf 221195) (lf 9371972895929856196636) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 1117009263874408532) (lf 3020251149) (lf 3020251149)) (node (lf 52232641372183) (lf 828753601639006240) (lf 52232641372183) (lf 52232641372183)) (lf 3178789)) (node (node (lf 1237015) (lf 9372062976718496792620) (lf 1237015) (lf 1237015)) (node (lf 12416639127) (lf 7453205256490795139080) (lf 12416639127) (lf 12416639127)) (node (lf 122610245099727) (lf 8781559996377811468324) (lf 122610245099727) (lf 122610245099727)) (lf 3440993)) (node (node (lf 4228128799) (lf 8486421108292781178934) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 1044957168468213768) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 7674728336952530599984) (lf 136355080093924) (lf 136355080093924)) (lf 83571944325144)) (node (node (lf 1026919682631049378) (lf 136353669906516) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114362968260804) (lf 855785094336987158) (lf 114362968260804) (lf 114362968260804)) (node (lf 3080313) (lf 972891881472655422) (lf 3080313) (lf 3080313)) (lf 1117015861950873696))) (node (node (node (lf 253969) (lf 819749697698054188) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8486529214475047567450) (lf 4228259887) (lf 4228259887)) (node (lf 136903762043093) (lf 1044939577892519968) (lf 136903762043093) (lf 136903762043093)) (lf 3309873)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 8191102041038283653128) (lf 12819325083) (lf 12819325083)) (node (lf 193520556818464) (lf 999900283486847014) (lf 193520556818464) (lf 193520556818464)) (lf 3506539)) (node (node (lf 14966841503) (lf 1026920778115612726) (lf 14966841503) (lf 14966841503)) (node (lf 56630687948871) (lf 7453232280287582666764) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929839) (lf 999903583229689918) (lf 62129856929839) (lf 62129856929839)) (lf 12214255623)) (node (node (lf 11208532105) (lf 139652607492186) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1044942875756363798) (lf 14027448523) (lf 14027448523)) (node (lf 140203773386943) (lf 1044949475913236548) (lf 140203773386943) (lf 140203773386943)) (lf 8633913979596758794264)))) (node (node (node (node (lf 548883) (lf 9371927857734559154200) (lf 548883) (lf 548883)) (node (lf 1044936279761125512) (lf 17046683760) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7584096337) (lf 7453223280784909303834) (lf 7584096337) (lf 7584096337)) (node (lf 3293449) (lf 999917878088810570) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 8043699245025388494892) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 1144039658134306916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224275482) (lf 7010528450110397169700) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408201)) (node (node (lf 119307817394313) (lf 8634058110177997701172) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866543) (lf 7674701293364533772296) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848542276) (lf 1044957170481479718) (lf 195719848542276) (lf 195719848542276)) (lf 3187075)) (node (node (lf 1008894837821505680) (lf 8043699252721969889338) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291179273090748661770) (lf 972881982512414732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1076488969238724782) (lf 1071967774337515594) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15436144742))) (node (node (node (lf 581639) (lf 116558702215196) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 8043744303011894837332) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839151171) (lf 7674728324857902694426) (lf 5839151171) (lf 5839151171)) (lf 3326231)) (node (node (lf 7674638256168252833928) (lf 9371927868729675431980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482917) (lf 7674521149379438624776) (lf 1482917) (lf 1482917)) (node (lf 69825364451415) (lf 972881984123027492) (lf 69825364451415) (lf 69825364451415)) (lf 3490135)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1044943974328483848) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 1044946175633473578) (lf 131407277777095) (lf 131407277777095)) (lf 123154362793995)) (node (node (lf 55528894275589) (lf 126457528238156) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 7010483406417541988374) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 1044942878440718398) (lf 8121147479) (lf 8121147479)) (lf 1035945571099918422))) (node (node (node (lf 80999653353768227677749252) (lf 7822230229749414133804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 9150566962934502342742) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419007622332438) (lf 7453277327278972731424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 8264961099116549947444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855785096552431766) (lf 7231862342004387381256) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 140202699612319) (lf 127557845680164) (lf 140202699612319) (lf 140202699612319)) (lf 3375461)) (node (node (lf 4228112407) (lf 8043735279319965663286) (lf 4228112407) (lf 4228112407)) (node (lf 125358017388738) (lf 6272586616372495335436) (lf 125358017388738) (lf 125358017388738)) (node (lf 1630363545429098538) (lf 7674755358550294872112) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469212171)) (node (node (lf 10846928735012479320070) (lf 125358687682646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968211596) (lf 936849887629803542) (lf 114362968211596) (lf 114362968211596)) (node (lf 136904835801273) (lf 999917877283504190) (lf 136904835801273) (lf 136904835801273)) (lf 139646433361931))) (node (node (node (lf 1187975) (lf 8633913990591875072044) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1144034160576168026) (lf 4228243495) (lf 4228243495)) (node (lf 136903762043033) (lf 7674737335355692335136) (lf 136903762043033) (lf 136903762043033)) (lf 3473717)) (node (node (lf 153933775577096) (lf 139650057355316) (lf 153933775577096) (lf 153933775577096)) (node (lf 483381) (lf 7453277314084833198088) (lf 483381) (lf 483381)) (node (lf 15101321433) (lf 7453340380972290916390) (lf 15101321433) (lf 15101321433)) (lf 3408241)) (node (node (lf 18143888220177) (lf 1053942375879884854) (lf 18143888220177) (lf 18143888220177)) (node (lf 127008023044291) (lf 972870987395973132) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324327) (lf 909834889216999492) (lf 69826438324327) (lf 69826438324327)) (lf 1008906381149601846)) (node (node (lf 15637815463) (lf 15033303136) (lf 15637815463) (lf 15637815463)) (node (lf 13893198023) (lf 8191246163922941165590) (lf 13893198023) (lf 13893198023)) (node (lf 2040033) (lf 1071984267817238596) (lf 2040033) (lf 2040033)) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 8634103130781108699160) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 8412679180088710447180) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085573325) (lf 828759098794573850) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 999917878491463760) (lf 3244301) (lf 3244301))) (node (node (lf 5436088337) (lf 9150503889449974857772) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 9372063008604333998182) (lf 11879686289) (lf 11879686289)) (node (lf 14899962058) (lf 7010555471708161441828) (lf 14899962058) (lf 14899962058)) (lf 3375437)) (node (node (lf 50031738724379) (lf 8634085131775761973300) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 8781505937789120135176) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474179749) (lf 972874287944171562) (lf 128108474179749) (lf 128108474179749)) (lf 3383707)) (node (node (lf 2617548835) (lf 9150539925943575281722) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 972886380558991372) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 1071971072872398928) (lf 62129856716849) (lf 62129856716849)) (lf 917515))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 8634103163766457532500) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 22817710162) (lf 972888580521803802) (lf 22817710162) (lf 22817710162)) (lf 3195163)) (node (node (lf 14295474329) (lf 9371954890327439704108) (lf 14295474329) (lf 14295474329)) (node (lf 65425170161687) (lf 828747002958528520) (lf 65425170161687) (lf 65425170161687)) (node (lf 105784551419033653416149022) (lf 7453376408669798318116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 10805813403) (lf 123157516910646) (lf 10805813403) (lf 10805813403)) (node (lf 1613893) (lf 1044946173351772168) (lf 1613893) (lf 1613893)) (node (lf 130857454854342) (lf 891813893100847152) (lf 130857454854342) (lf 130857454854342)) (lf 139647037456395)) (node (node (lf 10773348927598900822020) (lf 139651667968076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 972867689532129302) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 972886383914434622) (lf 8523800631) (lf 8523800631)) (lf 1144031962157006934))) (node (node (node (lf 95118293082253) (lf 8486313016404165951532) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 9150593984532266614870) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441649815) (lf 909828290536620064) (lf 119311441649815) (lf 119311441649815)) (lf 3162411)) (node (node (lf 118208171548823) (lf 8486340042399976734772) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614297241) (lf 972867688592605192) (lf 136901614297241) (lf 136901614297241)) (node (lf 8265145767599913156766) (lf 828759099599880230) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3506533)) (node (node (lf 10805829783) (lf 8412679167994082541622) (lf 10805829783) (lf 10805829783)) (node (lf 5302181955) (lf 8191048000041778364428) (lf 5302181955) (lf 5302181955)) (node (lf 15973834954) (lf 972891880533131312) (lf 15973834954) (lf 15973834954)) (lf 11543085067)) (node (node (lf 12282290339) (lf 136353804124246) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 1071957876451164182) (lf 6376005711) (lf 6376005711)) (node (lf 69826438225983) (lf 7453376426261984362564) (lf 69826438225983) (lf 69826438225983)) (lf 8633850929201975492632))) (node (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 8634112177562782056544) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930329) (lf 7674755349754201849888) (lf 136904298930329) (lf 136904298930329)) (lf 3424567)) (node (node (lf 14563877015) (lf 918833287546896436) (lf 14563877015) (lf 14563877015)) (node (lf 434205) (lf 855785093397463048) (lf 434205) (lf 434205)) (node (lf 15101321377) (lf 7674728331454972461094) (lf 15101321377) (lf 15101321377)) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 116560715481146) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575395639430) (lf 7453277316283856453644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332567638062) (lf 127556503666756) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 13691314252)) (node (node (lf 11879620745) (lf 128658162139236) (lf 11879620745) (lf 11879620745)) (node (lf 16040714439) (lf 8191264178321450680342) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 8781560015069509140550) (lf 3227907) (lf 3227907)) (lf 10201464856)))) (node (node (node (node (lf 4630585349) (lf 1116976278525575192) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 9150593979034708475980) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912791199888) (lf 891813891624452122) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211535) (lf 8781650092559614853200) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 8265105209906579554348) (lf 11879456909) (lf 11879456909)) (node (lf 1482915) (lf 828739306377019400) (lf 1482915) (lf 1482915)) (node (lf 1826911) (lf 882806693040783396) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 8634112153373526245428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019320927797406) (lf 972885280778911752) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369535652) (lf 7231979454286396899370) (lf 15369535652) (lf 15369535652)) (lf 3506559)) (node (node (lf 11476967587) (lf 9150611983537613340730) (lf 11476967587) (lf 11476967587)) (node (lf 129206509461699) (lf 1044946173620207628) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792661942320) (lf 127558248497246) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 17046757502))) (node (node (node (lf 9739988966106397196292) (lf 136349911810076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703019) (lf 8634112170965712289876) (lf 3288703019) (lf 3288703019)) (node (lf 14564368581) (lf 1044949473094664218) (lf 14564368581) (lf 14564368581)) (lf 3178785)) (node (node (lf 14228357272) (lf 9150638997438796218412) (lf 14228357272) (lf 14228357272)) (node (lf 1396180759362191382) (lf 1044919785072312328) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 140202833862875) (lf 7674755351953225105444) (lf 140202833862875) (lf 140202833862875)) (lf 3318163)) (node (node (lf 87971467575436) (lf 12214730806) (lf 87971467575436) (lf 87971467575436)) (node (lf 6778691653) (lf 1044949471886704648) (lf 6778691653) (lf 6778691653)) (node (lf 136904835916005) (lf 127555698294832) (lf 136904835916005) (lf 136904835916005)) (lf 954846692946640920)) (node (node (lf 12148121765) (lf 125358553464916) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 1044926383081701398) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 7674755366246876266558) (lf 2039929) (lf 2039929)) (lf 1026943869403299936))) (node (node (node (lf 94568470151309) (lf 7527091331768779194412) (lf 94568470151309) (lf 94568470151309)) (node (lf 96768634421388) (lf 9372062999808240975958) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761685827734) (lf 127555698163744) (lf 118761685827734) (lf 118761685827734)) (lf 3309867)) (node (node (lf 963857191877664902) (lf 117659824472116) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 7305658325498614562824) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 891813892429758502) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359083)) (node (node (lf 12819095707) (lf 981884781841825846) (lf 12819095707) (lf 12819095707)) (node (lf 6912925767) (lf 7305649320498383061004) (lf 6912925767) (lf 6912925767)) (node (lf 1957999) (lf 891817192172601406) (lf 1957999) (lf 1957999)) (lf 12080021515)) (node (node (lf 15503646887) (lf 126458467762266) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 7305793441184017317910) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884026638398) (lf 1044943978355015748) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 810731503327019032))) (node (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1117015860944175200) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454570648) (lf 8781559994178788212768) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3277119)) (node (node (lf 119307280507017) (lf 954862084565925940) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705591) (lf 936849886690279432) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206689) (lf 7674755353052736733222) (lf 15101206689) (lf 15101206689)) (lf 3252619)) (node (node (lf 123705863954589) (lf 125356808634426) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294601) (lf 891813890684928012) (lf 4765294601) (lf 4765294601)) (node (lf 131407411994831) (lf 118760544862278) (lf 131407411994831) (lf 131407411994831)) (lf 14362402902)) (node (node (lf 15637717129) (lf 128658296356966) (lf 15637717129) (lf 15637717129)) (node (lf 53331750412365) (lf 8191291199919214952470) (lf 53331750412365) (lf 53331750412365)) (node (lf 3482023) (lf 8781587036667273412678) (lf 3482023) (lf 3482023)) (lf 8412634115505134338072))))) (node (node (node (node (node (lf 286731) (lf 9371909843336049639448) (lf 286731) (lf 286731)) (node (lf 828759099600830600) (lf 136355146301546) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6510223437) (lf 7010483408616565243930) (lf 6510223437) (lf 6510223437)) (node (lf 3211529) (lf 972891882277961802) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 139649520484396) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 9371981942711529554020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 127557845647392) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 14563877001) (lf 9371909858729212428340) (lf 14563877001) (lf 14563877001)) (node (lf 11732696719070564040734) (lf 7231979435594699227144) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181459523) (lf 1044949473899970598) (lf 7181459523) (lf 7181459523)) (lf 3473785)) (node (node (lf 725166411895472272) (lf 139650460008506) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 1071957875780075532) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 118760813297738) (lf 140203773452463) (lf 140203773452463)) (lf 15033171979))) (node (node (node (lf 73735) (lf 100066027552796) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 1117004865827897420) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 972881983451938842) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 11879587985) (lf 8634058105779951190060) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 7231799291609604079624) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 127555698196516) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 119857371906203) (lf 1144013269855240244) (lf 119857371906203) (lf 119857371906203)) (node (lf 5033746499) (lf 7674737322161552801800) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 7674755355251759988778) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 116557292929035)) (node (node (lf 1351717) (lf 119860458373196) (lf 1351717) (lf 1351717)) (node (lf 1053962173398221003) (lf 5903651740395191353366) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 203417570787410) (lf 7674728344649111994430) (lf 203417570787410) (lf 203417570787410)) (lf 1008922873824018516))) (node (node (node (lf 352267) (lf 9150638988642703196188) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 1144030862041284692) (lf 3288703013) (lf 3288703013)) (node (lf 65426780905495) (lf 7453232291282698944544) (lf 65426780905495) (lf 65426780905495)) (lf 3195173)) (node (node (lf 30238247673875) (lf 6863008549512073887796) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 7674566185375712411656) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202699612375) (lf 972891879727824932) (lf 140202699612375) (lf 140202699612375)) (lf 3473761)) (node (node (lf 6375612447) (lf 918834387058524214) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 5682272791614206427148) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 7453376415266868084784) (lf 1925227) (lf 1925227)) (lf 1116976279532273688)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 882806692101259286) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712016089) (lf 8191291221909447508030) (lf 16712016089) (lf 16712016089)) (lf 1144037459715145824))) (node (node (node (lf 385041) (lf 9150404810258172526636) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 8634103167064992415834) (lf 7449485359) (lf 7449485359)) (node (lf 119311441764505) (lf 7305793446681575456800) (lf 119311441764505) (lf 119311441764505)) (lf 3375413)) (node (node (lf 18143619768329) (lf 128654940913716) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 7453250292487068925960) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 127555698212902) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 9371972910223507357750) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 7010528436916257636364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 127556101013566) (lf 69826572574823) (lf 69826572574823)) (lf 12214255627)) (node (node (lf 15637733541) (lf 125359358771296) (lf 15637733541) (lf 15637733541)) (node (lf 14027448519) (lf 7453376400973216923670) (lf 14027448519) (lf 14027448519)) (node (lf 140203706269886) (lf 999917877686157380) (lf 140203706269886) (lf 140203706269886)) (lf 112160387203096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486511163792654336024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936280432230536) (lf 139654620758136) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6510223377) (lf 828753601236353050) (lf 6510223377) (lf 6510223377)) (node (lf 3326217) (lf 127557845991498) (lf 3326217) (lf 3326217))) (node (node (lf 3288473609) (lf 8265060173910305767468) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 9150639029324633423974) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224209946) (lf 7305676355290286866468) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457353)) (node (node (lf 119309428072601) (lf 981883682330198068) (lf 119309428072601) (lf 119309428072601)) (node (lf 140200551866527) (lf 972881982243979272) (lf 140200551866527) (lf 140200551866527)) (node (lf 195719848542244) (lf 7010555475006696325162) (lf 195719848542244) (lf 195719848542244)) (lf 3219847)) (node (node (lf 1008894837821472912) (lf 918836586081779770) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113813212455107) (lf 1044939576550342668) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144045712696787118) (lf 118761215950928) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 15704342535))) (node (node (node (lf 1122439) (lf 117658213859356) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 9150548947436481200212) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5839151123) (lf 1044942876024799258) (lf 5839151123) (lf 5839151123)) (lf 3424537)) (node (node (lf 1812127763) (lf 8634085127377715462188) (lf 1812127763) (lf 1812127763)) (node (lf 12416622757) (lf 972859992011096072) (lf 12416622757) (lf 12416622757)) (node (lf 69825364451407) (lf 1044939578160955428) (lf 69825364451407) (lf 69825364451407)) (lf 3359067)) (node (node (lf 18143888236557) (lf 116560447045686) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 7674755336560062316552) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 8781559999676346351658) (lf 131407277777063) (lf 131407277777063)) (lf 128651921014795)) (node (node (lf 10773132750418740527108) (lf 128656551526476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 7453205264187376533526) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 8781532989073698357310) (lf 8121147447) (lf 8121147447)) (lf 1053959967663112203))) (node (node (node (lf 81000833945388945089052676) (lf 7896017206044386557996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8412724221582542372950) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248573974) (lf 855785095008075808) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227943)) (node (node (lf 84023517438318590189256710) (lf 8633895980591412068404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 7305649318299359805448) (lf 12416639157) (lf 12416639157)) (node (lf 140202699579599) (lf 1071975469576732708) (lf 140202699579599) (lf 140202699579599)) (lf 3391845)) (node (node (lf 6375596055) (lf 954863184077553718) (lf 6375596055) (lf 6375596055)) (node (lf 125358554259650) (lf 7010456379322219577356) (lf 125358554259650) (lf 125358554259650)) (node (lf 1630363545428901930) (lf 972888581998198832) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008892087498440732)) (node (node (lf 10847144907794593103878) (lf 126458199326806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 118759605059606) (lf 1695823) (lf 1695823)) (node (lf 136904768684216) (lf 127557845893182) (lf 136904768684216) (lf 136904768684216)) (lf 85772107743256))) (node (node (node (lf 1302673) (lf 9150422824656682041388) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 9372063002007264231514) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 972886381901168672) (lf 136904298930389) (lf 136904298930389)) (lf 3522869)) (node (node (lf 10805780631) (lf 7822338320538517733428) (lf 10805780631) (lf 10805780631)) (node (lf 483373) (lf 7674638242969750470664) (lf 483373) (lf 483373)) (node (lf 123710025179297) (lf 972881984257245222) (lf 123710025179297) (lf 123710025179297)) (lf 3441009)) (node (node (lf 53328528777241) (lf 9371999931821271629878) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023109831) (lf 828759097855049740) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833839) (lf 936856486981271620) (lf 61030076833839) (lf 61030076833839)) (lf 1035927978913873974)) (node (node (lf 12416508041) (lf 136354475212896) (lf 12416508041) (lf 12416508041)) (node (lf 14966972619) (lf 1044943975268007958) (lf 14966972619) (lf 14966972619)) (node (lf 17047683296) (lf 7674755370644922777670) (lf 17047683296) (lf 17047683296)) (lf 125354526933016)))) (node (node (node (node (lf 13020446854) (lf 9150611964845915668504) (lf 13020446854) (lf 13020446854)) (node (lf 58827831877675) (lf 9150548943038434689100) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 7453277323980437848090) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 127557846040656) (lf 3293453) (lf 3293453))) (node (node (lf 5436219409) (lf 9371864818334892130348) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 1117021358502314090) (lf 97318457409680) (lf 97318457409680)) (node (lf 14899962010) (lf 7305703376888051138596) (lf 14899962010) (lf 14899962010)) (lf 3391821)) (node (node (lf 85231410240267290920763402) (lf 1008905280094470196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019321196298414) (lf 7305793433487435923464) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15571132612) (lf 909828291207708714) (lf 15571132612) (lf 15571132612)) (lf 3408255)) (node (node (lf 2885984291) (lf 8043744288718243676218) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 7674755338759085572108) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723713616) (lf 122060287705182) (lf 202317723713616) (lf 202317723713616)) (lf 16644104312))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 1026937270790029396) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 186922681647172) (lf 8191264180520473935898) (lf 186922681647172) (lf 186922681647172)) (lf 3244315)) (node (node (lf 14295670937) (lf 9150611975841031946284) (lf 14295670937) (lf 14295670937)) (node (lf 65424633159703) (lf 7305604282303086018568) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658228184424395685918) (lf 7674737337554715590692) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490139)) (node (node (lf 88521223397517) (lf 125356540198966) (lf 88521223397517) (lf 88521223397517)) (node (lf 5167947843) (lf 8781559980984648679432) (lf 5167947843) (lf 5167947843)) (node (lf 130857454854310) (lf 909828291610361904) (lf 130857454854310) (lf 130857454854310)) (lf 819738704125280280)) (node (node (lf 11611185315) (lf 117661971955796) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 828753600967917590) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986798679) (lf 8191246185913173721150) (lf 7986798679) (lf 7986798679)) (lf 1144031961552699403))) (node (node (node (lf 112710479126669) (lf 9150395803058917769260) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768634470564) (lf 9371981935014948159574) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976533143) (lf 936849888300892192) (lf 122609976533143) (lf 122609976533143)) (lf 3195179)) (node (node (lf 118209782161559) (lf 9150422829054728552500) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 8191093033839028895752) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 7453277330577507614758) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359079)) (node (node (lf 12819112095) (lf 8486466144289054965814) (lf 12819112095) (lf 12819112095)) (node (lf 6912794691) (lf 8781343810401557757964) (lf 6912794691) (lf 6912794691)) (node (lf 15973834922) (lf 1044949474571059248) (lf 15973834922) (lf 15973834922)) (lf 94567060602924)) (node (node (lf 15503515811) (lf 139652339056726) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 7305766419586253045782) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640414) (lf 7674737355146901635140) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 774702706307989528))) (node (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1035951067114553440) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454570708) (lf 972888580924456992) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522871)) (node (node (lf 88520954929289) (lf 9150503893848021368884) (lf 88520954929289) (lf 88520954929289)) (node (lf 368669) (lf 882806691161735176) (lf 368669) (lf 368669)) (node (lf 15101272273) (lf 7453376409769309945894) (lf 15101272273) (lf 15101272273)) (lf 3391859)) (node (node (lf 10625756950164884652048) (lf 117660227125306) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035945575865442438) (lf 7674638245168773726220) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110621361578709332299202606) (lf 1071964475802632260) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13690830859)) (node (node (lf 15637815461) (lf 15301738596) (lf 15637815461) (lf 15637815461)) (node (lf 16040845519) (lf 1044946174291296278) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 972891882009526342) (lf 3293443) (lf 3293443)) (lf 136349643374616)))) (node (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 8486529206778466173004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322190992) (lf 909828290133966874) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 127558248759390) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 963864885774172204) (lf 14026940557) (lf 14026940557)) (node (lf 1532087) (lf 7305541231908302716936) (lf 1532087) (lf 1532087)) (node (lf 53332690034775) (lf 891813892295540772) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 102815008792731) (lf 1035926877858742324) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 8191237149027105013768) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892455) (lf 7453340383171314171946) (lf 1892455) (lf 1892455)) (lf 83571943604235)) (node (node (lf 1351843) (lf 9371972912422530613306) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 8781559983183671934988) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 1071978769453793374) (lf 202317723467824) (lf 202317723467824)) (lf 17046683659))) (node (node (node (lf 10268844169) (lf 139648446742556) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 9371981933915436531796) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497259716) (lf 999917874867585050) (lf 14497259716) (lf 14497259716)) (lf 3211553)) (node (node (lf 14228553880) (lf 9371999926323713490988) (lf 14228553880) (lf 14228553880)) (node (lf 11437512784544503480342) (lf 828750301493461000) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195679) (lf 972888581192892452) (lf 123710025195679) (lf 123710025195679)) (lf 3342687)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (node (lf 6778560517) (lf 8781587002582412951560) (lf 6778560517) (lf 6778560517)) (node (lf 15638257893) (lf 7453340386469849055280) (lf 15638257893) (lf 15638257893)) (lf 963853892201398296)) (node (node (lf 15369347237) (lf 126458065109076) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 7453250300183650320406) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924214) (lf 972888582937722942) (lf 25233924214) (lf 25233924214)) (lf 1035951068658057312))) (node (node (node (lf 112160656195725) (lf 8043600165833586163756) (lf 112160656195725) (lf 112160656195725)) (node (lf 1433647) (lf 8412724223781565628506) (lf 1433647) (lf 1433647)) (node (lf 999917878962077846) (lf 1071957877122252832) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178801)) (node (node (lf 963870386017198214) (lf 119858847760436) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3959775259) (lf 7453232278088559411208) (lf 3959775259) (lf 3959775259)) (node (lf 1843297) (lf 909828290939273254) (lf 1843297) (lf 1843297)) (lf 3391851)) (node (node (lf 14966579355) (lf 8486511180285328752694) (lf 14966579355) (lf 14966579355)) (node (lf 47834057990211) (lf 7453223273088327909388) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856929895) (lf 909831590682116158) (lf 62129856929895) (lf 62129856929895)) (lf 981883683873701940)) (node (node (lf 8486322024707295297670) (lf 128657491050586) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 7453367393773962166294) (lf 6375989319) (lf 6375989319)) (node (lf 17114718431) (lf 1044946177378304068) (lf 17114718431) (lf 17114718431)) (lf 100065759117336))) (node (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1144037459111051360) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454554264) (lf 972891879459389472) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309887)) (node (node (lf 10805780617) (lf 9150539922645040398388) (lf 10805780617) (lf 10805780617)) (node (lf 69823216672815) (lf 118759604944904) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976446263456) (lf 972888581327110182) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375481)) (node (node (lf 123705863954585) (lf 126456320278586) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436399625) (lf 909828289194442764) (lf 5436399625) (lf 5436399625)) (node (lf 131407411994799) (lf 999907981276201030) (lf 131407411994799) (lf 131407411994799)) (lf 14362001419)) (node (node (lf 12416589961) (lf 15435956326) (lf 12416589961) (lf 12416589961)) (node (lf 62127843434573) (lf 1044949472826228758) (lf 62127843434573) (lf 62127843434573)) (node (lf 3514795) (lf 999917877820375110) (lf 3514795) (lf 3514795)) (lf 918817894384107544))))))
set_option maxRecDepth 524288 in
private def p31947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c6974fa784da136426983cf08823daa779c26d029601147d98fb7011e3e9c77980af1e8a3ae462480e502b234a4277818b031e04b403981191f6a18d42e8870f0cf20c1a7dbcae705c20bac4944fb589361362779c26d005601145df8b4905c23a9c11f8ef304393ece24c89329f633ec460882b317553ec6022814b1f5a3ebe66b8cd317722d9413282e1015e08fc08e821d0d3b1a7431c4fad808a09b41598bc115562efc5a4808f05c2066411f8fab8caa087a7d4c6bd0cfd3e9e136802b02963d34753864f0dfa19ea7d2ccdf1f470acc5e54fa1894a226a7cfc70d0c653e7602180890492007c0264f8382be3e0a7cdc15501013c3e787821e8b2709fc2c94f9987e614ea7cbc0e500813e5601581ce9f270bbc4144f91805e01027c7c09707aa01aa7c4c02f1f111886310806a9f1b03ec0204f8b821601027c4c46b00813e1e09681169e8300ac7a04f8581560f9c0404f8381563e061f480809ec3003c7b086149eff3bac0284f7d832a0732758c0311d613dee277845c9ef30acc7534f77825a061a36cc6f70db13dd6001803c83a307440354f7384d23a9a349c70f0d253dc613980809da301ac76880ce9edf0274019827501013dae0a580451ed53db61598eb89ed702bc1598f009ed3087c00581169ecf00640284f659e0a19627b1ceeb00993d8637e85f49ebf10f407a847e9ebb009c07380ce9eb701bc7a54f5984760a2a7abc61b00d53d5675481ce9e873d0c03546f78e221bdc2d34f5385fa25e27a8c32d1e9f10f41a54f47804e3d1a7a6c2e106053d2e1e1805e9e930cb41b84f47803600f27a2c0e7011a098c75c4edf804e1bc275cc0270cca1af432981cd0016000c75c4665804e18343158ede83a319940e84f438c4219f6373867c9e8302bc0a4804705c20acc08b8f2f1e7f3b4c31b4ec1801e01ac76085f29e7b1af432e4f3b80fe108279cc03102c6114c06e4f358296011479a4f37833a0962345c6810d153cd618181170cfe1af431d4eeb9dd601aa799c61d00d505ce32081729e633c1430a4f2f815e0332796c42b093e1232795c2770635287e5328389143d086602382189e530bb44c0469d8dce196a30cc69d0d021862793c04d1e4b197435e86169e4716a425186769e430274129805c9d47109c75145ff8bfe1a9a358c7110d611c0e38287029ce3188c03546a18e221a8232ac6551ce20a2a78fc1991deb3bd47534e9b81363b3a389c7150e263a6a78ec3eb01013c6e1fb84d89e33026402e4f1780de017278ac03102c20b1c06d4f13821602840c34f1184363c3e0358ec10cad3c3638686549e17039c01e4f0980d619947534f078dfa193a320c6411e0b1bf43044f0389be05da780c02900d63b440694eff815213e40c74efd865e0f3277dc6571db20a32309c70f0c253be671a86cc9def011c01581991dc23bd610d8ef38c9a3bc638786568ccb19943274eef80563b82776c141025e01ac0278eeb8c361c343084ee9811209241464ee78ac222e2772c61f00d51a1e37e86869dc7192c770c199039d3b7e01e800101993b76026828b1db7184c76cc70f0cc13b5e1f280809dab3b440354ed38dfa189a768c6270ccb1bf430f45f98bf21992767c13b00b93b3638686249d9700a400d808d01ce1bc601e806b0de21812764c6e70c713ad675a864a9d8f05240664ec58e1a192a761c70f0c691a1638686849d831c3c30e4ebf8c7a05d275ec09302e601ac378863c9d7718a437386509d73033401e8eb78c4a3ad638686049d67024c7524eb181ee0102757c5f90ca53ab673984609d571c5c36fc7110dbd3aa6329806b0bf2188a753c19903993a96145806b0cbe1bc6386861a8bfb17f43784e798132010271cc45b08ba0fcc26b43198b5238e218bc31900f60c5a33bc40d1cf1180630086769d4710d4750c6a70b8617fe2ff87088c07180c3894e9f80ae0f3274ec5ab0b7d3a6e2d485da9d331c04334c7110cd1180e30186ff0b853a5e2db835d08913a560b2831b1d2701fc26d4e918b52170a747c19f002d3a3635184349d1716d42ed46718e2a19c2744c42b09193a1e06582ba8df31be42d346a38e0a1a8a318c5ff0c611abe38a86ae8bf717ec33a82ba9d0b169c35987050df11a7e224869f0d531c543544e8385d60a8c118466b8e0a19aa740c5bb0897032c2254e7f84f608c273ec349078939ee2eb85970e261c543754e798b7e108e27187030e0a1b1220cc41900e6108a73bc425086539761f98e5c9ceb0ab405d4e538662394a72ec4511cb939ce1f68331075539c6386865e9cdf0fcc0b1845709a939b601780a101fe0102735c6e70c5139a603c80169ccf00d41f683709ccb0404731c2af0175043601780a902193986050815501ee061a72fc3f7010139760ac84d49cb70284017810d821a010235cc10308fd064638686b883170644037818a9cb313cc72bc3e90841395613c85909ca70fb41d14e5187d2108403784d89c9f05640c34e4d87ce135e01a832d06e5134e26b807d09a5392e1f384209c930fa426c4e47805e02940204e4587ce0dc2721c1a1045d39062e0850f1c7f1c04367c7110d9d38f61c484909c7714cc7154e398b82176471bc6ff1c6b1c543894e338b5a170a718c5af0b8538be41d82f1130538b617b88829c57068413d81de9c53127c713c42b09152876204840d1439) (ReplayFast.packedGroup 6 0x9946698c1117722d94023814b05c202bc11f821d0cba1af431d8117025e39b4623428f805e0264086828f18262efc7cb82b3023a18a4373865104ca345c01581f91efa3242147c265051e2eac1598199008e00ac753864f0dfa196410d823b181a07e460f428f8332011c015826505c2087c32c86570dfa1c3c3278661051e024c7bc8099005e2f2c7c58bae851f00ac1328ea71f4a0acc0fc8f59176504760a5802b05663cba086cc11023a025c0498cfd188e043467f411d823a03940e741d1991607e466f41cf805e39e208ecbb9015e00a40a58cd305c2011c04c8265039e04b402e8f750472196432b865d0dfa1c3c35e86270c3a198433c863b1e5e033c035811d056a10ac255848b0d6e1b2c38e828f060a15ac2eb41cf977202bc014814b05c2011c13281170c6e18e437e86e70c4e196c797821f1f4a065c0fc8c8a8313074419b8ced1a7e309468f8b0b17b200ac13180451abe06640a481cf01ca039c6308dbf013606220e7c379015e05240478199008a098c01584010c3e073c630461f81360404767823904363bcc7278dc0880305240478199008a098c015812d027631843048f47007a1004655801d013e015c6d28dbd06fe36c46e1832d0a2a0d32304c0af02920114302870d0c660b7c08b4401811e182410d86570e1e187431f806b02ea0f3c26f8401084236f2304c08f007a00746d2823900c20f0c6de817906fe37046d88dbf006a0fcc2288f4886f302bc0a4808f03320114131802b1f6e31840738faf025a073e0e78ef70436147c32c86570dfa1c3c304861d0cc200f4035828d003a0d6c7d841cf81ce023c0cc8263005608e411d8cab00ba018c0368073013e0abc6de81791b82073c37e861f00d60f4c6d88fc706f211446df437980563d241bc86050a3e1c347714fc7802a071473e80c09e9300f400e8f491b49073e01586270c9e3d740e7837f0882147c7e2c3771b6105e67c784e10c361c3431e81789f5f039c0578149008a00ac08c86370c6a1bf438786090c4e193c30e863f007a3d740e7806b02ea00741ac851f08023eba7dbc14903320114131802b01363edc0728dbf031304ec76781890472370410d86570e1e18747c78dbd09f2062a7dbc0af0292023c0cc804504c63c7c10d86590cba1bf435e86090c763d1c08c8cab1ccb04b47324f1f84723a6a332c0451f6d0cde0e8833719ae334c56f8c111772011c170814b015e199408e81171e3e04c46234fad8ba2134a78fc12d0902023c013804704ca026c7ba86590cae1bf438786270c3a19e478f806b1a020f3c0ac8fad019e110426e8fb98ba20c1278fc6570e1e1874047802704ca3bcc0728f1e9eeb011c10e8f0b84720172779c6590cae1bf438786270c3a3ee40674665811e009c170804704ca18dc31c86fd0dce182432d821f043a000c11c8e9b1e16311a312c0af0296023c01382e1008e0994779811d022e04b47a18d010c4a039c623809b1f5918960a5808f004e0b841328f2f0c4a1c343028027008e199435e865d1eea087a7d6c0e5031233fa7a1cf031e02034c257862b1f520c22781c4ad09563d0c1844ef3804e011c31b86390dfa1b9c313865b1e5e087407382391d36311a19bc1d1005609b419b8fa505662eac5e08aab177e01140a5808f05c2066410f86590cae197437e870f0d7a1824324864f0c3a18fc33086790c76073c035851f079e3bcc2408fad17ea3f145d78291060a0a2c2b585d104722fe42c8807100f6017426c812d1e053f1604d81591f8704ec7e0c101030d3eb6047806b095e0c127b5c4f908413bce0478045023a046c000812d007a039405d82a7055e2ecc11d81ae866f09b401583371572305c6098bab008e06640a68f451d4e302432786fd0cb23a6c11c821a866f09b401580451ed6052c1368d13177e2b9c7a2808f18923ae40728d29027613ec0c5418982b213bc0c441d1866e07447d28ef319ae334c56f8c1116ca099402382e1011e052c00c823f043a195c32e870f0d7a187430b804d025a04bc62381011f823c7e01382651f1e33f40c584f919fd3bce1598fad1755074619b8f1f066e3bcc022814b03a2335c6698adf17722d9413282e1004e023c0578019047e087432c86570cba1bf438786bd0c4e19e430b8f2f01a60c2402680e501ce12b40968c471f8333fc6808fbf89de062a0e8c14b008a00ac13681d115da344c5e08b7505c2066405780850032087c32c86570dfa1c3c2fa86270c9e187400780d303a601ac1b0c32106c2110428f83cf1f7b351c7ddc03506f10746136802b008a07447b5c2e103320d5610f86590dfa193c75341d184da052c0228481177e2b9c7a2808f18923ae40728d2906aa056427781d1031e397426a80a91a4a110469383d31ed50d5604783551a5519fe054842086ab02bc136802b029601141aa83070cf619fc37e86bd0c4e188c0698fb9895601aa1aac26d095e12b47b5433799da34fc6128d1f16162f645c5802b04c601140cc808f029202bc00c823f04363bdc32c86570cba147c37e870f0d7a17d430e86610c2e003c035828d00a20cdc1aa8fb188063ebe6d28db11c9a36f2779cfb11de63c7e6088c1716a6304c015826d008608fc78f4ef39f6201140a58faf029601141368ef31a262f041708199015e3ede08e8fb38d3a087a0e8c02b079e0fcc1fb81d11a4a)) (q (ReplayFast.packedGroup 6 0x33601480cc871701241c5404f8086013a029c04300a51b9e20583b6843f011c10f421d808e0872371ce2d10751b4638286f88d571c1435546758e0a19d2317c7050c5d1b2e38286d08d2f1c4434b45f58dfa17d2324c6fd0c911a463868f568be31c342f846838e1a1a42337c6830cdd1b2636586c88d6f1b2c35b46ad8d961ab2353c6cb0d4d1b7637986e28db71bcc36d469b8de61a6a347c6f30d1d1b4e37986d28bef1c542fb46d78e2a1b7235fc7150dad1a0634086be8d7b1af437446bb8dce1aea321c6e70c8517ce38785f28c8f1c3c32345a78df6169a2fbc6f50b4d003e2fb800e8beb17d400745f38be6003a2f8c5f1001d197604680270cb938ee170814b04d60c0a715c02b1ee5195e05780291d8d19560ab8f128c7b13bc72e4635806a3912313c0a91cb118760198e3a83bf00cc0ef4373806a0dca070c03101c1038e01880e281bf00c406f40dd806203721bac03506e90dde01a837686e300d41b8461b81e63c520c4c3311ccd01ae0198e2a808306240208ced1a7e3c9c6308c250282347c022806b01e6357a06dc655043501ae049803101b6037c0b18dc100d608ec6558d5f1b7e0abc7a4406b8332098c015821b0cae1c3c30e806b07be186a311c6231abd186e6df84551b6101060c480410c36189c60b8aed19ae344c5ba826d0332021469b863d189a04bc76c824301e632641578f491a9d189e1328f270c4e30445a98c131812010c11f81991de9189e13280450296189c015863515ce2dac624808f003204bc76e82491922197468b8d29055e03947a4c03101be115405f819f1de710f419980168cbb05cc01e46358056052c022826500620b840cc8635043e036c06f86570cba01bc03e81630e1e1af430e86171de6023c0358f591e923d327acc08f008a3d3411f812f1ece0eb41fd841d18e93d365cd83df173211545c94ef384ca2b147798aa09e9308fc76c4627808a09946698adf188e2d94170808f025e006411f86268c3701040c4861b182e2bb466b8d13008a052c170802704da066410f86570e1e187469b863d189a023403580f30062036c06f81631aa20f7c6a384551a9d18f6018815501f2036a30dc0410312186c6098cd315ce01140a5802b0c7a3cbe0798d168c7b00c406d80df00de099431e8d289e2f0f0c20e4ee181f2345a680c1fb1a5918f6047845508a6349469583df1d4a08e4030837f06fa349c1e18d228c3701040c48f2f0c6a186a31dc0f3183d18d607a80f31b0d186e01886350056066431d8ab91812036c06f8c1f02c630dc03e806f028a023c02382650c9e04b4680870f0cae086c11c823b00c2303415780bf1dc201ac30d870d0c7a05dc26f84e1084230ca770c3d507be30cc61883c308aa10fa680c61d00d60f7c61884551869193e05d8f17055e095a31dc1990056011c132803102960b8410f86590cae197437e870f0d7a193c30e86610cf218ec06d80df02c63404047806b1dc2147c03e807b02960994182828b0ba215cc11c8f170b2204b470984af023534060b1814b04ca2b1459980931f1e01ac1828b2f07be12bc592811b08aa04b405e8f5b087d18d6023826500622b7c608808f02960b8406d80df00de058c6808f490e1e18d432b821f1eea002c7c34f49804e187403583df19ee115467f4f2f83123c9e07781551b4b00c406d42b58136061a020c1890082305c66b8d1304da066415a8b750c6e3134043812f1db2090c64c81f91a6d18de018815501ee036a15acda51a6d01060c48637056a345c07d803101b601bc0204ecf83f2324273ccda51a2d0ad6132804703320ad473c8ecf16a6302411f8ef58436195c38786611c9d3b3e0cc82651d9e2dfc62a8ef3811208fc0978ed89d9f0664767823f04763b8e0fc8b5e9d9f03ec132804705c2087c32b870f0cc2196437e86491c9e2d640448ecf1db3011c170821f0cba1af430b863900020132727c2651c9d3b3e0968b5901760a9c1578c43003e06ba73cce791d4f369460f4e798332011c015826502960b8410f86570cba1c3c35e861d0c7e18ec73c811b1b4a09940188c5501e2024c0bb80db00d6058c2508d889cf30264096805d0472369432b870f0cc2099462a8e4f81260a2a6d2c09900623e32329c21b0cba1af430b8f770099192e11f823b16bd18e6023814b05c23ecc08b463799a6304415a8c470c57024c17082650c56337a319c0470c8618fc373870f0cb618d47b4462b808e07e4645819704763eaa314ced90cad189e793821c856b00c407b80a1008106260c482b519da34fc6128d1f17b2098c02281991cda31840498627171608fc097821b0cba1af430b804d003e1002313cd5f184a39b430fcc61015e052402286230132024c0178f970c3d188e11d81f91955187e0cc8263005600bc10d8ef70cb2195c28f86fd0e1e189c30e80cf00d611041b283cf1f89100665581f91abd0ad615a8c1719ae344c5e08337808a052c170826d03320acc10f86570e1e19e47a642b584ca0a3c15a833718262efc5b58045029602bc159835506f332440fc8d1686ab0224015802f032a092400f81cd0ca6192c35e870d0c4617dc30b862b0cbe01ac007805101a60a34190835f07fe11046928e451a4d0cde19b8bcb040a2fda19bc2b30332011c0158265066e2d4c11f8ef4866f0acc0cc8047005609941708354856b) (ReplayFast.packedGroup 6 0x11c1ea8e711e7a086c11d8c43055e3bd267fc61b175e02bc0a4808f033200ac130804719fe0ac4715864d0ca23abc7618ef11cd639c410d80d3079e08e4220805d025a046424084ab18f213742f284d518fa13ac1eb8c7499ff186c5d7808f1dda04b411e8cfe9deb172c16d4cff815e05240cc802b04c2011c374821b1cb2196c7788ec91e66045c67f82dd00ee0c52776c05d1cea095a770c62b001e04340208c550332186c5d78c4705623b840848c769dc333dc621861b175e02bc0a482af04c23b7673a8ed9825a340416e869d822e1a7410f4ecf98ea3b2e1eb8ec787aa31f42f28c788c5718ac0204eb7833e0712758c3f509ad18ae31581011cf3040c6c34cf7811e098411d8cec8c57055c31547d58276061a007c10d04c2010400787d51cf22d64562823f011233da73cce7901122a845bf8ea7840a2e7273cc157033200ac13080471cf22a8411f86e90436396432c8ef11e0e07341588f2715560524799856902ee2cda73cc0e501423e423eac00f01ca1f540e78ac498d70f4c6354e6781ca36323eac04102ae003c072862a801f003c04487d516b239b45504e65820a3e4272ec4fd0319363627e818e99fb05dc6c6400f821a09843ea800f16b22b1411f8cf799fa33da007c199005609840238e6d154208fc374821b0a3e196479e8ed31e0e07341588f271556052405780cf1ce211041b283cf164a3eec190832d001e008458c4cfd82661c423eac0411cba2b147328cfd19ee08ec2ad87d49ccb041462a4e5d82ae026c09d818701fe040457d4e5984c23bec10d4cff879e15a4040828518f933de67b8c4299fb095c67bc1f918a933ce2f282850639322e1ef8e70988f38ac75d865697730a140404adf8a2a0d3a146c6ad0b4d074616e8314821b043462380930082074456f828d16ca08fc0978019009a185466f8f05007a039c30d8bb8851b337c30d8bb9051a042467f428d81ce024c14682390476322c15780bb025a182401e801d19e633dc67e809f0786018267bc37f19fe340c67b8e4f887a391628a8d3f865a0d3a146c027012605041308047026234fc001801d043633cc77886611e660a341e7840319fa027c78b4d3f8282039c32e4d0185b617a418b4ced832e006c15ac21b1eca00f20e8c10d188e024c13082b516ca08fc09781d10e23007c0cb864f809a3c9410d42b5839e041466f40db808e08ec0cb80da821b043466f8b65056a322c0fd8d02856b022411f8261003e065c10d86591e7a192430b81af05ea0132147c03d1d6e195a086c10d19bd05de14285e106390436020806382ae040431540418082018c0868c171a2634fc0cc826b05c20ac410e410d82ee018c147810d1a3e0ad468b43598d92138a15acb6b1892304c09782b51922052c1ac8ae70032197407282af027a02ea1accb6b1892304c0978ecf056b098c044801f04921c42147c04100c60434609817716d60a3c68f82b1056a2b9c1ac8d1687f702a420d4359803202240a5804504c600ac1ac864d1d5e184c73883cf0c3e3244732804f075a0fec69380a90836188e3118d288c3f0224762865f04c60de6124828a86b3098c15881cd032a324473280190112098c1258710856b0de40448263003e065412481cd0c9a184c026812d1cc10a3e68f82cd177e0ac4044826302960114057828f15ce006432782b486ab11041bb42b5805607343288eaf1cd639c406983cf0882003c1ac832106e23492147c26303f20d54648410d80c60664131817700820ac40868b53047e086c32c8f071c5504360cc8263021a087c10d82e1047e2e2a0bbc06300820ac4676828f00c60104158861f1826347c573804502960ad462486f5177e3cbc15886f5177e347c0478263005634a468b8f391a5605dc0e6864f832a12a66808c9082ef19447578ec50c8619f4738865f060e0f5472784a91a4e08e40bb809f0c7704b402e42b5811e098c15a8ee104c6023c72282b48c4713bc27c8d2b07aa349a15acd1f02960ac41668bbf1d72039409d864f0569187e031828f00820ac430f86231616318437a8bd9058a357a311c199008e098c01582b11c5619343288eaf1de2190c33e821f04360b8411d8ab91812303404786f5028a0c1c5d58e710c7639d40968177095230d479c8c368c3f0ac40cc82631c5619347788f1f04350a3e0318041056233b4031804105620a3c73c8ea70332098c715864d1de2087c10d82e10c450a3e0318e6d00820a3c1668bd91a3e187c6124ced9a7e305c689862584d60b840cc821d843e043632c8f070399018e02082b1182233b46698cd705c209ac0318b65047e087432d867d1c75018e6088ced0296334c13582e119ae0104158810d15be18945dc8031060619e4778821f043a064c00581970472005c79a8c8b025a3dd4031809f1f8e0abc66f4e4582aa18ae09d82b4821b30446768cd319ae0264086862b1d62311a0bcc09702f138b60a88f4281b7098406d471584d63b62388c0431db91c3e0218f7e8e1b00ac7aa4705810e3bb237ec1431d9518e613586388df700d47c246f982863d7237ac1431e891bce0218f668dd309a477b403d804e00f208bc045022d073601581cc80a3010c028421b808e086a08cc04502310136021804c871b01241c64367805a0d9a08dc0450235074e01581d281a700a406940cf8052033a068c02901a1))) (q (q (ReplayFast.packedGroup 6 0x30440868cd280c7010473281b319ae305c6898aed00c631342ba83631a9a15d40468141008a2f7c255804506c302bc1b04bdf813e09a40cc802b003a350c1e180610472086c3748ef10a3e3ccc726835b1a8d0d861348199005600f43028ecd1d8a1a442f880cf06c23bba2bac0e709550d8e046814106c612ae30d8bc086c702bc0228363003612a664c81fb1aa50d8e1348199005600f43028ecd1d8a1a442f880cf1dde0f3c1e983210882147c7de41b39cca01040d98cd318262b9c1318045011e186c5df8149015e018c62484a901ce00ac0ca8f4700361bf430286070be60f3c7668ec50642033c7ca844106c6147c7dd8d24858f19642ba8ed30562195a0d9c2c71d7e39940208ecb03662ae430d8bab01ce050c11e835483670b1c7658ebf008212ac30d8bdf01ce2fcc5fb85cd036608ec77b41b38332098410d86e90cb2147c32485450a1207ec5d9801b03652f7e30d8141013e33dc65f835504720174030812d07863bdc67b809317be0074304803c97bf07ec65843558126027c0cc802b04c2011c10d86e90cb23bc428f8f051da63ccc01e83cf000200741ad841d07862f7c6ea83550df132fe30d8365847a0d9265ec01d00790d960a08093033200ac130804704361ba432c8ef117ee147c7698f33015e1be41e7844106ca0ddc6f942c79dba026c73280411e2a3bd476e809b1e2a3afc02084ab1e26050404181990056186c16380e717e23b845d981fb17ed0b1e30d808319ee32f4163812d00ae32fc0fd8bf71c1e182401e801d06fe377c7a88df2997f33dc5d98cbf0c1200f400e837f19623d4465a431f865a0d2a163c61b0282020c0378071033200ac130804702f2398c5d98cc1015e1bd4158831f0ba217941638cc4997b186c67b81410332098465e8bf1055e02bc37a80bb05623b6278fc01506993c5e67f86049e2b003c6044edd9dba3c540848c349e2b3b742558f1381ca042465f81fb1c1d32fe67b8cbe9ddb0504049819900560984023821b0dd23bb432c8ef10a3e2fc47698f33015e1be41e7835b08820ddc6f74edd9cca01047658edd1deb2ae430d8bab01ce33dc60681fb18713b767658ebf008212ac0a08093033200ac76e861b1dea039c5f88ee11def07ec5d94ee184c2011c11d8ee09deb066401581fb19ee05040498261008e32f45d98eed04720174096860902f200f4660801d06fe32c465a8cbf087a11442e6847a9ddb09840238ee18436396477884031e653b760a0819904c2186c5fb80e7015e1bd467b82b119860abc76e4ecb8082003c0318c089d7f04346084e65820a073a680c6911d7d31f614285908957003c0868041095601c403780730132027c5978093028206640158261008e31f40e8ce711d5e3cf40e84c7d87aa0f4c1eb8b33164a2cdc2f28b311773114424d84dc973304b4060431f863e0b7434e829b025a02ea255ce650956042459844ab808204340078e65012605040cc802b04c2011c5988b9917722cbc30d8aab015e31f456882af1cea04b427b8ef5056238ac32686511d8639ac08c80d3090212ac2208b330bc6134a63ec3cf033200ac130804704761ba410d8e590a3e19642b48b37050a16442f28b3307be2c947268b1906e6008c19085f4977306640158261008e2e5c5ccce711d5e3cf40e6821b043e0ac411d82dd15a20abc6804b97879e0f541e983d716662c9459b8165006a2ee2315c4eb08a2126c26a45758282196432d8ef11da63b243218f33023205d41e784810942137c599831702ca179426a8b3708820f840678b2508ae2aaa163c3d70b2a39c435e8574856b0f5459b85e5166504ce15882c7188e2aaa007c10d03320984007808f0c560ad45ac823f0032086c79e861702650ad6315800f011e0434130804102ae0ad403880a9172e039467f8605007a00640808b7e972f023c0cc8261172e36145bf823f0436396479e861708121bca5cbc157011e098430d8cff0c222e5c11f8019026704cc0264b9782ae06640158047172e2d240a480af17323b2c16e831b062a0ac47158eaf1ce20f541eb8c7d17353b2e023821f0cb63bc47648f33022e0f540968fbf17353b1e01e801916fd33fe0cc8ec51e1a07460e6821f0562074215ac62b001e023c086819904c2010467f80e502022dfc11f8019056933fe0ab808f033209843298cff16fe055c0cc802b008e186c0c78b4909be05245cc84f909de2e5c5cd83d51ce218847578f3d0d76073410f82b101960b7425b85d1062d33fe0cc81570ca633dc5af8b7f03f62e7263ec5e5173d194e0478261008e08fc00c86528c57003c047810d033200ac1308047008218ac77080e518aa186c67f8baf00e201bc039809f029202bc63a8c7d056238ac32686511d5e3b0c7788e6b1ce2086c06983d51d9608ec2208c791886137415780bb09023bda63ec61b175e02bc0a48199005609840238ec70476310c15780bb025a31f40e8821e98fb196c7788ec91e66045c1ea83d705ba31e463e85e5063d3b1e0cc802b04c2011c10d8e591de216547998ec70639322e7578c8a99ff18ac020804704c204340cc800f011e3b84072802b0c362ebc0a480af18ee33fc0b28c791dda0ac4715864d0ca23abc7618ef11cd639c410d80d3047212ac02e8ef7825a0462776ceed1dee31d42e584f71dea3bee05c847e9def023c0cc802b04c2) (ReplayFast.packedGroup 6 0x664023802b03a110060ab827704d206640a480af0d3a0b7418a82b1188d042e25582690332011c015800f0216028c04e80a701562ae45858ac51542188c59782e1025e18cc34e821f0ad205d40008ef10c223ccc1fe804e8217003c0858245957207fc60f410b89560664007810b080218dc3278b0b048a1c52327c26906c607d40ff8ca08c6f09a40cc812d025e2b1463082e1043e19647698649023a2ebc07881f50176310c153801f048606ba200c269033219742008b0b05c23d0410f8aab0cb2192c793440184d20d8c200826903320b8410f86591e0e193c0bc86368cbb09a40cc812d0cba2c2c170821f0cb23b4c08e8aab02aa03bc0c3465d8cba09a40cc82e1043e19647838e610c9f07fc147cfa51c55042e25582690332011c015800f051e042c311864f16162b141708f410c66087c55581750cb63bc401884df1d923ccc08d83cf0902128459981631cde0204592827907c22cda327c4ab001e19747a0864103fe2f2a085c28f0956042c5858aa11e822aac0aa80ef0fa9042e14784ab04d206640858b8b05c23d0410f8b490cb218dc325cf0702f1042e085813b0c95042e255813b02150a3e00784ab04d20664023802b051e193c311865516160b8410f86590cb63bc4769867d1e6604741e78aab006202040b18b3307c62cdc7dc80628cbb07fc6af465583fe080c6c5464f851e04b425582690332011c015864b16160b840a5821f0cb23bc47698f33023a0f3c55580311f35192e25582690332011c015800f005e192c5c582e10296087c32c8ef11da63ccc08e83cf1f362d22325c26903323c6411c821b0cb23b4c73081ff1abe04745e54559829605245ec428f895609a40cc800f04f20a3c58582e1043e196417585591da61f9408e8aab01e62bea147c26903320a3c5c582e1043e1964769811d169219060788f90851f04b4147462382960504630410b84d20664015810b00f63972085c07b030e003c13c8047021619041478b0b0c462cda147c2931e31042e6de8b2f05c2398408582cd1f4a0bac1474641808e2e2c5cf862385c2052c1eb8f0e8c2f0214304c019007917d605384fd0835000e2b48605007a000400186388ad30b841358f9f1e1a15a4005821e8aeb09dc04e8253052d15a6170814b022d12ae0078cdf0402340a1ffc31b053e0c72147c5591255014e0b280528367028c7c840638ab6163a007c063001e34da0bcc2b11c550436309863e801f018c0078d1680a70a1472f404187e6115c1bb400f80c6307c0bc80e5021a06641318041047e086c79e86170112011c0158063001e05040978e710366014c57d8e471b0a0ffc72c417980c6307c086819904c6010411f821b1e7a185c32d86430112011c0158063001e050409781751ce206cc02984df079e0eb41fe8afb1b0a029420d404180c6307c0318b7f001e05040498047021a098c015806300820a3c57d817901ca039c6c38bcb02c2369406e8f39056211546c483559c56322c6bc417982820d545e5816102f2027c6c28d8701ea0dfc06e84551af105e60b08093008e098c01581791b0a12ac02e8061025a0f0c6b6801d007a181430586910c860f3c0ba84df084112ae0cc804704c600ac11c821b1cb21ba432c8ef11e0e3ccc7158569056233f20bcc04702f236246c380f51e7112a6320817486ab33dc0498ca106aa01c4037809f1b0a362c6c384a9007a00741bf8d6d1c9e35e2254c2631e2d0d5606281410126361c254835504720174030812d0786182465e8d6c895303140a08093008e098c0158d851dda08e402e812d0c1205e401e8d89003a0dfc6b68d7906cb0cb4228836187e60dc2147c09900c6036e7c881071b0d018e020806301b6335c60b8d1316ea01141478c4d0282021c1b28aed0aea006430d836117810d965ba8cd704d2305c626812f010e0d8c0fc8c9886c7090c388428f9a26066460b804504d22dd47368aed010a006430d8101178205240578d4f051e04b40d9824309510a3e0ab819904d200ac0c5818709f213bc0398d4d1aa20f54772870d0bea147c1ab832106e6351a0d9c019010a193a06dc06300820434131828f0126036c6098b53033208fc10d86591e0a186c5d581b315720064073803c8367081461c40db81b606cc5b5836501ce0d8a1b2c019025e050432e41b384c606640d98019095506ce30d8b4901ce33dc5af81fb06c9036e06d81b315cd036e311864b01ca024c13180db15422cc411f812f0e2200845688b19055e194e21e80be81b700040cc814104c6036c09782df0d39192e0cc826309562a8413181990956036e771809301b5188e13186230c96186c555464b8126186c5a4823f025e1c440fc8bb28c470664131802b0c4602bc0a0804501262a8411f812f04361a7416e82c68c47024c13181f90c960814753812f0e22330a255c093025e08fc327428f821a098c0318041051e304c5a98c09033208fc04481570436196479e8f050c2e12ac55c8019007a1bcc72c80e50812194c0548c32895707e432a8c0d025a1c42147c10d00c601040078b6b189206cc573828f01ca055c6948eff1a4e0e041bf8d231a4a0cb421e83c906950a3e0d98ae70112098c14783638c362efa147c019007a18140ab804500560524147869105620d8c69380a90202188c0c7436387ae0f546978cf31a5506ce1028d2c821b)) (q (ReplayFast.packedGroup 6 0x29c0c3812d027607cc5a983631819019e00780a7000603940b9806702ae3632033c00f000612ac0b9806703a604fc0aa81591abe09a40cc802b008e0b847d28d8902662f2a0e9c0a7033203940c3818f025a04ec27c84f3056a2f2c79382b11abe074c5bf82790c661c52033c26901ca115c0aa85731b7e13e40c5812d0276019a2b9c201066e2fda22bc0a71ccd074e134819900560b840a5801d043e196432d8f071d9219f40e9811b061212bc2b98e12856b02bc3f24173801e000c25580a701ca0ad413b815702e50ad605380e5056a115c09f815502b218246af445781ca061c0968d5f033200ac0a5801d0c7202bc6c2864917960f5406e84571b110ad613481990056011c15a813f02aa05643048dbd1b820f547388f3d043608e474d8b8b03e6090c655460984d2066401582e1003a087c32c8f070c121c4215ac0a704d2061c096813b00ce09a40cc82e10c72087c05786591e0e0ad45a4836303e62eca495cbf107ae2fe2099c0af02651f9631c8dbe8fab09dc0e8406783e6019a388cbf107aa2fd2304c2b31c55100600784010c111ba61598e3a8803003c20080028cab03947c846499abe36146bc83d30039100607281b2851f02bc15981339c5a199208ec1ff1571019e5c5836319550076023826b05c23c3a001c00f0956000c04180670266304c00e8ae7011a02440428c491a4e2dac74d813b04a63974648815702aa065468f8bbf0566047475d81cc803b003c00e81338006019c04184ab033204cc0468091010a10046048c3316a63a6c09d823909fa086c72e818b0cb2055c0aa81011e0e0a3c6124401800604cc042808d00ce020c255800f0c922d6432a8b8b16fe055c30d81011692061c09684008cab0664170821f0cb23b4c783811d056a2d22324c00302660234041800f0c9218ec0ab813b0dd239e40c34649800604cc048808d0956019c00786490c7718ec62a464983323a6c09d8239043619647698f071c560ac479386490caa19767d28d5e8cab040427e818a8c9336f408e8bf08c77080463d45758832016c14b42c787ce0dca099c00f048a000c04184ab001e15d4099863b1542021c5628afb0c360b1c555463b83fe197413b808302ae03fc0b9c18f0bd60ffa099c65515f6020c30d8aab0dd22b1404a8b2f015e09dc0f98ad1033201940338083026605cc34e82dd062a01f40b28b330cae3b4c78380cf1dde1104222851f06ee2c920b9c12d0c76017c11c83c304362c6432c80230c9205ca374c1571f8519765bf808718a9195e03380830cb21972327c6d10d66122a320cc55012a36122bac4ab0006003c2ba860995f6080459a457583fe357c0cc806705c2087c32c8f07010638ac3208fa287fb109c24542fb893e05d20b9c12d00ba08e417a81ae8007000c68b800301b6003a07cc1951e8e3ad40e640db840234b200ec1ff1a2d000e255800f01b6000c00e80f916a600641348199007a181478682fa81f3007460f809d03e6303413b82690c6633b200ec17301f2007409f827704d215d20b9c0f9003a05cc09f827704d23c5c7a340f9803a04fc13b826919fe18147a380f8803b0ff400e45f187aa1a4200ec19904d2007416fc2df043d15d667f86051d8d0ff61fe860504d20664786821b0472027413b829687fb3d1c07c81738aea328207cc1f30402330a001c0db0956003c0018c2501f20ff42f881730c0917c63048b528ab313cc0c743fd81b6000c00784ab01f22d4c1348199003a0bee10d8243181a07cc60f40f9984a03e40a28c0902e618147a38c0d02763c820b9c26903323b147868e2b05f6087a07cc0f91812307c1fe81731e8e07cc60643fd813a09a40968f21181a3c2c67640f9983e027461282691eda2eac09d80f88007036c255800f0006027405383fd17163184097826906c632ac0f98d5e87fb188c134819905c2007410f413181e602ea07cc15501f1042e0b18da481f303e40c3400381b612ac00781310006052c311810b1716006401e86051d8a0ad671582b11e4d042e0a5862304d2042c74d4003801e12ac06d813104d20664023802b0006007410f82e11716006401e86050c0e182c76286910c26190c71583cf05623c9c630812f009e05d41d684df07fa107c6de401d84d2011c01586591de23c147838f33007a3bbc1e7801d00320d6c28f8b9109ae2e4a001c00f0956036c00182b51abd0d7e13c8296856b000c1af8269048233b2001c2690332011c01582e10006087c09686591de23c847828f071e663d1c01e8eef079e00741ad851f1962135c65a413184d2066415a8bd905c2000c10f812d0cb23c147a3803d1766006409842b584d2156475c82b31abe02bc15a835f83e632aa15ac2691d720acc0cc80470056006c7a386051d9a3b1434885f1019e3bbc1e7832108820d7c28f8fbb1b6104c67908b48821708e41298ced1955036e255800f0216091406d806f0146027405380ab15422b14597812f0c9e050413b82690332011c01580af0d3a0b7418a831b0562195c735862107ae0ad206dc0db0262193e555861b15f50b1e0ab8401025a3f02098c0af029209dc1348199008e00ac3278ac502621a7416e82c70cbb18cc10d41318c9e04c4562464f829209dc0ab8401025a07440ab8b971cba2cba31bcc6b18e918ce11c829681b707fc06d4569828205245d741d184d2) (ReplayFast.packedGroup 6 0x2efe0538bb982b202025d9cd710702363a5d7c3f506ed2eae139824d172f06741174b938e261bfa5c8c51316ef38fc2e04b3380622cca288c5030a211e9619c833d0f492dd62f5831c96bf16645acc5fd0e0d2d263808b378d4210d2599c03508bd2c96243838a963317a418e4b0b8a66077a08bc149015e045a576cf3100992b9e0fd8b3c95a309f40404ac58aae39ca314c0291da10866130828b0c52086210dc261032e08ec10d42918b2a0a4255cc15b01c52aae2288aa187e60dda36cc3ed0db124ae0a18ed501a11f9635b871d0d6a1b742b0854b0b42175a3eac42508691c56364871c8e2315842ec46e987ee164236cc33106e51a7628686898d961b82332c0a9031d196e04f80608cb30cbc1a546578732007232ac6a10d9e14342d284328c971a8421946498d2e1b0a320c0d708c118de31b854e8c770d2428e454f8ac2153a31cc399092918de36b86948c671a84252862b8d86138a312c123092d123e251848e8c47109c74686b28c371c042e1460987f2138a2bac049008e153a2b4c18502fa0202279c2290aad12ae34d86b488af067411844018092011c19b43638e061b821aac40b07710cde28185508607109c248400780561a243438eaf1dca001c7ca42df865a0dc215ac6d90a510a3e1708308848b0e9c77e83aa843f0244042808f16ed08760ac80a91f0105b67d48302826702241d980210e1d04762628494821b056c09240db809a04340ba40cd81e63692032c14d0566033200ec4b90929003e0a981350249000e007800301b6345a001c003003a00ec032406782aa063a032c00f048a047400e84ab0006003c033806515f60074041865500050196032808304d2066407281ff158a021c0b68171154204cc555861b16160b8410f865b0cfa38ec18282b10ba2369403d807d02c62ccc2ea8063166d04ce0ff833716622c2c13b813309ee15d2099c4f71065019e08e801d001e190403381ff012a2cba08ec11d026505ce0ab818e823b12ac1348199001e04740b98f270c3607fc158821d161505ce00e8065010612ac1348199000603940078e6d155602bc0b9827702ae061c096869d05ba195c325831482e702bc0cc8b0b02e618e40ac8f7682f30fd4199417384d206645858b3305c20acc10f86650cb2196c769867d01a612b418441339cda2bea033c1ff158900762558269033200ac023800301ca003c2008067003a30240738c1f186a2eac30d8f39184a30dc0a28173186604cc0bc8c3107be39c479e821b047201ec0e8c0ab052d05e622a82c501bd04ce79c8c3704d200ac02380dd08aa30c41ef8e711d5e04ca0b9cc1f01ce2eac30d8c25028a039461a8f39186e09a40cc802b008e0f542708e710c423abc79e86bb043e38ac15882fd01be110425b413382f2369200ec067080212ac134802b008e000c072800f026600740b982df0c3605846d280dd1b1231546c382b108aa051c1aa417381ca0d8c1f4816504ee15a431d80e717e6074427985e517f20f843158be6803b003c00184ab0802019c0b9801d1abe08046e1401d81ca04cc14781670c4609a40cc802b05c20074312821f0562196432d80df1e0e19f415a845508ae18241f183df1be918266f883e11c25115e7dc84568ae7016c09e445780fa395428f8f94851f188c134802b008e03941478da501ba0ac478486251b7e370422a83df1b610a3e31181990056115c00e828f01ce2fd41f183df17f22f9c13c86fa851f0b8413481990056011c5d7828f18f105ce0338623001e000c2558401026602ac1f4817302c6115c2b980e717e613ac2104573833209a4170821f0cb619f432c8ed3175e02bc15980d30cca31dc1848441090213ac7d6417381ca05cc79c82b59b0e080470741738c46115c0b982b489e713ac1f48fb4856b066413482e1043e196c33e8baf015e0acc3328c770612120427585d11f4d04ce15a813302c20b7e31d817381ce2f2c1008bf682670ad413481990056011c0b981330c36362462a8d85028e0f547388f3d05bd04ce13b85690266039c38881d0826709dc09981d082e70ad4072817306c7186c79c8d8682e70ad413481990ad21f5413b817301ce2f2c49585e505820c720b9c3cf0ad209dc5d78ecf0c6e02bc63b84510636137416e8172856b09a4015804701ca188c1b182b5018a058c2798dbd18c237041ea84e11b7e39c43108eaf0d7638ac77782b10b720aec06f86730882115425a8db1090a148437b44f3833200ac072801d0c4a0ac406f84f308aa15cc1ea83df1bdd15ce70483d31be113ce70383d51c190ad61b1807d0c4609a40cc802b08ae059c170801d043e196478384f301ce2fcc5f883d317ce114413482b51ddd13ce0cc826905c2087c32d867d0dd22eba1b1c0e506c6369406e82b10c4a36f46df845506fe36c210ec2e104390d8e3118269033200ac023845705c200741b18711015e039c15986651c5a31e21b1c4570c460d8a22bcc6101ce2f621b1c269033200ac170801d043e0f3c32d867d1c760c1415985d117e20f4c5f98bb917cd0ad628f837683a7115406e417389021992099cc7507aa31e2033c4ab04d2000c072800f00ce05cc6198133014e01f47b58c3482e709a40728173184a055c099417384d203940b981338266307a0b9c159186e0f540b98155175505ce134802b008e05341598f088267)))) (q (q (q (ReplayFast.packedGroup 6 0x2c9a273c4e701f21b0431786c580f201b4017842115ce2b4a317c07900da00bc07c86c10a43108457e44e781f20b5c360852109ce1b1431780ed0e0600bc55d85c50e8e04243904abb81f21b0403c806d005e2a8e2108b388e43040c55f471f806600bc5718ad90f5a2b6a290c07900da03e421086c1005e2ce401786c116762bf416b87ad02122c6c1918023167a1484292c06904022bba034c031005e2ab40a1803315c206540498069018d14860178043008a1c7c5518abb02de04e439040c784c600947998e711a3e17cc75785250a4202c40e685f7018e1bfc2df874680d300cc0178ae104c600c4556814300f201d4012806907c20d6c1ec8b3f1f2a2cbc32686510be619f40578abb0926136409582dd198103e636082d7006600c456f8dd501f21eb40848df31b620df46fa808d1a4e33d45f0819501ce3d1c38f860504023b146a282630dfa0d6c7ca4705808a1c126fac2d70f5a01e40368421021f043c6344db1821201e403680351b6210840878c6c9b630b5c03c806d006a00c42108be901ce36c43a34df395be37543608df306fa07ec03c806d006a108465b4df381f20b5c56f87ad0d8237cc56f81fb1ba937ce03c806d084232ca07cc6c11b6203e262dc26d1ed91cde1008d5481f3375456f86c105ae01e4036803318b6108468281fb198e006c0ca82011aaa023c1318df30e8e00f407c82d10c0a1cdc7628f949be700c45fd807500da0394073818f18fd375656f86c11be201e40368dd49be30b5c03c806d0f5a37c41be84211bc937c601a807900da10846fd4def884237da6eac4211c2d043e03a806d021d36c621185c48de300643784adf8d822b7c6d881031b3d36c6360807900da36c26cfc2d7006a11fc21e8d9e95bf0b5c0188adf01ca34a41be8dbd08fe10f46e0cbc701ce31426decbcf01ce316256fc6c100f201b456f8db18842363a56fc6c105ae01e403680351b622b7c23f843d084236326d8c2d708ee10f401a86c11b3f349c6c6cd7b1ac30df46b74adf8d8200cc0188013002211042338d8b06fa349c6708bcd18ae35bc6c9808d02860d3c00485091946006c7a381950c0a181c76686470df203440da80af05620acc1538c21054a0b946b0400980262b7a003c00700120d9a6c5c0351a4e35ea6c4c101031d357e03a806d031d354e2d485d69a8f0e642aa492b856609b44954c7380b60f32566c545040207ec28f8ae9159a2a760ca8d1e8f5b04243d6476f80ee01d4158831d0edd043e087818e8f5b10f423f4725805e010c0248725153a0f0457d47459a9a2be2360c40d0f250b5e3d685c70f5a1b043a28d4708ca01d403680e5031e31cc05f82d71aa300bc5814d4780ea1b0403c8d470bd2136a639c03500620dfc5f780e718e51d163608d470f5a01e403a85e909b611b43a24d4f8a021432063c0c9018e3b026a6c37f070235aa6a3c035005e38141bf8b448f5b1b043d68035005e350e5a0837f1bfd34de01a803106fe2fac0738c6e8e8b1d0c20687449a1b3d1c30281cb0d211cde03a803500622fec6fb82b30a4637146798e188d831cdc36087ac963300d4018845c8e6f1b040198d09006230046978d0d00ee01d40368d37031e321407382d30e6e0acc58c8dcc9a6f0b646864d2f805e2d02686c6c10f5a365a62dc07900da108470a47ad80f201d401a80310bd2117426d478d81ce316a360c6c10b96039403c807500da063c210876a8edf00c40178ab105662c423b4cd0d1c0a148c71246c18b8e1cec16c846d08e617a46978d2d0d821da43b746c18bd234b403a807908da136c69b878d0b720d7403a807909b600cc3da87ab0f5a138c3608e350bae148c6864d37806a35fa1acc3590e3934be03b8075006600c4166829f063534a601a8031005e2f2457c80e718a51db60e1851c8ed700c40178bcd15fa039c62b47698eda1dac69487689a5b00d401985389a5732443154d29884a3a5c27186a90d81349e03c8d2580da1082691c5530a69001e13180069a3f098c3864d1b88aa03f406e4d1784de3e52689c43f017d340e734837299ff0fd41b94cfd878233de19783a299db0c8419183a307822c6a66bc149015e034a669c029029e39c202ec09b026e0172662c32f002d330e07780dc998317442f28305161932fe1c8811c997b04ac09e46d78dba1ad2333c6d70ccd32d638086cf0a1932c619e8cab8a061432650c4950db21182336c33b0a19168633686d30a1e168464cc5c11d320aa2336c66d055132562518c950b4a168c2a58eab0bad325625187e518f1324619e86548cb3196428b4c8b87260f2263dc3cd09ee10fa34ec5610a061a742a54c798946122a63bc55f0a0a152a63ac05b04b131ae144859898c32b6466d837d19b9315636586ee989b346c5c2823f1a79310e24f8c429893102c1c48d84988f10242cb4c4381962f4261cc5a7186f1a9c21945778aee1af47384c3585fa0c625b8c24304762dc25adcb5b047e3252619c5030a1d30c62d78ea2984b0e242a54c17884e10d2609c5bb1d0d30461c48550822b045460c46018b5e30422fdc5fb0e310aee30082ba98230aec606c5c30c0318043854c098d4e2fe63848e3097ef309c631812f17192fd62b08d9e97e71b4438c4bf181ae38e421f4be784da05447724bdf9c1a138463b4bd982ba0b9c0924bcb8b6217625e0c1570101) (ReplayFast.packedGroup 6 0x352a290c37f0a4213c470b87371b1d14866cb8e1f04023562277c07900da00cc0188025011e13bc1bf837d0a4214946cb8de71c2a300470f81fb09fa10746658c85075a0f0c00d814301f22e8a292c5eb00ee01d401884f509e231fc5fd86f505620acc18e8dc48a4334242788d0489df00d46be832b09de00d465c81fb1c0113be29285ed0bd600d42778521032a098c04786f509521bf439987351d2238dc7454525806a00c45f544ef8bda17ac27745219bfe13d463744ef8f261e5c3ce8e910b5215ac71b85d68653034c0348035005e0ca4594833f005e34bc59c8b4307a607ec56a8033005e2b8c0ca8b4300622abc03b8075004a17ac2f684f504022b245788143012a098c2548b0f063a0ac40e68f071dca1ccc39a87310b2a0c62254c2630286009415981cd0e463aa2223cb931d210cfe0178afe865301a406984f11a5d043e323866081f3098c0ca82490e1e01441ad86151e0e3e52069c06909ee03e40348033006200bc012810f06522cec5808b4515ca2ac41bd83d30212173458f843d03f611ec56b84410bd613ec0ca876f1596050c04a820115e6098c0e686511e0e39ac772800501a50ca62768068860f1e943d0833b0f51043e07c8069006a00bc2768b2a81f301a407c8035006600c4087838106fa0c1c231847108de13dc6fc8cf917d213bc636808d01ce050c3a3873f0b5a16fc37f8e350d5211242158741097a1d2462d85da860f0df41c0833509ee00d40188d8d1bf22fa408484ef017e02f463682af025a02340738143060e32da087c06901f213b408741b580260d3c284808d006a00cc018837f1792360466e81430012327c00d81951e8e181c30586470c8606d40ba82a717310c8e046803117c232cc0a18306856f319c1bf8c68821f00d415b84fb09ee043a15bc2b7006a00c404683231bb635fc5f6843d0212050c05f80bd055e04b41838cba86470adc1bf84f7011a00c46f18d9117fa386c21e81090286002405e8cc9025a0c1e2548f46856f00d401884fb09ee13b408780e717da0dfc5fe410f99020dfc638406981f20b5c3e2862f065201a43df835d0b561eac2df87010d420c1c1bf837d021e367c23382b6821f00c43d681090e86349c5f080e7021d0c1e31782d7065201e4036802f088e03e416b87c500d21efc19485ab0b7e1c24318862f0e5a0c8c3d681090e8603ac076830706f60d5c16b802f0d8a008c693833f1675104604980c6867f00bc6938524860f050c16b87c50f7e16ac2df86ff1c6a1c1c347835b0e5a00bc012871f163e0e1429180951646080457482630c4219f418385d70f8d0c1e13181430ba2179458382b3060d0c8e07c82d70f8a01a43df83290b5616fc38086a10c5e00bc6938afd06f62bdc21e82b788761e9a034c3290c5e03e416b87c50e5a01e40368035006600c40178025056e01a419a87ad087a1c7c5808aa508ee1ae423f8441157e039421087c30a762bf4208855d07a624ac57a83190bca1f1a034c0f90c5e0ca415b807900da00bc0348af706f61482034c0f90c5e0ca436082b705ae1f143968031005e04243a180690e3e2a9c6938b1b07a61f0c20885c50e1218c407681430a7e2b32034c32905ae042423e80350062118407c87430c5e1b0415b87c50b8a1c2431880ed0a7e1f143e185c50e0e17f403c806d08420c8c1bd872d005e1ef419f81fb0b3e01a456946c1856e0b5c03c806d005e111e2238b2106f6108459e4447805e1eb458142b780f201b41bf82b71be210846c942b78026111c21e82b6888f0df41bf807900da00d401884211b1a2f84084874301ce37d2194c62f01f20b5c3e2803500660ca41bf86c10f7e2c643d585ad0b7e1c1c2fe853b0aba165c3e14443805e2d0a194c3290c5e03e416b87c500f201d4018802f16822abc21f86c10f7e2c643d584db0886111c2df8335006a00cc38087070d1e0e1429d857b0f861f0437b84090a061e8c1a487bc8d830d7458c87aa865318bc03c806d005e1b041948b1d06f62a8a194c0f905ae1f143d3833506511b0607c82d70f8a18bc1be87a706530ca42e2462f80f201b401a802f0c5e1b043908b291bb20e046f7472185ae00d4017847f02122be46a68d8a8d831c8431780f90d821d0c03c807500da00d4018842115760e045ee80e7031e319a55dc07500da00d40188be901ce063c63647218e4218bc07c82d7006a00bc57c81090e862aec01a802f165a00cc56e803115522be43e2872d00f201b421087c30a8a2c9c20884030a3e07ec10085c5159e2bac38481951a3e18c40a180ec957700d40178af9165a07ec28e4721887e18be07c872d00ea00d4018802f0c5e1c8421e832b1c022ca46be8dff17d607ec0488cb90402352c131874f18de34dc0a186f50dfa3db415883d71b6a33cc701474f80ea01b46c4472185ae01e403b803500260d3c3908d7d1bfe380429f82010f86352c2ca8e030bbe1642390c013069e1cb401a8033006200bc01287ad08ee1ae457c8d2919ba2f242208c530122050c6c08009193e3d1c302853f1d9a1f0c3df80d108063432317c2d71a4e18ba360c0b5016e1d3c17a87608c5f00d46bd87ad1bed0cae01a803319f50ca638086a108750ade29f834e84df148c1378ee50d0e0d9c006832b06523c0415b84e78b7e17dc37f40f989be03e4360807900da00d401784e70842)) (q (ReplayFast.packedGroup 6 0x960028001004a001c0488069093a00d401881090b9a06d2012c035005e2cb4590837b1679001e0008005012200d40178007004a13ec5614025805e009427d8ac0804b13dc1bd802f09f62b1a003c001000a024401a802f000e2be457b837b09ee2bf2003c025000200140488069006a00bc0038b2d007213dc0178035153e2c5c59383b5079a1dd201cc02f006a00c4554807700ea13dc59385eb07aa02540fd8201159e2bac0ca826309522c24317831b05620b3c16e81cd043e19340968ec30272045c55b400780d20244002800109ee00e42228006807300c40178aa706f62ab2003c0690efa00140008091004a13dc0848463017e0abc28e85cb07be051c0038039060d001e0178b21163608042a28095011e2ba428f8006807301a424e80050002024401284f70212118c05f82af0a3a02f42e583df028e01e403b806d005e0f3401c83c518e604e414b8497011e2c6c6768ad315de06540118410811f0dec04a8acd164100ce5ac8596804b00040028091006a00cc0178add15b60dec27b8ae08003024401a8033000200941c0808f19f213dc693408f8122023c27b81c8843f030423880ba839301e4692808f804a0e04000809100d2127401a80311af62fa46fd8109029e17341008d49011e06d6230847c811f098c0478031006a2fa403b807509f631b407386f50bd63db4158831d1b65031e1248050804b0004002809100d200d46b58025018e06d427d8c66836b00d46b5810900622f74073873a818f00d46eb810900622f746af82b709c2039c3a140259a4e0014000803500622f7404884f918ce039c1fc8d6b021237741c185cd0d1e1d1c004c7070b8900060028091006a00c41be837f001200940008d8d03922f1a000c025001200ec072837f06fa01a41ef8005012200cc01880c717c233d46f2814f088a17340da872903f6080400040c7812213dc012c00901ca0dfc1be8005006200940738d2717c1009603a806d1a4e063c634400986fe0df40348005012201e403680350012031c6c684210066336c222814f07be009427c821f18a211ac23a808d0f621ca431487b304de17145ac859c818f0244084800506fa0dfc03480910012111424e80c70e7d087e39f814f09be11a423187470e7a171438086a1086e10a421380cf096a1a04316400980f201b4018800917c100066598d45032a00020e4c0e709f231420dac37f06fa00140188be1006633d46b784410122137c23180bd017e04b41578cb3032a06d463480e7064506d6034837f06fa00140188be1029e02446b785cd006633d41ef813502760804616821f1a8a0114000c00106ae347a063c035036900e62f5804700921ccc39887270e6a17142d48ea30e021cac36f86570a9e1cba000c263011e00940008ee501ca00e434380c706ce002c0e48f00865306540e64005800a024421e810900d2127401a85cb08f606d601884608037159c293400d8bfe1712002c09100f201b4002800989ee1082002c091087a00bc0488069006600c401281b507be0cac57e8bcd19c2053c2228d9300120ca4651876b18ae006c046803d0c0a1a1476680d10df200140068d0d06cd0cae03481b507be004c1a583ad005e024424e8035006600c41bf8d5115b22a943928329029e111455f809509c20cac2e385eb067e118423d433f804a0394235892b0f6615ac3da432b805e0ca455f8031154a11140a7801306960eb439283df005e00c4552803315b200942e3847f0f8a0394137892b160a0c6457a85e10f8d06d60488069006a35ec6c0832918a613840da4329820613ec2e3847e836b00bc01a8af91a5206d462940f98bfe10ca048c069093a2ccc0198031005e0ca407c833f01220cac1ef844315e22ce45578ae3012e098c222872903f6334c56a8eaf032a073415882b3161e18bc03a806d1b1213ba195c035005e2ca2048c33f0a4a00d4700832b093a00c46fb8d4b17d602441ea8263029e07ec65c801b0bb61d3c63784e10e5a1bf22edc07500da00d401284ff0202061c096813b172a010c1248f628a4b0cfc24e8b33006600c41ef80d306fe34145fd8d5503f6053c222808f0c52331c39480e50072065468f83570b92031a07cc32900d201e40368031004a18542928d270ca20df433085db17862f8c601808f03f613f45da841d1762006c1d683c3028e03e45a545db80d21944222849d0bb5198624e8b33006600c45dd84450ef9194601a803319f600d40188beb065200d46a586151a4e00d432880e709fa31ba328c2630c2a023c034814f1a4e3ae47b682b1006a36d4317c07700ea2dd2314c3df004a053c22287290003023c13186910c521814000803c8a4b01e403684210c2a00d429280688c2b01a424e8035006200bc5948aaf088a176e599877c8ad709bc18c432980d200bc1948aff067e01e40368035084214966be833f093a2ccc018802f179e111427e81111b7a1cfa19fc035067e35f41bf8d8e86531494194444381a6110a292c07900ee01b40188201084210740f9829709fa0eb411c856b088614841e18c87180633342928ba48ad700d47004525811a039c00d8f471e620142290c37d1bd113be24e8b33006200bc5648b39155e138422287aa86530a2410084430a4a034e1bf8e1680d301a406984ef065109a61348eee89df00d427785211afa149601a8e010402) (ReplayFast.packedGroup 6 0x229c616875714322d923abc75705e622544608ca387121b023abc5a905e6224c1c486c10eae0ccc5f44c9585e622ca453c6c709a622e445788a716e932067288e7c8d8f1b1c5994c6f893e2b247144c098b660d661ac85d68c930cd43248c2c9433286417988a90ac2102c6044a1998de2862604c0331d21224e33b88928c932c2c59f84a305e621cc1c48407076e192427146c7967e30b43ec84a305e62c2c3638c090d8231c61c488728d8f39f463883f90d8e17f44418c798ac2165a638c6091cf931b62528c6786b2354a604c8930712224c251841917fb101c7044be3894a27225c9c38917252f865af8e909173119421f48ad8ace165a452c5390a6e22861fa83708fb31f641f7830709b2226e03d81651d05225e29e8c088fb32c2c1c386251ce6004c61682f318da2f8c63383a7075201f41f283f1002a1f1c56b829f08e6038c44d88c3115a22843ec8897093e102c5fe489b9172226c5f088a49173128c3608b93117131b6179888705e630b43128b0b18da22ac4548c6f8ac23a4438385fd0f7d31b61c38c698d82220a633c34918b7145c628c5c7087d1f9621584ad0fca122a61bc4ad0bad30b6179887a98131f1c29c83f10506163a5fdc46d17e315042e74bed8a86173a5f4c2a3002d006e1ae801a917f1acc3558e8091771aac35944a182e212841338ea4914f0bcc45388bb1e4622fa093c135024d2f9e6d284609493128c5244be388ca11625f0c4a517252f7605a847c94ab12b42518a549787170c38082f30d6221ec43c8e2910ed2eee20384e2976b0bcc43f4a4f895a293a412c4ef10492ec621f8ba3865e0d325ccc1b90a312e5628186cf0cd92a760498a9c963315b458c8eab17952dde5bb8caa97272c647558b7096370cf436accb1186e1b52579caf305ea2c6a579caf310451ea63d4846d08b122be17988ae96eb0bcc45e4b718ada16c42eb4b6585e622aa5adc3410ca92d2e17988c4916b0bcc45a4b4185e6221259fc2f310f12cee4768b3385e6221a3ecc8691142032c3ec4aeb95d61b52597c35d0b861c1c36d85268d5b14042d58e4088931b2435686a70b661094252844896571b6422c4b27910a0bcc4754b2385e621f258fc0d708b52c6e179881e90430bcc4104b198a0a15b42a54b1785e621d2585c2f311012bce17b884a95e3077429c4aef85ea2382576c09f00bd2bae353843a95d316b44eb46678cce1542573c33107da0e92572c32f0e5d2b8e2138aa695c317543cf4adf877a10fa56ec3e508411cb6396883495b701f418e4ad7998a10fa524c4a514911b2e37086cb19552b4e128824f040d2b3e03e8da4959b16f42f74aa380f601f45514acb82ba0c6a564c6b10c552b1e17689849587109c560cb490b892afe46d82ed12e92aee176897a94cb15b45324aaf85da25e2009c013155d2ade09e80bf01522ac60bd8080955f01e41d54aad815204f2554c6b70e3a175a553c5050b56139a552c6a70da92a8e11b80150755180e2d5860318ed28f651e88ea8e071ef43818718953f11ac22c4a418a7e14d251fc53f0a2d28f617a883c8f631ec4474492b8e021712414c33508711eb63d688ec8f8f14f429a47c58a7a145a3e1c6df0f831bb42cb47bf881a165a3dec5b10ace175a3d7c7af14811ee6206859e8e471c8c47347b5841e093410647b3940a159c4fe47b185ea20ea3d7c56714791eb617a883e8f5715842b68a768f53118414f8da48f4f109c63c4449886611241bd84e28f4b0cf43d1c6550e011e8617a88268f3b2ecc57f47979d4210ea3c9c0e302211df62818e408eeb004403b82368edf30243ea476b80f6063a3a7c55f147d1d261ae85268e8f158403447439d421f523a0c33d1ced1cfe03b80168e7b38d439a473b8a7e146239bc56106311c0e3818e908e6b159c5e5473382a60202398c2f510651cbe0df851c8d131a242874727837e146238fc7270e3d1cb60b787ee84f7236c17a882c8343068413d82368e570a5412e4729923e15b4493472785ea1c9617688288e470bd441c472184fe163a38fc82305e2234a37ec1530319036e04380da803716c400d46f596e22d6a148c09705211bce0158be68d8b119c5f8428f84d60a3a292c5ad0a4900161fc8004818f007c06345218a423802360c56119290d5e1e88356860f057c183403182be00c20aac15519851a1e1418b0a8d0b05946794681810a1bca330c4651631195e13d8e42846301840388073046200541d2465187ee18d613f80808c5f102c271462d85da1dc2314c2f30ea9185602487af1c521ee22ffc7d50bfe38ca301c3630b85176e2cf8b590b89167626384588b17131c24b458985da1f6a2b5c97505e220b22a7c2f1105d1496212844c89df0bd417b885689ab16dc2d685b3152900161bf800481a72d0c0698e008647006419144a99d760342221c09900bd10a6113825a8823057c09240698b5201a21c5c32d0c690d5e19283af07150cfe2968cfe8657068473f4323810a2bb401e430787de124c26c42cf872e155215bc32f0532344a137c2c50199087e0cd81de8393162403f858a836b08a412b40f98b56140465a85c08123148c68b408f884e10ca034c6030bad00e624084d48063124c0934025808601245b240078b8a109c07c40059bba0e046fd400180f201b400384210002001401a802f004a2be457b837b15f9))) (q (q (ReplayFast.packedGroup 6 0x92c312889b09362b9c1f784db017e11b422e80f317d918ae315829b0bd2003220fc07d083d22ee45d8e28921b0fbc1d349018382146a47fc56117c118ae31585ee911f0cd41e2462b8a86223c14d88e10c560a6c44788df111e23b425182d7122518ae315888f05362362315c88f04960a6c31546338c6639da315c8e111be18ac46d488f854e223a47bc6b30d46023a447c00d0bd2223a453c42b093e3a02447c00d0496229c47b81230c4a127416b8913111d23de4538c2d05e62ccc585887911ee21cc1c48c6891ef1d4c48948f38816166a467c2d30b9d1bae16a85ce8d7f1afc37548bd8abe29e2453c543001910ce312849d05ae150c489400d849610cc091800d114e22f42f7858b11b6189424e88e911b2102c27188dd0d8623362128b36917b229c47048b38ac216d42eb48a7914e2d02457c31d1d0522ae1f783a4914f10cc091824b114e162c58b82f30bfe21da453c4330c4a12746168b330b520bcc451c6771105225624e8624911f196424d4861915a2d6474e485f91da328c46c485383ae14e2219c00d10be092c14f8861086623dc47f891110c6248a219c85f001a092c14f8861111e237c46c8427067210cc04783890d4e2fe4467462b884e0ce42038433011e0e2435088530c55223e42f824b11b5218647988cd123223ec453890890bf0a7c00688af10c20bcc42f88ab117a2254431c427111d10ce19c84070865217e1798863111a217c2d783390f2d218e1798873114e109c431888f8672101c1c4843388660edc34d86a490c30bcc459888f10c2228c453c3390b5e3a8404748978672023a433c01506951d7e19c89a68027131c312400d90ce23ac43389010bde004c453858b112e0cd41a2875f0019225e2f78013114e162c1258a3f112d219e5a089010bde004c4538867147e0d1448648678b16219a3b1c7630a39244e28b834517d1229e3b188a68ebf109c3af8be8921b14fc6968be89203092c46d88af84962c5a453c1230496145c29f8b27112f192443388e711be2b8c472486796160bcc43c8ae310fd192658b88da8723128c73d400d801a10da009c013024618941c8864909350e4600986250246226c26d839109351f961f784da8027004c3b1c3450e7d1d8670b8c8709c2387a09bc0a91d3d004e2f7824b08ee004c09b80be802701b4009413784960a7c5f485170a3a07ec0fe87610ec6044474d8181026e229c1e647639572038c03d8e828ec30c3418780e3022204d474d83cb079a0e3c55b413787960f1409b842100fe3a0a330c5a90b5e16ac4b5407981ba0b32009c07900260ee621083c486b306e428e424b81720ee4125834706b219845f44359849617a41dc834904961064433835909a61f9444b88b1081a10f470a424b81720ee4433834706920d643b08be9053e092c3b147618ec22fa2433c6250246126c1f788ae90a72494251890c877324042f483b88bb73cb424f8ac8877302e448083b90c4a131c38543b986b20a7c43385db11d6092e47488c90b5e237c2df87010e0e239c34b85fd11b2102c1c4859f0772092c42545db921223cc48a88531232245c46683890b5e10242ed85be920b14142af854c91a316bc2d688ca90cf240414f870b10ce02d473e83cb00ae108403e84cf07ce2f9a433c70b12020d6414f88e1016a39cc433849d11d60a7c1ac842391d2108c464486788c2219c6d2807b061e3a0a3eec905121e1f7462188d0918314e429a81db0b1d225e45888c1122639cc44b491391ea243c490838917f9240662d85ee916322c4489849f120d230648288f5121e2484493891f093e2e4a45ac5611c3a22c625284a31201176e38086970bb6092c1dc4033881200ca453c38f08411f96484890311e6245448d891707121f921acc3590f8f0d1c39fc00117d119be6318dc509c237321acc359185a19bc3128123099a131c24e849b053e02d43248ae704621a1439f84190f8e0bcc5858873110621dc43f840b06ba157c6fe4893927a24ec63b89388e7f0a7c39f8b410b861d5e2d785ad12611cfe38486c905e6138c439840b110508c674182eb00e208c40c7813c8cdf30b41ac829f0e7e19bc3ab80b51172133c1d38419054e0b6c449475786b217a4385473f985a10fc337875708ca1cfa3abc66f016a0a7c61682a705b61d5c20c889111270bcc585887910e6312444148919ce60e9c434cacf08c11c2e5ee843e8cdf0d642f4863b034e0aa4337870b0b8a2d02433c11f0272369475683ca8e7f0bcc585887910e6220c39f88768eaf2d043ab85af05e62c2c5e18c7110f11d5e499892d126224f449d873f881a0e246374713813e1082324c123072a178c151873f1d050d6632486250246127424d83ef1136136c45788b9053e0d6445a8b4b05e6230c43484238b5e19da1acc6490246126c31283ef115e226c26d82a3053e22e424e87570846000400b839516ea0bcc45388c110ce102c2b085b506b1108e14f85a90e2622441798893084615842058c66884721947188407084522462e1870905e61b245dd88908e270e5400b80771d223a0c37f82f90e251d5e32486250246126c1f7889b09b622bc45c8756915f0d243ecc32f07491d5e24e8c950b5222bc2e186ff05e638d445886c78ac2354a324cb330fb21b1c64086490ead229e17988948eaf1f643638c8109a6127445c843f08a2) (ReplayFast.packedGroup 6 0x2cfc17980b50a0616bc40085c30e021b7c451829f093a1214241854b0aba179c18782e51b4a3ab460f44238536108c42588ed109e23a2211c29b10960a6c46f829f05362324281829f053616bc71887010dbe1bdc2118503093a1214241854b066e157411e85e7061a0b9435d8c1489cf08c422487ab053e139c45e887489cf0bcc11884490f560a7c14d84e7116a2132273c23108920a6c2eb87ab09ca140c59d85a911b6109c19e8c3888930a6c48f86d684631d4c14d829f0f5608c4224875b11a2140c27288dd0856139a3adc7d110a11126224875384621eac281829f0536244c2d3c2f3119511262eb82310f56140c14f829b11b62cec45a88d109ca109c46e84490b4d08c614d86d70246226c312849b016a0a7c3ad84cd0f560bcc43b875310b61f4c35580cb04620be4300475b91360a6c36b81230c4a126c05a84cd0eb61aac2f18230924315842068e7a923f02d414f82a30c4a048c24d8013099222bc03b8071002e063c1ca891980c204f2465c8770856200442d484f8ac209023e8c84f1092127c2158e310dfe1aa474080b50fa1230e13280971d491d0e3a185be8f0338c43a1c7010d9e32c238cc5b50da11b5e09185d7053e226c312849b099222bc03b8071017e25ac5738061027a040c53c45d78dae00342eb89bd001a0a7c49b85af0e323a8c4ed471980261d0c4e646d78bae003410a89f88baf175c14d86928baf1e0400987190bae1b5c14f88bd910221e442d8503084e200245ac8511862212236bc2f30f02004c14d800d0dad175e3c085d70e3103a62e287090c6203a242fc6830c211b5624e892080131b4c00445d7842a281c00986d513c509062eb86ed0d9e1b7c619824115711c6642f829f0e311c7638e85c48f7312742ae85e68e3321d449785af1c621c1c2fe89c30e32091c3dc485f842a2712400c5af09cd1e063c087ab0536217c1798877110216b4400485f853e239c46888dd1003140c21284e68f570a6c10a8b268f030a6c324471d9c7e30ca38cc77d13811aee14b809d014e04f2288caa50a211aae091896b093512d631086bb09691a4e61688e08d131eac45e8a7e842b1a2410a8c2c8d1308542eec29b11c112362dd86d085af0bcc4614215891a08542f48a1905362cec48982d70d260bcc42f42d790e6328c4404215801a08544fb800d042a245410a800d0bd2286405c89fb13b626f4251840d05ae138a10ac215091b0a6c33a42d78d86097e3508c16842b097c10a8a1905ae21e44408503091a21d4355829f10b512363a985dc85af0a6c3498a19042a097c14d84e509460b5c24686888d57109c25185b517e622ca349c2f311cd1a2632485dd924e22e22ebc5030b3208f41238689157112362b0891e86af0b642e7425f8bd228644f28a09167602e436a89c6842b003410a89f7042a003450c85e904be044c4fd83570166292443e85dd13b50d5e4fd8a49139a0d5c4ed421584be044c50c8215016612342eb8675924623a22ebc5710cea21dc43c85d7110119d62b884e50bbb0bcc46e88e70baf16cc79685611551139617988de891b177410ac25f0226286433a8215116a21dc441835710f1085633a825f0226286410a4405894612945254215891a15c41798215080a0d5c46e448d8ae2274c4f087f508563cb435986ab1d020a7c49e44058ae208541ab848d017226da1abc5b308563cb435986b70d561c742eb8561053e24ec74087f2842b15c43c089c913be1fac3c185b30a0615842eb87170e3a1b3c36f86c91572152c27284e3048208540b58171080a1444799869306ad19d612f81130bd228644f289d7141a10342ed425f8cea097c05989188ceb0a7c2f48a1904be19d4400857105e6216c43b888310f222042da8718916b128c7d04801853e02cc458880111be239c46488e911ba1c662818719116520062d985b511951c662158bf28ceb097c2eec0b315910cae14d891484bf0a6c151800d04be0be41758e83065609cc03b807100f6063c09e80bf038a073c00b8343087e2c8c103425f84be2b8c50c829f124615c458585610bba1c6433a82f310b621dc3e985b51d0d1f7625184a5100115c62518be284bf2b8c14d85e91432134c12f82f905d63a0c13f807100fe108445a88e684bf28642f4829b11622b8c14f80df09a604b416e88e70fba2cdc6008dcd187e22bc014811702920a14022807100fe097c7648e21031e10842b88c851c2a025431047dd8bd2286414d88e715c60a7c06f82a3001a07143ee8b3791ce134c03d806f00fa10842c788b591d2103445a47dd9162134c45780711f221f741758d65065609cc59147dd85020a1413b87dd1647173410547dd97ea1f72571c29b159317a459d4ab98a06153255bc56d1dcd28662f481231432226c31284c9098a126c57383a505360a7c19788af117201c405f806108da04f453cc0ef08b928660918625093a126c16b896a9137048c312849b11361f924b5c39517d1249e1a18be8924b0cf4047492385e6220a490c40d1a55247e2068c910f811b5e47388df11c6236c36ac33d084e1b52311c6d70a9512362138623091924660068914922f048c24d49159646238a489cb3f11bd244658588e6917f21cc17988d88c5710ac24f88bf1e5910ce20483b68497109461c40f380e6136a006c62b05360034219829b001a18ac2f4800d0246)) (q (ReplayFast.packedGroup 6 0xbb443542fb8b121f8a08ccdc115ed033e0a48e6b1d92190c06782fb023137be0bf84fe9bcf0b8c2ad4de3825e036a590c37f06f62c8223ac47508da134a6edc015069d375e0ee820e9bab102c2744623812e33ca245c3890c46122a627cc4f01ce2f126dec34d087d36c621e834e9b3f1b6416383c88a97073c12e448d88560e2424686e10a951dd612d825d0eea3dc26c6c5ad16ed1a761e683c9066a0e1c34e4d8b845206d46c4c25b1acb027402f4d5f837618ea6acc1bf0c7535560de82569aa73cc43404d51872615526a5c53b0a8920361e0805e877f0efc04f83e508391f763ee880d102535266738bd30566359a6a2c57b0aad1b4e14486d297d311440c444118936104424a461b8caa186a48ec57b0a6923561a4843e90ab215446a82171239004600a801117d134de06b845c8d3f39dc212869e9a5f15842a64d2d87ee343a32dc3bf0cb534ae2b385b11cf534a613f8c48985305040a381451851349e501897f05fa24e2692c27f046d347e1f383769a2f14e42c84d1596b2167a687c2850b1d343657f80e7179d0d6e016835b0d21341600c804c99ff06941174ba9828a2ea267dc06f00fa10723ecc3e50fb133e60b180e099eb011c0228b4c99e7065c11d821899db00541524cd3808e098411d8ea4999733741598d5c999302840334cc782c63922661c53d0a3133061f683311f7522ae19788aa99770f8c1eb84e28af30f8c2bc4cb9805200ac15e4cb7839e081a65ac2890b3d32ce0e0851899370db429c4c358ace30d264ac409067631562cb8c550a1912ce259862091870f540a888c299270e8424a4c8d82a20bfc55cc09707aa3a92369c5030da61b7455c850e8f871f0c2a54c81898e125263bc5231b0117ee2da85fb1d1508ae115822100191c862a9872098e3338c1598d6297a30b4416641cb839614a23c6cbd10f1a2c02637c553074931a61be8de496b32d642e04af995b2148c57c4c0d981a0af255ccab9034e084c12b429184ce0a42147c14b051d319e02d83ca818f02240634c5b81ea2f72624c0a91e39310e11082ea986301c4039858e985b01ec03e858e8a4314845a14c1f88ba2dd422d4c158692145a030c09900c130061a38516823b125424d811d02be0202531c001002d29560dd8518949b01c43b548fb94aa29345314851825601d400b44d589aa214247bc8fb011e24223d3c8f70f4d2ff625c849697f30e2458c4b7986920f325b6c08f10f12d9e0ab8ac9031d1bd637a8d0f16ce09246464b6196c234545bc824319352d865b0823b04922db25b0cb61047e324a5fac3e909b52fce13982790aad107e037841e97c7056c06e4bdd82b636925e1c3a9065e14725c9c27d046d1f963f2849a96eb0fcc1b94b659ac62d2e6cb85d51b352d06455849a966f048424b42bb8b520aec7484b2385de261a572c32d15612b8e4c3821714112b26038806f06352ac614e801695530a8400b484f909e155a53cc98505fa24fa526c4a51499295e6c78d7d14970dfc57f4a2f930e0bb44764a29927615b449c4a19893a01a24adc05b0791249e06b82cc92472bfc1918b828c8311fc32084769013060c27f47dd8fba20242568802901b203448fc49f100d243614c80be91eb25d417e892e9197048424d48bd81b2118245ac407145122be4bc84ad12ed12162d48484914701cc03e818e9137056426d489183022ac2446c1570635222e081813c909f156c1f881bf109d1aee20386ba90bb15a40408055197921462d58a56909f146412b853f1ca91eae46482fd11a508561148557042a048c24b82eb050a179430cc16507fd085630c82148ea7101c47a46bb8672378230cc2290b4f016c0df825a8907015412c42158452156c2ab83f115ca0e8a0d5c5611cf501de30c807709060a7c10a843f016a1aec2d3834d065e0cb448b86ab03551aee30c8077042a120c14f80b5087e169c1a6832d0f561aae22e810b08b1169e0008926842b01dc0068463053e120c30c82150b4e1aec0d545a78906003403b8463053e085400086ab1616169c59f4215842a01dc0068463053e120c30c87ab001a000423186ab0ea6239a426c93b0fe6032c4e845a78a06169a0d5c5c50e021b3c4888503186619b40d5888d1116217421588008f5723442e187ab12211f46281866c8f571c0436785030f551f061be80ea8f5719b446c475391be1d4c46e84ad11d915461098550890718642418b268aa30e1c2a847a580e201bc18e475b865a0dd236bcf91041d186605c8076889712b422544e58cc216fa03bc29b00ee244225ec0cb179d01de36b829f0536186400684e5097a01dc35d475391d21d1c47644e5917a139421382f30a062004464427784ee0c723a4c7a51d211b5e4e0821510ea270c42789c6889710ac22546198906186235dc00d0bd60a7c0918625097e13d409e88af00e2018230cc29b164d01de14f800d0246189424d84bf115e01dc4b544bd897a18922eec55f0e91175e25c86248827186420945118d9e1f02273c511011d12162d985b512b5120e2f6800c8893109c2158a2e8483157c120432b882e105404042158bd6003610a800d065508562248215185911262ee8215842a2c2c10a829b11cd108e2b28eb284632434448421584621eac14f829b042a112427380b505b6108c2418b3f05e62ccc25187471105120e14f82f310b6) (q (ReplayFast.packedGroup 6 0x4554485d800221724b5c00112d52b5e0008ad69e4700047b84bbf80022efa568c00115a115a60008568843b000410e40538002014a790c0011f05020600080809e2b32ac6198335034e3c5278ec12509313c66109828918e939762d28e5c9e2f016c12d46d38bfa1b4c2cc4f1598e6319c63880ab15b937ae2818427068230e26efcb5b125530be6f58ddf090e30ba649cbf3013a0a5a32cc53f0cb1005e0008c93002d3c4e2bd84f29e2306343c94eb9868610fa019c0330b7d177628285dc9c9f070c12e4dfb9afa338c2918d9a9b87109437b40c9819205443004d39894a365a54cc33d0a022a62665c5ab0abe2d7a638c05b04b931a66388bce97af332c5eb4bdb87f2345259ece4f17b505de11482eb053e05940bb84f2800b001459e8c691bf52cb60f38d4a964315542ad827f19fd09f613e8e04800b00145908b2c931f101c206898e9a4311b475c49098ac6100c2cb49039ba6370c2a48d208337066c28c48b19162240c4844b6f9a722e0404b8b6e9a7302240458d389e1f01bc6d24eed9bd238041bd8e169897025c6254b53808601245a941a18aaa0682625c09518953b0e17e89829c9f37342228db4851f052c14782e10cf23b0c08d41a183420962679cef71d4d31be3508e4e980f170438086df16be08ec2a64bad8b56157c74e83630d5a2d7c3838cf30bfa025c2cb4ba99c560fc42794ba79dda236253dc5eb08f929ce1138556829329cc0a48143029a301a539ca730282052c5d64a7397522e9a527c22904b1257e3448a7a89530fc463741cd829a0acc25481cc92a7257c1ae8952923701bc03e84209207246c2568902920b293c53943639d3a0d8c4824bbd805200ac5de402f805e005a785c5451b3131de6d08c7719cd3c260c4853a80eb049409480751db22ac277ec04704c23b9254ac0ab08410a466cd8ca51b1e35f41488ce2951f2a3c54a466d8a0219b2774c40b0b3d3b6e0638edb1dd13be62338ed1002e0cb421f4dc187e20e8a261c4c31b813bde2bf85549deb06dc00b4ef182de20ea37ec6fd031a132424b4eef8a861c9a135c26d04d63342776c2f510553b9e149829501013b3e76789ea9dc7110c1034ee180d6077c14185569beb37d44fd4edd834a0684692853692e312142dd897094df23ec5374ead8b623ab266bc16519ad073613681cc9db30e54208452b8b5614aa2acc1590ab101de28480769bff0ebc6ff4ed581563aba5fdc2d917f53b4e0838f909bf308e46fc4cc981ee3322768c4671a6d1c861f8872089ab16f426a4e19827639ba67ac04319e937660ad812a9af7150c6594d05813e3d2a3d4c3310f511a2e2d68b2e889716cc22544d58b52135231ac18907160f22307c5550ab60fd431a421f843e083a01ec68b0c1e00f2032c06f1f21002e7698f0700160192331c23f1a090a460ca80911e0e198c6bd82911a750f0619783c1069935ee1bf8aff0406366258ec3e51c3115de0a885d50aed2a4658e8a911bb11d163a28d7a9d9f1fcc0b788388c370d0430d47a38f4617122cec4c70b3a3b2e57384949d8f0a241fc859e9c47172c2e48e229d83032c0744ebf992224aa75dc51903c614e2641c8cd0e01315e64185cd18ad3ae62a1835695332a643a04b5f96be17026fbc3f70b1d317e27b8ce2952f0dec54b4b29866a10ea552ce2912212a66552850c8a3706e428d4a978a02149a548cb291bed2a3e5478a910ada2a5a547c5610ace2a3a54aca951536157c54c4c4f989e2bd25eacc5f17aa039c5824eb5872a0d141e546f18086009c04286f09d5f0fac2104ead8a0a15b42944eab89922cda754c57b0aa914462b0851119553a9e2ad85551d4309fc2c84c558ace315274dc0471e213a6623184b917fa00743ec845b09fe3c9c14f810c9d2f029c0c74e8d988a2edc0738ad89d170a040ef473d8e7a1b32137c43f069a0cb422c845d02c609ba437c2ed10dd3a1e2298be294230cf419d8a109a5b050c0ba45e58bca34b267cc45319f12b967c9881e806b00d45724e81802a39fe28c834e855f0abc05f4e7d91663be46554b2587b62c9273cc4c109fe0f9c22f4e6f8136017a735c0d708ba0db45544cfd8ab6096c1f88cfc950323ec5404e67897e2cda732c015045e08d413f82ce9cc7041c7234e618452096a72fc40b0b2d299e33482a894cb29a45328a669cbb0d042864e5986da14d2727c5a308692ee61f78bb894db127c52d4a6194c210145364e4982be04aa721c29f02552186204886096532c741c08b2898ab140462a4e3f8156395a686cd0d18b138ee2af85969c730e842aa4e37866a0e1c63342bb85fa032c15d4e2d82ca136a715c2290ab5054e1cc855a80db01b409b80a9198a0f22093c153024d38a60df873a97830a145e04e258fbe1fe417e87e28be302542f84e1d839216441f8855a896f138425b4e19877a1072709c52d09ae14742a24e0d865a0cfa704c0ab1c11073615981cc9c1309e478e4e05834a08da6ffc3d1064a0e326fec14504ca1a4266bc3eb0bca13ac26d400b801607323ecc3bd0fb12ce67bd8460822f335c79f8116963b2ce458e837f1bc12ce61bd837d167137e62c482ef11a537d649b82fd12f937ce42d886b05fa221a10fc21f042129e653c8a0e92cf38c44b34df1926a0bf44bd452b8a0214aa6e0c0d908b514ce2998bae891710ac245458985e6) (ReplayFast.packedGroup 6 0x171438486310dfe19c464c8ec118263034075814504da065401d870c835b1d5c38086df0d9e1bfc2818cab18661f4420081ad085a0cd40d381a90dee24b43f389a50ee63d922a8c8e30b8a1c0436f86cf0a0632ac61987d1066a069c21681a911b110b603b858883533c5c2a88c6681d3108c552842311ce171437f86710b7a0b6c28f8757140a21344fa87f312761e4415e860104da071c2e287090c621c1c2fe87010cd20aa407480eb034e06a40a2803700761c3410384031969030e21180c308462bcc21185bd0a3e38a439185c50e021b3c2168f6719561c7419a8fda8e3b17143838e290e3910b62e287010d9e1bfc17a8757105e1d2c3a68835104e1f3c6c68503186610b4400471d91d23d9c2f58f570f59108e211871d0536206238ec4231c5202cc14d80b71f9a15ac32685a38e86168c58d442388460a6c440892b034e070438e8a5e9257108c14d8ae501723e9414c8fa90b5e16fc3808c910e76297a211cdc3053238a449589e71c5224dc71887090d921c1c2fe85af13ea1e243c5823913ee103448486770b2e167c2748147084524ae7ca8ea51b8624ac3678c9113821f4478a89a29f2b02e4752c29b0fc63f34714864d1b860a647ec8fdd1c6216bc38087070e121b7c36484011c5f38bc6fbc5fd0472103448486770da6167c27481470aca024c0b7874b1d49370e6e1829b1f2a0a647148fcb126e27dc2d78e310dfe38d42f58df69f970a647e587010b7e3a442d78fe38bd625027e5cc911382270c2f58fca9f2b0a6423186ab006a10fa076c16f01d9370e7ca8dc29fc3209c17b885a9fb711f421f4fd790ee0bdc4174f9585320a6c3ab8e290a3e16fc38086a11fb617cc28f8e2905320a6c7ed87570b7e1c0436f86cf0dfe3f5c7f08cab1866100428188cd004624bc3f487791f293f863ab85bf0e0232444e04fd785321d5c2df8fd70e013f7e648856a9fb702e43ab85bf0e021b7c367864d1f9a32ac61984010a06008c2a787e31fb63f7649482f1104d1f8e3e782f10fc53f6e2df87090c621bfc38080cb01d6009c7ca4fd990660bc44bd454f8a9e25da076c4e9070203b27ebcc91136d370e14d888105322b943ab85bf0e021a846e18a5f0a7e240419a80b91fae0bbc4ba8e7712ed3f5e43a8e7710ed370e3ab85bf0e022b9428180b91b860bbc4ba88cd12ed370e43a8dc310ed220644082ef13013f5629f8cb29fa721d417b882c9fa3220417b88389f9f20ac30d856a905725cc178882a9f9b260417888389f97271c311892e9f931f444d14fc783b60a4c103405980b21caa5edc28917b53f167db8ab09f8706f414e8fbf01793f0612e8fbd04b53efe78b8c711f7b0a4c11b4fbb80e238127dcc46309ee0f140c480049f470cf419d8988857330cc2008a9d057123d67d18872885f23d44e3442d885e008c2164fb786da14ea4a5c0b712953e5637b8f65885e10b2697c36d0d55188e2d785bf0e0e17f438086df0efa140c39b856111fe34bc17e86229bef37d47b24bf9871e23025dacbb511c919365fc897c8bef30b46fb8be68be727343ea89bc8a0f04d427f442d8ce2032c60982bd032a09b47ca864d0be6141c21685f69f6712e47d64c6d8ac231b27d8c561150d3a6e47282f5106d29461f5858e94930c5c0c58166920b292448245498a923a6a407ca510196203a4abc5ab12ad3ebe4058836821b125c24a810d15ce117a42cc2ef12f5212642c82ef05da2122571cae3110d3eb67558be69f57162403b89149f5324a4177885a9bf300342c4c5891bf2212a7d3c83f05ee221a7d2cfa510e915de1f185769f4b0bbc4ba4fa385de25ca4abc5ad0b5e255a7d0c34715613e7e2338f769f370034487c88305de260a404c49d07f22022463c08f121d216646382f310b13e5e03881db0dad297e52f887c9f270d1c5314f8f80e60a5a7c6c295007e08427c5c5570ab616041d14f878a720cb44524f858372298a7c1cc311d5d3e061a285169eff119c46a418d80e601f40c64f7d91ca0bb44bf487f90fe0bbc4bf4a1f943e2a0a5fcc2f11069297e177897c903302cc572481581722b92405c2f710fd1ff640a880b10322fe43fe4905920a297a7bdc0d902cd3de6037807309b103ce03780f286a70d4c29a4ae595ca0bdc178886a9eef10fc7bac34314c53dce26d815f09353dc622a85389edb20d417b887c9ed70bb44bb4f6993060bb44744f679ece20d22c3c2790a6d16162c3858501013d8e7b1897c9ecf0bd44714f6593ea1c444fd4f6385da238a034c4a500d1188e31185969ebb1aac1b6873e9eb7118c21f4f598972116a2fdc0cb095a17ea7abc5610da515f62be857f01013c2678485549eab069411a4f518cfa0c127a6c545190d3d2e14a80809e9301c41418f9104153d166c08d9306f635d20c3c07300fa061a7a1c4cf01013cfe79f8f419e820ec41d78b7a9e8335b41da8b7e9e7f2e046c283b31add3cf65d889169e6b0e6448b4f3182d63cbe0b88ea49d8f3b1c6394f2599da0d32328c545036708340d9820880030004328473380021cca77cc0011df13a3e0008e8e9deb000477a4ee780023b9a307c0010c1d3bce0008ef2977300045dc4e6b800239aa76bc0011dad38260008e08978300045e04d29800234a2624c001189122460008890823b000408e4cc580023312558c00115610cae000832a9553)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e47b685af0b7e1c0436787070db617f4655892b1f5d03b62d785bf0e0e17f436d81bd08460a9c01980ed13e6206423185eb13f607244fb8567021e333a40cc5af0b7e02e438486c913ce1cb4274840d13ed03b601985bf0e021b3c65583351eb602e436f84010e121b2438380ed1fb238bc3f140ed8066108c2df87010d9e32ac19a8f5b01720b7407687f1175a1fd2076c5bf0e021b3c65587070bfa1b6c07689ed0ee627a2076c5bf0e021b3c65586df08021c2436486310e0e37dc076883a8187030c7d58af28187030c2d785bf0e021b7c36789bd11b6140c6558c3305ea0cd40d3882d03523f223c4c7d1174d030e06180ba8efb13447a146239c8e0df458140c38b5e16fc38086cf0c46030c3f787d10fcd188e2d785bf0e0219a436788190b7e1c0436f8c71051214944fb88ff1a2a27ec20685eb13cd030e01980c3047216bc2df87010d9e1df44d888d9135632ac3118335136a0bb421f897300260a8c39f823106da3bca3bec7090d921c1c2fe87010d9e1f443c5878913ee242462384090ac215942cf89fb0bd6279c7988dd48187030c2d785bf0e021b3c2de82db1e161df423189451e2a27ca40cc1a71866251a3becf0b13ee118c78a40c38b5e16fc38086cf103216bc2df87070db61c0436785bd05b6030c4d58c33034e209c4d840c38b5e16fc38386db0e021b3c2de82db0186069c2d785bf0e0219a43be89478552238a061c8270cda27da01dcc83138100ce01985c50e0200ec06147e9840231c23abc06b040d14963be850316ee10de0d38335035109d613a81de8397015404040338eae00ec2df87010d4200cc49787d5126100ce01d85bd0eae16fc380847b0d9e00cc21182db1b3214fc0e58947051726dc65889cc83971fa465887ee806700ec2de87570b7e1c0423d87070bfa1b6c367828b136e273c6588505139a00cc15381c113a638ec2af810f0a4e3294666837f040a2b52019c7570b7a0b6c0e588dd05e600cc43b428b80760a2c3f487f1084a2a9a145c03b0eae16fc37f87010e1218c435487070db61a840658219084a14943e08436843326fc07089c2836308f410c410f8a0a03e41b1855f199638ec0cb8c07012e0a2c08781b0909b1c0446689c28fa71f6c17987d2889b1c044df88cd139d0af60068880839723740d6c2f5105d03e6282856f039500ee07c803b12ae16fc38386db035a0af449880e112790af607c893a835b03e401d893881f306b407c803b12ae113405c8bb5089e16fc38386db0579113e43b82f311b90af60708674835b16f401d89570b7e03e422680b905b61bfc35487070db606b4553803301c20d7421587f513c2032c227849d092a2cdc0c480dd179100ce4e98945006506b601d89570b7e1c1c36d80f9089a16f405c880b05b61bfc33885fd0fe2273c4ff80cb057a071c0d689f3037e35644d684090b3e0a2465b825c889b255c2df86ff0d5219c42de87f3109a27444fe835d1826113422785a50856127459789df0baa125459b8a090312037453d8bea92ab11f44a3c0df097925161b18f19199500ce28285bf0e0e17f436d855f1c76209c2938033034e06fc1bd8b911429210612b825d00d632da405c8dd11ca038447440f9908203e44a2803b12ae16fc38386db10163f5c07086e2928b03e47e8803b12ae16fc38386db106e20bc070883a92571dcc371484181f23f4240cc9f30fa226b207cc5bd10320b6c07c803b12ae1c8c3d881bf0b7e1c1c36d88359d36209e28283630abe332c1098529051209540e38cb69033200407c480f914e20c2400cfa10ed914ae52a8a6281f300ec4ab85bf0e0e1b6c07c852b1032210417a88e68a5716f401d854501f20b6c4ab85bf0e0e1b6c38086cf0e4630cc0d388011d36274c1ae852b038e06ca400c5bf0e021b3c65587070bfa1b6c3b98e9a81f300ec2de854512ae16fc38386db0e021b3c07c880f1002062c23e8c8712563b3a407c96512c2258c0708954900316f42a289570b7e1c1c2fe86db0e021b3c4078cab0fa20cd44138801087d209e4a387731289203e4b4896d0bd62564280801b12dd03e606f803b0b7a15144ab85bf0e0e17f436d87010d9e03e40c5847d190e300c767880f0e5b1cb44f3480f9956203c3b989ed1de21fd2407c7f1106e05bc40740f98076255c2df87010d9e209c07c8835125732ac468c335087d20d62de854501be2134601482792ae16fc38386db13ea20664f989f701c2273207cc03b0b7a15144ab85bf0e0e1b6c38086cf01f232ac3e88335100226944d880e1135920060de80591f223ee23b9c55f152e38ea07cc0df0b7a15144ab85bf0e021b3c4e889fd109a0d7407c866d17de0cd44d7837707da347c1e2471d9bf22bca2c3c2750b0d16b62d689708cc70214331442d87aa10b22acc0a90ab11c360228b5284fb0b8c13e460199fa155a036c05700d917c61fa8e12819f02bc06745dd8a7a3aea2a8c0931bf912de0a385f0885b051c25b40e18b6e1772061c9c1119a274201dc423007638a406180e101d30bcc42d40e18b7a0b6c29f8c151c5219d417987d310ee21cc065840917a6364c67d80e08187108c46885bd05b600ec29f8d9908fa305471480e911b219d401985610bd62cea01dc0e90846171438385fd0186147c2a88757035a1fbc4e6893713ee242401d40eb8712276a01dc0cb0f16) (ReplayFast.packedGroup 6 0x13a43508423047a26da211c2b9043216bc27485bf0e021a843ea84a0851716bc15c85650b7e1c04367828b0e0e1b6c42680e1084611322b2c2b909d302dc01944a785361932250c29b0ad50ae610c803301ca0ae42d785bf0e0e1b6c250882310160bdc714884a894316bc2df86ff0ce232e42df87090d921c1c2fe82f50e6220bc3a684a110750ae610c86d30b5e16fc38486c90dfe19c438385fd0db61c0436f86cf1046238446e875d0eb2238c47482f1081a19dc07089091a2a165c2748c6d094e024c2b286211ea20ae2369c5af0b7e1bfc3388cb90b7e1c2436487070bfa2bcc17a873105e63d9c417874d10761b4c20686771212159468a84e9094e3aca2d5c5bf0e021b3c3c48f66884b16ac17a86f704f610944174765868a2ac23afcf850e7517ce7e489bc843300cc2f982190b5e170438385fd0e021a8433480b30faa1e5c46e89d3066a0ce417982a9134a21dc39bc1a701f1086605a85af0b821c1c36d89b7043202cc37ece290c9117ce01980b50dfa16bc2e087010dbe1a8436780b30be61f542818cab18660d044d28437089d1bf601985af0b821c0436780b50dbe26f47e4852500ee3e92371c85910f518c605980328b57236c3ea88dc8a532d0424b4527816a00ca250c909081a19dc2cb859f09d2129c2b28ebc886b108c4df443195de20ca1b7c561188d0d8e2d28ac0857b0db4087c47f0d55030e6398cc512b500ce0618033127503e67638c708067030c07c80331fc103e606180f9084606f449c893d1d3a157c1b18707042617f4635825681f3030c01980c98f422322019c0c30192108c019829b10b624f449c810f125100ce06480330846030c11c85eb09ca1c1c37f85fd1c6a1d943b3893d01f22502019c0c3057a0dbc06180c9084600cc2de81bd086224f449c85ab06c610d41098f16886b24bc49b861b12590dbe05c80c8857b00347d440c98186032407441b194522502074c0e91191032611c80c311921f7c3b28767127a171438386ff0bfa38d40648fe301f3158447f87370d8e230c2cb40c9927a171438486c90e0e17f438086df0d421d9c3b28239126a0324497843b18de326421a80f9066a069c2d281a9125903262e287090d921c1c2fe87010d9e24d449e87670eca08e407c892d1ab23c5449b40c38186032441c82f511ce066641c82f1036103260618a050f221e3c2d785bf0dfe38d438385fd0e021a8401984410192244421180b913fa270415e84df0bd628243d987350f7a22b45f082ff0602025c1ea8c17096903260618a050b5e00cc2de80c9084627f40cc89f506de282461a81b1853626020ccc42313fa06f42df87010d9e353c19a80b91382186c4d78c7117b631ca064c0c3140a16bc2df87070bfa16f416d88e7019227d40df8e2910820a2468a8599081a1ecc4f585eb1411032606185af0b7e1c04334803301922704751861b0552277c4d781a71d5632fc7738c708193030c3f985af0b7e1c0436780330192118c7ad83351a9e3ca47ae89fc81933ca44f58239140a1e443c785af0b7e1c2436487070bfa16f42f780130cee10344ef80c90b3e13a4250859681f318bc2058e5f1baa051c2cf8cbb04ce3cba075c1a70551030e06185af0b7e1c1c2fe86db0a52108c07585af15ca1b8c7d782dd1c76332c2af80970331030e31880c30a5216bc2df86ff1c6a1c1c2fe86db0e021a8421181b10eda08e421183350bd610ec07c41b18b7e1c1c2fe87010d42070429381b08c63030c40085288c07268c1c489b88a5303ac57980eb018616f40df8e290b5e16fc38386db05b620d43d843bb88120eea11ecb290ed903ae2d785bf0e0e17f438080c3006603ac21180b90a52180c14d890f10fe0d8c6658ae3047a30d443546038bd600342d7890f1f4a21fc282855f0c060d8c2cc8387047a320443c84270ded14a605c81c10b5e16fc37f8e350e0e17f436d87010d4216f411c836f01f2149e594851c81f316bc4e389c30ef21dec4df88ff0e6e1b1c18080f9157238ea218c5ef06df070405c85eb08fe14745588217865a1aaa0d8c9bb138626fc076c40d1c7503ae06185af01d603b42de82db0b7e1bfc71a87070bfa1b6c01986750b122cec16e856111fe1cdc363859705120be424e809703322ed429f8f971b423a0c2c78bdd06de11820ccc50506c614a40cc81b081db17ac38e80eb8b7a0b6c2d785bf0dfe38d438386db0e021b7c35080c3006606fc7148841051203ac07682170a4e23a44ff8a0d05da10c45b888951305149e41388ff140510c675189e0842f16bc076821700261e5c60b8435066a1d7c2d281a881d7030c2d785bf0e0e1b6c71481bf0b7a0b6c07582179ed2209c7be40ed9386209c4df40eb8f8e1cba061c0c301d6030c076887d13ee3eac21189f306c608f4665410f842e0d8a075c0ed1ed9030e06185af01da1fbc2df87010e0e1bfc38486a10db638d4318810f084627cc282843b01d627ec2b68ead1796149c15987c081d7030c2d780ed0b7e1c043508033021e03ac21d8c1713b606f421184310b7a0ce44d580590bd61bf4396847f1e9903ae21189f30b5e16fc37f8e3501d627ec2b68bcb053637d2075c42313e627dc3018945070e26ac64080ea821f10c405f40ed8f02030e07680c3084616bc4de89bf0b7e1c0438386cf0db617f46558773138503b606180ed0846)) (q (ReplayFast.packedGroup 6 0x2d0a3b9cbff07022f923b7cb0906f62c323a5cb970ab51d1626986bb0fba385239bc52f040d1aee35d881108121fea36dc189175e1552369c39b010116962d28ad88d77101c20687fe8cef0e5c558467188420fac1678ab08c97180c28e463183120c02301ccc50ab5076e2be81db0aaa0e7404045ff8eb60eda2f9c37f1af916ae50e8a27148a1aec53e45a599ba0dfc67045a38e420e5c6c4459d831214b42aa427f84fe08ba2bace1d0aad15966438b4301ce300a294c3450a39149e1f38a948a4b0a6c17f8e4f04ae3eec02f450787e60b7a0f1c1e3114912d66c98b03070235d2253ca5914d612b454d43018e8a0c046b08afc8943106454843b79606364c1bf8d8086df0dbc1db445f894a35fa15cc2b91ae110de19e8aeb1961109642182f1133910162038a26876f294c53f84ad14c10dbe2028a6d14c10c066a6837b15ed08f611e884685732bfc1be8d7c847b0bc44d04219887a1db20d6caeb1a9d06667ad801d17fa12e474c87d90a0d03ee294832f093503866388f1704e63812064c437190100ee6388c7518e6256c0ce8cc4806700ec49d803b0192086401940c98c6200ce01d80e90076032407081ad01f600cc23580e50332016c09682390e5e0d145318a55037631c41008203124506660d680fb0bd638a401d80fb0066038423586610b821c0436f823d112624b41c4893281c3038401d8198835b00cc01d82b9007603ec0708301126e032407481ad0b523f8a180c9370b8a168c3808b95128503ee07d803b00660ae6059821985363f720ccc9310bfe24ba07dc03b019200ec2e287010d4203842de88c9125e0bb43ea8c17125224c415c893281c300ec0198527016e032201dc03b01c23f44318803b01c2244201dc0e101f600ec0cc40fb81c21c8c01dc0e10b5e00cc50280b5138200ec05988e70b821c043838f290cd21a842fe859d0552277c0d38427105203e201dc0e101f600ec019846b0bd6282450285af0432170438386ff0bfa38d471489fd115a20243de421981c200cc05a89c1135e27d41a085af0b821c043678e5d0c9503ee0708a05006600ec05a89c113d616bc2df87010e0e17f4072812d0f1e1e4438486c9021a26bc5a485a501f627d4213842513bd03ee367865501f6143a086c40b1cbe3754317859f1976099c0a38ebc807703844e880e10b5e00cc2df80b500750386086821915ca0a6c07042198c620382086c10d01c2086417fc7650ed9086601980e1016602dc25080b30f02129a0d6c5c104321c0207dc3350e6d038607d8af301f6038401981ad0e3a03ee070810d00660dbc7bf83b70a4a17ac2d785c10dfe38d438385fd0e021b7c350846b0f6209ec3d6856111661c445af85750b2e127418082ff012e0fe41ea84b509d2023c19a837b078a39cc5488d7d01f6117a25ac4df0882120425a874b05ea1d62292c5af04f616f42e087010d421c7c2928c1709d114962f7896b190110de1ca8a62884b016c7558eb50b3a10dc0388e051d1e3c5a1dbc5af0b8204341b780e1006610941db836e886f016c65f859d08421dd40dd80c2884b3dfc4e189451c5226fa1b7c0e1006610942d78f6716ee0cd41b7843188ce10fa212c0e1006602d421b846b0bd616bc2e08707084a1d0c4fb843113f5109621289bc886f00cc08685af0b821c0436f86cf0aca14942ce85ab0a062ddc21b8c328b572b0c4ed459d92d6245a292c5af0b821c0436f85251ec515962e087010d9e02d478a89bc89d3237c17a883086df1d0c13d42198dbe14920d6c5eb08d616bc59d867508621702086c21901c200cc0d6846b0b5e13a42b2810d053615ac41585bf06721c0438386a10bfa11342f5836f011e2792086c4b9053604322b2c4e9035a16bc5d385bf0e0e17f43d8836f0bd61eb2274c1ad043203842d780330b8211ac2f587010d4208f42268431136a271c44b89e4889b270c4d8889713c110c637f8e350e0e17f42b088b31012165a11ec01d09722b9c22c4219835a17ac01980b5016e16bc5d387ad0f622d641b741ad835a08f410c828b85362b9211ec0330166086638e81ad806606b410c80b7047a16bc2df828b0e0108662d785bf0e0e17f438086a1047a06b40708ba70862086413d4431974e10c420380330b7a119c2268e29037e3a6c5e184191c76381c1c489e0889b119c2ce85ee847b00cc059823c886b268c04789a6847b16bc2df87090d921c0434b8669035a00cc1db823c88470bb44b943b78e021a8421d83350e5d0ae600985ee847b02d44dd88db016a0bb44ba89a30552069c28e8bbb080e0cd424e83b70c4a180a0d6c23d035a00cc25385af016e0a6c7e7423d8c6206b60d685af0b7e1c0435086cf0be61d0c4d58219867210ea0d6c033016a16bc2d540e1843208f407084e90b5e1704380829b05162b92070c0e104322bca070c219047a38a42d785c10e0e1b6c40581ad05ea20ec0708836847b08f44e684230ede26f211ec423057208642d785c10e0208f421a88cd1fad10d62d785031c82270c43a8c070abe10d211ec5af0b821c1c211823d0bd61d0c212c9c31eae271a211c4e905730ae410c85af0b821c047b385030d4216bc21242b9847a00cc10c85af08e23d9c4688b7685171a843b6829b066a10ec2b5423d857208642d785bf0e021a84274823d1fae1f547e9423d8b5e0ae42df87010516) (ReplayFast.packedGroup 6 0x3e440bf4129804602e40948478829324c417e89768253008c2308bdd1e4e3694037891881cf291c3a78a4280bf07f46cc40238536039c57281bd016e008c3938e290eda35ec17f890915620cd4197832d00d605e42aa8ea7029215741f5807300fa0fdc094805f100209740718203022a0c5c11e819708761a9435385fd0e1213942538c471365065e0cb8c1917ae19742438a3106ba28b20cbc94b129a12b44a84179837a0bfc484829d1f7a14920a4c8fb0aa9045653c842f0cc21e5a011c0e715ca06f405b829d004617b40a4805911322ac408a8179032e173c0ed83170392374411b80f103e231a40d84237846e3c4403e891b06ee0a2a11bc23710021174663828a846f00d436c83690771076e6fa842f086e3f320cbcae5004605e40cb80e682f304540738ae502922ac414e81bd004617b444c8129062e15045f88edd0206041c07a847504ae096c10681671ede0dac29a8f83076d04560738ae502922ac414e81bd004617b444c8129016e016418b8677103219c416782230aba076c0bc8ea700d60cd469f83f71002045411b8d62822b04a40838207051208dc18b823d06de04542cc8fdf0dd904564828845133e0454534423d962236dc1bf8dc6846f37d421781ad1a4d076e5f881db020603d423a816682932b940de80230bda0a740a48909046e01c403d807f00be1dd20d7cb151b5e0e046e5414981ce2b940de8909016e008c558814904460d4420c81970b9e05e42aa83311522110c101825c82f3154c0bc8590832f0a740de81070b8e09d20a4c54117e22fec0838351041a20d40c4861d0aa9008e07380b7004600cc2128033047a10dc2b5402381ce2b940de85ef00462ac414e8677059e05242a28ea704ea0fdc20a810701fe13fa0a4c0e715ca06f405b85ef00462ac443582cf103219dc03a8059029215f20bfc7370421052618b814902fe04fc0de8ab1032e03c40b384f10792093c6b3851f062e14bc6568dc51b7e318c6778d4107a2012454e419782fe039408881631bde065c12783c30a620cca0cbc239062e2e345fb8323161d05260bf84ed01ea059a011cae501ce02dc18b835110d6008c01988430292151454781c91bd9052614e81bd01ca0a9c28f85f1195208e41498d65046e2e2468e801f032e06bc32286471d8a181c134861719d607ac583402381ce2b940de80b710d60d442f784df053a0c5c55888470252008c09485a2804708e407285451f1a09d46578c2b1b5a017c07f80f100462e3c63281491bc5168e4358351062e168c2f8c25d08862bb429887c08b47168c2aa83310a7607b429a45a39aca0a54484886b06a2137c11c831701ca168c2be8333027e05fc2f8861d041a041c6d48b8d195a2fdc631802301b524266c4825690d737d453c8ebf085d210e421886b14711d5e221875691f73a9c03e83f71e3920ce0198832908f211c55848c99ce62fe213ac21104ea083244cced914c509fe2ad827f0aa921ae19c833d1449210e19d833d142517d62fa8898905714746628b208f1f211c531474586f636b2073c29b01ce3e440e780a315ca06f412e40e78536039a2fac2ef1329039e07380bc8a1b377c415446f8a0214343368219867a268a0c3ca79151e35a2073cae5037a0a7453180e7087e3ae401a86ab01be08640c38e6f04ba17d406981ed062e31a47ee421981ce10fc01a86ab01be34343f140e795ca0a7407381bd08de08643c784fb08de118c06f83170e8a00cc53c8c4f0fc51d160de8fc708c6037c21e829d14c60c5c423812909ee13b418081670a620dac7a5428b9b8a2c3c1bf8db481cf02f414581bd053622dc14e886b0316298c07388fb1d72210c3a28bf110820a4c6b2823704b51d1675c8419053a1e3c697874490872ec420840e785160a7453181bd053622dc18b843d0bde119442183010662104426980e70fba38946e38dab07022c42073c5ef08ca062c06f85c701cd210e0de88b71086232442048fb9f4210fa468cfc503e23962466c07103bd232610888c38a8217ba456c07f1f1d210e20c852710862a52435c86b01791f663ec8b0e90d70a2c14d829d14c6211c0de88b7062e062c45688b301be21aa45bcf91039e028c12e48b38d560cc41b4836d1d4d22b6145829b053a298c4238129037a17bc23285c701be134c0d98a49115a152c10848ad853a0a4c14a81db03bd225614d88939562399442c488980e221323a2c0df08fa343475c874490d73434712886a90fb27dc20489aa90f701ec037829690d7134c3ee8dcc83b715f42a081db0a6d1e3e2a2878f0365216640c8ab0909b08bc2ba484787421042369c4d30da520de2af8fb08fcb1f9424b46d3906e365a08eceab0da60472073cb0318ba039c5e94843871e0cca41bc8fb150229bc24f8a5c906b348c1994833916e0bbc4ce483186760cf4444482d946a0ce451043c7878e3cfc50d48299e4e2ce2413c4631eb60cb46de4819872e156a408c33d1ab514c61088531040d202e5ba8373159e116a400c80108c120261a88004900303d422c47ff88a23b2a3fdce730d551f7e21e80bc8fb337141c08da88fab121c59a47c18f821dbe3b7837d070236ca3e0cda7160e0dfc6d147738ee62aca3d9ccf71d4d1e861e286d900091e3e13a82108f1302e41a84781883206241f383cb00ae1082319c33d0c651de66f48e170702))) (q (q (ReplayFast.packedGroup 6 0x81a250c3f71d4d110e14d8815088511be2f5826888870a6c52f8ebf1f4910ee6f889f0886f0cd407c42f1930a0bc441e42bf815608d20b3c167057d086619d8218878f1b64758855487732c4c6d683811b910bf603f81de857f3b9c10542838ad61434326426985560072120c32f0aa908f62d588431bc1039e0738884846b2fcc14b418797ba33e424b41159dee1d2a062c92d05fa25ca030cadd0795008e2a28274803b0a6c03085ed018a00740e48033062e061a00ec02301660ab403085ed004602e400e80c515620a7418b82350a3a20ac23d86db066a0cbc2aa8ea7116e0fac08a828a846b031414e81c7018a151200ec023055a02cc0118061003a17b40628ab1053a071c2a2851d0a520cb43d988b309da21a20e3c275021706cc4668f90818b0a6c06240e785de2612062c0230166031407380610bda008c05c847b1b3103b67128dce81cf008c05980230a8214fc06280b9062e11ec4358d62818b0a6c01180b31562008c03080c51cb20db46978c9b050617dc0768cb301cd03b644a839709ee256a073cd2f06da02e427b880909da3e247878460803b007425c8ab106622a7c7d640c5804602cc558823500c217b429f802301720a7418b836d1a5e14ec4688b2d038e20a412082cf1f7e00cc53c80ed018a1184627849d09d61f8440d881d102e1dbc73e40c5859e00cc53c80ed062e03145ee810b027a09a419983c301ce08f42e98a79106617d449f8c910ce60afa134c32f0cb61f02120c351060213ac67d8be6846b14fc03080230a5a2ac411a8fb309722a7a11ac0b301721aac11a824109da1182120cbdd1e4e369409e807b185a016c67f8858846b0d4419983f1074e15fc2b484f709da11845ee813d035f073c180417982460e8424d406185360182094c07f15b501860308ab081db2c8c46240e79b76372c1bf8b1480c304a403082cf004600540bc80e701da0c5c2538d6881db008c0948061059e00cc53c8d7b002a05e407380ec82f306f47df40ed9bea349c6f98f9b04822202073c129118639640308023059e00cc18b80e714f202cc23e8dce81cf10940d8832d0f020f12030c17900c20cb40768901004602e40d88015025206bc21d8437062e08d46d68dd3120620b419e87af01cd06be03081b1025215520bcc061065a008c05c81b102520c5c1b684190aaa00cc1dc847702f103b6011812900c206c419680b908860c5c2aa82691af611bc21d84a1036202cc0de88b71af6106405c87d908322aac23c849508aa06bc53284e5182e1a942fe85250ffa313c09d8f3f078e288c0768a208a4b287c5418a87150a1b0453844e5946628ec2b38a368943008c030832d017204a40d884430aaa09a46bd846f016606f445b843b08320c5c0d7881108eb27040738561138511be011812900c206c419680b9088615542378023025209a46bd80b908ea0c5c05c8a5f094236a223ac42f1bea11d424a890f0daa1b8a237c023025201840d880b90886155423744a7921e22042af887e89433e8c177883088eb37cc59182ef121e1b8c44088f5194625e2221c32d062e0db42a0841908ee1554019817994f216ac6e24061862e008c2218033025211d403080b91af602cc53c8a8f02f10186011878900c111d621285ee80c30184199446f8b8e09a6019831714f22a3c05c80b302f311fc6e84061825209a42128d7b00460cbc05c801502f2018421bc1bd016622dc13a406188320c5c23a80051bea10bc693833d1bba0d740a48eed00c20e1c2378e5b027a0c1c62d8ca082f3008c0bc81bd016622dc20c832f060105e620c8023065e110c00a8317046a10dc05986ab01be05e2221c1290aaa10642218023065e02e41d08387000a12840de80b3116d128620c836f062e11bc23acdb90e8a3722237cdf5085e37cc19e82ef16461b8c3d38978888704a41348425065e00540118437094207f40598f91116e222221dcdf5085e349c19e8aeb08dd10de2e38268884b150429a4269865e0dbc094802304d202e420c854510123bb4083847e84d30cbc29a8419017214ec05981f108fe2a42094cab10252008c1fa8269084a07242c7852d04f202cc7cb442583620fd475383b981720db45f880b308f109a6094832d04d20dbe0e0851c84d3008c05982690252005434382ad036509a6094852d0a8906c61988ab08253008c09481b10bde09a40e4854117e202e4460807f016617dc23c42699af609a405c834f05ff005413f81bd01863b54638426998ce224a0edce65103106c60948ab1072e0e540e485ef0a822322094c1b11af6008c3c4812903b508de03880730b2106c601180b30361076e1998ab08363076c0de81b1004622dc05c84a1066a0c5c20c8351051638a408a41db804606c405c81290832076c7c8807118620a74558822f0c060cca0edc31715220a2c1a8886714f20704415803283633bec011419783ca0eda094c023016604a40de83f1032e3954420419782522ac420c81bd116e065c19785410009065e094802315620cbc0de80b908fe22dc25041498292275a094cab102521aac06f8015032e0cbc18b841902f1065e2a9823482f32a4477681cf040607c40fe8c6916c2216a094cab1025205e41f884db09a60e84616417980462ac405c83f1021e05e42c881c900f60e8478d417995620fc42a088c107423c6c7bc82ad10f6) (ReplayFast.packedGroup 6 0x11bc05a801d066a171438086a10e0e17f434b829f1ed20bfc219c53505da236217fcc4705fe10ca237c0d708d63d64237461d8d8a02ea300c01d04f517d611e85f1803a14be14f871e8a4b0d1c554444394c60db423042bd8ac236820b1c163092d08f601985ab057a149400e85bd0a3a0d1c2218623109208f41348a62888717ac15e851d068e17d42218a62857b00cc29285ab003a147419a82bd0a5e17d410a861d0b8a17c417686008c3b253c003895c8beb149400e80e88a5f0af42fa43c7803a162215ec51d0a4a0074297861d1ed20af42f582691c5219842e087070bfa33142aa855d188e24b215ec61d0a5e147439d82bd10ce0f1a30ec5250b56007410a80e88a5f16ac00e86030a5e17ac22182a48a5f16ac2f5851d10ce1cec301884d00fe33146794525806614bc28e86450a4a09a47c945258a5e16ac32285bd0c3a08f628e85ef0a4a191c11e85568c8f089c7c946458a3a0cd42d5852f042a18742d7801d0c8e17042fbc7010d4217c417686010bed17d62de851d0c8a17ba297c033003a14742fa864b050614bc1a385890c9b08b4531452f8a3a192c2d7861d0b821c043508335003a1a4c33a852f0869192e28e801d0c8e0d1c39f85888c8f17d428e864590ce02f22fac61d159917c638086a111ee17c429785f48c3b00cc30e85ab0bd6007410a86450e763da4176898712e621844bf4645803a23a439d88d311da30d4472461d8066007430e85890c471f1c28e461d8c3a147419a85af0b7e1c04350801d0c460bcc5b68b168c47237c04786488c3b16ac00e85890c0705e439f46018e021a84300852f131a023c4c446019332023c4c845f79336023c4c945f5918e23f2297c7070bfa1c0434b852e8be323bc04788f08b5700cc28e8581068a13942d5856b0ba708a430045ab82a6089c53145a39aa6185a2c1c14906ba349a2c0c03309ca362c2b5c01d0e3d14d64c48e771315057e0af8080857b147443382bd0b0608bc3254091832a187c048452f8dce397c17fc38705fd139600e8af288df39e43d94443844e213a17fc55d0aa90af62ab8555045e01fc67b42ab81ba1994686428d80aa2ab2134c2270c0108f60738257013a096a0f4c393010106f64d98a070712278a073c5830b02020205ec0170bbe1392059cc81098e02f2011c5bb0045022e2af83890f8501d65a183231749008e14688a6803b0a6c03a82990166007401181e908de0af45584023804601d62f482aa80470aac00e80e70a5e008c0f4808b1562005403a81bd1c5208f407082fe847b15ec27240e781ce02ce059808a81cf0aac14c81e90a5e00740118ab1047a039c7148fc304d227e211ec01d00463f542bd82cf047909a649f89b313aa278c50389c50b7637aa00ec299003a17a4134401d853600721b7c0570795007600e82ab853209a2104c39509361254465813917ea0f2200ec1e901160074104807501663f0a104c08b003a17ac03a81bd04123c5a0f4c0b901150706040877d06263dea087cd811aea188c7a2401d8536007201acacb111a04f200ec2ab003a07a429a8299037a02cc2f481e9055602e4297844303820dbc01a810e8a6b17a403a423d86a2106423f823c88870aac00e85350a5e110c01182ff8bd20bfa29ac52f03d20aac0118d7b016611f4294ca0b083228746c74443817207a614d81e88823079416641e9855607a400ec29900390f1e426807f0f650efe729830085ff0d4423b841904790a0e7c5832f0ab507a62f4808a83830a6414e8545038d06c609c825a817b2b9c7d640b7844e2422045c02305e101d60738023853200cc13480231d5201d40d8891c80eb0a640198269004615ec03a81ed1f8a3c2203ac1c1037a0a6401980230e7609a4155857b1d5209741df83c115620cc429d81f1060101361678a62805f07a412e402383820a640198269037a08e42de83c7004601642f582ab05360a7401780b3156219dc42c8075064201ac05b824f0e1a151413a80ff01e2041c3388bbd199a321c6858c41174a300c70b8195003e022c097804d015e3d8205bc2ab078e16f42a280b6805f07040de82ab053a008c14c803305060bfc2088275005e216405e83970686093c1e542ff838206f4155829910810a0e0e08299006609a42f581bd00b63c5c7308209844e298c167839705fd02de0e08299037a08240358d548047070414c8023037a0aac059829d0822071a011c529038206f4155829d078e0a6401982690b7a02dc1418ab10a1a3b9c26880d508b6041c011428383820a64155852905260a740ef81c1037a0f1c2de8650816f0a6c1e38443016e0a0a221c52f053200cc14e829b0f1e110a297c29908dd14a615581c1053206f412e87571aa914962668b3688230f1c208450d873a16042aa444392ae170c37f86a91fba1f8c2a78ec11fb205bc40744118b7a15121e3c36f0eca070414c803306de0f1c13482ab05363e8414e8ee1198a15542ae85810a1a02cc29282891dce104422184d11001110e4ab85bf0e021c1c35085fd088514960de8ee31c9d14360e08299006609a41b781bd05560a7466285550b0215747d083c70b7a210405e82891dce17ac08789570b7e1c0438386a10bfa232c221c5990899070614c844306de1d9414d8443038200cc1b7826915ca02e4433864b198a08bc2c1855489cb38e453144a7814a)) (q (ReplayFast.packedGroup 6 0x2ec05f829f08fa1c2c0d98163069a0cb40ea40799b320ac40e7820303fa2e0c69d8ca504c61aa201ac0350bd211f429481b3017d00d607d803500f22fc415086d301760a7c05f816382c61c2a03cc03501f60a8405f843f01763ddc14f816300f2073c7368f91027a01bc095416382c60b4474a82cc80f3106435e403581f611f403c80350a62150429c8537114a0dac687407981f601e47c8807100de0a7c0f3407981f611f40f5865300f2171c107820d052a094c0308f4480f30a840e2820710f601e414f8f2a83d70ddc14f807f00fa079e18d807883ab134c6cb8a570fba107c15540fb83ba1b8c36a85e903d6077437180fb119e082438a40fb817e077410481f103da079c05d841903aa298c165867104ba188c09c80fb06010b2e0ee86e3041207c40f681e70d8a152c6288653059634322a5ce1904b908260ee86e303aa1cdc4678209017507ae0f581e50a95082653180c312363bfc104473783da079c63880ba8e2b106432984b48dc711f478546d5853e1622362c4d308321aec3ee8d908d830fac2c846bd8eb6194c52b46a98c3e0ca2352c3f71f310f7e66e83df19c91a3e0f082588d170ccc230868787de1362104c05b0412390c09e457f8afe2b1c46b46418c82385a298c0350a6119de0fe851c8ce7118c46a46719542330424a46659982347c3ad83c48487090c68846618eb6145a32ec4e30e2a1ef232bc5671cf5194629e87c50a32077429c832d1f09193e1a28aa88c97159c545457597e615d2318c13904b1188e1d084a1002d13be27788208bff31cc4ad8335070e1e9a2dfc5111c6e1f0a030c061083115fe17688ea8a6307745f88541059a2bc429b8455185a0372278c01d017d11c606c815908c106ce150847d1eed058e5f181630fc900d62a081dd0a6e15fc14f853907ea00740c480bb1642018c0d987b504a23e4401a806f00f1101639e8d4e870b0e5c63343238856193a16bc2d710ae0bbc46b42d785e621ba134c1890c6a0f2a116c40d094a34aa115c41903b6151470d41db943a101453e417f88e62fc209fc473119d04862d48ae8822b11ac73540db86860e5c1e2404d8066002408a817f009a3ae45318ef500eb089c78b404d803a02fc0bf8009022a016c11c804d09be00cc1d6812d01ca060c09e81db07f2105420b85eb0cba13c42e281210e0e04ac347813f01b60414325807481b72e0c62c80db064600841c241db98e6256c061839904d105fe004811500b60074026817f08e213dc338417f8012045402680330a12016c27b817e822b04543288eb90e7e0f1a0bfc3c9079a0e5c1a74115806616f4004804d0cc214242ff801d05b6045479a84f70ce2073c649822b0ca608b208ac04d0ca2118c01985bd0cc214242ff801d05b6045400480330b7a013433085090bfe19440ed8463003a0b6c1fc8415082e13ac11a812105ae15747c8817e85af188c2df86ff0d521c1c2fe859705ae23a20bfc01d0aae195c3328206822b007433881cf192614c41e0811502fe1552298c631078908b600e83c506020e5c19f8ac50a6208b40e245ff803a0b6c2848f0b0ce6118c00e82db0a8a13dc33881cf0bfe1e82339c01d05b614242a284f70ce2073c3d08d3f076d19c632983cc84570074649822b042119960ce81c48cc3002405a8651803a1942250c4a10aa9013600e804c8cb70e5c531422b992607140eb820e809b08ac01985bd0bde013428485bd001200cc32d822b05b6151433281a7036e19843568f7c8cc308a433046659e2e01ac0d9422b8066171438385fd0d26162433a840d0b2e157411546619032298a0edc1db1a8a0694531465d8472293c73081f303ee07d4225465b8b7a17bc00480b5006600242de85090ca2196c026c57b14e6013232dc54500ea041c78581f903fe31c203ac05b047203941d6812d00ea042422546518b8a1c0464886488c9707ec3f4444b9606168c5c242d785ae0bcc2254647833a081a322c39307d60f12320c2371d5d188e2d7884884570b3c326855683d315f42ab8555045607a2090c3991a8e04842be8ea682430e64090849888971f5c43288a90896227a2fbc0e71aa109a60db82688013007400445f59b72148c6784009801200cc38f8af30b5b08a42c0c8190e7d15e6280868a8aef1af42bc4009803a2e9c29a81a7067600242894535803a14d2245c4ad091514d638f829f0b0110e61a08438856715ec0ee8f088037140400d419988c60662005c2b30015135622085ac899f0074474427984f23d22226c01d1d6d10ce1388576877701fc679400b84da002a1d1ce2b17520e8a05ec73b01790b466628494847b133c77340bd847a14d428e85f509aa02f422683bb047a00742de8867053e3f0402a834b065a10cc23f84770c820b443be831103b2249a219c34b065a0cd42e287010d42106448682d11a6e363c7b484090865135605e83bb08df007438e40bd847a1474292851d10ce11341dd80bd0a3a188c19a801d0bee1712226cacd077717ac11e85350a3a17d400e846f0c8a191c311864b066a219c7e0804b09aa170438086a1089a1a5c1dd84328c9714744338cc5093604e47e04647803a188c2c44645847a17d400e851d017e060c06b846b1cf2135c22e4623853e08f2237c23d0a6a11ba1cfc4bb073e125229ac5250a3911be00e80bf0bd617d428e823d0306) (q (ReplayFast.packedGroup 6 0x3384041806f00e2165439f8aa9062a33642f38ae1086504be0188ce107ae020c051809919aa2d8c13380431dd609f2044c05119ca00c467083d701060e0456c80a30132028466a8b63188a16541da80c709c2104a028c03119c20f5c00f808300de0d945f48cdb19be0e0402483af15b2396c05180991a36311466a8b63176e031c133802902863baa00fc03119c2020c2d28cdd01460264050802d07a60dec66a8b63188a336c673804304fa1844309801f19d2099c79984b70282050c6728c0f176e03f4743401f81463354016803119c20f4c0508c4501322d8c021827d0c22154466c86831e1a0aac0288ce5003e337c193838d0a8e179200fc0a319aa0284622809916c6010c2a88cd9065e0224668801f025d01460508c45028e014200fc01f1e1a010c0188ce100e6098410d8705096e151c6078ce509260eaa155c03119c201cc1d683b119be0cbc25483a5069a33442a385150436322213ec0c7075a0ec466f832f1e9d031e063812f83fa3222028c03119c20f4c016805119be041c04c8b630086028462280a319aa07f4644812f0c223e7409687de825f020c2a8869119b2098466880898aa609f2028c09916c6010c0508c45014633540188ce107a600b404183b1064e07f4644801f018e0924308870f0d061544130838d19b233442a3827c8063027c0528b6315b20ab430b803119d202940548c45013e2d8c0558cd5010601cc03886050c0e3c14341861306f2338c1c58ce500a2022466d8ce70a5a0cfc36c858d0642337c2a383b307b60e32044c43d065a38347478e7e80a32b640138019008631841ef843d0aa202246738cd919a201446448f9d025a04bc5ec8c0e80a31af428a83ad055608e4028438b95b2338c00c84eb071631846738419075a031c0288c89047208fc28a82ab19a10e2e671845103d6339a1bccce3028e05140a18ce519b22edc2298cd6855b02940548ce31d1a01bc07280dd08aa024e630843d09e100c60528093006231820e9c0e51e723a32018cce3055a33940498cdb0156335413380a515b2009c04f8b63003202a4622845103a6062466f83dd07661c1460780310c2d0ab667180930156335413380a515b2027c5b18019008602a4622808307c6051c6308edf03a70294054806f01ca074c74640318c0e184c302809319b602ac66a8267014a2b64013809f16c6006402180a9188a020c15685510d2233640a18bb706f20ecc66f849300623764096866305ce33421bcc051009e08fc0968bd919a10ab604180ab013e2d8c15683e107ba337466f83311d1d0ab630685f919aa099c1bc8c888127338c1c58cdd07c202ac66a8267014a2b6404f8b630032010c054808300de024c1568edf01ca037474642ad815231140a38141028633946078bb701ea3a1a049c0a9188a024c0a3814319ca114c5db4093871633741f080ab19aa099c0528ad9004e027c5b18019008602a462280830d22197c76f80e50126322421e82ad017d0e2e0558cd504ce029456c809f16c6006402180a9188a020c1c58ce306ca11546728e8d07c6051c76f438595b233842d2838109ae336a139cda51d190916281805b0d3a0fe42df421d977208744ad4207839236820c0c1230e2905ee0df80bc826f3e1428c4111803a28f2080c5a7020215cc09b805b022206ec1a28eb518ce0ba4551812a822304042b9813718e218ec28c817b0a3a0d141018a63044a04420bdcc7104e604042b9813702463812088c12b1bb201bc03e8aa3003a08044ad872d017e13dc0884101820204de09b81bb00ea298a09bc3450709040609b81030302016c08083c918e60d140dd8f1702f631c479183ed07e20914295410189f61cdc09b810101fe081a080c101026d081e09b818309f6060402d852b040e193c0304207806604dc27d817b01ca016c1d6823903763c5c63882730df607b47148a011a52081c58285a3170d081e57c85a3040d13ee1a2872e840f2df42918b62826f04dc103801508ff13f40614207826e13f40df805b079204dc10383ed07e206147c88c7109f6034c122c20103da0a42103c18502fa091427a862503761dd209bc8a30e7a1d142f481370756081c0b1847f0a5631cc02d851518e20a4c10081ed1c5216346cf8290826f016c00a8345018604dc03047458bde150c7c087368e7b256c054872c8e6f150c295472d8842256a38ac1770c4906ae2da84a303551b8e2d98561186d1b4e0468d008d8b29e40268df48d7b14541a846a987aa0f6c7054671894a30222f9c019010a17ca311c325076617ce592885f009d174e24084d289df13bc412454b88da173a298c16515a114a610a82290a3a174c0a98d8a8a43119445c834710161aaa0f1c53d03c5107e14f803287771114601417f85b205fa1b5c2c105b506ee0dd8a628653098c194409381260de218dc45501bd08ce006823285a32bec165cb01090e2ad2163c779058e1482155c19d003a0712104c55b07762e5a103c05b1d6a357c53141eb8a5a2eba044c0891df9079e172812a83ab228c11b876b0b2106ce111825a82c7228c33f40fb86ee01cc7c8407981f600d42de847d19c601e457f81630dc60acc2e287010d9e075405f847d0e1606cc20c834d1b1e0cb42f941d595fe062c62c8ecf0e5a32ac6198335034e0ae45d98527040d058e01a85bd08fa03ec67180790542) (ReplayFast.packedGroup 6 0x4ec099807b01b2055c702868f059904ce0c78e9700bf01c4139405385423be40c5829f0002014a014c2a1053e00045318ef90052062c029cfc101c23862014c02900a60d0c292843d04dd014e14f800f09360a8477c818b02760b040008333087e22e431e81f304b2349413e402985423be40fc82c105860b14662833108c215640994001803a0a841568001198a298c7ad8331073a00a40298e6d07f6017c180405380520a84000801d14c60cc476880bb07420a3c09e825100aa155c12682c900a61182126c02900020a84531833107420a3c00e8ed1017604f4128855700aa331445c8f5b049a036407385ee849b00a400082a114c60cc41d0828f003a3b4405d813d055a33147ad839d00aa106c0e7824d05860c02126c1cf02670b3402fc1fb000900a600e82a10002331453183311da202ec45c83a1051e0e747ad82ad116e017c2ab822302660b142308029049e08ae5df813c805300a412e41338266097402a841b060104ce127813d08e23a5a02fc55304ae096c5f980299c3201540e085ee8003007415082ad053e15542ad822314c600a4292843d065a34dc137845908ba02ec1fb80d900020154099872b0aaa156c000824d00bd04ce25c885c80bf0fdc2ef829f08323ed4007805f015900a61508ef90542156c531833306d20db47ad85550aba0074156829f1a2622e4228845508323a842f0872f0a8a00a445b84b50586082c144857f0b8a1c1c2fe85991ed100a611c824d04a2069c2a282b5096a0ee43b982c30052053416d81db045637946838ba11c16355c354826302650b6e2e287010e0e19a42fe82a911c21efc47442b583f21042156c65b14c63e7c05d834318cd0aae2ab8dc10ab50a3e14f8e49117a04aa13ec5e70bdd09ce702825884d72aec470426185e62382122c48509aa2972117c0711e75034e069875b0ef1086e2af872884130dd41bb801505f9040e28e81fb0a2d008e31581030912008a103cc3311cd07de3448a74806b16f446782d30a8600d20f5c01d05b5079e00e82fa83a722e42928520827317b409c415d82ba079a0c8c54317323bbc28c8517198a08220bdca4f03ee39820bac5051849056e2fe869b06760bfa0a7c5e9040d05066a786cf0dda1b3471a85670e6a31543de8c8d0b3104e62f4843a825f1584338411b81ce13ca081c8bb114d034631d80bc819f007417a87da8037159c00d86bf0b2d031e53c8d6281833e7c05d40b18ac20912049c57d09e50226080817a810f06fc29440859c661c04350874080a3105c74f404f827202ea025c015038900f61738b92806f3dcc269402589020eaa00fc1510de10066671801919c2007c0128ed315b20e0466d843d0139006627b8018804b338c0128cdb009e024a012c01918be009401e85a4804b00945b1813b0032007c196803715b23b4c27f8f9116ea02d43af8d3e806f00945b1813b188a04e460781410032137c01b812d19c202540ba864319ce338c21e8e45018d009600c804b004a336c01e804f0b4a0cb4671843d15620d2c329846b0c69013e62f8018807b007c7698ce2804b0094042808715b239b462240258032007c671803d176e3b4c0108335025a137c01b801f15b20e0467084f9188a0094696403d99c6008419a8019025a137c01b801f01ea3ce46728ed315b20e0467084f9188a051c0ba80258c7e184c0278c61075a0f9c20e4019803e338c7698ce30032336c00f808918c2392c670401999c6014400c84770b8e339a00cc0c119ba007c6718ed315b200641bf841919c100666718441018233740288ad9019e338467385c71ebe2edc00c86b91889006656c803707862d8c1de8cdf07b20c9c0428025075a00641b38617028618141ad8ecd0d061be4068838d016216e4282856f0569006656c8085003200dc01e40cf81820dfc66e40c180a20274028832d1562298c05f8ce3025a03046078037003e0d9476980f50206339456c8bb7188a0234067819f018f182c04680371e8e3222060c0511a7e0cb41a5809d02721d7c6cf409d803a0302028cce3087a336c028809399c2022600f8ed301110146671801f1cc610f47258c60806f338c01b8c4500a2338407284f902c50146072809319b6338c028832d1562194a028c05107f21692049c05101130e0456c4037806e2b64028c0e5003e3e4201bc03702d2338c0e98ce51d1a0234072805116c6022414c865319b6006401b8c6108aa06245f18cdf0176303c0968622811300dc0b48ce31d1a039418d809280a300dc0b48ce303a63a34046802701ca0144044831b0b4a31841e18cfa8113056c607816119b201ec672814705620a7c15082991552036405d80bf025a125c21e808919a209ac170809d132e121c66f833118c1027617080451e060b84022811b051e3b24259408995a608ba028ce8d01ca09cc06e829908aa02fc21e8c608063120467b401f99c6339c00f803119c201cc0288e0d03d614b466d844108aa11441c286d9176e339405180990142337c7a08025005233545b18c45018e18443418191096e37fc21682610a8e17442c98cd080a3007c0188ce100e633a41eb805119ca022466d84d7065a0b7c28f8455176e00a40a7812f15b2086c66a809d014e2d8c6228e8d0086138421e8fc504fa030466c812d04e21b4a13ec06f00e21cfc5548314843700a46728ce90062))))) (q (q (q (ReplayFast.packedGroup 6 0x76c17a874d0f3217b401e8755003a0bcc3ae403d83e6084403480b30bd200f40218687009d010e2f4803d008a010c023806f00fa047c5a6822907560cbc093404f80d2084405985e9007a01140218047009e2d345aa8573045208843908e7316ae2d4414f831d1e4e2d3c2308b470baa11143db404f802201a410880b3018617a401e83bd009e0ba463a403d82020124021804718ce0f245b5870d066a38ac1128221007a29445c58b9f1ca22e6c2ea87cb0f921b2c20040b3816601a4024804316fe17245ce40b3842201a410b807d0bd20fbc5d483a90f5208443c387770166031a10bc3a7149e08a467a811f1dcd084603481f30246085c2f48210842f0074091870d027a01140238043169a089411080bf11220e6c734421181c204f424b81590fc90706316875c80d317a403441b584520bac187811a80d3016c03487950f0e012402181b50d2a0702034c7870f2a016c03481f38ee20bb40edc01d0eb901a60c087770f2201a43cf41c186aa1dda0dac7830d5e0114024848f0f3d031e022804900861f343dd87b706aa12ac79640b38f2a0124021835500d21a5435786148127015408f8229036a024c2ba40698092010c023863706a900a628485bd006601a40c78009009a031c3858f1f037a00a2034c069006600742e2870702b619d2034c0b3009a01a443941bd998a38aa034c0090b7a063c0268509018e00cc38581bd1e3e33142aa855d134a01a42bc89b50af626b20dec04d1351063e0268033031e268c49785af0b861c1c0ad89c2831f013410c87a282e325dc0b5c2ed02cf007446e4111803a2afa059c0b302ce08e47d3816b017202cc0b38239167502ce05982ef05e6007446940b3831e05ac0b385bd02e202d400e873f053e01340f581bd06da34bc20c80b5016610f40888300837b08e41798e910e0223645da86cf0cd905c600e816b0b7a05c414f80b503d505c60b382f302d608e400686031162134c2de80b508fa365a0b5c1670472007459d87490c91059e17981670b8a1c2436487070bfa00742e882f704721c743ae87590a8e06f446c88e91cbe04343178ee91baa099c65d816b02e2091c73886ad0aed06f600e82390b1206ee14f804c835f165c3dc84e28333196c1e2418f803a08e45794167803a09820aec1c5042102de02984631eb6031c46a834702ba06ec05b8a6282bb031c0008f5b068e014c019873f05e1055e196834c818f0004029801d0229014e07080b50026000405c8053087e055c063815d01121b14792415d862e07ac6b140c783d6031a0abc053087e02d400082170e7d031e18b80c68193032439f412780b60184639405388c6038402941119cda3e4404c813c81c322e405a800108ca1aac19680b914c61cfc74781a51e2e3c9466181d2816702d45ee8123023e1cfc697836d08c610f43454053802617ba027c0ab00c1004e0298111016a02cc000801301c20074027807594c63a3c2144053822202cc000801301c2162c5318e8f00ea014a088c0130ad5038600e8cec802702cc2d680b301c2004c2f584190bd23c4c10a8545000202d40f583a31c560cbc7298f4481c302cc6c580e108ce39d2070c0b31b16067c0708ad7190103860598229050610fa064c32f1c5502ce2f480010066000408880b5024e02cc00980e1033e0322093c111016a04b42f5800103d6055c451816302ba076c1188d8502ce10fc6b781271c3239b41928c2117023cfc57e83010be611446c84167887a363a0aec05b079231cc1a183aa82af04440ab815d0bd6246c20c857318ea0ba4095415d822217ac0ab84191c7e149c055805b08b210f40304157822202d42f5800102ae076c11881eb037a36120abc0b50002016c1e48c73087a1fea099c4d10479047679b825c822b28f40048f6680bf0054029c227055500a600e82a48003014c397800100a622e2000c053086200a408a82a10532298c099811d02ae01c47c8805f03b2083c160807f00f6069c0298f5b087e0a7c000842101860574095813d04a20a1c2ae82db0afd05763ff800482af00a408a82a114c604cc08e829f0002381424181150266000401480531eb6017c14c82a102ae013c5318f91023a0a7c7028c75083217bc0e083690009055e14f82a114c609cc08ec29f03e607841298293052a04f408e815d1bb20b32099c29f022a000407080531eb60a8414c802914c610fc02f84190266073c02784b5000a0b1416182c108a20da40b34133853e0a847e04115853202ea02fc05f00a610c202fc2990542014c02f8d1308aa1144221854480bf045402f820103f60b0c150829f0002095c6928d4a822b3b44029802905420a6453180bb066615cc1ca828e80bf014c7ad841900be0a8414f80010a8a077429d8d251da2014c01482991a2602ec09e8ef3051e0fc47558ee704aa07f4180405f80a63d6c20c8ed1035d014e02f82a100a6298c1a1832d1da2073c29282990ca609bc099405f8542014c531832d1da2073c1a185250532118c22c80bb04de130402a841d14ad014e014829f0532000402984630986066465e80bb022a1872029c43d0542298c196845d058a000414f8f771da2014c099805f1f2104ce20c8a5680a710f41508a63065a11741628f7708323b4414a8f9114ad00a601484631eb613d422c832d155100a61508ef900520a7c000818b00a6) (ReplayFast.packedGroup 6 0x12545e281891aba11147b588dc818b1b3c06287ab06760bcc2898df3034e3b9c12b825d0446072a042c115018e0cf4014805f0bd603a400485bd009a0d4430d89b5021e05ec04289a482f717ac23585d7062e03146d4410f8bd607ac6b8847b0bae0c5c0628d5a81d316a42d7894080bf045400d805f010e031c49286a70e123a44718894080bf04540148009017202d4026805f02f6037c087865302ae03a20bdc463104e1aaa074c5bd03d6117422780e9097a1f4a087c009016a01342de81eb017200a47ad80df117e0cec5e3844f01d2032c3e9405f822a002405a804d0b7a07ac014803300a6017c0cd8e2b037a06240878253039e05ea0cdc05f01720a9208ac115003a24dc0d5819b139a014c48a419b926e066c0d58115033a02d43f7419d888216f407281eb12a9066e00e8915022a24dc0d585bd0066014c05a89cd0bd6037c0f587ef13f612f406582bb09ee2f344be85ad10f9045600e85bd010e00cc4de8115122a3d8c0c0819b0036097c380419b9d22259a070cf35003502ce0cd8ee080d3095420c831f032d006e0ce801b13c202cc4ec840d00d2277407085e90b96171c4f285671b2636840ed851681c3067400d89e100d2277405989d9081a17a44f2856717da17a42e486411c4502ce2f6819c80d3006c00e8e291225006e00d819d13c21034059401b93c2276c03489c9033a17a44f281b5003602d406386330165006e00d89dd033a17a4130893313921fac06589e5033a037c2a085ed13b2134c2b88c0480d3276c0ce8069003627745fd84f080d306740da80b901c2244a00dc19d0bd2279400d806918aa272419a88b9018d01a60ce806903f70cf462a41c58ac232520cec9e3036a07ec044824d03f6278c0ce85c50e021b7c36781b5003a239c0e2890b034e140c65587d1066a06a4478424d93c60674128803283f72cfc13341c5840e242a0cec9e3036a07ec0e2824d1d221c0413382f310f2098402689a7033a2d6c18c8447018e157402984f305da22ba0cec9330ba2278c17c819d1ea509861338251853e2aba126c01d11be06d44f282f310f2046c55741c5838a276a0fdc1a713c6071413385a113b5071600e89e3036a022448941b5803a13a20d5c2b1001200747b3419d806608a417585ad1cc2024c29a4077816201da0c7c18f0ada157c5464199950620dc542418f8c962a22022c4a30089056e0e088e081f33e1431d4087810e03e400e841f0e3d021e2de80f902b603e400e871f01f200740438af282b70074297811481f3056c0ce85bd01f2098428c873b031d039e073855306dd063e3b1854481f3056c07c8033049a17ac0ce81b5003a067c0e2818f04a214341a2867f0331063e09e80570356108453183450331056e07c819d036a00cc00e818f033e180c0ad8335198a15542ae86750b8a1c0438386a10bfa311c21a415b81f200cc13085eb003a06740c78419034e145c0ad853f03f60c042e286d90e021c1c3848de70cd217f436482a911c223a40e081ae84a33e14130418f81f2063c0ce81b5003a02f448a424d833a03e40198251049a03e4019819d024617ac130841904d6145c0ad81fb05d20efc2ad426b85d20a0a130c0f9031e06740da8260849b067407c818f036a00cc00e824d122909461748580849b02f428e8581068a19320dac033023706d45278295023506d602a811b836a047c08d419d878e022407c818f02d300747b140f9853e007407c824d003a2afc07c801d02d2069c2e287070bfa3d8c2c48f69086e1e8a0b4c5c50e021b3c7b183630a1d03e600e8273003a17ac13d826b01f2171438486c90e0e17f400e8f69081618bc6ea8e5f035e12740b4855d06220c4c2ab8b97033a094400b8cbc84f7007405e827a84df007413940f981f2022413740f9803a09bc14f80f91ed109ee7b18abf1bbe09ca137c5eb08dd03e62e287070bfa2afc7b18ddf0f460cd413781a701f209ce21188d884df171438086cf040e30cc7944267803a237a130c01d122909667078e1f090e310212ac539063e145a0d5c07d0bed056e33b851682232cf44e785f51ba5031e063801d053e2afa063c0c7138a17b44e180c7138a24bc0d589bf0b7226ec206811102b6127432b825482b718044e189bb081a031c4e281ab137e18944dc815b04ab17a44e3415b894634aa063c033018e00740ad82551379056e0ad89c28357270c12c89bd035627140adc92f0b5e01344d185c10e0e056c01941ab8bd200744e185ed1376103412c89bd125e271c2da81ab1382270c46d82f310ea0bb44ba827b09e606042ae8391137106ae49785b51386103428189210ac206ac3e1849d13720e1c24a4259803a1bf212acabf042a09ea129c30109ee0ae2126c58902021c7a123c01d1c521b52086c3311a6d00f601e810c847b00f455c4231807a1bca113c03d0c41086601e8ee4842f00f47384211807a3c020f9c98f12f5076e11b81c90d820fac58e8cf2838310343a9415f9d8628320a0c1291c59031e00e8648816717b44ec40698bd22792027c23f0492323a024c3e902bd011e01e8140808b097c2ff86c30c11010e1c986450aa900f601e801d053e070201ec1db0c520a9c01e803300861e2c02282f50e99011610a862c808700f43b385af0066011402480090b821c0435881c103021e0c18184910ef610ac029877e807b)) (q (ReplayFast.packedGroup 6 0x1ad40a8869b0dcd0956213817a84a700740448215010e040409180f90bc6177c1758213040e0e1c57388ab148214740c781a705521414333417584a605d436f86ed022a23cc0a842538abe0452128c1230ae613d40904109821200a42fd80c4849b025c2b08028848b2d143ea8abc848736442438c20847f1e940948420847b0dfc6c9423b89021372111c48109b1085e24083a682571204095401b8932006a103c49b003507ce1cc801a839712ec00d41c5897e006a0e1c4cd003506f6265801a8377131400d41b58992006a091c1230035043608682b683670fe41c3895a835314142d88175084e1b44370404f8352013c5b4823b16e5013e0278242835f0eec7004169803a05a20d5c4c7003506a66478b5d047e325a0c3c01d030d059e00e8166833b0d446b840c1802a0302003c00713f1066e00387f68333001c122418f800e28020c3c0070afd060600382d682f7001c4e24179800e13ba0b8c007108505b60038a8e82d7001c2244169800e2c9a0b3c0071479054600389ee822b001c5054109800e2522062c007142d02f600389b2812f001c5134089800e23aa043c007140d0146003893e8067001c5074029800e28aa004cc430101001e003801d00123d9c57980bd0e3d005e0c781988027014c2c44007800e00a400e801301121b52009c009000e00a400e829f1ec5001e0038013011217c40624013802600740048f670b52005c751801b000e059c0c0841e802f00244de4013810e00244fd4007822a00742c48af3002e0bcc00980c7010e1cfc0bc801b0066001c4398335072e0142009c0970b52005c00e8e910e0e1bfc2fe8e3505e619d458587510025025e0438b33002f005c00e80091ece005c00e871f012e02f614f80c4812f005c27240338672001a00bc087002e054400e80891675005e00e8151011219240a88089010e005c00d80bd0066001c19a8a3f06b2010c32d8ea68067007447488e71d22158447f87470e0e0c6413284b1095e17f463c884b0eb2025c01982ef021102f600e801b1d221c0446c86a1112d005e0a8801d11d2005c24e87030e8e239c05e855d003a05440448d470aaa19645da40bd82a2286400bc01d002e239c044801d0a8e1b540194017802e06e431c80bc82cf00240b44151803a00244714115803a0452084c217056205b2081c6390035004e363871111fe042463c40098012040c14f85c50e0e17f43808697003a004c19d82ff1ed1040e2e287010d9e007400987d111ce0a7c79440138206004a004c5090011004e009826e821309940a8823c809b013463840138376004a082c3cb079a0f9456f84f71529013678b82251eee3dd463984f70156049a009c1090b8a1c0436f86cf020a01340098503195630cc19a81a703521c92009c0131e520422026c2f50211004e00985c50e0204240d38a668027013414f8109054e1c7c0828109054e016c73080131ed1042602681090b8a1c04367801d040e069c36f88e7020a140c6558335035214ba084c01d021214bc0264109809a0a7c2678013820a016c02682a10b8a1c1c2fe87010d9e0eb411c85090b7a059c04380130bd60acc7bb847d0a8a042408380e50895059e082805b0b7a17bc0b381a718e206cc14485990b3e15741fc8d47059e322c2b488510279059e02d8513066a196c1e54153892a006a090c4970035045636a8008821f007436a4105803a1624081c509053e002207cc625003503a65ef8e0681cf10ac74485b71d0903866b98d6d090e306a06dc105017d022e06d80e913a2038407c808b139a140c4e980e7038a269207cc5e913ad03a64e980e901ce269407085ed1396102c0b589770452060408d829f13ae24c42b885b50aae157473d408b81d2022c07c821502e103e6074882f0a9e0bd429481c311b9022e06d817101ce26944e980f91396102c4e880e10206043c4e785050abe022c3e1801b070e245a087c7c50f8e0c7c2ee410381ce03e420c89a513a6272c20589d101d2038471489cf0abe36542f481c881f317b407040e781ce03a643b82f302cd039e07389cd0202036a073c0e713ae007446e82ed05e60bd44bb8877105e274c2d680b113a1039e2f480e193aa036c07489cd01ce031c043812102e217143808b5b134a1a843a1892501c22742074c0db003a2374179808910ed039e2de816713aa00a414f8f6a81b720bc00e82f511b9034655b886c80a3010c51f8ea6805300a400e800900a206fc57940c5837e00a2042c26907ce1c4a028c0b500a1017e0ad82ed03e50146004803300a200a40d3801d0b7a07ac02f8419010a145c2e281fd0e021c1c38483010cd217f4364819f054a0aa430188e911c2056c72985ef1bce06ba042c51517323e4a02fc00900be0d1c5318009005214545cc405f80123d6c019851700be16f40f5802903fa094a028c009182a00cc028853f0692010c07c80db072e0b3c40c891b01ce3a9a028c349182a19cc05a805102063e44129805f8b3a1b6a014c03300be006c00480bd0a3a0cd4068802902020074003864880bf002405e802902023cd41cc8153034a09fa014c5ab00130454014800900be17ac042804d01d2007451781150012017c0148085009a0314074c62509da3cf2062c5bd022a002402f8029010a02d47488701009a07ac7338033073e17ac18b80c5088e358c24e8463030e) (ReplayFast.packedGroup 6 0x168a01cc085083100ce11e8b02804f14dc1fa8538800f001c0b340139ab60df46ae400995ea00241c0837f00fa356c26b8d5c801336946274003987a386c2438e0a800300040b380030172004a001c009000300cc232800100061aac45c81570bd2119475c843f0002000c355801d0066009c22d8da5017601ec037807d00a6298c14b8f9109ae11340eb85410415009e2328eb90bda10fc00080030d5600cc1f98b750a82009c0298a63089a075c0d2853704f2018c2c78307078207cc09e81590445009e2328eb9003a1cfc38f40038bda05fc01c82390bd202d400e8465000201240608431183e04c406a80ef01e23ddc2e78193036e069402c825b04ae068c4068d051dce09dc1e7873f024a081c02680411c1a014400180271876309c6058c3f09c204e2001c00301d21a247084027804e121c6428e211b9a34c46848c29011a09b42a4405185962cc2026c46514ad012620c803308ca0b6445c815708ba03c452b4039816a1392019c0331a42074a019cd2108ca000429e8d2f026d000600e803308ca00041698bf10bd20a7c01c8f55039234646cd804911ce086c42a404985e60bb40688870807311940008aa9021a2c82019c0010302000400481788053044c2ed8122801305a4003c29f00660b9401c8573001200cc187830d000e00a40268081033e01b2014c007007215cc0048033061a007444880be800f00e42b9805b006600242f185eb0202001c01488a3016a1cfc090838f07960b8c19a8f17034e139c0634039801200cc2f180090bd600a4080803901f2001c05e8389022a0544063842706821b9c34c86a3087100e608080070052014c07c805102a2127c04540338202001c01480090066084c11082250072093c2f58055009212740478089010e048a044c009006600e41098221049e089402a8049093a04040038029011204cc028408f893a00a40048101000e014c0288123011306f411540498066084c11082250072015400480490bcd015600482890202001c014850300aa179c2ae854d0dbe0454376859880ab01542b98f2101850156053821c807300cc11282210012015401c8093011e01b43be4039811200242f582210126023c10e815900e600e2047c08f0075024e1748572811f17ac11085e712363122044c2250442048c2b9806d043a048202ac0330442084c0148009003a022408080070092023c04981230242081c0de81c3070e020419b80550dc2097433580ea8127179c003849d00a3140c02880bd01160e242dd8322811f014c2f585e7093a06ac043c0bd018e0d0412f40498202001c01485030066084c2ae854d0dbe1bb400485eb02a2045472f80bc80670bac31882eb006607840d84033801217ac14482eb0246047c08080070052140c1498ee7052a00cc2f3858507e238240c7895b04c100ce089849d00920fbc352877d12b6063c0ba80e7018900a6004811b010d002600481230bde00cc05b81650bde00cc05b80090246047c0898101000e00a4008829f0332023c049808717523b9c31840938a061b443598e3d0179023e02d8f7518f500a62f780b70012048c08f81130202001c1098229010e140c047816b0dca1b7435b871b1c7a031401486e3012d023e112822100b60cac7ba83cc80670024091825500120ba4091811300661acc04780871c560e1c18180c6811f1bbc3598e3d017a31d41448115035212440d9859a8067040414f8007011e021c2818032811f19ac14d8089001203ac0498e60806700cc38c8050801317bc08080070012023c175829f042608a411280870a0604240b586e10d4605b405b816082db066436881658856022a0b0c17b084e0582084c47f0ae5023e2f7808f021213d42b94161887202f2084c5ef011e05dc0b285e500121cfc14f8129063a08ec1408fb702da021a047c2f9001217bc080800702c2023c05b80b5033605c40c1808702fa0cec14f8108830713cc14283fe82fb17bc04780b502e200740cd80b705f200242a3829f06d604a408482170712361c32980e082e315cc02684fd033e030a047c5ef011e15cc00e8183017d023e0808171053e17bc0478183030a0024080812903d60b8c5e08557042e0d44070408f85f217bc09e8055053e04a414d841d017e023c23584fe82d71534608824c82c30be42f7807b00de01f40be830b02c21cfc2f785730012040400a816b016e110c2c8817106a215142798217185d05ae2f7857300120404003808f017202d420e8f91033607ac27f81090ca60cec08c408f83320404004800702d606ec14d84f30112157401985d90e2e19a435086f70552142c047817a837700240b581990202001c04385030dee1c5c08a87110065002609085ef001204f40e281850375071617582210ad2072c09040098bde015409081cb042a07140044215824201540ddc5ef042a05dc0e58531037600ca10ac2510bdd06ee17c808702460a7c1038121070e2b9c132868516320a0429d818e836b06d4090410184a617bc7148100835304542b08032820306ec1298215010e04040b6c18f02da02f42828033091606a404580b7018d099630c82ea8377048c1518207198a1cba0dac1b503760202129c29f042a021c1298101017a17ac714818f0a0a04540a880510abe218c24680c700a6022a130c1750179090e1218d8484bf0e2408a817b07fa))) (q (q (ReplayFast.packedGroup 6 0x2ac08a800f00fe003402a801f002a026420c83510f3900ce6b8838115fd007e0f88cc90091003600781370156007c19a800d03921914019400d803e0cd40078055031a02ac0948015013204dc02183e50832319c00683e50aa90036074800d02d23742021c01f001e02ac00a8099026e0354019888f0db20e4c02c4033802a007c04c8032803f003c02a88a301ca02ac094801500fe026409b8d711ac6376c0ef801904da010c02780f715fe007c06a8051949634fc6be401f802a02641a8800f079e189c1e18d97003e2e0a027c441002a04545e781cd032a3294722845c808702ac00781291ac601fc09b8099002a376c0ef801904da00ac02a88a301ca06341e7807d00e61d6c0718d7d179e31a42c1814d0016254c16e867b04320144184840f16961b0406a40319afe360c2ea8d5c802b003c02a88a3016a0632007c09d001e04dc06a80ff0085003e08a8137001e000402a867f01aa005401881f100872bfc1c0837f1ae2135c6be4031949a02ac0248cc900ce010c0184049859a0a7c446403183160264664806715fe01b41c0819c802b003c02a867f01aa2934055813703aa0004220801503be3c9c0184015802a0dcc0274031815601240c5812d026a00640558d631846366c5e78c6904da052c05783d7022e084416e840f0875003e2788055003a00d401880ab16ce226c04e813706ee027c00780a1152201ac6628152813f2d9c44d8a4d0e6604847c8806b851601ac01281488063027409b83770156039c02a889b006101263d28172806303e40088f77026a10fc0188e6d0091027602a867e813706245508152813302e408a406f801a09045314057862e027a027c05715223bb405b820505460c5c02781691ae101660e4837b01d2380a027cdb51b8a0dec6d4403b8086003c00e803f017d00de0078043003a036c08a400f808600740558059013602d40008043014a003c02a801d006a0054039837102de01bc06e8099014601c426d85910f4a03e404e8dbd006e00ec11980a903fa02b42c1804f1be502b659e86f50cde2272054c09f01522cf4337889d03ca1bd2054c7610875027e0888d27029206bc3b4409d81722e6204dc0150e7e010c007801d00de04ac04c813d00b300fc05d4057816e376a021c0110086026c007806f00ae059c04f4057808602ac04d8ac9001e01bc06e80ab00ae016204dc0150086026c16380011d0206e46ed40438086015e00a8aa8808701cc00a809b06e602e4021834d02e22a42021c06f001e02e40218001013e007402a80bb00ae003c039801501360dcc04e80ad0402295a04fc1010f25027605c8073013d010e039801501360dcc6ed8a91013a0154021409b80f6026a053c0c31045026e039806f00e20054055811500aa0a840d181a5033e229429c8537053a1cfc0318519020600042c7809b08b6088c0f9841900be05aa04dc06f019901ae6a18e14804b127c25689f0801f02ac05480a1002a01cc08e800106e22a440b780d301720d3404d823700aa04941e4889b054202840538073001e01ac323400f802a155c39f8025001e048208ec0a90142029c0398015016e376c548837300f6075c1058ef50899010e0b280b70086027e210809f152a049408e844d034605b20b2c0b70086376c00a805508422a5405282c703ae04dc1058165055d02de05c81b9016d010e021817180aa1062021c3e5082a376c0218c6708dd05be03d885282db108454a84a682d7378418b8dc502d310bc19e8df48067031c19e83391355001e019800682cf1bac003414f829e001a01ac035000d05961ab800682c30644003415b83c6001a0acc17f000d05462128006827f3bbc0034139919e001a09bcbf1000d04ce2368006826311a400341258b92001a08fc53d000d046e2e68006822b173c003410d8b96001a084c473000d040e19688a1000239fa080c2d9000d03be00e80e5017d03b619e840481d720144e78d2b100d03a600b833d08e9039e02a818a81c3171c00340d5800e363c2e38d9280cb02fc000806501b9034620688b4812f01f4039807f07d2025a062c0010eb610fa061c0070bd21eb400385ed0186238406884a511d2103433884e3025e157436188e70aaa1ac406240d18002022a062c3871c4e07ca061c0070bda001c061847305b210640ad8d8e8187001c47087db02de062c20c815b18ae31fa020c2d3000d006e020801a81830cf40d640bd8b6216cc4e7405180a2174c04440b98a86001a05bce810a3502ae2f48006812f3b5c0a94003848a30bc1c08002811f35dc6ca837b1b05010602080e0811b395c55083008113048c1034087800e14f47c387c48103020448f8812810312b40404085826a062a020c2d106fa0102040c4a3100501ee2a0800680b3159407640558bda001e0b48007030d014e06e878c80a301345dc4037800207cc01b8102809b01ec749404b831200e41e2404984860b441bf80419afe30742438d7880670b542f680e50bd204fc58180491b020df40198d7508320eb41e183bd170a01440208d3d009a329c02581db0aaa34f40268ca7041e06fc22581d908ae3132025c3bd078600741a7804b041e0a7c0ed81a0808310641d68a95015601fc020404d809a2e12028c2d516060124578404d8492112a024c2d50a9604fc2f680391b260e046ba875b0ca234fa020c2970472) (ReplayFast.packedGroup 6 0x40088055003a00244518377004a194c7368300804b0034084801380aa058a004c00d0012398c0008011001a042400480fb01aa004c6c08021801a0dec21e8d74802703540008011001a042400480fb039e00542e881f1040607f400c8b6f00260084000800d021203ec0e780251a662dec64e80911da608dc0474025887a0032010c00d087a35aa009c02b06f62f246298b7d1a6a327c0a183b50042098c1248edb08061c3a004c01d001a042400080150ba20044329811900260354180838115560ddc5d78b01160a04a42ea80088027000400680111a3e00740848653002a174402a891b045e08fc3608bf500262f542ea805280470004278401793e2106406880d4802b004400a808b002e02ac50140178002005c06340158022003400a80ab140627ec3fc81091532031a00ac0150156250200ac01100aa02ac0658441140627c44fd850100460d7404d8bc8802300540558055003a00940168035081a0044579871f0f5a3d9c2d687230a220cf405388da802301ec02a8015006a103406a891b004a00b400e801100f602ac02a8015006a103406a823f004a00740148a2f0f56359a014c00d005a035401d822f015600742d68a51024600a40218159026623e402289068087003400e80bf0ca6000402581508077016c44581630ae500d601284ce805b007420c81c101a9009600a80ab00aa003400e80250f623da433a82a3005a00ce20c89b1080e0352016ca0d127a16d44fb85ad00b62814281802d079a256c1978db0805b016c117802d067a0114125812301160a340da4025802a02ac02a800d003a103406a8419004a24547b189fb0b5a27d4097808b000204cc05f402580aa01ec00a840d01aa10641d680ab047e08bc17682f305ea0074012883f110e28bc02d85ad14a22824055879b001a2f4c6b38b851b4205341388563060a19e433e8613044e1a040418ed31605009602a807b002a103406a8419045e0bcc17a80ab003a009440f871f0b5a294415e8838804b015403d8015081a035420c891b003a0094008c5890e3a004415f81e9014a0572012c05500f6103406a80ab047e0bb4006801d004a24a46a481d70549009620c805b045e01ec15185ad14a20094016c0c702123dd40828163012631d2012c33d0caa1a341a98382802b02ac02a801d11c227c439882ed13ce1a4c4f6897b002a10644d4840901a900564f680b10b5a27aa007c00f13e1004e0098af4801f07dc2b3895e801b0094055800f01aa015448d800d17ea04dc68f80151afa365c0168a9306ba296a016c4a513a50056012800f01aa04dc0068d1f00aa29dc00a8a52804b015400780d508320034055891b17ea022c01680c71eee00ec2108097004a365a016c00d0116003c06a81371a3e015404c8419015600746be835d0059003602a8099026e003c06a841901560074000800d006600b40634033801a04dc4ff400d801a0154000800f01aa026409b801d018e00d401989f7067a35c4726845d01ae02fa01ac0c70132005e0558034801b003c06a8099026e02ac00e800d002e000402a80c7083200b40198035818227ea019c001018e00cc0fd89e68067197424e84a31656054a016ca0313e60cf42888bb51efa16b44fe4017801e035409b80ab0116015448d8bf5002e27a469c8a02802f022c1ae800f01aa04dc68f8d7c802b0d746be400d80aa02ac506893d026e27fc00780d5047e246c4f6800d000203140458bf506ba117a006c00f01aa10640558a0d026e27fc04c89f70a0216d400e88e9001a031c179833d05ea220c6b18c39107600b40af400f813204dc055801d001e00540008055003e005c4f888e1137627b43c289e7126a0cf41798046802f02ac2068a0d002a103420380ab026e003c02a8017003e00040068099003a16c44d8893d13ee23a4063815f0a020bcc19e82f51872220c41d802d884e048c2b9401780aa04dc00f800f013204dc05580331ac60c5c0948c7d005a1b646f380171b3500b60558137001e04a463e802d1bf500ce00a80ab00020154019800f07f204dc6b18129005a31f46fd86d909ae0f145088d70806710344f880ed137500b60d18e8a803f27fc20689e8803701343744015801a04dc00a875b18b2025400783f9015635f401683d31496366410181fd03e234ec65282910032065411b8f9101ca006c63e8ea11ac634640a28cd2803702ac03e83f70252038c6cb8d63179e11140e64015801e0fe40068137015635c462c837b1afa0ddc55083f50252365c27f8b6509c227c2007c01f002a04dc007801b007e02640558d7106f635f406283770db20fd403e860f01d2366a00fc139026e003c00d81f1003200ac00a81fd0406026415883f9001a02ac3ad8c59012a007c1e98d3b194a0a44131832903923c1c30f82191706051c1e084a11b2d007e04a802b056234d464f826306523c1c30f8b7d078235e41e88219028603c45e4401b8066292c3ad8d7c802b003c02a801d0069003e000801d017e0154000813701320fe400e82a101ae1174681829f066234fc1e2805e801b02640558115001e01fc00a800d00aa007c021801b00a2003414f8115001a003c02a80ab00fe007c021801b01aa189c1f583e500920f0c451888d163e05545e881ed03410126087800c803706340398033024e035431383e507ce018402e801a8087)) (q (ReplayFast.packedGroup 5 0x482006c101000d002e0038055001604040b1400b803a385c02a8675081a1a4a004c041000d00160038a9102360012003c0ab00aa0024005800f000e003c005800903ba01ec6eb820d0b0e0034166829f0a6e14e40138ac917560d7c03183311de90036004800b03ba01ec00882c900190046004801d01b2091c03c400d801200341668f7101b9001e03d8006801f002c0068107001e002400e84f1000201e2007c009023e1cec28b81e5010e193c014400b80160034099802280170024006800b001e0384003400f802a002e006800b001e11e4008840d01aa106405c8c1480232834045801106ba27fa008c08b001e12940068479001600cc0068665069235fc0798ed30119003e00580110016003c05c814e8023002414f81608017002400e8078801300340708009001a004422a81310016005c48d83b6802f0024006801102663692008c00d001203d406f80088017002400680fd003a0192004c025001202e402a800b08323e047c2400b8012015400884410016005c0c48025010e14cc2aa81bf08dd005e00480b9001600940088441032e021a005c009004a004405c8055001a005c072802103ea079472d802b003e08bc06a802d0032006c1ea800a80571104330401f802e008401f800d0012009472d81e503ea03940df80110172015400c802b01aa006c1ea802d0017007c1ae8d671792312c0058230803f015400f402d804a00840f28055001202e4055812918fa00c200dc009004a00840f28011088202e40558055005a006c018cc77003d00b600480b91b3900ae055801d12363b5c36085550e39008600480b900420edc0048025037e02e402a802a802f002401281bf0172015400b8021076e00ae117802a8043002401281bf0022110405c820906ee22b4107401780221104006805508f2002405c80ab01f63e440e780a5046e1e940798b7901aa005c0108030804b002405c873b173209d4085800901721cec5cc8275002b041c00640118012022c008873b0029004600480b9011600340998055037e009400880d5045e391c015c1d1043d0046012808b001a04cc0558055003e00ac008840d13e100ae00481bf003a19d2012c0090172022c00080b700aa0094014ca3f000201a2012cf8114c5005600480b9000202dc0068133038d004600480b90156159c6d0814f046e04fc05982350dad002600680250266022c02a8015001200440068025026602f40158029003e18cc4f94029894a08b41ae802913ed00ae4f48a9913cd00a619e869e80130024063402580460154004847900190026004800d0212000400a801100aa022c3f887f5045a1fb2004c00d0212) (q (ReplayFast.packedGroup 4 0x472380048003003400181cf0002002c0628269000e055c21f40058006003400a80010012002c06f8013015601547768f9100e201cc0798d170a72015c0058013001a000c7c88037001e00440e7825d003a015403780ba80070004004800b001a037c0018013002e001c00c801b0aca007c00280550d76008c5d180208047007c0028001003a00240558055001605042e9828b1c4a02ec5d18088803f0004004800b01be01540c4801f0d760084283843e804302ac02a800b0002054c0408e14803f000c009800b0ac9006e00c80090002002c00680df0006004c02a8eb900360d842b287610fd9006e0058eb9002e004c4298a628033005c000801300aa00e442980550832002c7bb401780020024005800d01be000c00980ab00aa034c1fc891b08322fd475c82c7077a15940a982590102044c3f685db01d5000e009805500160004001800d02c639b406940078026000428c8c0102b6001a00ac1ef000d004e0928006802307fc003400f83f2001a001c07b0006002e08680068007001c08080550316002c09d800f00ea003c2788055010a02ac45180011136002c714801d00123ae400180c91e49003e02a818b09e2021409d80ab1146000444d8a4d0016163c460800f065a000a007c0070a6e3bd4017400380263bb41988e6d0006) (ReplayFast.packedGroup 2 0x9800d00021c9c001801d0fa50006001801d0fa6000c0f3800700061fbc000800501561fe42d680770fe500060018005000e04b43f787e700aa1fb400080c70e722d6c36186ed0079001e00187f4800b000c3e780cf000703bc000c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31947 : (runProg 6 (evenMask 217) (s31947,get4 s31947 0) p31947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h69 h74 h84 h89 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u73 := (R u89 (R u74 (R u65 Z421 65) 74) 89)
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s31947 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1014 84),(R (R Z5645 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u36 Z2035 36),(R Z7287 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3339,(R (R Z7828 u44 44) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5243 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),Z5852,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z7480,Z2295,Z2295⟩,Z3613⟩,⟨⟨(R u74 Z584 74),Z5382,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1572,(R Z6845 u28 28),Z1572,Z1572⟩,⟨(R u57 Z2509 57),Z7620,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨Z795,(R (R Z5517 u32 32) u96 96),Z795,Z795⟩,⟨(R u36 Z1831 36),(R Z6996 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2865,(R (R Z7752 u28 28) u52 52),Z2865,Z2865⟩,(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4935,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,Z5739,Z1051,Z1051⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7357 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3386,(R Z7850 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z365 71),Z5284,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z6725,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2403,(R Z7525 u28 28),Z2403,Z2403⟩,Z3708⟩,⟨⟨Z629,(R Z5412 u120 120),Z629,Z629⟩,⟨Z1659,(R Z6861 u52 52),Z1659,Z1659⟩,⟨Z2629,(R Z7658 u52 52),Z2629,Z2629⟩,Z3899⟩,⟨⟨(R u65 Z849 65),Z5582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R Z7029 u52 52),Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4514⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z5043,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u30 Z1081 30),(R Z5783 u120 120),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2189,(R (R Z7393 u44 44) u52 52),Z2189,Z2189⟩,Z3471⟩,⟨⟨(R u74 (R (R Z491 u66 66) u73 73) 74),(R Z5310 u120 120),(R u74 (R (R Z491 u66 66) u73 73) 74),(R u74 (R (R Z491 u66 66) u73 73) 74)⟩,⟨(R u89 Z1368 89),Z6785,(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨Z2432,Z7554,Z2432,Z2432⟩,Z3758⟩,⟨⟨(R u7 Z707 7),(R (R Z5442 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6878 u44 44),Z1729,Z1729⟩,⟨(R u84 Z2701 84),(R Z7701 u44 44),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4018⟩,⟨⟨(R u84 Z905 84),(R (R Z5613 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,Z7242,Z1957,Z1957⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7784,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4658⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5215,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1132 7),(R Z5820 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7455,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3546⟩,⟨⟨Z544,(R (R Z5345 u32 32) u96 96),Z544,Z544⟩,⟨Z1461,Z6813,Z1461,Z1461⟩,⟨Z2463,(R Z7592 u28 28),Z2463,Z2463⟩,Z3805⟩,⟨⟨(R u71 Z748 71),Z5494,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1777,(R Z6955 u44 44),Z1777,Z1777⟩,⟨Z2827,(R Z7736 u28 28),Z2827,Z2827⟩,Z4286⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z7267,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z3246 128),(R Z7808 u44 44),(R u128 Z3246 128),(R u128 Z3246 128)⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1018 84),(R (R Z5649 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u36 Z2042 36),Z7301,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3353,Z7834,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z337 7),Z5258,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5857 u120 120),Z1182,Z1182⟩,⟨Z2313,(R Z7491 u28 28),Z2313,Z2313⟩,Z3649⟩,⟨⟨(R u74 Z588 74),Z5390,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1579,Z6849,Z1579,Z1579⟩,⟨Z2560,(R Z7627 u44 44),Z2560,Z2560⟩,Z3863⟩,⟨⟨Z806,Z5532,Z806,Z806⟩,⟨Z1879,Z7001,Z1879,Z1879⟩,⟨(R Z2872 u120 120),(R Z7756 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4966 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R Z5751 u120 120),Z1058,Z1058⟩,⟨(R u57 Z2093 57),Z7367,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3427⟩,⟨⟨(R u71 Z369 71),(R Z5289 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),Z6757,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58)⟩,⟨Z2409,Z7531,Z2409,Z2409⟩,Z3716⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z5418 u32 32) u96 96),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u1 Z1674 1),(R Z6865 u44 44),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),(R Z7674 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3939⟩,⟨⟨Z873,(R (R Z5601 u32 32) u96 96),Z873,Z873⟩,⟨(R Z1922 u69 69),Z7179,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3019 57),(R Z7772 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5193,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5790,Z1088,Z1088⟩,⟨(R Z2210 u44 44),Z7428,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3491⟩,⟨⟨Z499,(R (R Z5314 u32 32) u96 96),Z499,Z499⟩,⟨(R u89 Z1379 89),(R Z6789 u44 44),(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2440,Z7558,Z2440,Z2440⟩,Z3762⟩,⟨⟨(R u7 Z716 7),Z5462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z6911,Z1755,Z1755⟩,⟨Z2735,Z7713,Z2735,Z2735⟩,Z4046⟩,⟨⟨Z932,(R (R Z5617 u32 32) u96 96),Z932,Z932⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7250 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z3115 128),(R Z7789 u52 52),(R u128 Z3115 128),(R u128 Z3115 128)⟩,Z4691⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5221,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5827,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2274,Z7463,Z2274,Z2274⟩,Z3564⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z5349 u32 32) u96 96) u120 120),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u89 Z1490 89),Z6831,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7596 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3824⟩,⟨⟨Z758,Z5499,Z758,Z758⟩,⟨Z1802,Z6975,Z1802,Z1802⟩,⟨Z2831,(R Z7740 u28 28),Z2831,Z2831⟩,Z4330⟩,⟨⟨(R u84 Z1001 84),(R (R Z5633 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2012 71),Z7273,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R (R Z7813 u44 44) u52 52),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩,(R (R Z4828 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4886 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),(R Z5714 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u36 Z2049 36),Z7326,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3372,(R Z7839 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z341 7),Z5264,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5866 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7506,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z597,Z5395,Z597,Z597⟩,⟨Z1597,Z6853,Z1597,Z1597⟩,⟨(R (R Z2585 u54 54) u58 58),Z7636,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R Z810 u96 96),Z5544,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1899,Z7010,Z1899,Z1899⟩,⟨(R Z2876 u120 120),(R Z7760 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4983 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u69 69),Z5763,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2136,Z7377,Z2136,Z2136⟩,Z3437⟩,⟨⟨(R u1 Z402 1),(R Z5295 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z6761,Z1341,Z1341⟩,⟨Z2417,Z7540,Z2417,Z2417⟩,Z3735⟩,⟨⟨(R u30 Z655 30),(R (R Z5434 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),(R Z6870 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z7682 u44 44),Z2649,Z2649⟩,(R Z3963 u120 120)⟩,⟨⟨(R Z886 u20 20),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1928,(R Z7198 u44 44),Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z7776,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4610 u120 120)⟩⟩,⟨⟨⟨Z270,Z5200,Z270,Z270⟩,⟨Z1108,Z5797,Z1108,Z1108⟩,⟨Z2220,(R Z7445 u28 28),Z2220,Z2220⟩,Z3503⟩,⟨⟨Z518,(R Z5324 u120 120),Z518,Z518⟩,⟨(R u84 Z1428 84),Z6800,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2446,(R Z7568 u28 28),Z2446,Z2446⟩,Z3778⟩,⟨⟨(R u7 Z725 7),Z5472,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6925,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7720,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R Z942 u20 20),(R (R Z5621 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z7254 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3211,(R Z7793 u44 44),Z3211,Z3211⟩,Z4768⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5234,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5838,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2281,Z7471,Z2281,Z2281⟩,Z3572⟩,⟨⟨(R u74 Z574 74),Z5365,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6835 u44 44),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u128 Z2488 128),(R Z7603 u52 52),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3829⟩,⟨⟨Z776,Z5508,Z776,Z776⟩,⟨(R Z1813 u100 100),Z6983,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2839,(R (R Z7744 u28 28) u44 44),Z2839,Z2839⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u84 Z1006 84),(R (R Z5637 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2019 71),Z7278,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z7820,Z3317,Z3317⟩,(R (R Z4833 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4893,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5729 u120 120),Z1044,Z1044⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7353 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3380,(R Z7845 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z361 71),Z5275,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5871,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7516,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3674⟩,⟨⟨Z621,Z5401,Z621,Z621⟩,⟨(R Z1602 u96 96),Z6857,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R Z7648 u28 28) u44 44),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),Z5559,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,(R Z7023 u44 44),Z1905,Z1905⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7764 u28 28) u44 44) u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4987 u32 32) u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1076,Z5777,Z1076,Z1076⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7386 u52 52),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u74 Z485 74),(R Z5304 u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6773,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2428,(R Z7548 u44 44),Z2428,Z2428⟩,Z3750⟩,⟨⟨(R u74 Z683 74),(R (R Z5438 u32 32) u96 96),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u36 Z1723 36),(R Z6874 u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7692 u28 28),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u84 Z894 84),(R (R Z5609 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7221,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7780 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4635⟩⟩,⟨⟨⟨Z289,Z5208,Z289,Z289⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5814 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R Z7449 u28 28) u44 44),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3521⟩,⟨⟨Z538,(R (R Z5341 u32 32) u96 96),Z538,Z538⟩,⟨(R u84 Z1440 84),(R Z6808 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2451,(R Z7588 u28 28),Z2451,Z2451⟩,Z3786⟩,⟨⟨(R u71 Z740 71),Z5477,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1770 36),Z6940,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7727 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u84 Z948 84),(R (R Z5625 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),Z7259,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7799 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4783⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5239 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z5846,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2290 u100 100),Z7476,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3608⟩,⟨⟨Z578,Z5373,Z578,Z578⟩,⟨Z1553,(R Z6841 u28 28),Z1553,Z1553⟩,⟨Z2498,Z7613,Z2498,Z2498⟩,Z3837⟩,⟨⟨(R Z783 u32 32),(R (R Z5513 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1817,(R Z6988 u44 44),Z1817,Z1817⟩,⟨Z2851,(R Z7748 u28 28),Z2851,Z2851⟩,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5641 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,Z7282,Z2030,Z2030⟩,⟨Z3326,Z7824,Z3326,Z3326⟩,(R (R Z4837 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4869,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1015 84),(R (R Z5646 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z2036 36),(R (R Z7288 u44 44) u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3341,(R Z7829 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z334,(R (R (R Z5244 u32 32) u96 96) u120 120),Z334,Z334⟩,⟨(R u71 Z1174 71),Z5853,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2306,(R Z7481 u52 52),Z2306,Z2306⟩,Z3620⟩,⟨⟨(R u74 Z585 74),Z5383,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R Z1574 u32 32),(R (R Z6846 u28 28) u52 52),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2512 57),(R Z7621 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3860⟩,⟨⟨Z797,(R (R (R Z5518 u32 32) u96 96) u120 120),Z797,Z797⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z6997 u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2866,(R Z7753 u28 28),Z2866,Z2866⟩,(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4939 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,(R Z5740 u120 120),Z1053,Z1053⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z7358 u28 28) u44 44),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3388,(R (R Z7851 u44 44) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),Z5285,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z6726,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2404,(R Z7526 u28 28),Z2404,Z2404⟩,Z3710⟩,⟨⟨Z635,Z5413,Z635,Z635⟩,⟨(R u1 Z1663 1),Z6862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7661,Z2632,Z2632⟩,(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u89 (R u65 Z851 65) 89),(R (R Z5598 u32 32) u96 96),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R Z1919 u69 69),(R Z7031 u44 44),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2940 57),Z7769,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4526⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5045,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5785,Z1082,Z1082⟩,⟨Z2204,Z7405,Z2204,Z2204⟩,Z3472⟩,⟨⟨(R u74 (R Z492 u66 66) 74),(R Z5311 u120 120),(R u74 (R Z492 u66 66) 74),(R u74 (R Z492 u66 66) 74)⟩,⟨(R u89 Z1369 89),Z6786,(R u89 Z1369 89),(R u89 Z1369 89)⟩,⟨Z2434,(R Z7555 u52 52),Z2434,Z2434⟩,Z3759⟩,⟨⟨(R u7 Z710 7),Z5454,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R (R Z6879 u44 44) u52 52),Z1743,Z1743⟩,⟨(R u84 Z2707 84),Z7706,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4022⟩,⟨⟨Z908,(R (R (R Z5614 u32 32) u96 96) u120 120),Z908,Z908⟩,⟨Z1963,(R Z7244 u44 44),Z1963,Z1963⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7785 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5218,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1135 7),Z5821,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2269,(R Z7457 u44 44),Z2269,Z2269⟩,Z3547⟩,⟨⟨(R Z545 u73 73),(R (R Z5346 u32 32) u96 96),(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R u89 Z1484 89),(R Z6814 u44 44),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7593 u28 28) u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R u71 Z749 71),Z5495,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R Z6961 u28 28),Z1779,Z1779⟩,⟨Z2828,(R (R Z7737 u28 28) u44 44),Z2828,Z2828⟩,Z4306⟩,⟨⟨(R u84 Z998 84),(R (R Z5630 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),(R Z7268 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z3247 128),Z7809,(R u128 Z3247 128),(R u128 Z3247 128)⟩,(R (R Z4813 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z5650 u32 32) u96 96) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2044,(R Z7303 u44 44),Z2044,Z2044⟩,⟨Z3355,(R Z7835 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z338 7),Z5259,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5859,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7495,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z589,Z5391,Z589,Z589⟩,⟨Z1591,Z6850,Z1591,Z1591⟩,⟨Z2570,(R (R Z7628 u44 44) u52 52),Z2570,Z2570⟩,Z3864⟩,⟨⟨(R Z807 u96 96),Z5533,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1893,Z7003,Z1893,Z1893⟩,⟨(R Z2873 u120 120),(R (R Z7757 u28 28) u52 52),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4980 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z5752,Z1064,Z1064⟩,⟨(R u57 Z2095 57),(R Z7368 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428⟩,⟨⟨(R u71 Z370 71),Z5290,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u89 (R u74 Z1317 74) 89),Z6758,(R u89 (R u74 Z1317 74) 89),(R u89 (R u74 Z1317 74) 89)⟩,⟨Z2412,Z7533,Z2412,Z2412⟩,Z3719⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5427,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u1 Z1675 1),Z6866,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2637 u52 52),Z7675,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3943⟩,⟨⟨Z882,(R (R Z5602 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1923 u69 69),Z7182,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z3020 57),Z7773,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4594⟩⟩,⟨⟨⟨Z247,(R (R Z5195 u32 32) u96 96),Z247,Z247⟩,⟨(R u30 Z1090 30),(R Z5793 u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2212 u44 44),Z7437,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3498⟩,⟨⟨Z503,Z5318,Z503,Z503⟩,⟨(R u89 Z1381 89),Z6790,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2441,(R Z7561 u44 44),Z2441,Z2441⟩,Z3763⟩,⟨⟨(R u7 Z719 7),Z5464,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6913 u44 44),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7714 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨Z935,(R (R Z5618 u32 32) u96 96),Z935,Z935⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7251 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u128 Z3116 128),Z7790,(R u128 Z3116 128),(R u128 Z3116 128)⟩,Z4719⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5222 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5835 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2275,Z7468,Z2275,Z2275⟩,Z3566⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z5350 u32 32) u96 96),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6832,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2485,Z7597,Z2485,Z2485⟩,Z3826⟩,⟨⟨Z765,Z5502,Z765,Z765⟩,⟨Z1803,Z6976,Z1803,Z1803⟩,⟨Z2833,(R Z7741 u28 28),Z2833,Z2833⟩,Z4334⟩,⟨⟨(R u84 Z1002 84),(R (R Z5634 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),(R Z7274 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7815 u52 52),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩,(R (R Z4830 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4888,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5715,Z1023,Z1023⟩,⟨Z2054,Z7337,Z2054,Z2054⟩,⟨Z3373,Z7841,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z342 7),(R Z5265 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5867 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2336,(R Z7508 u44 44),Z2336,Z2336⟩,Z3663⟩,⟨⟨Z599,Z5396,Z599,Z599⟩,⟨Z1598,(R Z6854 u52 52),Z1598,Z1598⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7637,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨Z811,(R Z5548 u120 120),Z811,Z811⟩,⟨Z1900,Z7016,Z1900,Z1900⟩,⟨Z2877,(R (R Z7761 u28 28) u52 52),Z2877,Z2877⟩,(R (R (R Z4458 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4984 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u69 69),Z5774,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7383,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u74 Z478 74),Z5296,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1358,(R Z6762 u52 52),Z1358,Z1358⟩,⟨Z2418,Z7541,Z2418,Z2418⟩,Z3737⟩,⟨⟨(R u30 Z660 30),(R (R Z5435 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6871,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2658,(R Z7689 u28 28),Z2658,Z2658⟩,Z3967⟩,⟨⟨(R Z887 u20 20),(R (R Z5606 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z7209,Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z7777,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4614⟩⟩,⟨⟨⟨Z271,Z5201,Z271,Z271⟩,⟨Z1114,(R Z5799 u120 120),Z1114,Z1114⟩,⟨Z2222,(R Z7446 u28 28),Z2222,Z2222⟩,Z3505⟩,⟨⟨Z519,(R (R Z5327 u32 32) u96 96),Z519,Z519⟩,⟨(R u84 Z1429 84),Z6801,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2448,Z7572,Z2448,Z2448⟩,Z3780⟩,⟨⟨(R u71 Z733 71),Z5474,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,⟨Z2761,(R Z7721 u52 52),Z2761,Z2761⟩,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z943,(R (R (R Z5622 u32 32) u96 96) u120 120),Z943,Z943⟩,⟨(R u7 Z1984 7),(R (R Z7255 u28 28) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3228,(R Z7796 u52 52),Z3228,Z3228⟩,(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5236 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5842,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2284,(R Z7472 u52 52),Z2284,Z2284⟩,Z3574⟩,⟨⟨(R u74 Z575 74),Z5366,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6836,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2489,Z7606,Z2489,Z2489⟩,Z3830⟩,⟨⟨(R Z779 u32 32),(R (R Z5510 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1814 u100 100),Z6985,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2842,(R Z7745 u28 28),Z2842,Z2842⟩,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5638 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2021 71),(R Z7279 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7821 u52 52),Z3319,Z3319⟩,(R (R Z4834 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4899,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5732,Z1046,Z1046⟩,⟨(R Z2078 u100 100),(R Z7354 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3382,(R Z7846 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),Z5277,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u89 Z1268 89) 121),(R Z5872 u120 120),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7518 u44 44),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z623,Z5402,Z623,Z623⟩,⟨(R Z1603 u96 96),Z6858,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R Z7650 u28 28) u52 52),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5563 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,Z7024,Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7765 u28 28) u44 44),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1077,Z5778,Z1077,Z1077⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R Z7388 u44 44),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,Z3447⟩,⟨⟨(R u74 (R (R Z487 u66 66) u73 73) 74),(R Z5307 u120 120),(R u74 (R (R Z487 u66 66) u73 73) 74),(R u74 (R (R Z487 u66 66) u73 73) 74)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6774,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2429,Z7549,Z2429,Z2429⟩,Z3754⟩,⟨⟨(R u74 Z689 74),(R (R Z5439 u32 32) u96 96),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u36 Z1724 36),Z6875,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R Z7693 u28 28) u44 44),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z897,(R (R Z5610 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7223 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z7781,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4647⟩⟩,⟨⟨⟨Z293,(R (R Z5209 u32 32) u96 96),Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5815 u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7450 u28 28),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3522⟩,⟨⟨(R Z540 u73 73),(R (R Z5342 u32 32) u96 96),(R Z540 u73 73),(R Z540 u73 73)⟩,⟨(R Z1443 u96 96),Z6810,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2452,(R Z7589 u28 28),Z2452,Z2452⟩,Z3789⟩,⟨⟨(R u71 Z742 71),Z5479,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1771 36),Z6950,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z7733 u28 28),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u84 Z950 84),(R (R Z5626 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z7261 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7800,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5240 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5847 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2292 u100 100),(R Z7477 u52 52),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3609⟩,⟨⟨Z580,Z5375,Z580,Z580⟩,⟨Z1565,(R Z6842 u28 28),Z1565,Z1565⟩,⟨(R u128 Z2499 128),(R Z7614 u44 44),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3840⟩,⟨⟨Z785,(R (R Z5514 u32 32) u96 96),Z785,Z785⟩,⟨(R u36 Z1819 36),(R Z6993 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2862,(R Z7749 u28 28),Z2862,Z2862⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u84 Z1011 84),(R (R Z5642 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z2031 36),(R Z7283 u44 44),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3333,(R Z7825 u52 52),Z3333,Z3333⟩,Z4852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4873 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2038,(R Z7290 u52 52),Z2038,Z2038⟩,⟨Z3351,(R Z7830 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5245 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5854 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2308,(R Z7483 u44 44),Z2308,Z2308⟩,Z3642⟩,⟨⟨(R u74 Z586 74),(R Z5387 u120 120),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R Z1577 u32 32),(R Z6847 u28 28),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2518 57),(R Z7623 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861⟩,⟨⟨Z799,(R (R Z5519 u32 32) u96 96),Z799,Z799⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z6999 u28 28) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2868,(R Z7754 u28 28),Z2868,Z2868⟩,(R (R Z4441 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z4950,Z88,Z88⟩,⟨Z1054,Z5741,Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z7364,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,(R Z7852 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),Z5287,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u89 (R Z1282 u73 73) 89),(R Z6754 u28 28),(R u89 (R Z1282 u73 73) 89),(R u89 (R Z1282 u73 73) 89)⟩,⟨Z2407,(R (R Z7527 u28 28) u44 44),Z2407,Z2407⟩,Z3712⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5414,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u1 Z1666 1),Z6863,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,Z7667,Z2633,Z2633⟩,Z3931⟩,⟨⟨(R u89 (R u65 Z854 65) 89),(R (R Z5599 u32 32) u96 96),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R Z1920 u69 69),(R (R Z7032 u44 44) u52 52),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2945 57),Z7770,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4530⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5046,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1084 30),(R Z5786 u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2207,(R Z7413 u28 28),Z2207,Z2207⟩,Z3488⟩,⟨⟨Z493,Z5312,Z493,Z493⟩,⟨(R u89 Z1370 89),Z6787,(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2438,Z7556,Z2438,Z2438⟩,Z3760⟩,⟨⟨(R u7 Z713 7),Z5459,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z6881 u52 52),Z1744,Z1744⟩,⟨(R (R Z2713 u100 100) u120 120),Z7707,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4038 u120 120)⟩,⟨⟨(R Z915 u66 66),(R (R Z5615 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7248 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7787 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5219 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5823,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2271,(R Z7459 u52 52),Z2271,Z2271⟩,Z3550⟩,⟨⟨Z546,(R (R Z5347 u32 32) u96 96),Z546,Z546⟩,⟨(R u89 Z1485 89),Z6815,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7594 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3808⟩,⟨⟨(R u71 Z751 71),(R Z5496 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1782,Z6965,Z1782,Z1782⟩,⟨Z2829,(R Z7738 u28 28),Z2829,Z2829⟩,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u84 Z999 84),(R (R Z5631 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R Z7270 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3257,(R Z7810 u52 52),Z3257,Z3257⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1020 84),(R (R (R Z5651 u32 32) u96 96) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u36 Z2047 36),Z7314,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3357,(R Z7837 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),Z5260,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R Z5861 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7503,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z590,Z5393,Z590,Z590⟩,⟨Z1594,Z6851,Z1594,Z1594⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7630 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R Z808 u96 96),Z5534,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1894,(R Z7005 u44 44),Z1894,Z1894⟩,⟨(R Z2874 u120 120),(R Z7758 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4981 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5753,Z1067,Z1067⟩,⟨(R u57 Z2097 57),Z7372,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3430⟩,⟨⟨Z386,Z5291,Z386,Z386⟩,⟨(R u89 (R u74 Z1322 74) 89),Z6759,(R u89 (R u74 Z1322 74) 89),(R u89 (R u74 Z1322 74) 89)⟩,⟨Z2413,(R Z7535 u44 44),Z2413,Z2413⟩,Z3722⟩,⟨⟨Z652,(R (R Z5432 u32 32) u96 96),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z6867 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z7676 u52 52),Z2645,Z2645⟩,Z3947⟩,⟨⟨Z884,(R (R Z5603 u32 32) u96 96),Z884,Z884⟩,⟨Z1924,Z7193,Z1924,Z1924⟩,⟨(R u57 Z3021 57),(R Z7774 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4602⟩⟩,⟨⟨⟨Z268,Z5198,Z268,Z268⟩,⟨Z1103,Z5794,Z1103,Z1103⟩,⟨(R Z2213 u44 44),Z7438,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3500⟩,⟨⟨Z514,Z5320,Z514,Z514⟩,⟨(R Z1392 u123 123),Z6798,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2443,(R (R Z7562 u44 44) u52 52),Z2443,Z2443⟩,Z3775⟩,⟨⟨(R u7 Z722 7),Z5465,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6920,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7718,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R Z938 u20 20),(R (R Z5619 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7252 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3117,(R Z7791 u44 44),Z3117,Z3117⟩,(R Z4727 u120 120)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5231,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5836 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2278,Z7469,Z2278,Z2278⟩,Z3568⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z5351 u32 32) u96 96),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6833,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u128 Z2486 128),Z7599,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3827⟩,⟨⟨Z769,(R Z5503 u120 120),Z769,Z769⟩,⟨Z1805,(R Z6978 u44 44),Z1805,Z1805⟩,⟨Z2836,(R Z7742 u28 28),Z2836,Z2836⟩,Z4342⟩,⟨⟨(R u84 Z1003 84),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2016 71),Z7275,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7817 u52 52),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,(R (R Z4831 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4890,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,Z5719,Z1027,Z1027⟩,⟨Z2058,(R Z7343 u28 28),Z2058,Z2058⟩,⟨Z3375,(R Z7843 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z343 7),Z5266,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5868,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7513,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3671⟩,⟨⟨Z609,Z5399,Z609,Z609⟩,⟨(R Z1600 u96 96),Z6855,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2602,(R Z7639 u44 44),Z2602,Z2602⟩,Z3881⟩,⟨⟨(R u1 Z814 1),Z5549,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z7018 u44 44),Z1902,Z1902⟩,⟨Z2888,(R Z7762 u28 28),Z2888,Z2888⟩,(R (R (R Z4459 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4985 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u69 69),Z5775,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z7384 u44 44),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R u74 Z479 74),Z5297,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1360,(R Z6769 u28 28),Z1360,Z1360⟩,⟨Z2423,Z7546,Z2423,Z2423⟩,Z3738⟩,⟨⟨(R u74 Z679 74),(R (R Z5436 u32 32) u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1712,(R Z6872 u52 52),Z1712,Z1712⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7690 u28 28),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3971⟩,⟨⟨(R Z888 u20 20),(R (R Z5607 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1937,(R Z7211 u44 44),Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z7778 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4618⟩⟩,⟨⟨⟨Z287,Z5203,Z287,Z287⟩,⟨(R Z1123 u94 94),Z5800,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2224,(R Z7447 u28 28),Z2224,Z2224⟩,Z3517⟩,⟨⟨Z526,Z5335,Z526,Z526⟩,⟨Z1430,(R Z6802 u44 44),Z1430,Z1430⟩,⟨Z2449,(R Z7578 u28 28),Z2449,Z2449⟩,Z3782⟩,⟨⟨(R u71 Z736 71),Z5475,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1766 36),Z6929,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7723 u44 44),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u84 Z945 84),(R (R Z5623 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R Z7256 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3231,Z7797,Z3231,Z3231⟩,Z4780⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5237 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),Z5843,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2287,Z7474,Z2287,Z2287⟩,Z3575⟩,⟨⟨(R u74 Z576 74),(R Z5370 u120 120),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6839 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u128 Z2490 128),Z7607,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3833⟩,⟨⟨Z780,(R (R Z5511 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1815 u100 100),Z6986,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2849,(R (R Z7746 u28 28) u52 52),Z2849,Z2849⟩,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5639 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2022 71),Z7280,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7822,Z3321,Z3321⟩,(R (R (R Z4835 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4901 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,Z5736,Z1047,Z1047⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7355 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3384,Z7847,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),Z5278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z6721 u28 28),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2401,(R Z7523 u28 28),Z2401,Z2401⟩,Z3696⟩,⟨⟨Z625,Z5408,Z625,Z625⟩,⟨(R Z1604 u96 96),(R Z6859 u44 44),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7652,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3885⟩,⟨⟨(R u65 Z843 65),Z5575,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1909,(R Z7025 u52 52),Z1909,Z1909⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7766 u28 28) u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4989 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1078 30),Z5779,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u74 Z2177 74),(R Z7390 u52 52),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3469⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z5308,(R u74 (R (R Z488 u66 66) u73 73) 74),(R u74 (R (R Z488 u66 66) u73 73) 74)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z6777 u52 52),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2430,Z7552,Z2430,Z2430⟩,Z3756⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5440 u32 32) u96 96) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1726 36),(R Z6876 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2694,(R (R Z7695 u28 28) u52 52),Z2694,Z2694⟩,Z4010⟩,⟨⟨(R u84 Z901 84),(R (R Z5611 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1951,(R Z7225 u52 52),Z1951,Z1951⟩,⟨Z3071,Z7782,Z3071,Z3071⟩,Z4650⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5211,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5816,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z7451 u28 28) u52 52),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3524⟩,⟨⟨(R Z541 u73 73),(R (R Z5343 u32 32) u96 96),(R Z541 u73 73),(R Z541 u73 73)⟩,⟨Z1447,Z6811,Z1447,Z1447⟩,⟨Z2453,(R Z7590 u28 28),Z2453,Z2453⟩,Z3801⟩,⟨⟨(R u71 Z745 71),(R Z5485 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1773 36),Z6952,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2825,(R Z7734 u28 28),Z2825,Z2825⟩,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u84 Z952 84),(R (R Z5627 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z7265,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7801 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5241 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5850 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2293 u100 100),Z7478,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3610⟩,⟨⟨Z581,(R Z5379 u120 120),Z581,Z581⟩,⟨Z1566,(R Z6843 u28 28),Z1566,Z1566⟩,⟨(R u128 Z2500 128),Z7618,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3854⟩,⟨⟨Z788,(R (R Z5515 u32 32) u96 96),Z788,Z788⟩,⟨(R u36 Z1822 36),(R Z6994 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2863,(R (R Z7750 u28 28) u44 44),Z2863,Z2863⟩,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u84 Z1012 84),(R (R Z5643 u32 32) u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2032,Z7284,Z2032,Z2032⟩,⟨Z3335,Z7826,Z3335,Z3335⟩,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1017 84),(R (R Z5648 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z2041 36),Z7298,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3352,(R Z7833 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5246 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,Z5856,Z1177,Z1177⟩,⟨Z2310,(R (R Z7484 u44 44) u52 52),Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u74 Z587 74),Z5389,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R Z1578 u32 32),Z6848,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2524 57),(R Z7625 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3862⟩,⟨⟨(R Z805 u96 96),(R (R Z5520 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1871,(R Z7000 u28 28),Z1871,Z1871⟩,⟨Z2869,(R (R Z7755 u28 28) u44 44),Z2869,Z2869⟩,(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4953 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R Z5750 u120 120),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R Z7366 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨(R u71 Z368 71),Z5288,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z6756,Z1288,Z1288⟩,⟨Z2408,(R (R Z7529 u28 28) u52 52),Z2408,Z2408⟩,Z3713⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5416 u120 120),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u1 Z1672 1),Z6864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z7673,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3935⟩,⟨⟨Z864,(R (R Z5600 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1921 u69 69),Z7173,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7771,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5052,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5787 u120 120),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2209,Z7417,Z2209,Z2209⟩,Z3489⟩,⟨⟨Z496,Z5313,Z496,Z496⟩,⟨Z1373,Z6788,Z1373,Z1373⟩,⟨Z2439,(R Z7557 u44 44),Z2439,Z2439⟩,Z3761⟩,⟨⟨(R u7 Z714 7),(R Z5461 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z6901,Z1746,Z1746⟩,⟨Z2719,Z7712,Z2719,Z2719⟩,Z4042⟩,⟨⟨Z917,(R (R Z5616 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1973 u118 118),(R Z7249 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u128 Z3114 128),Z7788,(R u128 Z3114 128),(R u128 Z3114 128)⟩,Z4670⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5220,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2272,Z7461,Z2272,Z2272⟩,Z3563⟩,⟨⟨Z551,(R (R Z5348 u32 32) u96 96),Z551,Z551⟩,⟨Z1487,Z6823,Z1487,Z1487⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7595 u28 28) u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3823⟩,⟨⟨Z754,Z5498,Z754,Z754⟩,⟨Z1791,Z6973,Z1791,Z1791⟩,⟨Z2830,(R (R Z7739 u28 28) u52 52),Z2830,Z2830⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5632 u32 32) u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2010 71),Z7272,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7812 u44 44),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩,(R (R Z4827 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1021 84),(R (R Z5652 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u36 Z2048 36),(R Z7322 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3359,(R (R Z7838 u44 44) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z340 7),Z5261,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u32 32),Z5864,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7505,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z591,(R Z5394 u120 120),Z591,Z591⟩,⟨Z1595,(R Z6852 u44 44),Z1595,Z1595⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7634,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R Z809 u96 96),(R Z5539 u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1898,(R Z7007 u52 52),Z1898,Z1898⟩,⟨(R Z2875 u120 120),(R (R Z7759 u28 28) u44 44),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R (R Z4453 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4982 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z5759,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2099 57),(R Z7375 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3434⟩,⟨⟨(R u1 Z398 1),Z5294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u74 Z1328 74),(R Z6760 u44 44),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2415,(R Z7537 u52 52),Z2415,Z2415⟩,Z3733⟩,⟨⟨Z654,(R (R Z5433 u32 32) u96 96),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6869,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z7677,Z2646,Z2646⟩,Z3959⟩,⟨⟨(R Z885 u20 20),(R (R Z5604 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,Z7196,Z1925,Z1925⟩,⟨(R u57 Z3022 57),Z7775,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4607⟩⟩,⟨⟨⟨Z269,Z5199,Z269,Z269⟩,⟨Z1105,Z5796,Z1105,Z1105⟩,⟨(R Z2214 u44 44),(R Z7444 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3501⟩,⟨⟨Z515,Z5323,Z515,Z515⟩,⟨(R u84 Z1422 84),Z6799,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2444,(R Z7563 u44 44),Z2444,Z2444⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z5470 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6923,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7719 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4094⟩,⟨⟨(R Z940 u20 20),(R (R Z5620 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R (R Z7253 u28 28) u44 44),Z1977,Z1977⟩,⟨(R (R Z3121 u122 122) u123 123),(R (R Z7792 u44 44) u52 52),(R (R Z3121 u122 122) u123 123),(R (R Z3121 u122 122) u123 123)⟩,(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5233,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5837,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z7470 u44 44),Z2280,Z2280⟩,Z3570⟩,⟨⟨(R u74 Z573 74),Z5363,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6834,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2487,(R Z7601 u44 44),Z2487,Z2487⟩,Z3828⟩,⟨⟨Z771,Z5505,Z771,Z771⟩,⟨Z1808,(R Z6982 u28 28),Z1808,Z1808⟩,⟨Z2838,(R Z7743 u28 28),Z2838,Z2838⟩,Z4350⟩,⟨⟨(R u84 Z1004 84),(R (R Z5636 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),(R Z7276 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),Z7818,(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩,(R (R Z4832 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4892,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨Z1032,Z5723,Z1032,Z1032⟩,⟨Z2071,Z7347,Z2071,Z2071⟩,⟨Z3378,(R (R Z7844 u44 44) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z344 7),Z5267,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5869 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7515,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3672⟩,⟨⟨Z620,(R Z5400 u120 120),Z620,Z620⟩,⟨(R Z1601 u96 96),Z6856,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z7646 u28 28),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),Z5551,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z7022,Z1903,Z1903⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7763 u28 28) u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4986 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1075 u69 69),(R Z5776 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),Z7385,(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,Z3445⟩,⟨⟨(R u74 Z482 74),Z5301,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1361,Z6772,Z1361,Z1361⟩,⟨Z2426,Z7547,Z2426,Z2426⟩,Z3739⟩,⟨⟨Z680,(R (R Z5437 u32 32) u96 96),Z680,Z680⟩,⟨(R u36 Z1713 36),Z6873,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7691 u28 28),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3990⟩,⟨⟨(R u84 Z891 84),(R (R Z5608 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7217 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7779,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4619⟩⟩,⟨⟨⟨Z288,Z5206,Z288,Z288⟩,⟨(R (R Z1124 u94 94) u118 118),Z5810,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2233,(R Z7448 u28 28),Z2233,Z2233⟩,Z3519⟩,⟨⟨Z529,Z5338,Z529,Z529⟩,⟨(R u84 Z1435 84),Z6803,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2450,Z7582,Z2450,Z2450⟩,Z3784⟩,⟨⟨(R u71 Z739 71),Z5476,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1768 36),Z6931,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z7725 u52 52),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R Z4242 u120 120)⟩,⟨⟨(R u84 Z947 84),(R (R Z5624 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),Z7258,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7798,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5238 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5844 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u100 100),(R Z7475 u44 44),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3579⟩,⟨⟨Z577,Z5371,Z577,Z577⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6840 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u128 Z2497 128),Z7612,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3835⟩,⟨⟨(R Z782 u32 32),(R (R Z5512 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1816 u100 100),Z6987,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2850,(R Z7747 u28 28),Z2850,Z2850⟩,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u84 Z1009 84),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2023 71),(R Z7281 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7823 u44 44),Z3325,Z3325⟩,(R (R Z4836 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4924 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5738,Z1049,Z1049⟩,⟨(R Z2080 u120 120),(R Z7356 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3385,(R (R Z7849 u44 44) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R Z5282 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z6724,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2402,(R Z7524 u28 28),Z2402,Z2402⟩,Z3707⟩,⟨⟨Z628,(R Z5409 u120 120),Z628,Z628⟩,⟨Z1605,Z6860,Z1605,Z1605⟩,⟨Z2613,Z7654,Z2613,Z2613⟩,Z3895⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5576,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1911,Z7026,Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7767 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4990 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,Z5782,Z1079,Z1079⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R Z7392 u44 44),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3470⟩,⟨⟨(R u74 (R (R Z490 u66 66) u73 73) 74),Z5309,(R u74 (R (R Z490 u66 66) u73 73) 74),(R u74 (R (R Z490 u66 66) u73 73) 74)⟩,⟨(R Z1367 u25 25),(R Z6783 u28 28),(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨Z2431,(R Z7553 u44 44),Z2431,Z2431⟩,Z3757⟩,⟨⟨Z705,(R (R Z5441 u32 32) u96 96),Z705,Z705⟩,⟨(R u36 Z1728 36),Z6877,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u84 Z2696 84),Z7699,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4014⟩,⟨⟨(R u84 Z903 84),(R (R Z5612 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,Z7232,Z1954,Z1954⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7783 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4654⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5214,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1129,Z5817,Z1129,Z1129⟩,⟨(R Z2240 u123 123),(R Z7452 u28 28),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3545⟩,⟨⟨(R Z543 u73 73),(R (R Z5344 u32 32) u96 96),(R Z543 u73 73),(R Z543 u73 73)⟩,⟨(R u30 Z1455 30),Z6812,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2454,(R Z7591 u28 28),Z2454,Z2454⟩,Z3803⟩,⟨⟨(R u71 Z746 71),Z5489,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1776,Z6953,Z1776,Z1776⟩,⟨Z2826,(R Z7735 u28 28),Z2826,Z2826⟩,Z4282⟩,⟨⟨Z969,(R (R Z5628 u32 32) u96 96),Z969,Z969⟩,⟨(R u7 Z1995 7),Z7266,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z3245 128),(R Z7806 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩,(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5242 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5851 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2294 u100 100),(R Z7479 u44 44),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3611⟩,⟨⟨(R u74 Z583 74),Z5380,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1571,(R (R Z6844 u28 28) u44 44),Z1571,Z1571⟩,⟨(R Z2502 u110 110),(R Z7619 u44 44),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3858⟩,⟨⟨Z791,(R (R Z5516 u32 32) u96 96),Z791,Z791⟩,⟨(R u36 Z1825 36),(R Z6995 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2864,(R Z7751 u28 28),Z2864,Z2864⟩,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R u84 Z1013 84),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2033,(R Z7285 u52 52),Z2033,Z2033⟩,⟨Z3337,(R Z7827 u44 44),Z3337,Z3337⟩,(R Z4856 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31947 ok31947)
