import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s13185 : Store4 := (node (node (node (node (node (lf 155653) (lf 1531963) (lf 3195205) (lf 15033368672)) (node (lf 10403111059) (lf 1728595) (lf 14362001415) (lf 8456585318)) (node (lf 10805829783) (lf 1585320401054597152) (lf 83570937610264) (lf 1103503966308384816)) (node (lf 130303739125901) (lf 206716307161176) (lf 112162400469046) (lf 130303739125901))) (node (node (lf 4630618117) (lf 69823216672799) (lf 3318163) (lf 1032312)) (node (lf 100615985504407) (lf 1531270608053633044) (lf 98966247473176) (lf 134703730999304)) (node (lf 15100813471) (lf 1612353545167495266) (lf 117659287601196) (lf 101165807435784)) (node (lf 11745452199) (lf 3195139) (lf 100063612108854) (lf 11745452199))) (node (node (lf 221195) (lf 55531042086981) (lf 3457387) (lf 1008922871609426004)) (node (lf 48930482233353) (lf 66526426882073) (lf 10201382936) (lf 1103478675795738646)) (node (lf 12148056227) (lf 16040706222) (lf 963864886311043116) (lf 909828290939273254)) (node (lf 12148170899) (lf 3293455) (lf 13690945612) (lf 12148170899))) (node (node (lf 1695919) (lf 1062970472097464460) (lf 3506553) (lf 1008923971792142422)) (node (lf 10805797005) (lf 1826911) (lf 963853890255241240) (lf 134701180911652)) (node (lf 101166882275492) (lf 1859795) (lf 12080627764) (lf 101166882275492)) (node (lf 34638307680295) (lf 3309863) (lf 14228111444) (lf 34638307680295)))) (node (node (node (lf 1204357) (lf 105015911276699) (lf 3375445) (lf 917604)) (node (lf 10182981044251920580612) (lf 5839151171) (lf 917515) (lf 8456700010)) (node (lf 12819095707) (lf 140752589668512) (lf 98967589650476) (lf 16443179088)) (node (lf 1062944631225090188) (lf 2056379) (lf 12214632502) (lf 1062944631225090188))) (node (node (lf 11074117765) (lf 105015844192430) (lf 3514795) (lf 1008918474770874444)) (node (lf 963857191877664914) (lf 134154714497172) (lf 810731502655930392) (lf 134706147213320)) (node (lf 1008894837821472912) (lf 1630363545429098538) (lf 11543560236) (lf 828753600296828940)) (node (lf 1450033) (lf 3383707) (lf 117660227125306) (lf 1450033))) (node (node (lf 9887797105876965343236) (lf 1663051) (lf 3457393) (lf 116555078467668)) (node (lf 101715631349909) (lf 66526963769369) (lf 10201579544) (lf 134702523695130)) (node (lf 12148056197) (lf 202317723467824) (lf 102266661453876) (lf 8781505959779352690736)) (node (lf 12550824083) (lf 3162391) (lf 13691076684) (lf 12550824083))) (node (node (lf 2214731785) (lf 6376005711) (lf 3359103) (lf 117655798071382)) (node (lf 120957017735308) (lf 69825498701911) (lf 1008889885857890328) (lf 134701315031078)) (node (lf 90067113590792198824411146) (lf 2007221) (lf 954862083894837300) (lf 90067113590792198824411146)) (node (lf 11437512784544503578646) (lf 3178801) (lf 14362165334) (lf 11437512784544503578646)))) (node (node (node (lf 1597587) (lf 1126004372998013082) (lf 3490133) (lf 917606)) (node (lf 12147925125) (lf 14295916691) (lf 94568200896536) (lf 134700240912392)) (node (lf 14966841503) (lf 7181492323) (lf 100067101294636) (lf 134702925643838)) (node (lf 3288719399) (lf 2007277) (lf 12214796342) (lf 3288719399))) (node (node (lf 188423) (lf 860289795624386718) (lf 3457381) (lf 963886875201421396)) (node (lf 1253401) (lf 103367511432038939215151126) (lf 819738703521300504) (lf 1103472078591655956)) (node (lf 3422904355) (lf 62129856929895) (lf 11543756844) (lf 828750302432985110)) (node (lf 1369155862660481040) (lf 3260681) (lf 12483084346) (lf 1369155862660481040))) (node (node (lf 918828891648401540) (lf 13826097355) (lf 3424627) (lf 116556286443604)) (node (lf 101165808427158) (lf 1558297154224275482) (lf 954846690732048408) (lf 134702523744288)) (node (lf 10847144907794593103878) (lf 811059) (lf 117659824472116) (lf 1071961172301512766)) (node (lf 3557072917) (lf 3244321) (lf 117661971955796) (lf 3557072917))) (node (node (lf 5436088337) (lf 14966972619) (lf 3473791) (lf 123152148201562)) (node (lf 2214846487) (lf 122609909481630) (lf 1008889886260592664) (lf 1103512761730449446)) (node (lf 102816082649251) (lf 8121147447) (lf 8265105214304626065460) (lf 102816082649251)) (node (lf 9076653869361651925142) (lf 3309873) (lf 819290) (lf 9076653869361651925142)))) (node (node (node (lf 872488965) (lf 434221) (lf 3391835) (lf 983146)) (node (lf 47832447000599) (lf 48933972369429) (lf 8264916047727113371672) (lf 134701985955848)) (node (lf 1297054836638023696) (lf 195719848542244) (lf 819749698637578284) (lf 16442392656)) (node (lf 4228243495) (lf 1720444884563640382) (lf 954863185017077814) (lf 4228243495))) (node (node (lf 1188959098322862084) (lf 1728707) (lf 3457383) (lf 963886876543598676)) (node (lf 48930482233367) (lf 66526426882133) (lf 117657945423896) (lf 138001058529300)) (node (lf 1351717) (lf 69826438324303) (lf 954857686519414828) (lf 828753601639006240)) (node (lf 3959873587) (lf 3244301) (lf 12483280954) (lf 3959873587))) (node (node (lf 1302673) (lf 42336231399437) (lf 3408249) (lf 116556286525524)) (node (lf 12550660251) (lf 1843421) (lf 954846692342661144) (lf 1103503965234642976)) (node (lf 1515687) (lf 2007219) (lf 12080431156) (lf 1515687)) (node (lf 1098979476296319124) (lf 3162407) (lf 14227914836) (lf 1098979476296319124))) (node (node (lf 1543675923) (lf 62128917192781) (lf 13690830855) (lf 123153759010912)) (node (lf 6375596059) (lf 53332689952801) (lf 83569729634328) (lf 1103486374122078256)) (node (lf 26941055131685) (lf 7986798679) (lf 98964100399156) (lf 26941055131685)) (node (lf 101717107974297) (lf 3277119) (lf 983130) (lf 101717107974297))))) (node (node (node (node (lf 286725) (lf 4228341811) (lf 3178833) (lf 15033417824)) (node (lf 1220629) (lf 5839167571) (lf 835591) (lf 8053981286)) (node (lf 12819112095) (lf 141302345490593) (lf 83571340263448) (lf 1103512762401538096)) (node (lf 792728653582860428) (lf 25233924214) (lf 116560447045686) (lf 792728653582860428))) (node (node (lf 4630683653) (lf 11732412989545260630046) (lf 3408225) (lf 954875279242330188)) (node (lf 118208171548823) (lf 1531272257522401300) (lf 7896017195049270280216) (lf 16442327048)) (node (lf 10805780625) (lf 13208400242012121219110) (lf 11543461932) (lf 101166210138120)) (node (lf 12819226795) (lf 3318163) (lf 100064014827574) (lf 12819226795))) (node (node (lf 352267) (lf 11953868503918561476612) (lf 3506539) (lf 1008922872280514644)) (node (lf 88520954929301) (lf 66526963769429) (lf 10201415704) (lf 134702523662358)) (node (lf 99517413499043) (lf 62129856716849) (lf 963864886713696300) (lf 101166210482214)) (node (lf 12550856883) (lf 3195157) (lf 123158993305676) (lf 12550856883))) (node (node (lf 113261375897744) (lf 1062970472097464460) (lf 3187075) (lf 1008923972329013334)) (node (lf 10403094669) (lf 53332690034775) (lf 963853890657894424) (lf 1103512761596231716)) (node (lf 1400875) (lf 1728691) (lf 7896161325630509187124) (lf 1400875)) (node (lf 30239992635415) (lf 3162411) (lf 123159664394326) (lf 30239992635415)))) (node (node (node (lf 1335429) (lf 105015911211163) (lf 3391829) (lf 983140)) (node (lf 12147925139) (lf 5839151123) (lf 983047) (lf 8456700016)) (node (lf 14966579355) (lf 140752589652128) (lf 7822230229749414133804) (lf 16443179096)) (node (lf 1062946280693858444) (lf 2105589) (lf 12214648886) (lf 1062946280693858444))) (node (node (lf 11074183301) (lf 105015844192414) (lf 3375461) (lf 112158240014412)) (node (lf 963870386017198226) (lf 1098999269653364884) (lf 810731503863889944) (lf 1103472078054785036)) (node (lf 2617548835) (lf 1630363545428901930) (lf 11543593004) (lf 828753600833699860)) (node (lf 1369121227842879504) (lf 3178761) (lf 12482986042) (lf 1369121227842879504))) (node (node (lf 11611021453) (lf 58829979623499) (lf 3482023) (lf 116555749556308)) (node (lf 87971199107220) (lf 12691792317210438565912) (lf 7896161310237346398232) (lf 134700509724698)) (node (lf 99517413499013) (lf 974947) (lf 837768494790950964) (lf 1071961177267748926)) (node (lf 1482805) (lf 3293463) (lf 13691125836) (lf 1482805))) (node (node (lf 3288473609) (lf 7449747535) (lf 3383707) (lf 117655798153302)) (node (lf 120956615032972) (lf 69825364451415) (lf 83569595334680) (lf 134701315129382)) (node (lf 90068884478223274941366282) (lf 8523817079) (lf 954862084565925940) (lf 90068884478223274941366282)) (node (lf 11437512780695877238806) (lf 3211569) (lf 14362214486) (lf 11437512780695877238806)))) (node (node (node (lf 1597603) (lf 1126002723126591642) (lf 3359063) (lf 983142)) (node (lf 14295408773) (lf 14430134467) (lf 7822194189957278826520) (lf 134700912082952)) (node (lf 1318945) (lf 6913024067) (lf 7896026213243641315372) (lf 16442327108)) (node (lf 4228259887) (lf 2007261) (lf 12214845494) (lf 4228259887))) (node (node (lf 319495) (lf 5033730115) (lf 3506533) (lf 963886875335639124)) (node (lf 18143619768341) (lf 14967038103) (lf 102264782405656) (lf 1103473178103300116)) (node (lf 11476967587) (lf 69826572574827) (lf 7896161321232462676012) (lf 828753600967917590)) (node (lf 11879702701) (lf 3293449) (lf 12483117114) (lf 11879702701))) (node (node (lf 253963) (lf 13826089154) (lf 3506547) (lf 116556689096788)) (node (lf 101165808427156) (lf 1558295504352788506) (lf 954846691000483864) (lf 134700912377888)) (node (lf 12282290339) (lf 1666396739890462770) (lf 12080332852) (lf 12282290339)) (node (lf 1387137825643986964) (lf 3277089) (lf 14227816532) (lf 1387137825643986964))) (node (node (lf 5436219409) (lf 1827023) (lf 3506559) (lf 123153356161114)) (node (lf 6375612447) (lf 1843297) (lf 1008889886931681304) (lf 1103478677137915946)) (node (lf 95669055742114) (lf 8523800679) (lf 963869284357554228) (lf 95669055742114)) (node (lf 9076626847213796245654) (lf 3326257) (lf 835674) (lf 9076626847213796245654)))) (node (node (node (lf 1409359877) (lf 1564735) (lf 3440987) (lf 1032298)) (node (lf 84022336846697872777953286) (lf 48933972254741) (lf 774702705905336344) (lf 16443179016)) (node (lf 10625756950164884619280) (lf 1603336999258325028) (lf 102266124582956) (lf 134705073340496)) (node (lf 7449468967) (lf 1720444884563509310) (lf 963870383869182006) (lf 7449468967))) (node (node (lf 1188963496369373188) (lf 1859779) (lf 3359083) (lf 963886876946251860)) (node (lf 48929945346057) (lf 48934106603545) (lf 10201284632) (lf 134700107169812)) (node (lf 55528894341157) (lf 69826438324271) (lf 954857687458938924) (lf 101165807894560)) (node (lf 12282405043) (lf 3326221) (lf 8265096210403906191418) (lf 12282405043))) (node (node (lf 1433745) (lf 44535388872717) (lf 3424633) (lf 116556689178708)) (node (lf 12550627475) (lf 14832804045) (lf 963853889181499416) (lf 1103473179177041956)) (node (lf 1450149) (lf 2023635) (lf 12080463924) (lf 1450149)) (node (lf 1098977826827436180) (lf 3211559) (lf 14227947604) (lf 1098977826827436180))) (node (node (lf 1812111379) (lf 12396644407632502292496) (lf 13690830859) (lf 8456552548)) (node (lf 4228112407) (lf 53332287299617) (lf 83570400722968) (lf 134701986119728)) (node (lf 3288703019) (lf 7986798647) (lf 98964100481076) (lf 3288703019)) (node (lf 12416639129) (lf 3309887) (lf 1032282) (lf 12416639129))))) (node (node (node (node (lf 286739) (lf 34638576115755) (lf 3244369) (lf 835684)) (node (lf 46732801155093) (lf 6107603027) (lf 868359) (lf 8456700006)) (node (lf 14966595743) (lf 140752589668572) (lf 83570937692184) (lf 134702926594110)) (node (lf 1062946280693907620) (lf 206716307161176) (lf 117659958689846) (lf 1062946280693907620))) (node (node (lf 4630814725) (lf 105015911309487) (lf 3440993) (lf 8265105227498765598796)) (node (lf 118209782161559) (lf 134155184283858) (lf 8264952076524132401176) (lf 16442392584)) (node (lf 15100813465) (lf 61030076604459) (lf 123156845821996) (lf 12348751880)) (node (lf 16040452267) (lf 3482023) (lf 112162668904506) (lf 16040452267))) (node (node (lf 614411) (lf 1761475) (lf 3285391) (lf 1008922872817385556)) (node (lf 101715094462613) (lf 53332287332377) (lf 10201464856) (lf 134700241289238)) (node (lf 12148121765) (lf 202317723713616) (lf 1008900882584829996) (lf 101166210547750)) (node (lf 12282388643) (lf 3227925) (lf 13691027532) (lf 12282388643))) (node (node (lf 1140957193) (lf 129757137707148) (lf 3219847) (lf 1008923972731666518)) (node (lf 10805747853) (lf 69825498701915) (lf 963853891194765336) (lf 1103478676869480486)) (node (lf 58827831877675) (lf 9224480056518695862450) (lf 8265096207105371308084) (lf 58827831877675)) (node (lf 34638307581975) (lf 3195179) (lf 14362116182) (lf 34638307581975)))) (node (node (node (lf 1597573) (lf 1126004372998078634) (lf 3424597) (lf 1032292)) (node (lf 12147957909) (lf 14430150867) (lf 983051) (lf 134699569741832)) (node (lf 12819095703) (lf 6913040483) (lf 7896017206044386557996) (lf 134705074077790)) (node (lf 1433647) (lf 2105581) (lf 12214681654) (lf 1433647))) (node (node (lf 90169886736517) (lf 105015844126878) (lf 3391845) (lf 112158642733132)) (node (lf 963870386419859607) (lf 134155184283796) (lf 100065759117336) (lf 1103478675124649996)) (node (lf 2885984291) (lf 1630361895557480490) (lf 11543642156) (lf 101165002588180)) (node (lf 11216124826914795126800) (lf 3211529) (lf 123157785346106) (lf 11216124826914795126800))) (node (node (lf 11610988677) (lf 113263389532354) (lf 3359091) (lf 116556689080404)) (node (lf 828750302635278484) (lf 12691900403601495457816) (lf 8265096191712208519192) (lf 1103473178908606496)) (node (lf 810742502000967812) (lf 974931) (lf 112162266251316) (lf 1071961172301348926)) (node (lf 3557187621) (lf 3162395) (lf 13691191372) (lf 3557187621))) (node (node (lf 5435957257) (lf 7449862223) (lf 3408255) (lf 117656200806486)) (node (lf 120957017686156) (lf 123710025162959) (lf 83571340165144) (lf 134701315194918)) (node (lf 102816082665643) (lf 8121147495) (lf 954862085102796852) (lf 102816082665643)) (node (lf 105015777091735) (lf 3244337) (lf 14362280022) (lf 105015777091735)))) (node (node (node (lf 106663500726404) (lf 483381) (lf 3277145) (lf 1032294)) (node (lf 14295670933) (lf 963886882651390098) (lf 7895981166252251250712) (lf 134701180551176)) (node (lf 53328528793625) (lf 7181459523) (lf 819749696221659180) (lf 134705073340484)) (node (lf 7449485359) (lf 1153058959936815324) (lf 918834387595395126) (lf 7449485359))) (node (node (lf 9739988966106397196292) (lf 11880144581317376901187) (lf 3359079) (lf 963886875604074580)) (node (lf 13745439023113) (lf 1108007568553951382) (lf 112160387203096) (lf 1103478675661520916)) (node (lf 11476983971) (lf 69826572574823) (lf 8265096202707324796972) (lf 101165136805910)) (node (lf 1466419) (lf 3326217) (lf 12483166266) (lf 1466419))) (node (node (lf 385055) (lf 1679437) (lf 3252619) (lf 116555749605460)) (node (lf 1269787) (lf 15101305045) (lf 954846691403137048) (lf 134700912476192)) (node (lf 1368229) (lf 2023669) (lf 123157382692916) (lf 1368229)) (node (lf 101716973625493) (lf 3326241) (lf 123159530176596) (lf 101716973625493))) (node (node (lf 10805715085) (lf 1958095) (lf 12214255623) (lf 8456699994)) (node (lf 2080595991) (lf 53332690018385) (lf 1008889887468552216) (lf 134701583466538)) (node (lf 102266259726498) (lf 8523800663) (lf 1008905280631341108) (lf 102266259726498)) (node (lf 9076653868811560468630) (lf 3391797) (lf 868442) (lf 9076653868811560468630)))) (node (node (node (lf 2483101701) (lf 69823216705591) (lf 3473755) (lf 983152)) (node (lf 84023517438318590189256710) (lf 1531272257522516036) (lf 774702706844860440) (lf 134702925594632)) (node (lf 10625756950164884619280) (lf 1603336999258325028) (lf 7896044227642150830124) (lf 134705073340504)) (node (lf 7449600047) (lf 1720444884026638398) (lf 100062672486454) (lf 7449600047))) (node (node (lf 1188963496839159814) (lf 14161633475) (lf 3391851) (lf 1008922871206723668)) (node (lf 18143619751945) (lf 66526963769431) (lf 123155503644696) (lf 1103472078725873686)) (node (lf 10773132750418740527108) (lf 1958094) (lf 8265105209906579554348) (lf 8781505953182282924068)) (node (lf 12550840499) (lf 3162383) (lf 116561923440716) (lf 12550840499))) (node (node (lf 1433759) (lf 129757137707210) (lf 3449251) (lf 116556689244244)) (node (lf 102265185853586) (lf 1810645) (lf 8265105198911463276568) (lf 134702523777060)) (node (lf 1515685) (lf 2023603) (lf 12080513076) (lf 1515685)) (node (lf 1098979476296204436) (lf 3227943) (lf 14227996756) (lf 1098979476296204436))) (node (node (lf 10134659219) (lf 12396716465226540220432) (lf 14227767303) (lf 8456700004)) (node (lf 6375596055) (lf 1585320401457315920) (lf 83570937593880) (lf 134701986218032)) (node (lf 3020251173) (lf 7986667575) (lf 98964503199796) (lf 3020251173)) (node (lf 12416622745) (lf 3350935) (lf 15033204832) (lf 12416622745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 34638576050203) (lf 3342673) (lf 868452)) (node (lf 10182836929063844724740) (lf 6107619411) (lf 868363) (lf 8053981290)) (node (lf 10671579287) (lf 123709958095008) (lf 83571340410904) (lf 16443179076)) (node (lf 1062946280693907596) (lf 25233924184) (lf 123157516910646) (lf 1062946280693907596))) (node (node (lf 10000375941) (lf 105015911309471) (lf 3490145) (lf 963882478497087564)) (node (lf 819742003801809042) (lf 1098999269653364884) (lf 810731502521712664) (lf 134705073340424)) (node (lf 15100813457) (lf 1630363545429098570) (lf 11543543852) (lf 1071961172301299720)) (node (lf 16040583343) (lf 3514795) (lf 116560715481146) (lf 16040583343))) (node (node (lf 9887652990688889487364) (lf 1761487) (lf 3408241) (lf 1008922873220038740)) (node (lf 101715631349911) (lf 66526426865689) (lf 10201530392) (lf 1103478676064174106)) (node (lf 11611185285) (lf 202317723713584) (lf 100067638165556) (lf 999900283486847014)) (node (lf 12550824099) (lf 3277077) (lf 13691043916) (lf 12550824099))) (node (node (lf 5435957261) (lf 5436465227) (lf 3416479) (lf 117656200708182)) (node (lf 120957017735316) (lf 53332690001999) (lf 963853891597418520) (lf 1103486373450989606)) (node (lf 58827831894059) (lf 2007253) (lf 954862083760619572) (lf 58827831894059)) (node (lf 65424633159703) (lf 3260715) (lf 14362132566) (lf 65424633159703)))) (node (node (node (lf 1335443) (lf 1126004372998078618) (lf 3473749) (lf 868454)) (node (lf 14295441557) (lf 14295916739) (lf 1032203) (lf 134700106678280)) (node (lf 14966579351) (lf 7181475939) (lf 810742499382820908) (lf 134706147819630)) (node (lf 3288719403) (lf 2105565) (lf 12214730806) (lf 3288719403))) (node (node (lf 73735) (lf 105015575691422) (lf 3424613) (lf 8265105231896812109908)) (node (lf 963870386419851410) (lf 1761367) (lf 819738702581776408) (lf 134702523580428)) (node (lf 2886000675) (lf 15906480301) (lf 11543707692) (lf 8781505944386189901844)) (node (lf 1369155862660497424) (lf 3227913) (lf 12483067962) (lf 1369155862660497424))) (node (node (lf 13758734477) (lf 113263389532354) (lf 3391859) (lf 116555749572692)) (node (lf 101165338640532) (lf 1558297154224275530) (lf 954846690597830680) (lf 1103478676466827296)) (node (lf 10846928735012479320070) (lf 811091) (lf 116560312827956) (lf 1071961172301447230)) (node (lf 29140480991253) (lf 3178785) (lf 13691240524) (lf 29140480991253))) (node (node (lf 3288604689) (lf 1695947) (lf 3441023) (lf 117656200872022)) (node (lf 2214846491) (lf 1008928926440472734) (lf 1008889886126374936) (lf 1103503965637296166)) (node (lf 102815948431523) (lf 8121147479) (lf 954862085505450036) (lf 102815948431523)) (node (lf 9076653869361651925158) (lf 3260721) (lf 14362329174) (lf 9076653869361651925158)))) (node (node (node (lf 1089541) (lf 483373) (lf 3359067) (lf 917610)) (node (lf 7822230218758660702340) (lf 48933972369477) (lf 774702704831594520) (lf 134701314785288)) (node (lf 53328528744465) (lf 195719848542276) (lf 819749697698054188) (lf 134706147213380)) (node (lf 4228243499) (lf 1720444884563640414) (lf 954863183406465078) (lf 4228243499))) (node (node (lf 9739988966106397196292) (lf 1663171) (lf 3424615) (lf 963886876006727764)) (node (lf 18143619768329) (lf 53332287348821) (lf 116558433779736) (lf 134702523645972)) (node (lf 8338730055520019054755) (lf 69826438324327) (lf 954857686116761644) (lf 828753601236353050)) (node (lf 3691421747) (lf 3195149) (lf 12483231802) (lf 3691421747))) (node (node (lf 81605370723245044590002182) (lf 44535388921925) (lf 3375481) (lf 116556689129556)) (node (lf 10404224882845061103626) (lf 15101305037) (lf 954846691940007960) (lf 134700912541728)) (node (lf 1450151) (lf 2007251) (lf 12080414772) (lf 1450151)) (node (lf 1098979476296319140) (lf 3195173) (lf 14227898452) (lf 1098979476296319140))) (node (node (lf 11879587985) (lf 16040845519) (lf 12214255627) (lf 123153356292192)) (node (lf 4228112411) (lf 53332690018337) (lf 1008889887871205400) (lf 134702523875376)) (node (lf 1417261) (lf 8523800631) (lf 98964100382772) (lf 1417261)) (node (lf 12416639157) (lf 3359031) (lf 917594) (lf 12416639157)))) (node (node (node (lf 4630585349) (lf 69823216672815) (lf 3490139) (lf 1032304)) (node (lf 84023517546404981246148614) (lf 1531272257522515988) (lf 774702707247513624) (lf 16442228744)) (node (lf 10805829785) (lf 195719848296484) (lf 116559775957036) (lf 101165136265224)) (node (lf 12819243183) (lf 2105568) (lf 100063612059702) (lf 12819243183))) (node (node (lf 106507) (lf 15235375299) (lf 3441003) (lf 1008922871475208276)) (node (lf 48929945329673) (lf 53332287348761) (lf 10201366552) (lf 1103473178237517846)) (node (lf 11611185315) (lf 16040706222) (lf 963864885774172204) (lf 101166210383910)) (node (lf 12148170915) (lf 3244303) (lf 117661435084876) (lf 12148170915))) (node (node (lf 1695903) (lf 120960038027404) (lf 3473785) (lf 117655797973078)) (node (lf 10805797013) (lf 1810637) (lf 963853889986805784) (lf 134701180813348)) (node (lf 1515697) (lf 2056403) (lf 12080578612) (lf 1515697)) (node (lf 1499191) (lf 3260711) (lf 14228062292) (lf 1499191))) (node (node (lf 14161191059) (lf 12396716473473078771728) (lf 14227767307) (lf 8053932134)) (node (lf 6375858207) (lf 1585320401457315872) (lf 83571340247064) (lf 134701986283568)) (node (lf 3288703013) (lf 16577650871) (lf 102266795671606) (lf 3288703013)) (node (lf 101717040857240) (lf 3490115) (lf 15033253984) (lf 101717040857240))))))
set_option maxRecDepth 524288 in
private def p13185 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe8422b480986d60e5a19ec32f0679201e21283868e3f0c3418b43ed87da06b205cc72501721c7a402c36106c604da401c1c3041d08fe11f83648187030c0544801886210723ffc0a903e91ff622c842d062d1fee1c4839486a30db41c041d386a2074a3fcc30f062d07e60fc877a8f93040c3e447f785ca1fdc1a7834d064e1e0c1cb47f785ca1ef43f947f586d60e023f9c2e5059d061e197804f030d1fc6208829c8ea7092c3a947ef843a08aa3f6c30f06311fae1b8877c8fd3092c19347e7858a1f96142829e8eeb0df43ba47e385060aec14f47e184960cb23efc2e505a11f7621b846e8f8b0dcc1cc407780ee1f123edc28505a11f663ae83828f9f07fc3e7810304521f64030822e8fb3040c3e4821301be036c0ed814902821f5e1228014863b0c3c18e47d58f2a0ca23e9c347074a117a3e8c459067e0a7a3e7c1bd0451167618683110b391f3622d82d08f9700ac04b4445804611123e4c1a300c51f1e00383ac8f8b040c03143e5831e06ac1f28168808f063c0968179008d1f0e1a181ae815f041c04080ae8f830ca43dfc21b02c608323dec41f08e610742188333064e0d2c1cb47bb85be013c07647b9861a0c623dbc08d03b11ed60a281d68f6702340fe81d88f630b5415247af86660e623d6c1a3045d1eae217843e8f53013c0c547a7867e10b418b834f05391e960de81da83e30dfc0f847a3851a0aaa195c33306551e8616e82a48f3f11641c2479d81260aaa3cdc1270242018a3ccc09503b505ce0de820c826704cc0b94797808a010c3c24795881610fa3c7c78f0f27106c3c4c40b07091e16187832c8edb0a1416942318346082c11842518eca09423b5c06b00710e3e16c80ec86130cbc131430786120e3c183409b81f6079404d423b81a6029a11cc23b04720d92235c43708360b3a1ecc3d90139119e0dd81d688cb09a421444638032096c22ec03707730ee4024420780ca006401b40d7840e03dc06b4455851a0b6a229c07d015d069e13b81a688a3096c024444d85f6046a02cc05b00b208ba225c00f0299111614d8088888304441fc403f803200fa21dc01d00710d061b481fe834f069c1a04439821a1e2207cc0f908510fe60d3822e87cf0f9c1fc8222825f00cc097403d805e00f2137c06d04f5000e134800282d7064c0d7414f871209ba000c0f1000100e60178038807700bc01d4037805e00da06bc04101ad0276019814e808f010c0b5403f807e011a018c0310139027e018809e813700c404d4049807e012221bc45d08a110d622e8436885f117421743c588aa0f12214c46308cd08d62148234884f10a4213441f8852107a208c429082110c622584408843112c21c4415889610c21d0c46b0741101e235843a880311ac21a43fd87fa101a1ffc44508290f4e22283d2800f119400343fb88ca10021ebc46507ad0d4e2298352874311341a9423587fe08d2003c3a1000d00d6034802f0069076e1b481da841f0e2410742ad86ce0ab2154c36705510a961b382a485570d9c15541d986d207620eec36903b9075e1b481d684230e24108420d871208321f8c3690ed500d63c88034807b0bec01e411987a204621f2c3f107c90f3621083fa82cb118c1e6412f825e05943b64151806605421e3c445078d100e0fd81ee877b030408d403d807a04763c2811c867b013c132427584ea018419e405780ae0ef4231840304f91d8e17c87628f0f0ebc2024467877a015a227c467089e0d4a13fc02f04fd0fb61d783ec87c301a41e5c02f007909fe00e8034800302dc034819100010016017801f006d000e17c827e800300bc000842107c2053c00280030f0d000601783b3079600021fcc44507f11d8e02b827f0ec60ef23c8c78502310ee61d783b88f1f0a1c17182d082d3010c0b4478d842a16ca1ddc40707fa0eea3bec285058e1df21d3c3a70821109621282fe8f170dac1c1445b88da106623384188817117422d43c18782015a19fc467081509d613a833e845b04241164231821208c21f1c46307c50f7622a83dc8f0b0f441d7c455075d0ede23283b6877f0efc02b4001806a000404d43f188ca0faa1d1c3a307e10f2623183c88edb1db40d543d98f0a0f62224c46307b10f3e037811900ae11241e7478980fa029a3c3c09b006a0f243c2c46307550f0e23283c28f0711b421ec467087904be097814e81bb020406e43e98356015c1f4844988c60ef21d2c3a508911d661b58469073109ce13982f087530ea421a832084570dac3ac42298456017411442db86ce0b6c152477d853e10441c283a7874e1182234c77d08d11e0605281f28eff0dac1cd43f588ce0fd23bdc3690ef51df61d4845707091dee0dd81d88ef30ddc1cd43f788d60fda3bbc28705a10a9e1b3828d05ba023c1534775813207a2228c45106a5103622e840c882f10242358416882711ac20947738712083c10881c702e51dc61be82bf01320ac20d0c1a102e5109622d845d08491dbe141829c84df083c1098133049b068c0b94237846e0932129c26f046e094a3b6c3d908c60fa2109c38904250bbe139810f05660bba3b5c1bd03ad1da613882528ecf0b5c130476585ae09923b1c46308050936137824c8ec30b7c1ca475f87060c643aec459085b119c216475b84960b4a3acc3830732115c3abc46b08d11d56147829100291d4e1718287059d) (ReplayFast.packedGroup 6 0xfc4187836b022a18f42f981db02721d7a31ec33900ae045431e80b1113518f631e82c709d10ce602b83f106d619c419c81d68ce319c402b83f106d604542f9833903b517ce0ea85f28ce3015c1f8836b022a0e1422c8457087a1d5c3e086708c070bac3c745f383ee1fac2ea4409858213da1f8c1150c05015e08a85750a1e015a08ac3f1022a0b0c164877d043217cc20447e78f56218a2f9c491054e20ca204c2c9057a17cc42c8494822b0454208877c822b1df420483f1022a0b940d08878822b045442147df866605f23c7c45908ae10643ab882505a11e160b1843d10f51df61f8877d059204543c2878f054e12823c7c2bd0aa11e161f8877d058604542a7477d822a156c20483f1022a1de408a85608ef30b940d0855c882b105418c475d832601cc1f445f3857a0b0c2994409822a1e121f8c839022b143c02b811508120fc228cc2bd0f1d143e04a81db05ba05240a087550555108e0a08149002910263bf85f505860dac1c0845908ae10f43ab87c10efe17ca1f8c5db00ae04541f882c911310fc62e982e50342177219dc50f109a146208ac0571086178408a861b0bc20b0c1f881390eb9045630d85fb0586164c1b88115067304e444b411583b6020c046877d0991015e30588390c02177c20486210c3207e40de848d091617e426382e5058a221408a881d02e603540b187df083a1064218842300ae21ea08ac1bd0bf207e42638885058a0b94245848d04361de406a87df083e10642398423073a015e17f82fd06660cec19c8115022e015a3bcc1bd029e0fc60fb83f08813177c2c88619081205cc0b18621061e17e4172889d0c3910260de821b0812053c06a86210bf20b943ef845b0ef110260de81db0106023431084c70bf21f9c17288510811227619988690f060ca244dc7b309d11fae0de81db010602343f5480f8a56148c288830f050a213220ac415101d15ce048814903b505f62b98447085a10f43f6817d10f5142e419850a8ebb1d741c348998f6612da426c3711099225e1c0875d8eba1fb244ac2c705721372449c38108b2221e216833f0fda221c14f489186ea0a1c17587cd07350936007824c911f06f4446c8470aa9222e0db837d086d112e015844a911321ec3c1839c910f020c09c81da910b0b1414e4573861e0d1c0bd817f0ae621ea441c2190ac1220643c855c90ff08642a9487d837a204226dc2e505d2136a3e1c7c310f70c3c1944879843214b243bc0c5018e039a422c76d106f20041934811906e155a3c2c8450aa5103e208855a853b092c1208811053a103c06a84310f0a084a43ac0e701d221ce01380968f1f0dbc3c747eb8b0e1fac25e48718436058c0b9486f858e12f2436c1bd0f6521ae07181da8eff0b941b582c30f12106c23787df0efe035410d881c8ee30a1c17187708f5b084c3d6820e90d30ccc1bb8396849f09c4127485b81aa216a420c1631081105e12584168fbf0a143ef47d58faa0e0a405c36d0622202c1a848679066153a2cbc37106da165a323c647059213623dec1c70419150618883310651129612587bc8947128c25282c10ae1128e16482bd0945127616e82ac857f127415f8540849b036c12641c7838e072400a486586e20dbc2c2412981ce03ac03a812890c70ccc4044861851a1e82228c24b08a11f0618883370f821f1242cc2dd10b1217e14082a48ee71f4c3c5405d80ba04443b947bd850e0bac3de82ce90bb0bac1cb42d381aa0b4a42dc11301cd216604782ac90af038c108485585d60b94331424d842609341074853843214a2212c425070921463ab8778904b20943bf4835866e20d43c187c4909f08bc10647f18fb21fe2219c7f108651d861c48760909b06dc406484b84821e9a424c2190a5d211e10c8524908b086429148438ac208642984841836a084a3c2c1630f090a8e1518432907f0ba41cb483d861a0db43af483b836e0dec1d048398a5e08642af48378432149a11fc36d070508f611e823e906b0c4419b83269067086428f4411843214aa151c41105451b5e3d386d6906309043b7422d850a17c202fc05f045d068e0d1822c802308542db400d8022003404b482f8a9e08542d3482d842a16b2409c0850ef9047e08f80628f270c441b68812882f0dac1618793082d20ae3f987ab8f5611ba414c4590705209e22c8386904b086c06a820e9047035410d8437036a083a3f9c373066a0e5a327c333066e193a20bc2850fe50a76142876d082e0a72229c45301a120860a3801483430ccc0d047f786661d623e1c43108e20e623d5c40b0f151c760e8875e8db30cd43e246d788b21fd22b9c7ab0631132e15e84ca847708ec17a82fb0db10be616182b70ae508ee36b82f90e39043e087823a807b01b401e43d786e60f5a231c0730f850ef603483bc88a30ccc3fb433d80ce114203bc19f00ed05ae0338462800701c4001406f80de05aa13bc2df0679030e08080c283f302340fc41a584ee0694031481f84f20bf20b6c16d00c51f8e04287e2903b06f41074453815a114c069481b842a128240cc241063911a616a82aa83430dac2348396826b04d40d0481785760afc16086448ffb0db418687fd07052056186881390160e0a408c28505391e8e16e87a280030794000480f88be0e1a1f5c12b01390f5e19a832084ff0f5c1f5411d823a09fa406c3811017)) (q (ReplayFast.packedGroup 6 0x5e618883310fa904f63d3879e822305bc109410b82160442096c06b031e04b400e8179035609fc09e400b8026002c3de42a585ba0a92291c3330651119e0fb84668a330e4c07342bb8cd2140415d86508a2f019401c40b98172030405b8734806b03c405b8034889b04b40bc83e4825301c422640a9825204040734081810202a228ac26d04d60bf2289c07d0155143e08680ac8a170cfc3f143ed80d60fb401c44ed812a1dea1cdc7dd07350f9e1b1835d05690a963aa82a4840b09a407f875c82d3081409883e702d11176039826907d10c7e216833f063e074415043f380e606b413e83fd07e50ef612c845c81eb0bdc07983bc806303d401844e980f20a2c158442585861092270c1b50741118e3e3803884e706542314167809e09ca061c07d018504be0b3812e823b01a408e44dd814a033a26dc28505410ba642a82e90ce50afe15f85448223044410740a9820e02a219ec0210679134e0de81d88963041c04080a6838301e4018408b811600520dfc1bf0382005201ec0c1007908762db821d0b210ba6174865e895f16e410a856082e308bc0b8449b86fe1e02249c08d03b91056092830687e3136c27482eb09b90c2627682e309cd0bc62d3821d0b050b6e1b58518823f048c08f427385be0c22138c7ab101108be13882b904e20b1c25c405d80ae097c02e417385d61f9a0a7c5f30f5d017608a814f00ba0fc420785db058e07e4261405d829e017408a805707e208bc0b98057058e1244092824d814a07ec06841738a7605cc285836b061e070c16c878b0ebe08ac22c8139043610f43ac81da845f19c4117861104a108be16381f9098a0b1c16d405d822a053c117840f022a015c20a805d049a049418382e104e60ae42a187e70a7d09ce29c87e70a75017602b82f1024a0c1c02e8272882b04540a78839045f07e41f8824d05e208bc15c82c709c10bc617882b9058e139c3ef84e285e30bc43ef863706770b0426a42f189b20b0431d42718ba20b0425b42618cb2141415d866a82e3177c2f682bb098d053e02b825f02e2045402b814f04c2103c1388125108614b43f382e1060d09c628f82c7092109860a7840f10861f7c128c2190ab9053e0de87b304c205c408a814f0a6e0b1c24d414f84c206f40b8811500ae0b640a78307061601741c687ad04e20b1c128849e84e3094429d426180ae04540b881bd05b2053c183830b00ba0e343d687b304c2176c16384c284c309c4163826109621f7c25742db8fbe1322138c2610b3209461b5825084c30dc4128c30f0ebe04e40ed80e30ec9093612682b9058e1252126c5330582124a117c6350582134a0b8c171107105ce29d83330a7105c628781bd00ae053c18385df05c201743d6861901aa17e414282d1083e11cc30e859110d218820a7c057045e06f412681210efa1eb40ed859b029e05cc0b885730fad08be0de805705b208bc1858307071a01743d682f100c209c40a7886b0ecd08be0de805705b204843be87ad03b603840a7806105e20c141c6825104c1053e1178133826605ca08ac115029e015c14ec2d906c60a920d0c58d098602642f441158efe14c40a7805705b2148c0d082ad081e21e4047805705b20a941ad828d022a086c14e426586d60dbc33641a180ae053c3bf85230a620b64207830f082a04ec1528281051a213419d85150a26145c17581a084bf0b6416d82ad051e097c1c6826504ba03943b445238a62103c3bf85310ac2148c2ae47698ed20c1a12fc2d906160c14072876904bd0cb60b1832c8eff14c441c477d8242037c3d6432d84920cb23b6c12506151d6636b887b0492058c42b825e8daf0c3c1934531829e143e0de850e829f053c0de8531081d18f604c87348a6318f40a781c3037a06d41f8853110fe0a1410c830f0a8e0dc4406463d8c7a053a30fc19f045d14c64078508829f053c44083f1029e14c22f9c7bf10f514c62f98867050a103c30885090a620dac3fa889703a21f42308c7df11050a763fb8842829f0fc40a7876d0be60a742e4861b04821b5a14ec285053a224c1b585ce829f053c3b645f38bf617d42fb852386661d643fa821b08b21e14106414f829e187c30b836b0f1210fc23787c10c21053e02b85230c3617d43fa828508b20cfc20c829f0106076c2f9814e8a471df4298852306d60a14449477d8fbe05f430a476d8eda176a3bcc3330fa61fd23b6c51f0ce317743ef85e08c7b06f443345f3850a0b6406a82d10eda0b84124830701c2097a1f8c52f07e218722cdc125024e037c3e781d880bb036402e451986ea0ddc2cd439786ea0bac14387cd072d104614282870c710fc630c861302fb0cc40be413590021d6a02bc0570bfa015c43e8057102204d404a87a300ae20441f88135826a015c208881087e304d402b809503b6053c06a83f08823175c306877f0be10fc62f885190bc90ce604a87a2826b182c02bc135111e015a09ac1350822015c09a81bd0ab504d602b813506c61e8209ac057026a070c19c83f10be60b0c41945f3901e147a1f8c2190673015c0de850900ae06f409a887f06720b0c2a743398ef2210a09ac84900ae06f42af4115849a0834107813501b21ffa02bc057022a211a02bc057022a223202bc50f022a17fc08a888d0672015c1f881150be6075c3db81390fda10ac3ab84070f8221bc32045f380ae) (q (ReplayFast.packedGroup 6 0x9fc32182c909a907960f2829f0bc502f6392872d017a1cea233c4670c660b042684467858e0ae426f44658a52085c2d8422589de0b0c2674063844a089c0314325864a0ae416084d88813102433282c909cd102615e840888c7118c33082c109e5118e16482bd09c50e161c285ae85bf0b7c2d74385842e149a16fc2150aad0b4e22b875708b210f407a88710f5d0aae04a838508d1076e02782df01d1052e16f82d2819b0b6409280e701ba03320a1c2ab03b60a44147814b02860052226c101015910ce19387f8884b02542694423822e0fa2054c4b10151100609c87ec87ff07b4287434f869e0bda1a6c1cd089d02ce12080b306960d34219831687eb212c3cf43f1858e0f5a169c04f02ce03ac12482d287df04e41844189865e013c0c443d79096209a045c0910115076e1eb81da87c70cdc3e143df88920eac3b543d786c60aaa1e3c09509390f161b68331078d0e9e1d380fa87530254154836303b10cee1988344864f0cc4166c32706890ab616a82ac83c70b340f14129850e174a078c0f1025108fe1b68331047e05e441e83c708be11341d28073068905e61b6817881f30ae419d4041808203e2193c257064d0e361a887950a810b1632e82c50cf10d5e1d48356870b0d8c147829108461e62151c24105460bda0f8c2790691029605281fb03e104fe09f882086fb0a343d843538bb20cdc2ed42fd85b60df42d142b185d219d212ec37306a500de00f8036813b066404e41e786ea20fa09ec17703cd01ae0fe806a820f006428b40dd820e037208cc2d706160e3412e40b384820b0c09e408780ae0cbc3b0402385060dbc1618385084a116422b8461067e104c21380fb0ede0ac427482fd004603c4059808700e20f1408c43d1865e1ea21e3c7d307050efe19787fa87770b0431e43a987521a0c19b868687530ccc19a867e86af1a1434583310d110d4e188833706450c9631d82c709cd04d61258135064d06e60dc844e863703c408d431983aa1f2a07ac33310f500de01b80f4804f03a401380e686270ba433c430983fa124a182c2790689074e21683f503a60c6217bc241062d0bd60a28466859b205c16682c7059218ba167c30907e10b3640b8663102e0b1431c41e383c613d426b82b709c9078e0f188950999078e16184ca817302e40f142cb850e180a14fc2b90ba90a6615c8830847709a407f8428846b01c423241e5857a0b0c2e8406d803e01b201bc3d1075e00da04ec1e5013908c60798230833b09ac0ce83be806f01a40608036846309a43b1406d80da00e20d7c1af0765087616382c90c7d07a62fe82c30bad079e0e082170a91078e39d872101761cc20e7c21d0c41027e143809e8383086410a851a830b206c259416d877609f2084c2130212083208ec82d0aa9041613c830081f70a0c15c829e81db07dc3bd40a380e6113204fc24b106e0b3a035c1450925012e12087f8808f01b403586fc80630e4c1c58031013e0a6c023808501da0b0c02580a3060a13ba051c04b013e00c414d8047010a03b4161839307160c1405184f08097027c018829b008e021407682e101f6021414c829b009613e41b5831f1051012e025882b09f503ee04f80310536011c04280ed09fe028c28140ed8a02141427e830d062e10ac20083d70a0d033e03981aa808f0da402385770af615e42be830d06e60cd418b83a90855011e1b482c7008e129a04fc36706d2027c2b685670ade15ac0298568813f027c1b380cf0592177a067c03106ce12da04fc09f06ce19041b3863f061a19141b6871c80a70c34029878a813f0d9c04f863306ce18c431c80a383a220f204fc367013e196c326865305da197441e8219027214ec1b68367072206cc0c2816302f2195a04fc3670bbe0e4c1c583670f16115c3ab809f0c92192c3f982e10609027e1b385d90f16117c210836b06ce0c3402983210c9e1952029c45f08420f5a025c30d06da0e0c40a8459039e10b418d404786d212ac3fe84a8806302c401880830196034c023815d02be012c1c9838b06160bbc34f86d30dbe1c5402980f30239012e1c9838b0616020c065836707220da414d82ef00a618bc2b280a3048e086410a85350b760614025816c80a708ec36a82f705f61c6a023c031010603b2018c2cb010614c408280b10566033c0f4829b05321a7c00d803b075611241e483e3005e05640ae815f0d8a1c4c37486df0df601e40e08031013e03ec03681e30256064402986cb03ce1c4423181510462110418986f50e2e0d4c0238325046907a617a801b06ce0da42a780830a620b2c15980cf06ce041405882f500760ec41ff82cd0b2e0e0c22b83f7075a0f0c1d583c906ae01e404f80fb03d10d5e0ae81d10d7903ee07d81c083d306dc0f4807901110bd6041853105960acc067810501621a440ac815d02be01e434f86a30d2e1a5434c82f5078e111217ac073025606441b3836907be0fbc04e81e50d3a110435483430c9615ac09d81ac859714c4058835506ae0ad406385330d361c3400d803b0e120ec417a83ff059514ce14d87068a630d9c2e881250bc60b0c2f6400580da0012176c393071613743cd82ed060913761c9838b06150fc632082c909a10c2616182c709e109fe16182c709e506be1d181ae820b07ec26e40a386aa0d5c05182b5020a032a076c39301d9063e1f8830909ed) (ReplayFast.packedGroup 6 0x8a0bcc30f0ebe04e41c18459087a0cb2094c12902a1050e035800681f7050c2b182bd0ac9034e04781d881230c3c42f83a08047008c16c8007024a216404880d306e20e0c22c843d067e10b4041808d03ba03ec18787f90fda09042df80ab07790246003802310b2175c16c812501a60234056402581221492011c1e100460dc40f2838108b210f421685d50bc617f41fa8283061e1fb42e181b9027216b4196811480470dc40f0802303ca0e0422b845904ee015c0e0815109260f442d482170a41008e0f081e5000e00940e581290bae17940f3802282530dc41c08459085a0a22012c3710702116420c81290bca00942e2412986e20e0422c833f085a0c3c3f6817903a22134094838108b20cfc1fa80fb0b7d078642c8006804b1d4c2f84007804a130c0128007058e176c4308007058217a4012c1e1004a12b20f0c007058e0b04012858510c2160a012c1e109920094248878b08b2115c21e8757093a086425081bd0f8213020f0c007058e078401285e109260dc41c184570eae116421e8867037a1f042ec41e1804a07842488219078e12820f0c00705920b0401281e1078e0df41de41e18bc60ce44464025804a07841e384b709920dc43c58459087a12fc18787f10ebe090409c832d096907860038025078e0b1c2eb8371070617840f085a706a61fba0f0c2250bb9009601284a1036e078425b84bb050a1e4c26041e1804a12840db8371000e08140f084be840b12f415e88610971009600382c702ee0dc4102847f08fa17742f083830666117c3b9827104560e940124205800e0b241608371040a08b40db837d0aa108b60f0837d0bc907861c18459061e0784227420590c2178a0f5c38108b210b43f68139061e10f4184832d0a59078614087b082f315442a682990a9d001e003858d000e05e425381150b1106fe02b84a682f70fdc2a3417982ee001c23a84770b1e0e1c22f8457074a1d5c2c980bd86661de43fb8863004b08141a24007804a001c05e8606800f00941b880070c0e0f1c2ed83f5025f09dc2e44007804a156c01284c306e2001c2ed88130be9001e01284c3000e0df42ff81770c2e121c242837107021184213845f074a04bc22a85c8825f207c13c8305020a03cc1a48515032a108a05ec1150629009601280bd0a4e1824302838d02f60f1205ec025022a0c3c1b88465053e0e0422f842101790096012812f0c0a0dc41c084570eae117c210860d066e09743e281e1045a1e4a09dc7e50be104be0978025028a04c6187837107020fd422c845f087a108419685cb017a171a097c02506e20e0422c842d0fda04e421e833f07ea0c3c196854d096a02143f285c0804b04bc01285d7022a124a012c025025e05141b885d70bb20c3c1c0845908be10b421e83a50ff20cb42de83270bb904be0128339000d009601285d7015b153c10a85d9047e1772012c861000f00942c68007004a219405685db0702116430785e90c0e0c3414181b9022a16ca056c007004a02b40a288650702116419f88650bb6183c2f48607061a0a0c0dc85b30f4a020c3f285f4815b00941c384590ab6001c20040ab82720cb2012c0250b0a001c2c1828310ca0e0422f83a50842162c18887930b1e05e419883c5067604c41918073025e05ec1f24025800e02ac432838108be10840128311015a02f42f540ad8622001c432838108be108405680bd86620c82056c45708b217741e88608815702ac2f385e50aa217ac10a823e815707fc00380ab096e128414181b710161302055c3bb015a144c08080bc8153128410c8490804b115c22c85d90c0a0f442f34007800e21942c5858d0b3a0f1c1c08459085a16243f681390ff2117c1d2843d0a8e04ec2c5832d0b020c9c2c74007878e02a405581c105ba21941c08457012a07ac1c084570826001c25f83db0bf9001e16e838108ae117c1d28459087a10b43f6830f0ff21e5c09c8025065a001c0df854d064e1572003c5590982120c00341eb8bce154418881bf90be20ea054c0ab0152068602b8314815317a426182dd012a02a40ff83ba815721941c0845f074a116421e842d0556097c05581ff0e6a06840df846903d6130425f8433096911a62f385e50b7e10ce188843288cf1d540b78804877b148410c85508577019415d40b3858602ca17ec36f05f90aee01083bc846b03cc11a419788ce0aea0b4c19702d110062ed84c30a1617a2054c51301510fde10c8510865b06241968166800f06dc003884c87b71dc42f843d1861e0a0c2708886862b14ac10b85b2861317741fa85ca85e3130c16085e885230cbc027876482130424427417583120f440d9817485170bc42f0428988020c22003c28b000d08962ed82d30bc104a609485d0843b214c2ac41eb81560eea0f3c2e30be1060e071818283bb179407d85d682a3015c1c240998666079a003c3f701321dd40f5812b033205441ed8007062a0a241d041d985b20494069c0cb01a602bc43b41bf898a0eec2f540ab8156144c148846881f303e431b82c709c5050e16182b90ae1025616e8095028505260c883ec828308741124091842e16b2045c09102920504045409183ae077404881be8117022c0df81d8894f15fc10b85108383015c09ec1c1027a1422249c4930a3d127624882170965124e10b85a68277144409d8588853f14b410b85b484ff)))) (q (q (ReplayFast.packedGroup 6 0x1f9c3f8845908be063c21e83a504ee0b3401440bd817a118a045c08b004a037205ec30f045e0b5413283830ebe115c04881cd0179054626482c10bdd050e3f6855a826707b43e783fe823700940ff4119804a061207dc1d308b101c61b6807081f300741ef814a81df0c443f44059867e106402c40e3866a1dca070c1c3059613aa060c2d7077d01c61b983790cdd019e3f8855a80cb086c4014059850a016201bc36d02a1001639f80370e561c8c00d806701f200dc39587450536019c39182530e8208cc00d80050e720fec1e1824304b21ca4070844500f61cda002c74504a61d04033874305f61c8c39f80050f0e050a01bc03700ca1ca406080670e7e1d0c072873901c61cdc07782f300e2046c1ea83fd01f608dc13d82570e8103ee13381788183019439480e5006e094c08c40658e7e1c8c010806700ca0aec12a817880cb081c03283b880ef03ec09940378e7e1d14060874700ee1ce401b87228183030439c80778e8601dc39140c181820bbc39940c18e461d0c3a282fb00e2019c002817b076101de03380e502d61ca2033c74300ee030439c806701ca1caa03bc1830e7d017e02f807680cf05f4391404980ce05b402441838e521c8c03683ad076e0cf2060c0c10e4505f605f874482f70f4c18d4179846e1d02060c0c10e8902960e180a482eb0dd4199885c82a30dec1b985a2829b01a43c883e08127024c3aa40ab850e0bac235406b815601aa0a5c19107d5051e187875b083610bc18b414384ce095c13740b980fa02e2004c00f00120532008c1430022152a0a2c363038a1e741524143842a157a09dc2a5026f024c15441338aea0be42b6412f8c5a090432e402d809a051c049802c825b0b643b640ab8156191a084c07d10e903e61d6803a813f0bac04f40ed84820a8206ec2190945032e15782fc817b00942ae40b380e208c2056c7f90e3e1a02047c42d0482023a055c2c30155028e1b281370ea9022e15f808b05920af424a408b89320b0429e40618c8a0904314402580c2028c17a8025016601743054057847a098a012c0ad00c206f4045838906d2015c012837f0471009605680b300c206f426980830f6610940124061815a015c17a8060804b182c0b886130b9a00942ef406180c202ce05982f5014502ce05180ad09da02b405e80cb016608ba069c5ef05721782065c1f9014502f605180ad09da028c0768083019604540698459067e02f2069c7f506a219ea065c0a3037602b40eb8139104e10b41c287b908c902b60fb80a3800e1884003805706ae028c11481cf04ea02b40a2873d03961864309860b06e61f0c0af8749025a1c9a056c00700c1028e003861d015a032c0b1800706ae028c34486850cfa168c188887b06f610fc21a8320814702b40bb81bd000e0d5c05140cb828a1e940de8109042606cc0c140a38402001c30c86130c161644245848d019611b4238842d087a0e943dc85410676028c1a340cb8f821b643f9843d0442087c223833b08ba0d1a056c0070c3a02b400386130c3205f429740ad800e182a046c0f904c10186030852e80af023426981bd0f6e015c00384c7015a1df405c40b3848a022a046c229000e09d40594061842e16da02bc08d037a1ed402b405f80c2017a05ec13b0bad02360458275011a004c05e80cd0452032c3a540cd800e073a05ec14502e902361d482750452091400381cf06ae1d343a78751017a0a6c0f1808d0e5d032e14f83150662119205ec6450cb209e431140b3839e0d5c3a540ad896210e410740ab858e13da035c2c50a0d016e174831305620b8c337402985820b243124025861a0a8a011c667058213fa003c0230b1a001c01180250b12016c18783ef0ebd00960118029004a16240bd817900b70dac2c940258b1216042c9836b004900a60038029054e034a014c0290046001c03581be80530784011805b0052008c1c38459087a10b42c480510381016e2c382c30b0500a601180070b0216242c380b310b2160a011c0230c0e016c014805d0046016c18a4029804602ac02d800700520682055c023081e016e13b8023000e016c15385db0b92181c035824100460dc42ad838308b210b4047c34f063d016e0118371000e17a402d85ff024a02ac3dd8083011e0e0c1d385da8157008c2e485e900b617fc1b880070c0e034c2ed82b907e9016e0118617090e12141b8800701620af41c0845f08c20e94213812f020a09e440f830501e60d241738195079d01663f280830295008e02c8007011a008c43681fd0199008e011800700b20dc41c18459085a0a240a840598046001c05681c1004709dc0114051861e02ac3f64023800e008c05e81430053049416c808d071e039c06580dd0f4a00a4028805b00b204ca0a1c007004602f4056c371108622040568382817b001c03580bc815b115c3ab80ad10d102f60dc817706e2050c2e2854d08f611e42de85cf07061fc418781b708b2117c22b844f074a1d5c14b80bd03d5050e011800703720dc4012860d0c1204a61998271015b0b8420a40258fb2012c0564023828604a4011800700ae0a9c24982c30049050e003806b0252001c01182a706e207a41c1830f08b210b405682c305ee170a098c2150b4904a600381310252050c098c1c1037204c42fe85d70b8a17c420b860c82630dc444b8139026202b20dcc007054e) (ReplayFast.packedGroup 6 0x14370400380a6000c1a18001001a00f40ae82750de21b8c002c0e101f100060018035001a011c029803d06aa0d641b3836902c20064384800506860644387801707560eb41e483b70002007c38681a703de006c3e580e500121abc0bb803e80370e4c1c583910116006c00e844c803f09a400f401b800a0d541ac86c303e601e405a809b0e0a040c1fc4001802e0ecc1d183ab007a014c0068003006a058400c870906861c3c0028191008e00bc1aa835906ce0da436881ab008605dc3868009034e1f2c38281ef021e00043614017807a014c006803502c20064023839307160d9c1c88369020e00e41e586af002e006c045809701ca02e200fc02f0082051436480fd01be1b0c040801d855e044200cc035008e02c41e583b3074604e401a804706d200140c881ab02ee006410c855f107a155a00cc3690439000e01a800d008e014c01e800302c204e4002801f06d215741b380208007014c01e800d0032000c1b4855d06ce00741a081df01f2008630e80ff0c1213140b6808501f5007e0c880b107960ecc1d180310359007601a800d008e014c01e8019000606440154003806a011c37586cd003a00e41d983b507460ff403780030dce1bbc00f81fb088209cc378401f868207b435f80b70989007600f86e8803300d4006804700a60084018801900720ecc1d181b08033006c00c801d00761ac2010c15d004100c61b48250804300d4006804700a600f40b0800503220084015c0b1035e0f2a010c3690aba0e4c1c583910042022c00d8219029100861b383690056025c00480e502ee0464357400d801a00c4347805f0d460e2c096869b019207ec352869305f6001c33b400d80621a3c02f869f00a600f434b819100661a8c1b38369001a008435380490d5209ac022825504ae093c35040498d4600f434b803300a6064434f805f00621a3c1b380210d4e1a6c1aa83590d4a023415981a700b5011634d80310d1e017c029803d0d2e0644351807306ce0fcc13e8177080a01141ee86950296077c1a0402184d202cc34980e50d1a096c01080488063017c34f83670d4a0a6c0188659055e008a02fc6a300a60d0c13a86a880b707d41a04053806a1bf434c805b07620f4c1c9838b07220da402f80690dee01b426380750dfe014c18580e5031602a203ac03502ba1bda036c035018a032437f86c101e21b3a034c0350dfa1a6402f8069006a1ab40b586fa80d300d435a86fd0d3200f4372804700d201b401a86fd0d32017c1c5812d0c0200d437b801b00b60eb41e180750d8201e404486ff00f70adc0184075806a031c37f82fb0d9d01b6003803503f61bda034c05f098e00d435a801b00b60eb41e183ab075e00bc03486c100f2022403580350dfd01ae15c803080d300d435a806901020abc01886fe80d300d437b86b502ca1b1c28c807b00ea040409986f9033203dc0b480d702a21c0437981a50e05017e02d83ad076e00d402f86b5017e1bfa02fc03500be1ab419e86fa80bf02c41b38369006a21cc072807d0d9e02dc360405b806a01b437d403d807a0564384403d82b2055401a803d0dee1b7402d82750e1d016e00e8343032a05fc1f6403d82b21a6a01dc0e50d5500d60ad8157006a057c01d84dd00d6034401e810d0142016c066403d80d6114c0ef86d1000a1a6c36e870b00d2061402a803d0e1100ee01a80b100d60d541ac836702be055c0ad869b000a1b74095801d00760eac224805f0e0a100c04e86c3018602bc3858111041e0a2c15c81ce80bf017c0ef83eb04ea066c3874035806a01ac0d4836702be1a6c38580bb011a065c26380e3064902ee1c9838b072202ec05f86c30186022a01ac15f02b61a6c36e801d0d361b44035839307160e44085808b021200d2085c6d100d60e4c04180e7010200d601a86c282130e4c1b3836901020422066c3590e0a1c3408580cc80b7001c02d406b80d6057c13a818e80d7055c0af806b05da0d64003849b00a61c2a035c35506b2067c0c1405386ce0504167827f00a601aa0c7c3570e1d061609583d90875060e0f7800682fb001c41c417b86d220e20bcc333029f10fc237814e82e70094098c1310a9904a6012855281ff00942a785dd02e6177c0b6845f074a077c23e82150bc20d4c3b98345045609c40c9807304d203fc094822282e7001c2ef416d87060db43c5861482530f340944043808608d20b4c04304750546021819c8167010c0594145808610a2094c0430781046e02183e882230444385411980320522088c0310d6d03860ef811a808b0c640ea844a80871224022804301c2116421e848f0656121a070c48d0f16123a06ec5a9042a032e0128550817b00940bb81c081231d5c203839910f61a2200ac015038e0442045c6b70d720e52014c2db019619ba011c02310b2022c15c85db0052022c15c802301a604a42ee408b8052008c2f485eb0252034a014c1e510b2008e0148023045e001c1e3878b0bca0b7c16080e080530bc40458177045e00a416a80bd061e001c0ef815106d61e2c19987e708b2115c115843d012203fc0b48522811702f404587df02a1022e1178007017a00a404582d501ba0b0424b8173093d03762a1850d06d61e2c19982d308ae08ac28e82030121022e16a82190a420b041b78497093e04641c18145059500a604580bd061e10241b5878b0666)) (q (ReplayFast.packedGroup 6 0x2c1b1813a802b001c43080050012035402e816300620c3c1488023088610c420f84710eb600f401681750071004e004803100da003e02e830f000a002406a80ff00de04d442280610075001600382d907120174004800504222074401820f02c60d8c0da81c900620c3c1488023087e1034009801b10c2005400780e6803700a421b8017850e000a00ac121024a029c0da82d9012e03ac0c0801b06060f9c0288029086d004e16c804d026e03ac007c08301fe0a1400a4005800e003c00980050606076a00ac0ed0075004e004805f0061003e00b8013026e003c0348014801f003c09d4013800e0a4410d800900ba004c02b8021003a00c2010c05d048200ea00ec041049620d402c40138012017400981c30426058c018830f004610fc217840d063a00fc26d80fe8027001c01081250026005c10d87ad06ba072405382b50039008e19487e100d5008618380068027005c10d800705b201740908227004e004c0e382130062058c017802100b1004e122801302760076004805100520174018830f003a06d4227846d00861ebc017401d80ba00c4187800900a200a41098163004a00cc02983290f8610fc015888b0045005e1b1821302c6086c0038291002e0a4c147803100ba0164029807100b61f0c21580570159005e0048363000e0a44018821302de005c026875500b2014c039803a802f0b6407480eb024e1f24049807f048e0a52003c00900860074017801700ba00c41998007006a092c25286d7008e10fc430842f081a01542ea881909b600fe09c808303a21e94019400780620ccc02e830f05ca1144022803d10c20104142800702c622744448065007d001e17282110426086c0da81c307360ddc003404588a20a1c1ba804b08da10f422788410a45005e02280d5005e017400b8025006600c4187801d00620b940038377036e0124228833310d20e5c236803d083221843ed8040809300e4125846b00c60a1402488610031005e00b802f008611440184017805e0b9406a806710c2005c01e804b08b61dda033c0d5005e017400e81c305ca01043ed841d083e10c42398031007201ac07a87bf0739007e016801f00ae019a00ec39f003901be0218333005d017e02c805300760c44017809f00be01ba039c0ff00be00ba037c0ff10c2000a036c28501fd01ae01c8333005901a6009813a80cf0a140a3406386ea02aa030c24902cd017e188837301de092c142843f108a208c41a404b807200b404c8030806f00940254021806e0f8a008c0250021001e003802080bb001c3054029800e00a202dc0070121016600386128023001c0084057800e04ba02ac00700c1014e003835680a3001c208404b800e20e2024c0070cd5011e0038662808b001c3004043800e1872020c0070c4500fe0038594807b001c313403b800e173201cc0070c5500d600386288067001c2af4031800e1862017c0070c4100b6003862c8057001c3374023800e168a00fc0070cb900660038658801b082c0d140078032085400685af0c1a181c00381c30f16116422b843d0eae1f043024019804a155c006c16d08c2109c22c8419085a00340188009051a0a0401582dd003204e400f803106c6003409c87990046156a00fc00702da116421e800d006200241b1836106be0d6c017802b061e1f840b1802d003d008e0188363001a05b4004828d006500663f680950286074c04182ad0046006200fc75502a6007a019c78d00060b2c30d4019800617fc171801880631e84006402f806200bc01a800702da070c20580390066173a01cc02f0b9100d601785ca801b00340034031805e05ca006c02f02da03fc018840b004a04c40e185c90b960034019c36b02f100c60b68459085a0bdc1a58030801b03fc01785cf07ae0fc4069800d099100c60b684590482023c0128066805f09dc015c0250056210c1b58867027a05b422c842d022a103c02e830f0ff2012c3f6854d052e0d32015c0250012210c3c581c1027a0df41de829d059500361268007054e048c0fc802f00560b0c4178247001900be123812503f2048c006811c8057048c0fc8113100e091c00482e5001a12ba010c5a10b3e11442ca40038bda000c25c88590bda1794012855101fe17bc10c878b0a421164216843d011e16fc02885e8800702c42f2800301fe05c406e816d08b2212c2df800900b20172001c5e50046032c2f485ed004205b4230842708be0e9422c843d085a02f429085e309020c3c3f68139065a16fc2f5881f060a07c41368195000500862f680070bd205b422c842d04321fb429081390f620ab40168093042a054c23385a88003000402b401f8002028a00ec001010d006e000839480330b4442d82fe802f097c01282770381003603180a48007207c082800301e6046a004c1290bee17e42fd836b000e05b420582150be217d42d583330386053a002c0010181000e0398117060100060008003000a03241c5836701fe002435d871900f601ac0968600801300040018005001a00d402380b107960ecc1d18053007a03240fd838b06d204b400480170322033c0bb817c802f057436d400986ce0da40bf81ab031a064408f86b30dda091c0e88076800b000400181fb01620034029803d000e00d4023817b02ee0f2c1d983a3035601540c8814d0d99000e029803d00061bac000800d02ba) (q (ReplayFast.packedGroup 2 0xbc19987af0f061b5a001c30f00250006002800b0412001c00680db00120e24001886106fe000400a8019050a003a000c2d9065e013c0c48001027d0056001886100ba0c3c002800901aa004e00f83330076092c42280fe8007000c005821b000a002406a8891005d002e004801310c2005c0098015041a) (ReplayFast.packedGroup 1 0xdc0088031000a002c006821b0012036406a805d0002187c0c3804300062184014803b0496)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13185 : (runProg 6 (evenMask 217) (s13185,get4 s13185 0) p13185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h96 h99 h100 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u116 (R u100 (R u99 Z1847 99) 100) 116)
  have u104 := (R u116 (R u100 (R u99 Z1850 99) 100) 116)
  have u68 := (R u116 (R u100 (R u99 Z1854 99) 100) 116)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s13185 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1447,Z3633,(R (R (R Z5636 u32 32) u96 96) u124 124)⟩,⟨(R u65 Z424 65),Z2083,(R (R Z4433 u32 32) u96 96),(R (R (R Z5865 u115 115) u117 117) u127 127)⟩,⟨(R u71 Z736 71),(R (R Z2480 u46 46) u64 64),(R (R Z4896 u115 115) u124 124),Z6522⟩,⟨Z1112,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5432 u32 32) u96 96),Z1112⟩⟩,⟨⟨(R u1 Z42 1),Z1572,Z3756,(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127)⟩,⟨Z525,(R (R Z2161 u46 46) u58 58),(R (R Z4786 u32 32) u96 96),(R Z6006 u68 68)⟩,⟨(R u78 Z788 78),(R (R Z2634 u35 35) u52 52),(R (R Z5238 u32 32) u96 96),(R (R Z6783 u28 28) u68 68)⟩,⟨(R u71 Z1167 71),Z3319,(R (R Z5506 u120 120) u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1729,Z3806,(R Z5769 u115 115)⟩,⟨Z564,Z2252,(R (R (R Z4833 u32 32) u96 96) u115 115),Z6190⟩,⟨(R u84 Z892 84),(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z5283 u124 124),(R Z7591 u28 28)⟩,⟨(R u121 Z1271 121),Z3388,(R (R (R Z5600 u32 32) u96 96) u109 109),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1974 u104 104),Z3863,(R Z5799 u120 120)⟩,⟨(R u78 Z680 78),Z2401,(R Z4872 u117 117),(R Z6382 u104 104)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R u121 Z2961 121),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1352,Z3505,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1485,Z3707,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120)⟩,⟨(R Z462 u14 14),(R u57 Z2097 57),(R (R (R Z4459 u32 32) u96 96) u120 120),(R (R (R Z5871 u117 117) u124 124) u127 127)⟩,⟨(R u71 Z745 71),(R (R Z2505 u104 104) u108 108),(R (R Z5195 u32 32) u96 96),(R (R Z6550 u28 28) u104 104)⟩,⟨(R Z1127 u94 94),(R u126 (R u121 Z3157 121) 126),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1601 u96 96) u127 127),Z3763,(R Z5736 u124 124)⟩,⟨(R Z541 u67 67),(R (R Z2186 u98 98) u108 108),(R Z4794 u115 115),(R Z6026 u68 68)⟩,⟨(R Z809 u96 96),(R (R Z2741 u54 54) u61 61),(R (R (R Z5242 u32 32) u96 96) u115 115),(R Z6961 u28 28)⟩,⟨Z1182,Z3341,(R (R Z5512 u32 32) u96 96),Z1182⟩⟩,⟨⟨(R Z269 u14 14),Z1871,Z3829,(R (R Z5774 u114 114) u115 115)⟩,⟨Z584,Z2261,(R (R (R Z4837 u32 32) u96 96) u127 127),(R Z6254 u28 28)⟩,⟨(R u84 Z904 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5327 u32 32) u96 96),Z7704⟩,⟨(R u121 Z1280 121),Z3422,(R (R (R Z5604 u32 32) u96 96) u117 117),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1986 7),Z3880,(R (R Z5809 u115 115) u124 124)⟩,⟨(R (R u78 Z702 78) u94 94),Z2407,(R Z4876 u109 109),(R Z6418 u98 98)⟩,⟨Z1044,(R u126 (R u121 Z2998 121) 126),(R Z5377 u115 115),Z1044⟩,⟨(R Z1364 u28 28),Z3545,(R (R (R Z5621 u32 32) u96 96) u117 117),(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1497 u94 94),Z3713,(R (R (R (R Z5644 u32 32) u96 96) u115 115) u120 120)⟩,⟨(R u78 Z483 78),(R u121 Z2119 121),(R (R Z4771 u32 32) u96 96),(R Z5962 u68 68)⟩,⟨(R u71 Z751 71),(R u57 Z2518 57),(R (R Z5209 u32 32) u96 96),(R Z6570 u98 98)⟩,⟨(R u7 Z1135 7),(R u126 Z3204 126),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1605 u127 127),Z3780,(R Z5755 u114 114)⟩,⟨Z546,Z2212,(R Z4812 u127 127),Z6114⟩,⟨(R u1 Z828 1),Z2826,(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z7192 u28 28)⟩,⟨(R (R Z1208 u20 20) u32 32),Z3355,(R (R (R Z5516 u32 32) u96 96) u115 115),(R (R Z1208 u20 20) u32 32)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3837,(R (R Z5781 u115 115) u124 124)⟩,⟨(R (R Z597 u68 68) u108 108),(R (R Z2318 u46 46) u61 61),(R Z4863 u115 115),(R Z6310 u28 28)⟩,⟨(R Z940 u20 20),(R u57 Z2946 57),(R (R Z5343 u32 32) u96 96),(R Z7793 u108 108)⟩,⟨(R u30 Z1305 30),Z3471,(R (R Z5608 u32 32) u96 96),(R u30 Z1305 30)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z2018 71),Z3884,(R (R Z5818 u109 109) u115 115)⟩,⟨(R u7 Z710 7),(R (R Z2453 u109 109) u127 127),(R Z4884 u115 115),Z6446⟩,⟨Z1060,(R u57 Z3022 57),Z5383,Z1060⟩,⟨Z1390,Z3550,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 (R u30 Z1518 30) 62),Z3735,(R (R (R (R Z5648 u32 32) u96 96) u117 117) u124 124)⟩,⟨Z503,Z2140,Z4777,(R Z5986 u68 68)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5221 u127 127),(R (R Z6674 u104 104) u108 108)⟩,⟨(R u7 Z1146 7),(R (R Z3233 u61 61) u64 64),(R Z5472 u127 127),(R u7 Z1146 7)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u99 (R u65 Z1700 65) 99),Z3789,(R Z5759 u124 124)⟩,⟨Z553,Z2245,(R (R Z4829 u32 32) u96 96),(R Z6132 u28 28)⟩,⟨Z864,Z2839,(R Z5274 u120 120),(R Z7413 u28 28)⟩,⟨(R u57 Z1248 57),Z3375,(R (R (R Z5520 u32 32) u96 96) u127 127),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1931,Z3859,(R (R Z5786 u120 120) u124 124)⟩,⟨(R u78 Z628 78),(R u126 (R u78 Z2390 78) 126),(R Z4867 u127 127),Z6338⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u121 Z2953 121),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1337 u94 94),Z3498,(R (R (R Z5612 u32 32) u96 96) u115 115),(R Z1337 u94 94)⟩⟩,⟨⟨(R u1 Z389 1),Z2044,(R (R Z4425 u32 32) u96 96),(R (R Z5852 u124 124) u127 127)⟩,⟨(R u7 Z720 7),Z2463,(R (R Z4889 u114 114) u115 115),Z6498⟩,⟨Z1077,(R u57 Z3032 57),(R (R Z5410 u115 115) u124 124),Z1077⟩,⟨Z1423,Z3610,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u30 Z1448 30),Z3689,(R (R (R Z5637 u32 32) u96 96) u127 127)⟩,⟨Z440,(R u57 Z2086 57),(R (R (R Z4449 u32 32) u96 96) u115 115),(R (R (R Z5866 u115 115) u120 120) u124 124)⟩,⟨(R u71 Z739 71),Z2490,(R (R Z4897 u115 115) u127 127),Z6530⟩,⟨(R Z1123 u94 94),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5433 u32 32) u96 96),(R Z1123 u94 94)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1574 u32 32),Z3759,(R Z5715 u124 124)⟩,⟨Z526,(R (R Z2162 u46 46) u58 58),Z4790,(R (R Z6010 u68 68) u104 104)⟩,⟨(R u78 Z795 78),(R Z2635 u52 52),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z6808 u28 28) u68 68)⟩,⟨(R u71 Z1169 71),Z3326,(R (R Z5508 u124 124) u127 127),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1734 u36 36),Z3808,(R Z5771 u120 120)⟩,⟨Z573,Z2254,(R (R (R Z4834 u32 32) u96 96) u117 117),(R Z6194 u28 28)⟩,⟨Z895,Z2888,(R Z5284 u127 127),(R (R Z7592 u28 28) u104 104)⟩,⟨(R u121 Z1274 121),Z3413,(R (R Z5601 u32 32) u96 96),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1975 u98 98),Z3866,(R Z5800 u124 124)⟩,⟨(R u78 Z683 78),Z2402,(R Z4873 u120 120),Z6398⟩,⟨Z1023,(R u121 Z2963 121),Z5373,Z1023⟩,⟨Z1355,Z3517,(R (R Z5618 u32 32) u96 96),Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1487,Z3708,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124)⟩,⟨(R u78 Z472 78),(R u57 Z2099 57),(R (R (R Z4461 u32 32) u96 96) u124 124),(R (R (R Z5872 u120 120) u124 124) u127 127)⟩,⟨(R u71 Z746 71),(R (R Z2506 u104 104) u108 108),Z5198,(R (R Z6554 u28 28) u108 108)⟩,⟨(R Z1128 u94 94),(R u126 Z3200 126),(R (R (R Z5438 u32 32) u96 96) u115 115),(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1602 u96 96) u127 127),Z3775,(R (R Z5750 u120 120) u124 124)⟩,⟨(R Z543 u67 67),(R Z2187 u98 98),(R Z4797 u124 124),Z6046⟩,⟨(R u1 Z814 1),(R (R Z2743 u54 54) u61 61),(R (R (R Z5243 u32 32) u96 96) u117 117),(R Z7097 u28 28)⟩,⟨(R (R Z1203 u20 20) u32 32),Z3351,(R (R (R Z5513 u32 32) u96 96) u109 109),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u78 Z287 78),Z1879,Z3830,(R (R Z5776 u114 114) u120 120)⟩,⟨(R (R Z594 u68 68) u108 108),(R Z2264 u36 36),Z4859,(R Z6262 u98 98)⟩,⟨Z907,(R u57 Z2939 57),(R Z5338 u124 124),(R Z7740 u28 28)⟩,⟨Z1288,Z3428,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1288⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1987 7),Z3881,(R (R Z5814 u120 120) u124 124)⟩,⟨(R (R u78 Z703 78) u94 94),Z2413,(R (R Z4877 u109 109) u114 114),(R Z6430 u104 104)⟩,⟨Z1046,(R u57 Z3019 57),(R Z5379 u120 120),Z1046⟩,⟨(R Z1365 u28 28),Z3546,(R (R (R Z5622 u32 32) u96 96) u120 120),(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1498 u94 94),Z3716,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124)⟩,⟨(R u78 Z484 78),(R u121 Z2123 121),Z4774,(R Z5970 u68 68)⟩,⟨Z758,(R u57 Z2521 57),Z5213,(R (R Z6610 u98 98) u104 104)⟩,⟨(R u7 Z1137 7),(R u126 Z3205 126),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u1 Z1666 1),Z3782,(R Z5756 u115 115)⟩,⟨Z547,(R u99 Z2233 99),(R (R Z4813 u32 32) u96 96),Z6118⟩,⟨(R u65 Z843 65),Z2827,Z5268,(R Z7217 u28 28)⟩,⟨(R u84 Z1209 84),Z3357,(R (R (R Z5517 u32 32) u96 96) u117 117),(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3840,(R (R Z5782 u115 115) u127 127)⟩,⟨(R (R Z598 u68 68) u108 108),(R (R Z2320 u46 46) u61 61),(R Z4864 u117 117),(R Z6318 u98 98)⟩,⟨(R u84 Z945 84),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u84 Z945 84)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3472,(R (R (R Z5609 u32 32) u96 96) u109 109),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R u99 (R u71 Z2021 71) 99),Z3885,(R (R Z5821 u109 109) u124 124)⟩,⟨(R u7 Z714 7),Z2454,(R Z4886 u120 120),Z6450⟩,⟨(R (R Z1072 u69 69) u117 117),(R u57 Z3029 57),(R Z5388 u124 124),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1391,Z3551,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1553,Z3737,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127)⟩,⟨Z514,Z2151,(R Z4780 u117 117),(R (R Z5990 u28 28) u68 68)⟩,⟨(R Z780 u14 14),(R (R Z2584 u52 52) u58 58),(R (R Z5222 u32 32) u96 96),(R Z6678 u104 104)⟩,⟨(R u7 Z1148 7),(R (R Z3234 u61 61) u64 64),(R Z5479 u124 124),(R u7 Z1148 7)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u99 (R u65 Z1701 65) 99),Z3801,(R Z5760 u127 127)⟩,⟨Z555,Z2246,(R (R (R Z4830 u32 32) u96 96) u109 109),(R Z6150 u104 104)⟩,⟨Z882,Z2840,(R Z5276 u127 127),(R (R Z7449 u28 28) u108 108)⟩,⟨(R u121 Z1265 121),Z3380,Z5544,(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1937,Z3860,(R (R Z5787 u120 120) u127 127)⟩,⟨(R u78 Z631 78),(R u126 Z2391 126),(R Z4868 u109 109),Z6350⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u121 Z2956 121),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1339 u94 94),Z3500,(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1339 u94 94)⟩⟩,⟨⟨(R u1 Z392 1),(R Z2052 u36 36),(R (R Z4427 u32 32) u96 96),(R (R (R Z5856 u114 114) u115 115) u127 127)⟩,⟨(R u7 Z722 7),Z2472,(R (R Z4891 u114 114) u120 120),(R Z6502 u98 98)⟩,⟨(R u30 Z1078 30),(R u57 Z3033 57),(R (R Z5415 u120 120) u124 124),(R u30 Z1078 30)⟩,⟨(R u84 Z1428 84),Z3611,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u84 Z1428 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1458,Z3691,(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115)⟩,⟨Z456,(R u57 Z2089 57),(R (R (R Z4453 u32 32) u96 96) u117 117),(R (R (R Z5868 u115 115) u124 124) u127 127)⟩,⟨(R u71 Z740 71),(R (R Z2501 u104 104) u108 108),(R (R Z4901 u120 120) u124 124),(R Z6534 u28 28)⟩,⟨(R Z1124 u94 94),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5434 u32 32) u96 96),(R Z1124 u94 94)⟩⟩,⟨⟨(R u1 Z45 1),Z1590,Z3760,Z5718⟩,⟨Z529,(R (R Z2183 u98 98) u108 108),Z4792,(R (R Z6014 u68 68) u108 108)⟩,⟨(R u78 Z797 78),Z2735,(R (R Z5240 u32 32) u96 96),(R (R (R Z6844 u28 28) u68 68) u108 108)⟩,⟨(R u71 Z1171 71),Z3335,(R (R Z5510 u32 32) u96 96),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u100 (R u99 Z1793 99) 100),Z3823,(R Z5772 u124 124)⟩,⟨Z575,Z2255,(R (R (R Z4835 u32 32) u96 96) u120 120),(R Z6202 u98 98)⟩,⟨(R u84 Z901 84),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5296 u124 124),(R (R Z7593 u28 28) u108 108)⟩,⟨(R u121 Z1276 121),Z3415,(R (R (R Z5602 u32 32) u96 96) u114 114),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1976 u98 98) u104 104),Z3868,(R Z5801 u127 127)⟩,⟨(R u78 Z689 78),Z2404,(R Z4874 u124 124),Z6406⟩,⟨Z1032,(R u121 Z2964 121),Z5375,Z1032⟩,⟨Z1358,Z3519,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1495 u94 94),Z3710,(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127)⟩,⟨(R u78 Z478 78),(R u121 Z2112 121),(R (R (R Z4463 u32 32) u96 96) u124 124),(R Z5954 u68 68)⟩,⟨(R u71 Z748 71),(R u57 Z2509 57),Z5199,(R Z6558 u28 28)⟩,⟨Z1129,(R u126 Z3201 126),(R (R (R Z5439 u32 32) u96 96) u117 117),Z1129⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z1603 u96 96) u127 127),Z3776,(R (R Z5752 u124 124) u127 127)⟩,⟨(R Z544 u67 67),(R (R Z2188 u98 98) u108 108),(R (R Z4800 u32 32) u96 96),Z6058⟩,⟨(R u1 Z817 1),(R (R Z2744 u54 54) u61 61),(R (R (R Z5244 u32 32) u96 96) u120 120),(R (R Z7133 u28 28) u108 108)⟩,⟨(R Z1205 u20 20),Z3352,(R (R Z5514 u32 32) u96 96),(R Z1205 u20 20)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1919 u69 69) u109 109),Z3833,(R (R Z5778 u114 114) u127 127)⟩,⟨(R Z595 u108 108),(R Z2266 u36 36),Z4861,Z6298⟩,⟨(R Z915 u114 114),(R u57 Z2940 57),(R (R Z5341 u32 32) u96 96),(R Z7775 u98 98)⟩,⟨(R u30 Z1293 30),Z3441,(R (R (R Z5606 u32 32) u96 96) u124 124),(R u30 Z1293 30)⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1997 7),Z3882,(R (R Z5815 u120 120) u127 127)⟩,⟨(R (R u78 Z704 78) u94 94),Z2432,(R (R Z4882 u109 109) u127 127),(R Z6434 u108 108)⟩,⟨Z1051,(R u57 Z3020 57),(R Z5380 u124 124),Z1051⟩,⟨Z1373,Z3547,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1373⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u62 (R u30 Z1507 30) 62),Z3729,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127)⟩,⟨(R u78 Z485 78),(R Z2131 u109 109),Z4775,(R Z5974 u68 68)⟩,⟨Z765,(R u57 Z2524 57),(R Z5214 u109 109),(R Z6618 u98 98)⟩,⟨(R u7 Z1139 7),(R u126 (R Z3210 u94 94) 126),(R Z5462 u124 124),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1680 u35 35),Z3784,(R Z5757 u117 117)⟩,⟨Z548,(R Z2238 u108 108),(R (R Z4827 u32 32) u96 96),Z6126⟩,⟨(R u65 Z849 65),Z2830,Z5270,(R (R Z7253 u28 28) u108 108)⟩,⟨Z1235,Z3359,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1235⟩⟩,⟨⟨(R u7 Z314 7),Z1924,Z3854,(R (R Z5783 u117 117) u120 120)⟩,⟨Z599,(R u126 Z2386 126),(R Z4865 u120 120),(R Z6330 u104 104)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u121 Z2949 121),(R (R Z5345 u32 32) u96 96),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1328,Z3475,(R (R Z5610 u32 32) u96 96),Z1328⟩⟩,⟨⟨(R u71 Z362 71),(R u99 (R u71 Z2022 71) 99),(R (R Z4317 u32 32) u96 96),(R (R (R Z5837 u109 109) u124 124) u127 127)⟩,⟨(R u7 Z716 7),Z2459,(R Z4887 u124 124),(R Z6462 u98 98)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u57 Z3030 57),(R Z5401 u124 124),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1393,Z3564,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1566,Z3738,(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124)⟩,⟨Z515,(R (R Z2157 u46 46) u58 58),(R Z4782 u124 124),(R Z5994 u68 68)⟩,⟨(R Z783 u32 32),(R (R Z2585 u54 54) u58 58),Z5226,(R Z6690 u108 108)⟩,⟨(R u7 Z1149 7),(R (R Z3235 u61 61) u64 64),(R (R Z5495 u114 114) u117 117),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R u65 Z1703 65),Z3803,(R Z5761 u109 109)⟩,⟨Z557,Z2248,(R (R Z4831 u32 32) u96 96),Z6178⟩,⟨(R Z885 u20 20),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z5278,Z7538⟩,⟨(R u121 Z1268 121),Z3382,(R (R Z5598 u32 32) u96 96),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1971 u98 98) u104 104),Z3861,(R (R Z5788 u124 124) u127 127)⟩,⟨(R (R Z651 u69 69) u109 109),(R u126 (R u78 Z2393 78) 126),Z4869,(R Z6362 u28 28)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u121 Z2957 121),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1340 u94 94),Z3501,(R (R (R Z5614 u32 32) u96 96) u120 120),(R Z1340 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2053 u36 36),(R (R Z4429 u32 32) u96 96),(R (R (R Z5862 u114 114) u124 124) u127 127)⟩,⟨(R u7 Z723 7),(R (R Z2475 u46 46) u64 64),(R (R Z4892 u114 114) u124 124),(R Z6514 u104 104)⟩,⟨(R u30 Z1081 30),(R u57 Z3034 57),(R (R Z5417 u124 124) u127 127),(R u30 Z1081 30)⟩,⟨(R u84 Z1434 84),Z3613,(R (R (R Z5632 u32 32) u96 96) u114 114),(R u84 Z1434 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1461,Z3696,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u117 117)⟩,⟨(R Z461 u14 14),(R u57 Z2095 57),(R (R (R Z4455 u32 32) u96 96) u117 117),(R (R (R Z5869 u117 117) u120 120) u124 124)⟩,⟨(R u71 Z742 71),(R (R Z2502 u104 104) u108 108),(R (R Z4903 u124 124) u127 127),(R (R Z6538 u28 28) u98 98)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5436 u32 32) u96 96),(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z66 65),Z1591,Z3762,(R Z5723 u124 124)⟩,⟨(R Z540 u67 67),(R Z2185 u108 108),(R Z4793 u114 114),(R Z6018 u68 68)⟩,⟨(R u78 Z799 78),(R (R Z2740 u54 54) u61 61),(R (R (R Z5241 u32 32) u96 96) u114 114),(R Z6855 u68 68)⟩,⟨(R u71 Z1175 71),Z3337,(R (R Z5511 u32 32) u96 96),(R u71 Z1175 71)⟩⟩,⟨⟨(R Z268 u14 14),(R u100 (R u99 Z1796 99) 100),Z3827,(R Z5773 u127 127)⟩,⟨Z578,Z2258,(R (R (R Z4836 u32 32) u96 96) u124 124),Z6250⟩,⟨(R u84 Z902 84),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5314 u32 32) u96 96),(R Z7594 u28 28)⟩,⟨(R u121 Z1279 121),Z3417,(R (R (R Z5603 u32 32) u96 96) u115 115),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z338 7),(R u7 Z1981 7),Z3875,(R (R Z5806 u114 114) u127 127)⟩,⟨(R (R u78 Z701 78) u94 94),Z2406,(R Z4875 u127 127),Z6414⟩,⟨Z1038,(R u126 (R u121 Z2997 121) 126),(R Z5376 u114 114),Z1038⟩,⟨Z1361,Z3522,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1361⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1496 u94 94),Z3712,(R (R (R (R Z5643 u32 32) u96 96) u115 115) u117 117)⟩,⟨(R u78 Z479 78),(R u121 Z2117 121),(R (R (R Z4467 u32 32) u96 96) u127 127),(R Z5958 u68 68)⟩,⟨(R u71 Z749 71),(R u57 Z2512 57),(R Z5207 u127 127),(R Z6566 u28 28)⟩,⟨(R u7 Z1132 7),(R u126 Z3202 126),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1604 u96 96) u127 127),Z3778,Z5754⟩,⟨(R Z545 u67 67),Z2189,(R Z4810 u120 120),(R Z6062 u28 28)⟩,⟨(R u1 Z823 1),(R u126 Z2818 126),(R (R (R Z5245 u32 32) u96 96) u124 124),Z7144⟩,⟨(R (R Z1207 u20 20) u32 32),Z3353,(R (R (R Z5515 u32 32) u96 96) u114 114),(R (R Z1207 u20 20) u32 32)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1920 u69 69) u117 117),Z3835,(R (R Z5780 u115 115) u120 120)⟩,⟨(R (R Z596 u68 68) u108 108),(R (R Z2316 u46 46) u61 61),(R Z4862 u114 114),Z6306⟩,⟨(R Z938 u20 20),(R u57 Z2945 57),(R (R Z5342 u32 32) u96 96),(R Z7790 u104 104)⟩,⟨Z1296,Z3469,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1296⟩⟩,⟨⟨(R u7 Z342 7),(R u99 (R u71 Z2016 71) 99),Z3883,(R (R Z5816 u124 124) u127 127)⟩,⟨(R u7 Z707 7),(R Z2449 u109 109),(R Z4883 u114 114),Z6438⟩,⟨Z1054,(R u57 Z3021 57),(R Z5381 u127 127),Z1054⟩,⟨Z1389,Z3548,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1389⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R u30 Z1509 30) 62),Z3733,(R (R (R (R Z5647 u32 32) u96 96) u117 117) u120 120)⟩,⟨Z490,Z2138,(R Z4776 u109 109),(R Z5978 u68 68)⟩,⟨Z776,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5219 u120 120),(R Z6626 u98 98)⟩,⟨(R u7 Z1143 7),(R (R Z3232 u61 61) u64 64),(R Z5468 u115 115),(R u7 Z1143 7)⟩⟩,⟨⟨(R Z163 u36 36),(R u99 (R u65 Z1698 65) 99),Z3787,(R Z5758 u120 120)⟩,⟨Z551,Z2243,(R (R Z4828 u32 32) u96 96),(R Z6130 u28 28)⟩,⟨Z859,Z2836,(R Z5273 u117 117),(R Z7322 u28 28)⟩,⟨(R u57 Z1239 57),Z3373,(R (R (R Z5519 u32 32) u96 96) u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z317 7),Z1925,Z3858,(R (R Z5785 u117 117) u127 127)⟩,⟨(R Z620 u14 14),(R u126 Z2388 126),(R Z4866 u124 124),(R Z6334 u108 108)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u121 Z2952 121),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1336 u94 94),Z3489,(R (R (R Z5611 u32 32) u96 96) u114 114),(R Z1336 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z2023 71),(R (R Z4319 u32 32) u96 96),(R (R Z5850 u120 120) u124 124)⟩,⟨(R u7 Z719 7),Z2461,(R Z4888 u127 127),(R Z6494 u28 28)⟩,⟨Z1076,(R u57 Z3031 57),(R (R Z5406 u114 114) u124 124),Z1076⟩,⟨(R u84 Z1422 84),Z3572,(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),(R u84 Z1422 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1571,Z3739,(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127)⟩,⟨Z517,(R (R Z2159 u46 46) u58 58),(R Z4783 u127 127),(R (R Z5998 u68 68) u98 98)⟩,⟨(R u78 Z785 78),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5237 u32 32) u96 96),(R (R Z6754 u28 28) u68 68)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z5504 u117 117) u124 124),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u65 Z1704 65),Z3805,(R Z5768 u114 114)⟩,⟨Z561,Z2249,(R (R (R Z4832 u32 32) u96 96) u114 114),Z6182⟩,⟨(R u84 Z891 84),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5282 u120 120),(R (R Z7589 u28 28) u98 98)⟩,⟨(R u121 Z1270 121),Z3385,(R (R Z5599 u32 32) u96 96),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1972 u98 98) u104 104),Z3862,(R (R Z5794 u109 109) u124 124)⟩,⟨(R u78 Z679 78),(R u126 (R u78 Z2394 78) 126),(R Z4871 u115 115),(R Z6370 u98 98)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u121 Z2959 121),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1341,Z3503,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1341⟩⟩,⟨⟨(R u65 Z422 65),(R Z2055 u36 36),(R (R Z4431 u32 32) u96 96),(R (R (R Z5864 u115 115) u117 117) u124 124)⟩,⟨(R u7 Z725 7),(R (R Z2477 u46 46) u64 64),(R (R Z4893 u114 114) u127 127),(R Z6518 u108 108)⟩,⟨(R u30 Z1087 30),(R u121 Z3060 121),(R (R Z5418 u32 32) u96 96),(R u30 Z1087 30)⟩,⟨(R (R Z1443 u96 96) u124 124),Z3629,(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R Z1443 u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13185 ok13185)
