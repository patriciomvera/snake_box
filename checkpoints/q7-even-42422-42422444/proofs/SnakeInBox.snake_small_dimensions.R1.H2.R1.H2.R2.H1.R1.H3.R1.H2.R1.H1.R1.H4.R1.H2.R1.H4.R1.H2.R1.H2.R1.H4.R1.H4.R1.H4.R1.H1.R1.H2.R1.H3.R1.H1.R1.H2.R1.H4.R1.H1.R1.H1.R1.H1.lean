import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s34558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 8855446047466539712540) (lf 12148056227) (lf 12148056227)) (node (lf 15772278987) (lf 9150593983432754987092) (lf 15772278987) (lf 15772278987)) (node (lf 1630363545429098538) (lf 7453250307880231714852) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 123157382692916) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 1103463281961631756) (lf 51132995625029) (lf 51132995625029)) (lf 1974385)) (node (node (lf 10182836931262867980292) (lf 1144013269854748683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995749) (lf 1035944469373550646) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711885013) (lf 76972793364488) (lf 16711885013) (lf 16711885013)) (lf 8121147497)) (node (node (lf 88521223348365) (lf 1144040758250029158) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 131955623329876) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8781541968785162420236) (lf 1859683) (lf 1859683)) (lf 3260687))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1053936877918666796) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 9372062998708729348180) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177963) (lf 8781650069469870669862) (lf 16175177963) (lf 16175177963))) (node (node (lf 385031) (lf 3408255) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 8634031088580233429044) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1103486372377247766) (lf 52232775721031) (lf 52232775721031)) (lf 140753663525040)) (node (node (lf 117110136283269) (lf 15033491552) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 1117018059967332406) (lf 8120623157) (lf 8120623157)) (node (lf 6510321693) (lf 5903624713299868942348) (lf 6510321693) (lf 6510321693)) (lf 2007229)) (node (node (lf 4228112407) (lf 810733698457960476) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 126459138850916) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 8781505944386189901844) (lf 1876069) (lf 1876069)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 1441956) (lf 8486421102795223040044) (lf 1441956) (lf 1441956)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 8781532989073698357310) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187857) (lf 918820090991050763) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150611980239078457396) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 1103512761998884906) (lf 122609976631447) (lf 122609976631447)) (lf 1859795)) (node (node (lf 118757994446996) (lf 1008918473160097803) (lf 118757994446996) (lf 118757994446996)) (node (lf 855787295844221082) (lf 8265096210403906191418) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 8781325796003048243212) (lf 140202833862871) (lf 140202833862871)) (lf 1153061708850118878)) (node (node (lf 1297054836638056464) (lf 1080949679992520732) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687883331) (lf 8265096220299510841420) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 6494001596149522546714) (lf 61029942616135) (lf 61029942616135)) (lf 3162411))) (node (node (node (lf 145136138895364) (lf 3162479) (lf 145136138895364) (lf 145136138895364)) (node (lf 1053937981860438178) (lf 9150620983040286703660) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5839167571) (lf 9372026978707803340900) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1071975465952673872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 1080958476085461003) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 15435874358) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 111058526797898) (lf 66526963769429) (lf 66526963769429)) (lf 8121147479)) (node (node (lf 12550660251) (lf 1080981567373705302) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 9150666026733141884986) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018337) (lf 7305676342096147333132) (lf 53332690018337) (lf 53332690018337)) (lf 3293443)) (node (node (lf 11476967587) (lf 139648446742556) (lf 11476967587) (lf 11476967587)) (node (lf 14497136836) (lf 8634103159368411021388) (lf 14497136836) (lf 14497136836)) (node (lf 1108016365720846534) (lf 8191246166121964421146) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3522869)))) (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 9150611967044938924060) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 8855464092651374805076) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245323) (lf 8781505953182282924068) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907479523460) (lf 3506553) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125901) (lf 131953475846196) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 134699570495500) (lf 51132995510293) (lf 51132995510293)) (lf 62129454063665)) (node (node (lf 99516339626131) (lf 126452897726518) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574692) (lf 1144030862041055286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040025) (lf 999883785980035080) (lf 2040025) (lf 2040025)) (lf 141303956299993)) (node (node (lf 846764701413228692) (lf 1144042956669141003) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 125358687682646) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 1071933684510752780) (lf 7181459523) (lf 7181459523)) (lf 3162391))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 116559775957036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062962225558880396) (lf 8855446079352376918102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 7969849217236121141290) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8265105214304626065460) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 765696606900404250) (lf 52232641372183) (lf 52232641372183)) (lf 974899)) (node (node (lf 10256777031044682629126) (lf 15436144742) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 1117024657037197366) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 69826438225983)) (node (node (lf 10805829783) (lf 7896017197248293535772) (lf 10805829783) (lf 10805829783)) (node (lf 14295867589) (lf 139653278580836) (lf 14295867589) (lf 14295867589)) (node (lf 57731139018789) (lf 8191102048734865047574) (lf 57731139018789) (lf 57731139018789)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324303) (lf 972881979022901310) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731785) (lf 1053928083772227612) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 9371999930721760002100) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 134701986414640) (lf 135804653068439) (lf 135804653068439)) (lf 2007157)) (node (node (lf 14496825492) (lf 1117004865827602443) (lf 14496825492) (lf 14496825492)) (node (lf 12685107381) (lf 9150539925943575281722) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 7453178237092054122508) (lf 14967038159) (lf 14967038159)) (lf 1148553160883421374)) (node (node (lf 123705863954589) (lf 8633913981795782049820) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511622) (lf 8855392030659290234956) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 56631493189671) (lf 6494019610548032061466) (lf 56631493189671) (lf 56631493189671)) (lf 3375405))) (node (node (node (lf 352267) (lf 3342703) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 12080037940) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994831) (lf 1071978764487688286) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013707411) (lf 12080021511) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 17046683702) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 134705073340496) (lf 14564384981) (lf 14564384981)) (lf 8523800631)) (node (node (lf 18143888236565) (lf 1080987064931844192) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 123158993305676) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332287299617) (lf 8191120057635816423436) (lf 53332287299617) (lf 53332287299617)) (lf 3178761)) (node (node (lf 12013854883) (lf 8633995046589074866204) (lf 12013854883) (lf 12013854883)) (node (lf 1769670) (lf 9150639015030982262860) (lf 1769670) (lf 1769670)) (node (lf 1108016365720617126) (lf 8781650062872800903194) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 9150666010240467468316) (lf 12148056197) (lf 12148056197)) (node (lf 51132727140421) (lf 8855473099850629562452) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407411962027) (lf 8191210143922015158310) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915460010125) (lf 8265060178308352278580) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400518164) (lf 1103478675661520916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1657386792259289136)) (node (node (lf 12147990677) (lf 1080966172666970123) (lf 12147990677) (lf 12147990677)) (node (lf 1098981675319459988) (lf 1080981565829988406) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14161633435) (lf 93463857414152) (lf 14161633435) (lf 14161633435)) (lf 136905708437720)) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 136353804124246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 999876090070286348) (lf 15369789635) (lf 15369789635)) (lf 3293463))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 126455380754476) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 9150611998930776129622) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 8191264189316566958122) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 117656804573195) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 8412724202890844700724) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215052822) (lf 1103500666699710496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13651122103079349665842)) (node (node (lf 14429642899) (lf 16107233392) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559979) (lf 117660227125306) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393488019486) (lf 7453151215494289850380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 1720444884026638398)) (node (node (lf 12819095707) (lf 10469425180) (lf 12819095707) (lf 12819095707)) (node (lf 14295801989) (lf 139653412798566) (lf 14295801989) (lf 14295801989)) (node (lf 13134604255219358924836) (lf 855766399552307222) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3195173))) (node (node (node (lf 319495) (lf 3228009) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 9371900847131911159852) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412365) (lf 9371999954911015813216) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332299202606) (lf 1071961172301643838) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1053944574500094006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 1071961172771455038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958517)) (node (node (lf 87421711769747) (lf 1026937272333533268) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058205) (lf 8634085135074296856634) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 7453223273088327909388) (lf 17114587295) (lf 17114587295)) (lf 17249018097)) (node (node (lf 123705863938193) (lf 116558702215196) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503777987) (lf 9150548943038434689100) (lf 15503777987) (lf 15503777987)) (node (lf 108203214755541699262988326) (lf 7969759136447480545306) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178801))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1026919677798301748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 9372063010803357253738) (lf 1761491) (lf 1761491)) (lf 140203773452495)) (node (node (lf 14161207443) (lf 963869285364187188) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1026932871938015286) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 1103503968992739416) (lf 16711885015) (lf 16711885015)) (lf 17114800375)) (node (node (lf 10478164982626875818004) (lf 1053967664244621323) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139650795946142) (lf 131955086458956) (lf 139650795946142) (lf 139650795946142)) (node (lf 12986944727638820388896) (lf 792710507210866700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293449)) (node (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 8486466160781729382484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 792721502327144480) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249052440094493458444) (lf 9150639019429028773972) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1071986469458690218) (lf 891803992664358950) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 7896161325630509187124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098995421161226388) (lf 134700107169812) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153054011731837104)) (node (node (lf 14295670933) (lf 14228185172) (lf 14295670933) (lf 14295670933)) (node (lf 4228309031) (lf 1035951066443415606) (lf 4228309031) (lf 4228309031)) (node (lf 14094516378) (lf 999907975236206600) (lf 14094516378) (lf 14094516378)) (lf 2105589)) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565911115702338) (lf 128657893703776) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15504007331) (lf 7453250299084138692628) (lf 15504007331) (lf 15504007331)) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 11812520100) (lf 139649520484396) (lf 11812520100) (lf 11812520100)) (node (lf 6375989323) (lf 9150666042126304673878) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 999895880608383024) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 774704900767711243) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 9371954894725486215220) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 1103512761596231716) (lf 122610110881943) (lf 122610110881943)) (lf 2007219)) (node (node (lf 14563860629) (lf 16643981323) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276699) (lf 128655343566906) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321431) (lf 666609717644263436) (lf 15101321431) (lf 15101321431)) (lf 141304358756543)) (node (node (lf 14966841503) (lf 1008892084880850972) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 136355548954736) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 6272613645666841002010) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 8486529189186280128556) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396644407632502292496) (lf 9150621013826612281444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090831) (lf 999907975907491910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 96767761850508) (lf 1008900880973791243) (lf 96767761850508) (lf 96767761850508)) (node (lf 16174686383) (lf 14227767350) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 108859503542342) (lf 1777753) (lf 1777753)) (lf 2007221)) (node (node (lf 10537361555) (lf 1080980466318344203) (lf 10537361555) (lf 10537361555)) (node (lf 34638576148527) (lf 9150620990736868098106) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 7453232280287582666764) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 2617548835) (lf 126454307012636) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 8855446073854818779212) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 7305766421785276301338) (lf 135805726941383) (lf 135805726941383)) (lf 3326257))) (node (node (node (lf 112709673787525) (lf 3473779) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510409228) (lf 9150422829054728552500) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728659) (lf 16442327048) (lf 1728659) (lf 1728659)) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 1080962875676033076) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1144026463994478646) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 134706147213416) (lf 136904298930389) (lf 136904298930389)) (lf 17114783959)) (node (node (lf 88521223397517) (lf 1144039658738401380) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 123159530176596) (lf 5033730115) (lf 5033730115)) (node (lf 123709958062240) (lf 8781505939988143390732) (lf 123709958062240) (lf 123709958062240)) (lf 3326221)) (node (node (lf 55528894275589) (lf 8634040082585348653084) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758980291) (lf 8412724220483030745172) (lf 13758980291) (lf 13758980291)) (node (lf 1621361844068098148) (lf 8191210140623480274976) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 9150593952646429409308) (lf 15369281699) (lf 15369281699)) (node (lf 15772246211) (lf 9371954912317672259668) (lf 15772246211) (lf 15772246211)) (node (lf 1630363545428901930) (lf 765702103586127908) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479093893) (lf 3424633) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 125356405981236) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1103478675124649996) (lf 46734814781461) (lf 46734814781461)) (lf 62129856913489)) (node (node (lf 10537312403) (lf 442375) (lf 10537312403) (lf 10537312403)) (node (lf 103915996995733) (lf 1053958868151468086) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950553) (lf 891795194289242120) (lf 16711950553) (lf 16711950553)) (lf 8121147481)) (node (node (lf 103914654638221) (lf 1080992562489983082) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 136353669906516) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 909804097522712588) (lf 6913040483) (lf 6913040483)) (lf 3293455))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 1116987273641377836) (lf 56628540203047) (lf 56628540203047)) (node (lf 129756131049668) (lf 8412724221582542372950) (lf 129756131049668) (lf 129756131049668)) (node (lf 15906726117) (lf 792726999885283370) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 8855392017465150701620) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 82471224475670) (lf 52232775720983) (lf 52232775720983)) (lf 974965)) (node (node (lf 7822230220957683957892) (lf 15033171979) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 1144039658134208566) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (lf 1941693)) (node (node (lf 6375596055) (lf 98966515908636) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 128658162139236) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264581) (lf 8781650059574266019860) (lf 57731139264581) (lf 57731139264581)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8633995055385167888428) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9371972933313251541088) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 7453376422963449479230) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 1008892087498440732) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 9371972909123995729972) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 1103490772168654896) (lf 118211661586583) (lf 118211661586583)) (lf 1859763)) (node (node (lf 118757994446996) (lf 1026932871938015243) (lf 118757994446996) (lf 118757994446996)) (node (lf 855787295844155546) (lf 8412670162993851039802) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025162911) (lf 6125012663782550487052) (lf 123710025162911) (lf 123710025162911)) (lf 1153061708850118846)) (node (node (lf 10625756950164884652048) (lf 102265050841116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664488512300269574) (lf 8412670172889455689804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616103) (lf 7010510430214329516058) (lf 61029942616103) (lf 61029942616103)) (lf 3195179))) (node (node (node (lf 145136608681990) (lf 3260783) (lf 145136608681990) (lf 145136608681990)) (node (lf 1053944579064430763) (lf 9150638997438796218412) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5704933443) (lf 9372063007504822370404) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735759) (lf 122052770775120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422740499) (lf 1116987273641295879) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 15704342582) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622509781) (lf 134703731048522) (lf 123709622509781) (lf 123709622509781)) (lf 8121147447)) (node (node (lf 12550627475) (lf 1080981565829988363) (lf 12550627475) (lf 12550627475)) (node (lf 96114251522628260181950494) (lf 9372062984415078187066) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 7453250294686092181516) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 12013838499) (lf 7822338307344378200092) (lf 12013838499) (lf 12013838499)) (node (lf 14497136836) (lf 9150611993433217990732) (lf 14497136836) (lf 14497136836)) (node (lf 1108016365720846502) (lf 909811792493494298) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 9371972895929856196636) (lf 12148121765) (lf 12148121765)) (node (lf 51132727140427) (lf 9150611997831264501844) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407546245291) (lf 765703203097755686) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915728511141) (lf 136351522422836) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 1103464382010146836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1657386792662138960)) (node (node (lf 117108525670547) (lf 12483354682) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319574676) (lf 1008923970718318646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967005387) (lf 765702099425329160) (lf 14967005387) (lf 14967005387)) (lf 1153058410315284696)) (node (node (lf 846764701413228684) (lf 1144046255808168048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 126458199326806) (lf 15235342531) (lf 15235342531)) (node (lf 7181459491) (lf 8191327223218675843084) (lf 7181459491) (lf 7181459491)) (lf 3211543))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 117659287601196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756131000460) (lf 9150593984532266614870) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175177933) (lf 8191210146121038413866) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187975) (lf 85770966892555) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 8412679166894570913844) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 84670247731226) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 811091)) (node (node (lf 10256777044238822162438) (lf 15435874315) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 1144046255204073526) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 7010429357724455305228) (lf 69825498701911) (lf 69825498701911)) (lf 1720444884563640414)) (node (node (lf 12819112095) (lf 8412526031313100505116) (lf 12819112095) (lf 12819112095)) (node (lf 15369609413) (lf 128658296356966) (lf 15369609413) (lf 15369609413)) (node (lf 13134604255219359170628) (lf 747680008495218710) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8486457131592242069548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 9371981940512506298464) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 999903577189777470) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288473609) (lf 1053928081825431563) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 1103512762401538096) (lf 135804116066455) (lf 135804116066455)) (lf 991349)) (node (node (lf 1269787) (lf 1144026463994478603) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9371900854828492554298) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 8781343810401557757964) (lf 17114587351) (lf 17114587351)) (lf 17249067257)) (node (node (lf 15100813471) (lf 8855274910680699322396) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 9150539935839179931724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 7305676349792728727578) (lf 61029808136231) (lf 61029808136231)) (lf 3457325))) (node (node (node (lf 614411) (lf 3375473) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 918833285130797108) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 9372026979807314968678) (lf 1745107) (lf 1745107)) (lf 131407411994799)) (node (node (lf 14161191059) (lf 12080701492) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 954875276826345526) (lf 3959873587) (lf 3959873587)) (node (lf 15101272279) (lf 16442523728) (lf 15101272279) (lf 15101272279)) (lf 7986798679)) (node (node (lf 18143888236557) (lf 1080987063388209163) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 125358016593996) (lf 139650796044462) (lf 139650796044462)) (node (lf 12986944728738600517712) (lf 765688909446594572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 1769668) (lf 9150666036628746534988) (lf 1769668) (lf 1769668)) (node (lf 9076870067985174806694) (lf 7010528447911373914144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 98967589650476) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 855775195645329446) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139275) (lf 3416479) (lf 139275) (lf 139275)) (node (lf 130303739076749) (lf 8412634130898297126964) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098997070630109380) (lf 1103486372243030036) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 132507192107185)) (node (node (lf 14295474325) (lf 1144016568389681163) (lf 14295474325) (lf 14295474325)) (node (lf 4228309043) (lf 1117010363385823286) (lf 4228309043) (lf 4228309043)) (node (lf 14899888330) (lf 972881979022753800) (lf 14899888330) (lf 14899888330)) (lf 140754200461528)) (node (node (lf 2214846491) (lf 7527046286976412385308) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 139652339056726) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 8781650055176219508748) (lf 15369789603) (lf 15369789603)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 128654404042796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 9371972927815693402198) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 909820590197129258) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 123154362793995) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8486511179185817124916) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 1103503965234642976) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023669)) (node (node (lf 14429708439) (lf 16107044875) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 123157785346106) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357932668928030) (lf 666609716033650700) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 141304358953199)) (node (node (lf 14966579355) (lf 918820090991263772) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 131957099724906) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 891795194960723990) (lf 125909316706469) (lf 125909316706469)) (lf 3227941))) (node (node (node (lf 581639) (lf 3309929) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 8634040091381441675308) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843434573) (lf 9150666047623862812768) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361574202983892762670) (lf 909835981749305414) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 11543085067) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660497424) (lf 1080966172666970166) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076770979996205891734) (lf 1103512763341062206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2040053)) (node (node (lf 102815008792731) (lf 1053958870097805396) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 9371954898024021098554) (lf 12684992669) (lf 12684992669)) (node (lf 140202699579599) (lf 738667311682322444) (lf 140202699579599) (lf 140202699579599)) (lf 17249018081)) (node (node (lf 15100813457) (lf 117658213859356) (lf 15100813457) (lf 15100813457)) (node (lf 14430101703) (lf 8412724216084984234060) (lf 14430101703) (lf 14430101703)) (node (lf 131407143526599) (lf 8191120065332397817882) (lf 131407143526599) (lf 131407143526599)) (lf 3211569))) (node (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 1116991671687888948) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 9372063014101892137072) (lf 14430134467) (lf 14430134467)) (lf 140203773452463)) (node (node (lf 12013756563) (lf 1008905281637974068) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1035940071326974006) (lf 12550824099) (lf 12550824099)) (node (lf 1777879) (lf 134704670769240) (lf 1777879) (lf 1777879)) (lf 16712130791)) (node (node (lf 10478164980977407000588) (lf 1080989262411497479) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019321196232862) (lf 136353133035596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025179297) (lf 7231979437793722482700) (lf 123710025179297) (lf 123710025179297)) (lf 3326217)) (node (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 8634040113371674230868) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642341) (lf 8781442900588476366880) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 11543167020) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249052438445024641036) (lf 9371999948313946046548) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1071986469458493610) (lf 91266445082662) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253963) (lf 3539325) (lf 253963) (lf 253963)) (node (lf 8707709976289488486540) (lf 8265096207105371308084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070629994644) (lf 1103503964429336596) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 132507124990128)) (node (node (lf 99516339626117) (lf 14227767307) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 1035953265466703926) (lf 4228309015) (lf 4228309015)) (node (lf 122059885199514) (lf 999917870841004040) (lf 122059885199514) (lf 122059885199514)) (lf 2105581)) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 131956428636256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772442819) (lf 855765298430066708) (lf 15772442819) (lf 15772442819)) (lf 3277083))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 11812520100) (lf 7822338316140471222316) (lf 11812520100) (lf 11812520100)) (node (lf 7449731147) (lf 9372062999808240975958) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 972874283515314224) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695903) (lf 85770967105564) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8486529193584326639668) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415303) (lf 134701315325990) (lf 135804250415303) (lf 135804250415303)) (lf 2023651)) (node (node (lf 14563942551) (lf 17046757502) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 131953878499386) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 8781316788803793485836) (lf 15101321423) (lf 15101321423)) (lf 140204310388959)) (node (node (lf 1318945) (lf 1026906483658768412) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 139654083887216) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 7453205266386399789082) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260711))) (node (node (node (lf 1188959098322862084) (lf 3457387) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167055019) (lf 8634103141776224976940) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716465226540220432) (lf 9371981942711529554020) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090799) (lf 8781650087062056714310) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 1026915279751708683) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 14362001462) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 134703462613062) (lf 53332287348821) (lf 53332287348821)) (lf 2023543)) (node (node (lf 12550643867) (lf 1117009264881107028) (lf 12550643867) (lf 12550643867)) (node (lf 34638576148511) (lf 9371981919621785370682) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051153) (lf 8191102043237306908684) (lf 53332690051153) (lf 53332690051153)) (lf 3187075)) (node (node (lf 2885984291) (lf 128653330300956) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 9150593979034708475980) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 855768596964950042) (lf 135805726941351) (lf 135805726941351)) (lf 3375413))) (node (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 134705073340424) (lf 1744981) (lf 1744981)) (lf 9372026984762365821102)) (node (node (lf 46731190509587) (lf 1080962874132037643) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187605) (lf 963886874261880886) (lf 3557187605) (lf 3557187605)) (node (lf 15101272277) (lf 666609712007053320) (lf 15101272277) (lf 15101272277)) (lf 16577781975)) (node (node (lf 86322065875085) (lf 1144039658134208523) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 125358553464916) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909216) (lf 7453367388276404027404) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162383)) (node (node (lf 10773132750418740527108) (lf 8412724189696705167388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206375243971) (lf 8486511196778003169364) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 87967910199328) (lf 1925227) (lf 1925227)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 8634103132980131954716) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053955576194228418) (lf 8486529211176512684116) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630361895557480490) (lf 792723701350400036) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 126455917625396) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076869) (lf 76973666336780) (lf 51133264076869) (lf 51133264076869)) (lf 62129856913457)) (node (node (lf 12147925139) (lf 1105974) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080980466318344246) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843417) (lf 999881586956746760) (lf 1843417) (lf 1843417)) (lf 8121032793)) (node (node (lf 103914386137229) (lf 1080992560946429963) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 139652204838996) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 8781559983183671934988) (lf 7181475939) (lf 7181475939)) (lf 3326223))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 102266124582956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713499443340) (lf 8486511197877514797142) (lf 112713499443340) (lf 112713499443340)) (node (lf 15906726093) (lf 7231979454286396899370) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 9150539922645040398388) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 1103503964563554326) (lf 48934106488855) (lf 48934106488855)) (lf 974947)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 1117019159478976566) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 6124985642184786214924) (lf 6241820701) (lf 6241820701)) (lf 140753864851644)) (node (node (lf 6375858207) (lf 7527082315773431414812) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139264549) (lf 693636811356061718) (lf 57731139264549) (lf 57731139264549)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 9371864818334892130348) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 8634112177562782056544) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 8781541996272953114686) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 1026906486007955484) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8634112153373526245428) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 1103492971191943216) (lf 135804653068487) (lf 135804653068487)) (lf 1728691)) (node (node (lf 14496743572) (lf 1053954470104891403) (lf 14496743572) (lf 14496743572)) (node (lf 846779546229620890) (lf 8634031091878768312378) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202833862863) (lf 6272586616372495335436) (lf 140202833862863) (lf 140202833862863)) (lf 1153061708849987774)) (node (node (lf 1297089471455674384) (lf 8264979100320919928860) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736546106338197510) (lf 8486457149184428113996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427989127239) (lf 747682205907861530) (lf 65427989127239) (lf 65427989127239)) (lf 3244331))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 1053944578930204834) (lf 9150666019036560490540) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933395) (lf 9150639029324633423974) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 1071978764487606352) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 1144008871808172039) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 16107044918) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 134703731245130) (lf 14564384981) (lf 14564384981)) (lf 8523800679)) (node (node (lf 837756402579759250) (lf 1026943867054456843) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551866543) (lf 116561923440716) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800657) (lf 765688907835981836) (lf 53332555800657) (lf 53332555800657)) (lf 3482023)) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 1622212) (lf 9371972922318135263308) (lf 1622212) (lf 1622212)) (node (lf 1071983720075411622) (lf 8191264180520473935898) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 8634112140179386712092) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 9371972926716181774420) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900137643) (lf 7305766428382346068006) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 1103469879568367636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792662138928)) (node (node (lf 117110136283283) (lf 12482723851) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 1026938369496236086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967005339) (lf 91266444738568) (lf 14967005339) (lf 14967005339)) (lf 140754200477940)) (node (node (lf 846763051944411276) (lf 1144046255204073483) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 128657222615126) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 972854492306014220) (lf 15504023779) (lf 15504023779)) (lf 3227927))) (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 123156845821996) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 8634103164865969160278) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 8781505956480817807402) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 98965106622475) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8634040095779488186420) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 87968782614560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 15704580202) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 1144050653250650166) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701855) (lf 7231790286609372577804) (lf 69825498701855) (lf 69825498701855)) (lf 1720444884563640382)) (node (node (lf 14966595743) (lf 8633886960198017777692) (lf 14966595743) (lf 14966595743)) (node (lf 13758931077) (lf 131956831289446) (lf 13758931077) (lf 13758931077)) (node (lf 13134604255219359170596) (lf 7453340372176197894166) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3326241))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 8855392013067104190508) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 8855491120846208843872) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567834702) (lf 8191327250706466537534) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5435957257) (lf 1080949681536499740) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688749) (lf 9372062981116543303732) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 104461457031230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 958565)) (node (node (lf 10404098780955983101962) (lf 963886877550231636) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685107357) (lf 9150548933142830039098) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 6272613637970259607564) (lf 14967038111) (lf 14967038111)) (lf 17249067249)) (node (node (lf 10805813393) (lf 9371783744745506291740) (lf 10805813393) (lf 10805813393)) (node (lf 13893165251) (lf 9371900864724097204300) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118798918) (lf 7453250302382673575962) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506477))) (node (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 963869282075590708) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 9372063008604333998182) (lf 14295916739) (lf 14295916739)) (lf 140203773485263)) (node (node (lf 10403111059) (lf 12080021515) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 963882476215304246) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 130849736343632) (lf 136904298930391) (lf 136904298930391)) (lf 7986798647)) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044446) (lf 126457528238156) (lf 139650796044446) (lf 139650796044446)) (node (lf 12986944728738600517664) (lf 8781415867995595816972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227913)) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9372062994310682837068) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 7453250305681208459296) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3539277) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 7822230229749414133804) (lf 15369281669) (lf 15369281669)) (node (lf 51132458639373) (lf 9371981933915436531796) (lf 51132458639373) (lf 51132458639373)) (node (lf 129207851638955) (lf 8781505954281794551846) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 3441021) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 8633995059783214399540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098997070630109332) (lf 1103490770289606676) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141303419363505)) (node (node (lf 12147925125) (lf 13691314252) (lf 12147925125) (lf 12147925125)) (node (lf 3691405351) (lf 1144031961552699446) (lf 3691405351) (lf 3691405351)) (node (lf 14899888282) (lf 1071961172301299720) (lf 14899888282) (lf 14899888282)) (lf 958557)) (node (node (lf 2214846487) (lf 7822194192156302082076) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 125359358771296) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772475619) (lf 675621313334919188) (lf 15772475619) (lf 15772475619)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 131952938975276) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 9150621006130030886998) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 8781505959779352690736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433735) (lf 125353386082315) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 8634085131775761973300) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 134700912672800) (lf 119311441748167) (lf 119311441748167)) (lf 2007267)) (node (node (lf 963857191810515078) (lf 16643981319) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 125356808634426) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658228184424395685918) (lf 7969660049559096819724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358887647)) (node (node (lf 12819095703) (lf 954848888547098652) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 136355146301546) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 909809593470238742) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 9150548925446248644652) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 9372026976508780085344) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090855) (lf 8191264204709729747014) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 918828887084204043) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1116994970222805046) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061472918) (lf 134703328591940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007269)) (node (node (lf 10671595675) (lf 1053958868151468043) (lf 10671595675) (lf 10671595675)) (node (lf 851282596235411612) (lf 9150611983537613340730) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 140202699579551) (lf 6272640659568023879692) (lf 140202699579551) (lf 140202699579551)) (lf 17248952545)) (node (node (lf 1008894837821505680) (lf 123155772080156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 8486511192379956658252) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526567) (lf 765696606027989018) (lf 131407143526567) (lf 131407143526567)) (lf 3244337))) (node (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 102266661453876) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134419) (lf 134700106678280) (lf 14430134419) (lf 14430134419)) (lf 9372026984762366017742)) (node (node (lf 14161240211) (lf 1026919680147488820) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1053954470104891446) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 134705073422430) (lf 16711885015) (lf 16711885015)) (lf 16712130775)) (node (node (lf 10478164982626875768844) (lf 1080989263955099748) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 139651667968076) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 7305766414088694906892) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 55528894275619) (lf 8855392004271011168284) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 8855401042256591503444) (lf 13893214411) (lf 13893214411)) (node (lf 1621357445551800420) (lf 855771895499833376) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 954857684640120876) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249052440094493409292) (lf 9150666041026793046100) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1062978719843958954) (lf 8191327237512327004198) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385035) (lf 3359103) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 8412670159695316156468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 134700107366420) (lf 1761367) (lf 1761367)) (lf 1153054011731837104)) (node (node (lf 117108525670533) (lf 14362402902) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 1053967664244621366) (lf 3691307031) (lf 3691307031)) (node (lf 6510321749) (lf 5534689831825006821388) (lf 6510321749) (lf 6510321749)) (lf 2105533)) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 136354475212896) (lf 13758931139) (lf 13758931139)) (node (lf 15772442787) (lf 7969849205141493235732) (lf 15772442787) (lf 15772442787)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 1360036) (lf 8265060173910305767468) (lf 1360036) (lf 1360036)) (node (lf 6375989319) (lf 8634103170363527299168) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 8781623053369664536624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8634103146174271488052) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 855777395541000234) (lf 119311441649815) (lf 119311441649815)) (lf 2023635)) (node (node (lf 14563942549) (lf 17046683659) (lf 14563942549) (lf 14563942549)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114603743) (lf 6272568601973985820684) (lf 17114603743) (lf 17114603743)) (lf 140204310388927)) (node (node (lf 53328528793629) (lf 1035913683047727132) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172895966150788) (lf 139654620758136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 7453223280784909303834) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309863))) (node (node (node (lf 1188959098322862084) (lf 3506539) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022243) (lf 9150611975841031946284) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771728) (lf 9150639028225121796196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735783) (lf 999910174259544138) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 1035922479140667399) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 15033172022) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 134703462809670) (lf 66526426882133) (lf 66526426882133)) (lf 8523817079)) (node (node (lf 102815008776339) (lf 1144030862645379156) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705591) (lf 9150639005135377612858) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051105) (lf 7010528436916257636364) (lf 53332690051105) (lf 53332690051105)) (lf 3227907)) (node (node (lf 2886000675) (lf 131951865233436) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 9371954907919625748556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 8781505947684724785178) (lf 131407143297191) (lf 131407143297191)) (lf 3391797))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511147) (lf 116560312827956) (lf 103915728511147) (lf 103915728511147)) (node (lf 51133264076883) (lf 16442523656) (lf 51133264076883) (lf 51133264076883)) (lf 9372026984762097385646)) (node (node (lf 46731190509573) (lf 1116991672695062580) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557072917) (lf 1008922871206674486) (lf 3557072917) (lf 3557072917)) (node (lf 16711885013) (lf 765688905285599240) (lf 16711885013) (lf 16711885013)) (lf 1144050661371723990)) (node (node (lf 103914386186389) (lf 1053968765702455398) (lf 103914386186389) (lf 103914386186389)) (node (lf 6644359235) (lf 126458065109076) (lf 6644359235) (lf 6644359235)) (node (lf 140752589668512) (lf 882782499758440460) (lf 140752589668512) (lf 140752589668512)) (lf 3211535)) (node (node (lf 10773348923200854310916) (lf 8486511165991677591580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772262603) (lf 8634085149367948017748) (lf 15772262603) (lf 15772262603)) (node (lf 61030076604459) (lf 1071944679627030560) (lf 61030076604459) (lf 61030076604459)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 8855464061865049227292) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8634103163766457532500) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 7231979450987862016036) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 128654940913716) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076821) (lf 134699570298892) (lf 51133264076821) (lf 51133264076821)) (lf 62129856716849)) (node (node (lf 14295408787) (lf 442379) (lf 14295408787) (lf 14295408787)) (node (lf 103915996881045) (lf 1117009263874179126) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950553) (lf 765696601867108360) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 720662262378037388) (lf 1144042957273284714) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 123159664394326) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 999876089399083020) (lf 7181492323) (lf 7181492323)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 112161729380396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129756131049612) (lf 8634085150467459645526) (lf 129756131049612) (lf 129756131049612)) (node (lf 15906726061) (lf 7305766430581369323562) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 9371900851529957670964) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 134700241584150) (lf 47834326425623) (lf 47834326425623)) (lf 974931)) (node (node (lf 10256632915856606773254) (lf 15301640203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1144040757645852726) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 10805829787) (lf 7822230220953321111580) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 136354743648356) (lf 125908377182403) (lf 125908377182403)) (node (lf 55531981545509) (lf 7453232285785140805654) (lf 55531981545509) (lf 55531981545509)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8265096202707324796972) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 8855473106447699329120) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 8781560010671462629438) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957261) (lf 1026906483658555403) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 9150639001836842729524) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 134701986218032) (lf 122609976533143) (lf 122609976533143)) (lf 1108019663920054450)) (node (node (lf 14496825494) (lf 1080976068271767563) (lf 14496825494) (lf 14496825494)) (node (lf 855786745484361882) (lf 8855392020763685584954) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862815) (lf 7305604284502109274124) (lf 140202833862815) (lf 140202833862815)) (lf 1153061708313116862)) (node (node (lf 10805829789) (lf 8412553052910864777244) (lf 10805829789) (lf 10805829789)) (node (lf 12027736550504384708614) (lf 8634031101774372962380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273252903) (lf 8191102050933888303130) (lf 57731273252903) (lf 57731273252903)) (lf 3309867))) (node (node (node (lf 221195) (lf 3309935) (lf 221195) (lf 221195)) (node (lf 1053944579064422562) (lf 9372062976718496792620) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839151123) (lf 9371999958209550696550) (lf 5839151123) (lf 5839151123)) (node (lf 140203773485287) (lf 1071975465952804952) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10403094675) (lf 98965106638900) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 16643981366) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043093) (lf 122053643190352) (lf 136903762043093) (lf 136903762043093)) (lf 8523800663)) (node (node (lf 1286173) (lf 1053965465221333003) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 117661435084876) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332555735073) (lf 7969759128750899150860) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 11476983971) (lf 8412634117704157593628) (lf 11476983971) (lf 11476983971)) (node (lf 14497136836) (lf 9150621000632472748108) (lf 14497136836) (lf 14497136836)) (node (lf 1108012517094375590) (lf 8191327230915257237530) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3440973) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 9150638988642703196188) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 8634112170965712289876) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 7453340380972290916390) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577741) (lf 7822338320538517733428) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726246480931749908) (lf 1103473178103300116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1657386792661942320)) (node (node (lf 10537312389) (lf 1053944574500093963) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 1035945568885194806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966939803) (lf 909820588183601160) (lf 14966939803) (lf 14966939803)) (lf 1153058410315284696)) (node (node (lf 846764701413179532) (lf 774704901438930972) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235375299) (lf 131955757547606) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 8781623033578455236620) (lf 15772459235) (lf 15772459235)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 125355869110316) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 8855464093750886432854) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 909820588586516522) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 116557292929035) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 9150548929844295155764) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 134700912476192) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 679987)) (node (node (lf 10671546515) (lf 15704342539) (lf 10671546515) (lf 10671546515)) (node (lf 11584834533905444192282) (lf 116560715481146) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364418591) (lf 7305577262904345001996) (lf 69825364418591) (lf 69825364418591)) (lf 1720444884563509310)) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 15369674949) (lf 136354877866086) (lf 15369674949) (lf 15369674949)) (node (lf 13134604253569890156580) (lf 8191210135125922136086) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178789))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 9150539918246993887276) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071978770998051014) (lf 9150639026026098540640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 110620845065368920025317422) (lf 8781623061066245931070) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 1116978478555529244) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842879504) (lf 12482723894) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8191327264458147414166) (lf 1103503967247908926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 958549)) (node (node (lf 10404224882845061103626) (lf 1008922873824018516) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685058221) (lf 8486511182484352008250) (lf 12685058221) (lf 12685058221)) (node (lf 17114587343) (lf 6272631652368769122316) (lf 17114587343) (lf 17114587343)) (lf 17249067233)) (node (node (lf 15100813469) (lf 112160655638556) (lf 15100813469) (lf 15100813469)) (node (lf 14430036163) (lf 8265105227498765598796) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 765696604417376282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861))) (node (node (node (lf 42333143932933) (lf 3457393) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 1008905279020384308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 9150666053121420951658) (lf 14295916691) (lf 14295916691)) (lf 140203773485231)) (node (node (lf 12013723795) (lf 954862086109429812) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1008918473160097846) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 134706147213392) (lf 15101272279) (lf 15101272279)) (lf 7986667575)) (node (node (lf 51129237020685) (lf 1144037459110920203) (lf 51129237020685) (lf 51129237020685)) (node (lf 1144019321196232862) (lf 128656551526476) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12986944728738600452128) (lf 7453277316283856453644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260681)) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 8412679184486756958292) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500755045) (lf 792721500716531744) (lf 66527500755045) (lf 66527500755045)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 8633886968994110799916) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249052440094493458500) (lf 8855491114249139077204) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1071986469458690250) (lf 8191246172719034187814) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385041) (lf 3473789) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 9150503893848021368884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 81371712847892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753663541484)) (node (node (lf 14295408773) (lf 13690830859) (lf 14295408773) (lf 14295408773)) (node (lf 3691405335) (lf 1026943867054456886) (lf 3691405335) (lf 3691405335)) (node (lf 14899822746) (lf 108857020432392) (lf 14899822746) (lf 14899822746)) (lf 25502318684)) (node (node (lf 4228128799) (lf 7895981168451274506268) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 126458870415456) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 7010528441314304147476) (lf 15504007363) (lf 15504007363)) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 11812520100) (lf 136350985551916) (lf 11812520100) (lf 11812520100)) (node (lf 5302214727) (lf 9150639020528540401750) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 972874282441506864) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 128651921014795) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 9150593965840568942644) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 134701181108260) (lf 122610110881991) (lf 122610110881991)) (lf 2007251)) (node (node (lf 10805764245) (lf 16644104312) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276715) (lf 126456320278586) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382309134366) (lf 8191020978444014092300) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 141304358887615)) (node (node (lf 14966579351) (lf 963856087936057372) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 139653681234026) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 8191327228716233981974) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 9371954890327439704108) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843418129) (lf 9372063005305799114848) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 8191327255104513048646) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 13690830902) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 1071964471306338372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007253)) (node (node (lf 102814874558611) (lf 1080980467862077524) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9371972912422530613306) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 7010510422517748121612) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1157564758855909600)) (node (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 8634085144969901506636) (lf 15503909063) (lf 15503909063)) (node (lf 127008828350631) (lf 8781415875692177211418) (lf 127008828350631) (lf 127008828350631)) (lf 3309873))) (node (node (node (lf 95117487743109) (lf 3424627) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351104630041640972) (lf 8264979113515059462196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728707) (lf 134701985955848) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710)) (node (node (lf 7748434236364146507923) (lf 1053941277911760948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1117004865827602486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272277) (lf 1071978764957499486) (lf 15101272277) (lf 15101272277)) (lf 17114783975)) (node (node (lf 88521223397525) (lf 1080989262411497483) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 117661971955796) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668568) (lf 855760900383555596) (lf 140752589668568) (lf 140752589668568)) (lf 3195149)) (node (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 9150548947436481200212) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098150) (lf 7969849211738563002400) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1026915279751790636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 9372026969911710318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071985919098699946) (lf 999890383721447462) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647179) (lf 3383707) (lf 647179) (lf 647179)) (node (lf 8707709976289488437388) (lf 8486457135990288580660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587207) (lf 1103512760522489876) (lf 48934106587207) (lf 48934106587207)) (lf 140753663541424)) (node (node (lf 117110136348821) (lf 14362001419) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 1080989262411497526) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321741) (lf 5682263784414951669772) (lf 6510321741) (lf 6510321741)) (lf 2007277)) (node (node (lf 6375596059) (lf 9371720694350722990108) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 139653010145376) (lf 14295802051) (lf 14295802051)) (node (lf 8634112179769926238370) (lf 855765300040679444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1441958) (lf 8412634126500250615852) (lf 1441958) (lf 1441958)) (node (lf 7449731143) (lf 8855464099248444571744) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 999895881279586352) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837191354318982) (lf 10469212171) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 8855464075059188760628) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631495) (lf 134701583761450) (lf 122609976631495) (lf 122609976631495)) (lf 2023603)) (node (node (lf 10738647188) (lf 1008918473160097799) (lf 10738647188) (lf 10738647188)) (node (lf 855787295844221098) (lf 139650460008506) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321375) (lf 675616915288408076) (lf 15101321375) (lf 15101321375)) (lf 140203773386943)) (node (node (lf 53328528777233) (lf 1053928081825644572) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 7896161338824648720460) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6272640667264605274138) (lf 1892455) (lf 1892455)) (lf 3326247))) (node (node (node (lf 1188959098322862084) (lf 3539307) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199746654370) (lf 9371972904725949218860) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728595) (lf 9150666049822886068324) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 118754235842640) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812111379) (lf 1053936877918584843) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 15301640246) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 1071965570817966150) (lf 66526963769431) (lf 66526963769431)) (lf 8121147495)) (node (node (lf 10671579283) (lf 1008923973335646294) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705567) (lf 9371999934020294885434) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 7231889365801174908940) (lf 53332690018385) (lf 53332690018385)) (lf 3252619)) (node (node (lf 11208532131) (lf 136349911810076) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 8486529206778466173004) (lf 14564253893) (lf 14564253893)) (node (lf 135805189808295) (lf 891797393983979546) (lf 135805189808295) (lf 135805189808295)) (lf 3424565))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 666609718516678668) (lf 48933972369477) (lf 48933972369477)) (lf 9372022478413690945710)) (node (node (lf 46732801187861) (lf 1144013270459334708) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 1026937269984591926) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777877) (lf 909804095508938760) (lf 1777877) (lf 1777877)) (lf 2039929)) (node (node (lf 103914386186381) (lf 1080990363466727526) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 128657088397396) (lf 13356277955) (lf 13356277955)) (node (lf 140752589619360) (lf 8191246158425383026700) (lf 140752589619360) (lf 140752589619360)) (lf 3244303)) (node (node (lf 11611185315) (lf 8634085118581622439964) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 8855446078252865290324) (lf 13893198019) (lf 13893198019)) (node (lf 1630363545429098570) (lf 1071944679627227168) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p34558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223e447871690f7225c38b4879912a1c5a358c87b0d6121ce43c86b08ec321cc35840178ec2005a3aec75d002d1d663ac80169de701447794f0b81c2013c7854ed586923b5275cc6d31d711c4e36987129d2f1b4c74b45b78daa16da186c6d906190c3e36c830e9ceb015c73a423380ae08ca24ac6d7092904d602a81348b6b1b542da45bd8daa16f22dcc6d50b7116ee36a85ba89371b5c24d44978dae125a249c6d70925126636b849886171b6418543118db20c42184c6d906111c36369870c8e231b4c3884edd8de63b72752c6d91d4939b602b8e6c9f371d3c39247a98ad21ea27ccc59b00591f2e43887ca8fa718cc14b470b89e21bd438547c38fa61f0a031c0cb00c50f7602c83dc9f2f155c7cac4710a313e4e32b8f918e9a1d1a3dec31d0f79369e18c831b1b4d20263f888088f2b222c3ca4f8f81ba049a7c6c02907793e2e0d480be9f1304cc2694f8787ae134a7c2c2c30cfd3e0e22485ea8ef701443bd478181a23bc2054c78101513e06282857e8eeb1dd403a4f7f889602fa7bec04d1e1d3dee343845a9ef31fe43b44f778a0a15da7bac37b1ea9016e026805b000a0892789cf1301513bce1558ef29ee71fec402c88d10093dc615b80be8ef70c64115405f809a02a43bd888b0ed2017c0028ef69e330b7c05f47fd8086022a29bc7290a6d1dfe0548f1902510176054877b0efe222c43e87690ffa017400383c29edf015c15c80be8f53018c3d481c49ed306740338f689edb156422e4f6b863e1ef27b4c0e11ecf0c7c7984f65806201d27b1c76d0f893d8606584370ebd3c7e217804d1e3d3d7e02683c49ebb0b0c1334f5b809a001c02e47858f0a02a27acc04301113d5e02681289eab17f41f9475f809a1d7a7a9c77b01513d4602680629def3bdc1134875912621d43584f4f8eda1f527a6ceed00c53c6e026805c9e07158c22e47bd809a3c6c41a87bd044a00440028f029e3701343b887911e353c4e78982288fdf21943f747c7906a1f1a7a5c2bd0cfd1fde43e87f690071fc440147758eea02a23bec77d01513d2615e8696849301a41244f47853e0a7415b82669e8b22843f2c8930fc91de640d87f10ef13d0e2b48b989e2f03541468f169e83079c15f82669e7f1f1c00b88350ec13cf638b8881112622423b3c7671049220e44288828f071e0c0544f3b905e20fc453481f9126207a79cc6e70a561cba79bc2eb06ba0caa44ec89f113a3b7a775c0ad1dd53cd6350867a9e0b092c0548f050f851f0644587c09e6707742e5822a8f7321f43dc47a98f521db643e876c9e63013c0548f1902591f8e44f87e29e5f02ec1b94f2d8f861f4c1684777911a1dda777ceef05a13a0e35887171d0621ca795cf210e5d3ca63658edf1e431c5c741889c9dfb1ac477e88409e2f01040444f139e2e1ee23dac0511e411dd63bd888b0ee91d8e021808c8eb71ed43de875b0ec61da44008f129e4f1dfc054475f81521dec3bf875b0ebe1da43fe8f139e26017a792c0a9078a1dfc791c87d0ff93c860ee82269e3f0dec1e24f1d81c23c5278dc05b0006049a3e9c88d0fa53c5678a80a88f1b21f43c64f198f1a3c5e43e877e9e2b1e0475381268faf1d8c3eb4f13800e0f123c4c88b0f113c46027803501923c3e02d8eed81523bb43b4479b90ca1e6a786c1b106dd3bfe77f87b49e17066c0934f0991161ed23cbc88d0f2d3c1e14f81e104cd1fe644587f89e0b22343be478f8f1e21943dd4f03824e016c780c7891dff222c3b44787911a1e1a77ec89f10e53bee3b187bc9df3228442bc89310ad070606781c09def1ef405487630f053bd616082629de707741124ef1859e3bbe05487d11ddb222c3bd4eeb807e0222774c0ad015e0dca437c68d0ecb1d944374ee78dba1cb4739ce730e0d0db6224857686d70db405c836a9dcb1d3432e87429dc71b5c1d48492911307a40f586c68ecf1d9c4444ee1872610aa76fc6dd0e5d1f7644987dc9daf1c5c2b78ed711213b7636987510e153b6e0f2802c9db31ba43974ed7912620e274ec6d708d213a408984948fbf1c5c74e87de9dab1b5c1768119061521de43b86b09da71e84410c88510413b4637887429d9f1b4c379870c9d9b1b4c3854ecb89562074414c89f10513b261a0834305e60982763c8850fbd3b1603e81d103153b0e0f782c304c13b06160825e9d7f0afc1304ebd8c4a0ff4211486b8e561a2c44e889f10d53aee36a84929d731d2c3864eb783c607841a24eb586820d140f08eb385820982758c1e10502097a757c4c7097e03da389c7530e253ab616887b511161f42755c34b06893aa63ff8ea790ca1e3a752c34905da0c22751c0b700593a8636685b11d3f1c5c4228e9d910a22520f2c1e303ca1b1a74dc6970d420af474cc44d017d3a5e37987109063222c4184e95815602cc0ea4e93946e0d2c59e4e918da61c4a387c6d30de21c3a747c0b903a93a3606b82e289ab0af433e44cf89aa1af42674e8b8db2084c2de4e89843a08240164e878c661adc742c3530e493a0e44f888e8c17182c740c2c304c539fe0f3825e9cfb2204421c893108539ee1398e798e2e1f2c43888969cef1adc31987249ceb17747364e7390fe39c644f889c98531af435b87530a0e1c3a5facbf517fe13746144bf589be13845fa4e6f88da11bc0164e6d83ce0afc1194e6b8a3e105a383c6cb0e0d) (ReplayFast.packedGroup 6 0x4102872c5850b5d438e3468765110d438641088589fff3ffc1e150df80b2133a86ec0d31a65436e2188fff07913cb62fe8f2ca1b3177411950d785760da286ac83d1129434e16080bea1a3189430c50cf81ba038468f477f809e1dfa866c0490059432e0ed826f049143263a78740a18f15041b550c5816202bc39f867aa18701fc14d47c385460b3c3e18248a1830a8c0ed826b049542fe21f85c1078942f634382d2a17706bc0768134a17306c419d90b785820da285ac33b1d8142ce30090b186ae090c19f428f851e42be06a808ca15b0aec1b947138a0e1c4a855c5830b5942a623084db0919429623090a4a14f15b441e88a69f733ee434650a589b63ce424688211145428e088830aa1431d44386509f88e2145284ec0e702c9426e31d872c8f3f1e7c41c509989261b042da509788d63b8a84ac85b20a1424e1608370a12311ac24944e789ce41f2847c50320f942363108724a11716ac844c84510b1421e3a88724a10b18a4350508390f61d943485081904a225283fc6f51d9941f62358494a0f70ff47f4507982b60bb41a25077903e210c2d586ab091541d62358498a0e70864187507185da0c2a837c08720db056c0c6506b8c6e1caa834c88f10aa180a833c213061941961d7849aa0c7035c2bb81ad1d3541863aa8724a0bf1d542bf505d90f6216c302505b88d212523e4c8550f91416627b8492a0af0ed42dd505584323a92829c2551d55414631d8602a09f163c30b504d87fa144a825c4f307d5412642a880aa08f0fe4289504589e61342821c393092541060ad85149d770ebc75d503f8b2600b281ec7230e3a1a5a81dc821091940e62c98591005940de42a888ea06b11ac2894f1985ae3c62819c34b0e4940c633280be83a307440e480bea05f047c187502d82261252815c6090e8140a607f8172a04f1f3c13b502586661c92811c4f70aed4086196901f8fc61e7280ec2550c31406e2c785b6a033223c17487e306593cf679e8706a02f095419f501585d20cb2809c1e104c1404603580651b59403e03580692019383e44188589b5b115420c4da79b5a369c18e8e0ea01b1614302432f85d60d74197500b8df21d221b1c32706c540261bd9000a00f00dc802c0cb1e35400e2ca8616a0030f147ffcf791e3536b66d38dac9ffb15247fdc4710a253fe60d780ed02c93fde31984289feb1a0c2e0864e9fe70c6c0934ff18a0a15e27f7c0f305da05927f6c6c703ca00b42c8821e9fd7068418f81269fd311c429c85129fcf04d425c81489fcb039c0d3817702c93f8e38285f69f67188c7d94f9982ca03d42894f2d84d6076c7964e5d8b52360a72ac59d1f31394e72a8433087a394a72ace5d086239522e9c5d30bb21b1a7f0c3dd07c93f7e15d82e29fbb0e2c1c486c69fb70d441844eff9dfe089a7ecc03500c13f5e33187409fab11241ee47df8fbe0bfa7e9c6f90e9e15043a24fd18ee6206c22e4fcf8c4a18727e6c58f0b693f2e31086570c353f2618c8ef29f1701547c54fc78b0616ba7e2c62b0e493f0e0dc83689d3306e474c47b383b6092c3d981fc9f8313942348ee29f7f0ddc1e14fbd8cb202fa7ddc0e502693ee63b288729f6f148c38b4fb5802a0f127d4c44d1f513a661648e989f67163c30e4fb18c4218727d4c73f1f513ebe18e8f0a85270ba4194429185260a443924fad8fc6223a756c2a50b861a1475682269f5712a40964fa9859219f27cfcf9f06d13e9e1bf83dc9f4b079410f4fa39df61dc47a84fa186d60da437c8f9f85921d0214cc627052d0a5614c872305293cb61518f2d04953e760c180889f1f18943924f758e7e0b241b84f699d3e16ba7b2c76d1ea13d8e313829a9ec33c0478d4f5f9ec63c6a7abc38507061b1a7aacf1b1e023c2a7a9c2c90e6e0dc2387c74b0e1d3cce3a786f90a821d02789c7511d213c460fd87b38f661f12781c895107a15aa77bc813112939ae3b68f1a80c7013403147a9809a1ea23bac0650ee9227e0288ef691370144789489980d63d823adc0530eb5225e0ca8f10912710cc781489180d63d52446c06b1ee914de220853691170ac47b4488580a63cca43ec1951f1d21de0ca8f5690e310c47af486980ca3d92030c04d00c116be36685ae844b0144112407580ca01d2125c06904950536033814c829f019c0a743c780a60f1a1e2c05307890fc603583f08787014c1e143cb80a60f2a1e4c053079108ae028822a844f0144113422980a208a2096c04f025904a602781288257013c0954127809e049a1f7c06b07dd01ce032807290cf115473542ff8da20bfa248c6cf0921123e367848e891b1b3c24643f380d60fca245c6cf091516c636685b08b571b342d545ad8d9a16b2385c6d30e1521964428876905b22144164845910a2112430c89311212036449880c8f3f224c3cf475d90fa1d72428c87d10a11ece43e87b2907f222c7a9475991161d623f9c88b10c11fb63f987ec8fc31fcc3f047cf8fe61f3a3d3c7f30f4d20f641f883c905f20fc4174825907e2092409c83f10251e9641f87a490b721c442d484f90e2213a408c8711021211e43888468ec3227c3b04855913e2152425c89f10951fc63f88868906f1fc441b481b8fe2206a41ac83510cd214e41a88529067219441947ab90ca1eaa3fac88d0fe91ec644687b08e2f226c38b489591321c5a448c8910e2d)) (q (ReplayFast.packedGroup 6 0x350c35f92338b9617ac49552178da2251c46d840712b3238431a887b00d6019403487cb1022216c13b841b0c0a07cc1c985810b71236e318862d242e25da46bc94700d601944ac88e10c52236c807885d1026106c1c983972462235a4acc94700d60194318862d12ee403c42e881308360e4c1cb8959246311ac089849891bf261431688dea43b4874476522f88aa15aa90ed21d0da224bc31386231cf2019403488d304ee48b60fb8926a4571b4443d52298d7e0cfa912c1f704ed488e235922189fe124a90ec94700d6019490e922111a618c4911885d1026404420d9225128e488490e88d30c62488c42e88132022216c4528529127a18ec39589230dce14e448f522380d601a4807905112f548864a3921d244218c44695221928e01ac03280692442181442e88132022106c9119225924e4894491522782b647b2912c3970e3615dc27b891aa44714f449152218b0a249a90fc6d1206d4876368806b00d241a4035806500d239e413a8687243321ec4088418928f251c3178916928f48644934945a01e07dc813885e91ab48740328069128e235431081f7128a09dc3e4900ea43b18b43198946a433487490c8633122d4876368806500d207dc90dce7904ed486636888d50c4a237c90bd037201d48562848e90a2f311ac8bc521389ca124a908c4f72121483e27984cea41b0d2419f405d80ba00040078ffe9f3b034c7ce520b8d86179a904c58f0c4616da484c31d1211481e065875aa40b0bb41a48340a4073eec0a45201888e0b0c30986788eb740043ad519783ba465a8ffc6f908e2152c26651fd8a96427a8fdc74f0e8947e60228122a3ef0e5c87244af89ba118425751f5868a09ec75a51f381fe42928f8cc13072e2f9a8f7c56908b947b62358514a3d706cc84e51e98b3200b2739c6dd1ce61caa8f3c51d07df1384889437986f210241f74ebf83ce3afa44dc2b10632226a8f2d1070d8e185413351e38c4a166c1fd8616a3c347845bc84dd1739478626d84df1705477e0da83708cef077c11946758cea02f433b51dd84aa0a5a4afc27f1eb125364af894f09be25324afc4e109ba257a8d2c1d92349435686a85709d630cc47584d5980ca01ac6ac51db8e9a1c928ecc1a323af12a4094418383061c928eac5b523a71b0424c51d18042006427d8122a39f18f42e651cd80b2015436086bb09ad21a62038868a397077444f47b585561ed28e4c76110fd1ffe3ff8f231d4e3c9c0058128a38f16342db51ad8db246b28e2c5830b55470e1588f6a8bd317a435d85e4a38300c478751bf8dba1caa8dec3fd0c2d46ee3198087085546c637b91b0a3730dec1f750fd833643f28dbc1f70b61400600a8005200146d61739150a36703e40dd813ea0ff0d348d94e698c5216d272dc6310e493966230848a9c433d3c1684d1b816e02cc02c80551cb2155a68cc05900aa346c68284a51a311e3e28487110a121e3c37886f31d221d4471089288f1f02dc059805900aa1e3c3a585570dea396623884d28f1f02dc0598ecd20fe1bc42ab412d84561e3c0964e21816e02d402c80570b7e19f470bce591c3e385c2e08e209cb339a472c85c31cb539a62e385cb1cd146ce0ad8188a363016402b865d0bd146be1a48724a35b0d443924eb98de23ae28d5c58d0bcd46a63b787ff1eb60f0a8d3c5d50d8d4696152889e8eb71d6c11351a386960d0222cc4591cd739ac40c4fd78e9a3f5a8d0c6690b2a17828cfc34d0e49467606981790111466e1c786c6a33302ac1c080470059465e155822a8d371a6c38d869ea32b03c42618134a3270fd47fe51918fe2193a8c7c5410e9e13ac2bb518d888e183c8c5c38f080946262a0874f09c615da8c3c1d10af9461643d885b0bfd460e1f685fea30316142c38bdea2ff19748bec6f70e8145ee36f8706a2f313f477151778b0a16aa8bac1ab21a545ce2ff8ef90e5545c636e870689071aac24185aea14b1474852516f8e46062c0c4803f011945b61fe8428a2d716342da5169902621228b3c07110f6204420e51658c76422e2c2908b0bfd458e178810d061d458628f8ef710cd457e31c85870bfd45761a98633010e0a6a8adc3a1076600b27c6c01b1f19456627d907ca2af010c04851559dfe3c6a8a9c8290959454637685871d053b9637b8ee4a29f0d5c3a1514d8a3a1b3c175835d221938462c186cd1d0536be6d7831d1c21452e22a8f02a2930b2c13c5147a1aa15b28a2d0812151450e2818ecc89db13b483f514183ee0bfa89fc3970d631ac489ec825091544ee3148724a27306ec0a15137859609d289ac4ff092944ce31b872ca26313cc897c3d707cd44b6271905aa2571c5c3d38172a25316142d648278fc2209a893c87b0eca1a2a892c85b0fd121be437887aa24721ec42385aaa243091c2c3911ca23f216c3005009886e402288ed0370c01446e790872ca23315042bd47678ece123288bd03b10f14456840848aa2271b2c79e51118c86443e43088a121e54436123910b911e1f8c19451098e32441e0f681ef0d8d441636381ef0689440e21b837b079644067b983f2a1ff15cc2ab50fd81c21dfa87dc2b1034a3c9a87cc1d903f543de08a8310a1eb06c419d8164a1e71b9439650f181ae43be0d580bea1db035c0d680bea1d70adc13d90e983c2097a86bc1ab21ad227644e887ea1bf015486f50e788e2) (ReplayFast.packedGroup 6 0x413e5bf8cb3a0de2dea5a5c6d1111e406442a8b4b20a22d1a658ccb10abe15a46594da3858243d40d88021017d2d1680c8b44939b2a74550898b8d9a41ba4bfc9190059176614185bd0bb125864e0832114212336466897f1316258407f86430a56368a2ecc06d209e17624e5d019111e272c4e6885520a1413e367814b04860fb48279037203227244e3906f8b0a4172827c14b049a058482780bea04303fc174902102e5413e45e90378d9e03fc895501b976a3f9e1908ae28e130b0c33d45d98d9e09fc288824307da1764013802102c6057c869826705861a6c3848a8719e32a347fa8a888e13402c3a486f71fcd1766143827f21ea1764678871920361a6c475802d220e1d5c37a87090de6409e1ee83e0a037402c3a486f711d600b41288fe6a00f138426d8aae99e343d4392869d0e8e1b4c12183ed200e2a2c5418ff30be62a22658ccb10ac633c2803c6cf09c2401a2ecc28704fe176279ac1a703a9176616190f51e6a1c6480d867f11d600b488385d907c9406e399910911d600b279ac7250d661d1479a5007959a2b2c5638ff5a06e41427f9ca8b150e2a0c54691710b0a383c3024fe78d9e2a1c53a8a7f150a29a47bac2eb1dff11848a84459819a1162768c52722cd3b0e0db8fe68f5303343d44eb1819a47ba73fc6e5239d397606691a89c67034485e4e3180a243ea717c0cd21b50d8e15683629c0310fc7fa44af8dc212ba6f6c62723b936660cf814e9adb00d487c4d69857643c26b3c1ad21fd35963a791189ac306847f94d5f869a41ba6aac7550d41354631586a09127033c449489188762242446c437111914de0d28536910b0abc4424379885e0de24afc0d512bd35361a890a29a7b17b48554cfd858e43624acc1b91ee9251e28e90a8928b18a480d487d809e21f24a1c2ed24192366311904e91af0b0475844ed8ea613b246ac74d22fd232e3088ec2918f1d2c76848b9857e39fa42ec60d08420a242f247cd850a23b438d806700ca01a431686210c5618a442e85271172231c3e68d451196101422384431aca35842088d5f11aa143c46c8d4e91ab01940348d6d0126027c04e8049043e33f40ef8d071aa9232e3e6862d0c4218ac47682850c52217429388b9118e019403483811abe10446b248c78e46360c2f28d3d088a1014287802b071e0e1c91a48b980ca01a446588b9128a231a42ec6290c561a0446a89428f9b18b4310862b1ab202c4221876307c91a7e31686210c56179434f80b119fe023a34fc62d0c4218ac2f2840519fe007c04845e591ae360c0464285850a188490e862312ee23b403280690c4e23840fb82770f9e1b4438b42918082087a142d21d11da251c20386d10f9a0a442f2869f12b20194034806b1ac6251c318828512ee3544807885d1026397420d469f85221794032806b0c5a01a46b188ed0e3635346a881e104c20b0c15b869e9a9b18a4316922c92cb101423583810931236603280691aca019c6a28d6905fa349c0bb8d4d0afa158c46c81f712c934f603380651d7e237c05e84470886098413181ef02b614546a18d4b1a8e1af491948df880a00ac1c6904104c9179646f829100ca01a46b288ed243a17946b48947080e35642218d6119fa024c0008f1b0126003c04f806500d21da43b987f910360f0c44984a90942353469e813b1acd360e00e801f1a1f098405e840491bf23b490e88df1d7e1f344a384071b0602f41618405070e343a6c1cebf128e101c130802b080a111c2218d0f80d601a42f4892b243e343a6bdc71b0e821d1c35e833b0a29343e2c386049a0f172c3ad429191da48742f287cd128e101c3688d0705222564687871b01a615f406a87cd052201ac03280690c5235ec7188e2f1bda158c46c894512c935ee0578ebf04c2078411d4d0f8f9a0a444a38407011e059c36880930002026c033806b00ca01a46bd8e311b9a343c0bc8ded1e361dbc3d581c30ac648626bdc407011a010400e8ebf247135be0ad85168523251c38f871b00d6019403486310c5a0a4414489771c02403c42e8813083616a47194d0791da48744a384071a0e02c46acc40507020e1c1f24d07928e101c46f8763011a007c202844307c933fe391897182b6255628a86c50689237e31689328f9b251c035806500d21f3246dc06700d2405246bc0af0162098401584048bcb4874476894700d6019403485e50f9b261446f862912e207dc13b87cd1026106c1c98397244625522f2c8ed243a251c20386d100d6019403488db1a0e17946b18cff03e601040488717204e235a67fc06900d638040328d630da2251c46d84071ab2024401f8cfe9ab301ac03480671b9a01946b1817b19ff0bf46cc45e591da487490b86d111b63afc2f280af04c20784170823a8bcb23b4368921d11b63afc68392170c52003404e806b00ca48ec6ac85e51ade08ec0f0821f04c2360c02482c319fe35ec6c290070b863bfa2f2c06700ca01ac6a481b31d7e356434982b71b06361413085c3004607bc4958f710892179291ec44d058602fa916d22d11a548ee75f8947080e023400e80412473098415b823a9a0f23b490e86d1128e236c20387230126003c000809f00ce01ac0348445080a00ac00f838f070e143c91a8dcb1a0e3c6c3b487f9078a48de2c3905ca46b019c0328ebf04ca098405782c1058602341a08d4b1a8e))) (q (q (ReplayFast.packedGroup 6 0x1d543a787530e8e255c5bf474787f20fb44b48747005a23d44ba49798c763b9a3a3c6d10e8e24ea4b4c92d005a23d44aec6d1176e2e3447bcbb317462ed426e85f320412336128824d07ea090c47b89790e1223dc4bc86d106ae0fe41f688cd12d2255e4c088f5005a255c7fa895c930341bc6048ff5181925a660d8bfd17e614ac3738f2a919b23dc4bc86d107f20fb45578a0711ea048c016805700b217ac4c088cd12d126067fa905d0b0e2602503c6d120de30fc558914501fe282c7fa8a06956341bc6178ff518652abe5cc8357130d2716024842a930f276c5c691f3176d25fe19089b092f30fe41f6897916fe260c47a897e93071b4465949798e960fe41f6901b12f223d40168937129a23fc45e49798da241bc5d38b5113ae254627088ff8da223f607f911691ef1d341fc86d106ae0fb447b802d11ea23f48378b7b17522e544eb80ff214a2e2247ecb7f176e2e644ed80ff214a2e3247bc0b306e123be28a86b706961c9436291a306ae094423c86c1213e0fe412183ed12a223f44778753150e2a3454490510c76216c452872d0dba1b9c55748ef87f223f41ab83ed11ee273447788f5005923de36788f691f3229479c48f787da23dc01688f51502223c738885511f241bc3018ac30c762afa47ccac91e722ab247bc8f711fe3fd447c496190b6229439648fd8e9633c41f68a8720de23ac47e802c92a3145435b834b0e4a094423c86c104861d543a88a8719e20fe41f6906f11ce23f654188f58772086c2dd48e7824600b4283ce951e0d0a1e1d583e48097090c1f6814b050e012c3aa874f0ea60c5c28386d1203623147fa9019167d23165dc88c386422b92283c3ed048642f218bc31704a2058c1fa804b0e9e1d541fc83ed0a0e1b44121893b125a1d1e7fa8930862f012c3a9874f0eaa09440b183f507f2090c1f683170a0f23cc016807f0f010c5e47b88fd11fe23e43658ff480970c5c0258ab513960fb4121814b07ea23d45598da30e8e1c244618725050214441fc88c512a2239c35d83ed0da23fd40a589750b760e4c2bb857d0a0e13640dd8961169e42a2473cab50da2090c47349758da225e24a8c24313b62dfc0a580ff167240543f587a502e206ec2be48c58e4a0a041fa8ab31b461d1c47a86d10a22052c1fc824307da2edc83788c512a21aec2dd83930aee15f428384d903762ac45a789c492a3090c5db8ab50da2239e1f6910704ce02d401680f30d8e160482e48c38daa1b44461906f1922231447380ff16952316368901916ad230e36888c3118a239c07f8b4491cf326c6498729193d2316368901916bd012e18b83f507f2090c1f6834b06761c94359874500961c24462825102c60d2c47348c58daa00644a889cb12e9012e1a5872504a2058c18b83f507f215dc025805d815601fc84a802c80971b5419d86d104860fb4479804b00aa015c02c91d112a2231407f8c9b1926322c6478c9518ea32640d282b1087a12a4066805c92fb219442c497580ae1ad435980590bd61b543688975118a260c4c3897d01fe18f464f431787ea090c1f683171566368c3a388f5217b32845434cf18d961b3c5524ca194fa1b3c6784c438c7a43ca283c5070aed23d6559857d034e0594013802104ce3dc455c474787ea1d1c16182670afa008c478c1a7017d0c5e28883f507f2090c1f6834b02c60cec12887250d661d1418b88e791e600b403f857d0856035c62143178daa1acc36986c900aa016447a88f711fa23bc47f84d70b0a1b7447388f10c0a118442c8865062e0c4c650509585be10ac621c049053d30fe837887b187e425462150a3875616ea5a8cb5117290a1e14388c8a043218444091709e0f015409f4cb583aa04fa4bcd06f17523fd45d24975a0de21ec4bc909512e923264648cb49de33bc434d90eb0b6d3bc638e869505863c1a67ac8810e0d32d655a89cb15663fe479a813e992340644e34c8da0de2a0a5a9c2c30d35254e26c8142919310ac1fc824302c609444a9842b075623225a7c0ff09223b4c0b848c98d9e09440b1842b07f2090c1f683ad169e00b2462c8c520de23224a9c3ed07560eb4016895191de254c4a88b518da241ba5a7c92520de24b25a0cba716070c8456f4ab985861a6255ac01d0036099c05c8164956702bc0568267004e0592558cb4b14ef30641908b0294df1bc43a249cb81ce048a4e4c3211381271636889cb118740644e447a393ee0c844da4781875a10aa2ecccb519ea158c67542878a22052c1fa83f904860fb4036828304fe107c143808500fe368c2ec87810e32230c4798ab10b76160436186bb0b1a4794161874914de29dc4e287a316f1271636889c48f4740a43d1879d10b61f8c3039015169e190c5a94a7796a22ff2537ca77156a2acc55c8a6f0c863cdc892860695632ac43688b410da240dc4e24ab19562262c55a47818296090c1f682690e4a1b2436a88c311e6428c3c08b41a0322d023c0c14b11861b24121878101fe271680c89c48f03368c64680b905420b0c15f909d193e323c64d8c99192632442208051034a1e02646cda304ce02fc01381e70322069c0918c8f191a326c64c8c931922014415880cf08663bc25a8c9ff20422d42851cab120de2ad2479c24d02c202fa461c8f3118640dc4a745d9850617642de90a2a1532c141908c1ca147090c1f689cd0da2) (ReplayFast.packedGroup 6 0x12c76989cb07da2fcc4c58c3f09b2133426786bf0d661bd48ef91a3029640cc3aa910b072e1c5c44a87a71026105c7a18a0f09c227fa7a1c0ff1e8605c2885cbe909c22f5a61fc98b16de0e5c61f86d121012fce47e847121f6090c0258ed313960fb45f984d9099a1acc37a86fb20661d5487f8c5d09c230f287fc6d1246e2e825f9cba30da2417444a86ab104a123407f8bf291fb43ec368824307da413c1a589c711f92d4616e86a091fb43ec36882430096272c1f690ff131623f48858a0f17d230dc07f839708c22d42885c4d9184f309c884c7550aed23f64c586d1171a23f44ed5081a102124287fd0fb0096272c1f690ff0eaa442426c8576a2131b445c489d711fb118447e50ff97461b441218bf301fe2e248a28b94a1f70fb412190f5139943e627984cca1eb1b3c878ca8320de2a1a870c6fb0bc1430e29591469da70e1c2218404984f138426e8c2720de308a64fc98b150d272e1a5815b0a2a255423c838d04a2101475188b78102141e087818c80970d2c02589710a0d22b6223867e862f111c16483168f3b48a43a245078096141c1a583f907ea25540b181610f3a0164143479d9e3222b410382968a0f012c1fa834b12aa05843ce88b1116e00644e58506916f012c1fa834b12aa05840b183f91e3222b40ff8296916b1614459ce9f0b5922c61a5875520661ae419f88b1016a0dc2458cf19062e0b2434e48af85921a6a456cf19005a22ae042829a8f3b0d2c1fa804b07da281c3a6898106ca40cc36486b30e8218dc18b892d124a1d1e2c29184862f3c6486180be8503240464f898880970a04025831711da246c45f806700ca40a43ce87e311b6243218bc8ab062e1d1a455c2510096019c03283f90e8e058c45a88b70506107c04285bb005a473445688b3115e22ac45880ff02e63b4c4a348c98e5224f245bc8c90e8d22d63a3816307f20944025824307da22d40168085119122d645a898b116d436e09b84cea1b31be436350bd83e60bfa854c84521c9428e05d8370a12b111c34d50878d961b345604fe59fca15ea81dc74b14dd40562358ef09feb24dc783c32112093bc627f8ee29d0f0b047864da386422b626afc46110c932ce3718ae299431b4c3a98724890711cc01642fd8922122c17e8482993f1b448378ba89937271c5d34c99838e02fa64ac74f22f9324e37d84cc99231bd42664c8f904a2122646c38f070216d255cc2b71571261e0f789869917111c34b4c7588ea00b2623c321160930fe07f89da986717c48bd4c2f875645aa614c3930b693056357848c981f417460788789823111c33d4c0f8d5640ea5f9c6d120de275a5afc5830bda448a5abc20f0b792d46840848e969f1b9431e872a95872b0c60b4b4b847e09ec11e4b458de61782564cbb30c7a2eaa561c63d181d2afe31d8643188d2ad631d864318212ace01682f5156311d43634aaf8de23f5a4bacfd70e9a25d2505d0771101281e1b3898092d30d2c3aa89830e4a45d44b449c78da6421a4c1c7550af926063a6874512eb1acc39249698d72468a025c28100952546160918691df1384248428187f20fd4043828112a20d4c0c6818b0a2a11e4477829f03c201144c048ef91de035c0e38f7092a30a041fa83f902b205544a8495d85b60a7a4a8c08706a625744a8829e92bb23bc16d8f7092a30784106898091ef480c0a348ef804602d413342818502021c1a983f507f20fb40ad82511abe439c0c5851501f203ac35e86c10d8a3a1c8d181ab11de015c02c81cf1ea617ac48c892d1242247447b90e1128d23de498915f125123be0168d69008a0a7a140c3f507f223bc13e808706a606340c5851501d6043c1a98981038e0a02477c3f907ea09f4043835302b20554140826713020adc14f804923750a0601181e11e320a7a13ec08706a609340ad818b0a2a1b1474391a30e9a06ac1b8404b809609f414048cd8c723052140c5150d8211e43a383f904860fb41408b7f11de260a140c3f904860fb447789cc84fb012c3a3851508f21b0435b909f07f20fb414088f7119a09f447789508c0f161c321860692a3090c4ba48e78a5615b213ec3f904fa23d44c081e10b76107c778895084fb1b3c12183ed04fa1d5483788e692af1b9c31b8f850e56179c45183bf105a12aa473c6cf1712275c5ca80ff228909f6392827d1aa1233612183ed19420fe44a8875504860fb446688f511ce07842dd841f1de12546392827d0d4123de3a3851508f21b0435e845f07f2090c1f688f712ae1d3c3a588ef0d9e41bc5a890690e2e18dc3f6874906ae0a4c5aa8951138d255e1f685150d7a090c3a086370d9e41a247bc3ed07f21454360874708f2090c47788cd8d9e3232140c04b0e8e145423c86c1213e2a1c466828112ba1b3c1fc89570ea62e345db896911ee261e0f085b691df23d4477898092bb1d544ab4281919a2a1c36086b70e4a0a044ab90a30d6e1c9413e8d51185225724c0c267016a00b24abcb3917322edc4c3835d15c5233654386c10d7a23348fd83570486281a466ca0b0e9a1d2c46689810e920b044ab4981930223363678bb3171a2e8c5da91e10dc22332505c2430e8a0d5c503c6cf16720ba488549818586255e13388ef83c2428a466c8610be633d23a3c51508f21b1436086bd0d6e117c84f83f904860fb41a5825123461c9447786d1119a)) (q (ReplayFast.packedGroup 6 0x275a4f6c8f5132125c61cb86cf112a21e48378813108a106c13791f691eb0d344b848ef80ba012c47788f513da32342028a33191648745b7814b00e240da4f6c04b11de23d41f68be701fe1b3c76983ed148627b4038827d18ba1d4444a8813104a106c1c9870b07c230b426c8461091909f6367839704f927b64f68be094a70e348cd4a438d9e290c52d8a63072e22544128491091e136422f84611922294a5f3c6cf14422dbc03888951026106c1cb8ba294430c8451048f58d9e0fb450b90f5116123be02e8ed3009623d44778c8d080a111c4f191e50d9e0fb490c8be710f6216c90f8a671e2229825f3cbed17ce48a643d885b1e21486622391e50d9e2f7c43d885b2432487e038903702961a5c90ec71d12a948661f68b751e222db28f2d1c717cb17a411a869a97bf0c8450d48ef91ea017402588ee902b03fc20d880f102a20843d3848f2052117c0a5851491df23bc8f286cf112a209440987170f4e03fc1f6921917be01c48bf9037083205d40a581bb0a2a15f422f838d091a10142b4897d18812f7e367887b10b60fb44e58f11184e2f8c7678bde93971c5c3f089cb17c9486638e875112aa052c81b807116e5479652b86cf10f6216c1f6917f14be29747888ecf14b145fe3678c2694af1d4451b4a1f8d9e287a477c3ed11de03fc36787170fc2225441291490f4e295c5b58071206e05d40a581bb0a2a427c2be845f091a308e26e84e11845452636781f7116a0bfc35787050919295e190871d12aa052c81b807115ad23be07f8a5711de452250fcc27143d45263678c27145d23be3678879108a225441280ff0eaa45245138a2f145a47dc2d488eea2931b3c81084e11459295e3678a5f148a0e5c44a8c27104a1d544778a5691eb012c47a86cf142643d638b88950f9e204c1f68a7b00e2106c1c985b50b7a46340f99069a2921a6a788c5870c8617fa613c74715eb18dc34b49e38ea21a5a4a7d1330d2d1056367841520dd23d61f690f506462a0c53d8415872e1b3c44a88790e8e204c42282af083647dc038806f03b63c44865405d80960fb412188f500ba253c613906915ea303c4f9899513c627bc0fb900d10b2217c42287cf21ca105413b506982ce149c90c91e514762a3c5e1900d03ee217c3e782730596355273bc5151a1f1adc3924c278096253c8ef8c0f91be0d340ad80bd01762be61b88ec8929f012c47a805d129e2dfc12183ed13162dea57ac04b11ea01746c185e51da6269c46f834d02b6062c1ff818d077a04f41f14ab9908a47da503d08923ed27b65218af503ee1f7e17387de9397291457c81f705ce0bfa4b4c447017d253e367804b11ea017475f82431da60fb44e58969129e27b45da494f92d2012c36788f500ba179475f82431da60fb45038b6f13b62e8c1a6815b031a0e5c44a894f01f2459a503c6cf13db41bc82e906913ae16042c3863702b62e842f586bd0a2925a602589cb11ea017412183ed12d22dcc5da8a8b174e28dc2c28397201a07dc84485ae93971d444be84050056260655c826092fb1d446454969809623d402e824307da1b3c878896914662dbc5d181f700e2486a4b4c0ff0d9e0fb48378a2f16d601c4607917f129f136436783ed213e309a458c6cf116123d601380291a1d22c650b8abd152a0e5c18bc07104fb2254409841a80bb360c6468405130e3a8a025c34b0096272c02e874d1302281c81986b70d6614543a0833b02b60c5c48c8525117901764e583f500960d2c02e895502c2056c458827d11e723cc5bc427d8a3a149445889d480bb272c025827d13da0174479c52113a101764f689cb06962aec1fc825100ba0fd447a834b138e256c60088f312d123d64f689cb00960d2c55d83f904a201741fa871511ea1d5473b8515123223ca47ac25104860fd41fc8abb07da300c4a78a9b17fa1b7401688f30a2a117c3608afd11ea0b9c5fc858512fa40324f6c04b0a4a14744e5834b15760fe4128805d07ea09f44ea87551cee145445e88f293cb279490c89e30a3e27b290cc5210a4e2f024f2c5230a3a14944f252178082022a4e5c9cb009648368ef91eea40727dc2938bcaa3df2d9429389d0a3cb2f1c29389f2a3bf148c29289ce80970d2c4e3804aa3bb368c53e404b8096474653e91cf9b462e0a8e6c2dd052d46a64bf89a2a30b2a2c5408a8314f62a1427083970bde282c8bd51198bde45ea025c04b11fb1d545a8404b869623f402590ff85ba083c14b404b91fa012c1f690ff17321b3c1a58b9522322da28bfc14b206d43fe02589cb21fe2ed44ed86cf150e2e8c5b780ff072e225441288eea1ff23f402583ed21fe1b3c1a58ba716e644661cb889510f6204c4239118a2170b7434c50ff91fa012c4e5834b07da442c8bf89d721fe273a8bfc6cf01fe413c44a8b03104a0e5c4775167904a1242895c32115d144668fb841b03e601b414e510b86960fb45418a7b21ff0e5c16e8297053607cc03691f722d2106a87dc6430e8d413e1908ad69e87322c2024c9f85ba090247ec8fd13f30b744fc4c3f841e16da55dc47902c614524fcc20f0481273626c84dd13f211c464948fd84860d2c1f688fd138e23544e68abb13162ed44c58fe6957723544e690ff174527364e686cf193e2af491b8aba91fb090c1f690fb0da223f48274bf385ba0a7a47ec8fd08e243ec368824d0486) (q (ReplayFast.packedGroup 6 0x432c23184651e7d28fe3168a3893271b3c315862d148229144c986430a4a1d1a4f9c6cf0c5618a43168a3f14be296429192289357012c316862b06663b4c31483ed13e626ac02e862b14f526ae54989ab00e2148c36789ec93e7012c4a8c62d14251f7e295872a8667303c67f42878a4621ea02ec52312e1012e025805d15760a1c02e87df0e9a27cc19989510c6e012c1f68b7b16fe28a42c281f70bfe422460a49f394fa0cce02e8abb00960a1c19949d997be28da47cc51d13710cce3ef874d1916012c19989db12a218dc3a68c8b07da268c36788d513ae16142ff8859108a26444ec89b103ee1bb4173874721ca120443243338fbe23e41f683330e9a406c378870c8667149436789510c6e1d3446a89f314de271c199851508be1d1c5d091b515bd301617386ed0ec127ce29286cf0e8e2d024a8c74d1f221d0435e86b3204a145247cca870a4a1b3c3a683ed11f21bc43a0863712a1265617086a092a31d1c54148f98e9a23547bb85250d9e2a2c5408a83150a1384430888122311f7e02e804b0fbe254447c8e7713a123e64a887df00ba012c1f688f90eaa322c4ca89f3134e27bc0fb8c0491f30fb43ef895116fe27441a6815b21ce23d428a82430d8a2dec5bc8b8516ee40341a0885b06ae23e24a8c05d1576012c1438950984f16f42db83b9207d25463ef805d0096254453e8a2916f607dc6138b7e9497292487d8a4a92a3012c02e87df1fda25442908b7892a328a45bf83ed0da221ec42387170f9e1b445bd81f70e8e439431b839312a21a6a7f6ca7d0fbf012c02e87df15760a1a7a4cf490d413d2e7a586a09cef0d341fa815b11ea145436086c51d6a0d042dd82c1083e09840c5897d004645d264dc5b50b7a0d340ad89ff8d863ad24abc81d10520c6c256485f8d9e451456d4287875616d4361828700b21b541d5842b0b6a16f436086bb00823fb23efc7df00ba012c42f89570eaa322c4ff89a3132207dc4ed8c278eaa0fb4602c5851ced2836367911492af217c3ef805d009627fc5068c051916255a506c9ff0d9e0fb4506834d11ea271c1218b9d0a3a41ba506c9ff0d9e0fb44ef875113aa147461349ff93ae0d3464d49578d9e26b44ff899b141e14740fb8751141a1c5c1c987cf1aa2254621582cb00da09e242fc7df10be25443aa8c8b13b525464ed834d02b6439c28a86c5176e2e344ab8b9890bf25443ef805d0096217c3aa8c8b13ae1d541f68585132207dc73bcc151082215457a85fe90bf25443ef805d07ea012c1f68e7712fe0d340ad88f50a2a090c362834105820984011897d22ea062c036900d10be1f3c4c5851d244a28b27f9c51d13a93d0e17080be9cef275c1a6815b21ce14543628ba9172a2e244abc3410a3a14ac1ab8f2892a31f7c02e83f50096255c3aa89a3069a254435c872492af2a0c1fa83ed0dfe268c5468a8102b6439c47a84e10a2a29fc1218ebf1fe6117c35e86c10a5617bc4ab85e3150925461a6815b11ea0d04475895099170d340ad8e76982b1614872839308561a5c350806d0c6e0b2c2ff87c904f1295e06a869a92fb01f40e6818a8fbf0174025897d14ae03fc29286cf174628cc0fb87df15c530163a88bb4958b21e47638821155b305417f4a57809601744be85250d9e0fb45568a570a4a1b3c1f68c0510f6216c5d38ba91e223b3c5d04a57a0de090c52b86cf0a4a309a52bc6cf0a4a21e4422921d14ae052c0fb9037158a4392602c751174d2ab6025805d155a25f2562c39300da10aa556c0ff0a4a1b3c58188791d8e20841909149143525f6543897d0a4a1b3c1fa83ed11d62a0c8788747048618dc90e81610d362a7e17082d9017d2a5637d8a1f87ae13324beca830a4a0fb48bf497580f21e0220ac6f10e81017602e874d153e10544ba8ad906423ae45c1497580ba1d3454f8a7d082b012c02e8975082a276c1f689750e9a275c4e7852322fd25d61a688f512ea237a20ac04b082a25f250bc41b22d216ba4bec52507da2dbc5198ba304fb01c413e48ef872e01c440a44158096017420a83ed11de14943a6917f1d722e9a477c0ff0a4a1b3c3a68717112a1f844128321143e4524581441591aa1d341f68415101f149454a8a17157a2b141cb80710b06106c4078845104216ac2f78ac70e1e1c2c26c8e591559105619183ed0a4a29ec20a8a8280bb23bc02e897d11ea47ba54fcc8d1e8525f647a91de91df017447a88ef13a223bc5bf88ef1da60fb44be8c8d080a111c8f289e3170a2a7c368887b10b63c445be4a9f953e33c4914497d91de012c1f68ed3191648cc368897d23352d167678c0492fb1b441f6887b10b63c4491687170f9e2dec0fb87470c6e25f4038906892fb3b4c5e28bcb168a25f48c5522d87da29249168a4ea4672a7455286cd245b1d1c3a88af49917322c90fca2921eb1b2c38b87cf16ca01c487a8b7aa4330c8450e519b8e2e1f3c5e68a51181a01c487ac1f70e8e3b7613c863719230b2c34d4c8b8d962854547807113db2254409841b07260f92477c05d11ea23bc4f689da939b0e5c4e68a0f141b1b3c44a8879104a21142d786ab0b06122c50684d91db92736367889510f23a8441288450bde16bc50686ab139a122a4f6c05d11ea23bc76989ed191a101422391e50d9e0fb443d885b13c23c444ec49ed8096017447783ed11ea27b45f3c9cf12e2) (ReplayFast.packedGroup 6 0x462e27983e2a16741743148e6921660ecc1d086c505e60bd475184050a3129160ad8a450a2d460628f8b64a2ff18ec4478e71237d45a685989ff05e60bd48ad51678cc61a5a87ac6fb21e945261eb83e8a28b07846c1513f8b1a16e289ec3d721c1445631491c6a1f718dc29491bea1eb0f5c2f350f183120634069808ca1971a9c50650b3a0ba3ad42db50a3842a16f2844c54b21cd41be37186df160141a6374872c99370eac64d505d8d86164c4ea50438d8e346c7594c9b8c5e326a81fc3f5084540962228556a03711845064fed9d660cfa7f1c02303e2095c05f4b278dba1b8c36f8b269f230ebc9184f3f888a111c20a4f1d8b0e18e43004f118dc61b845364edd8bce1784118867a9c9b0f442f44e4ba17604fa6fcceb3068137d66fa8e4b0ad237e26fac5610abe37d26fbcdf71c92158c7264eb385e60bd40164e778dc61b8456d4d83856e09826bdc71b0e85357e36a862923b533fe28f914a99170e042024c3d8c7646fa617c469242530b60278f1c982b161c32190b321e52f9e38d870c97c318a44e349ff8b6a27fc2de4b45973a2af61908adc955f0ebc4cf4a93817229de0dc8ec894bf18bc6174a5b8daa18bc8cf49cd8486273252cc5091d2d294637a8710949711540388418948b23d4607862f1ced290e75c8bb4948307dc75044158e96105251fc6df2225288607c850120f928563d38716941318b48194a05875e488a4f9c6290b7927b676389e98d5a0bfa4ecc03f01aa02224eac3451d660d024e8c0bd2145273e73e8706939b0d5c1a149cb8d860cfa4c9cec7108a0bfc4c985ae935b0c844de497192e22e724d5c593040616da4cfc62922d5266637d86c6801300242358ef113312676117859903e1266e27f904293330024769899789fe0fa24c9c39301f212624b8c52113bd25464a889eb0a3e280a4a8c5270a422f6a477c8e516d2149c4ea48e58a3e14844e748dd8092011424c48b18c863c4477c90f2915b18a44f148519e223be43d1484985ce44fa407d1770f9b44f442445a38b463a0a3e2c39714190bee44a8e83104a0bec24647a38c861b94395469f872e41da325c39323750cce0fb88b480bb1acc35a85e080973d24456400987da012c38d871f0c5a18a4315800900ba192c40a869f06661e8c4d3469f94ee2a82199ca7d17062d94293921e80bb00245bf804b0c5a18ac199800900ba274213ec6370d3509262548d3680bb092402e86d1009618ac00486290e360fb413e87c503ee1a7c3158b648f8b1b4431586290c5a1c6c1f68a511476293c2938ecf149509f63688c0d1786302c293888f10aa3c445a2424980ba002402586d10c5618a431683ed049209f40fb8b650d3f149c038887b0e8e1f2c76e427d8c5a4862124c3ed1786292429390f480bb012c316862b06660024769862907da269c54e86cd142a2a3c038852713d90026025862b0c5218b438f871b07da002446a864b102a017412489db1fce2fa462e827d14c5092640789ac80bb012c316862b0012205438d871f0c96092434f87c50c5618a41f687cd141201744f547cd8c560fb43e6805d139d205667f88df088e35ea3e6c62916051f163168a370c5a2f7a34fc62b0c5218b41f68a131506017453d464b8de229bc5578741080a46341c6851506721b1a124c52502ce012c38d800911aa1b3c31586290d3e1f34316872307da092407f888f112a21e442a88251d8e1f14325918120ba17fc121863712aa1d040a586f1206e2dac137914905fe0b9c57b47c58a4a1b3c51787470c6e1d0437889d884931494315862912a22a0c4b88a7a8013012c3158ed30c5218b41f683330012092450289ad133627a40fb85231399092631586290c5a1c6c124427d8a4a23ba124c5250d9e09243e280ff102a07dc13e887b112a21e442388251d8e0bfc35686af0b5a123426c87051d222fa213ec52504f9205607f85251442290a3e2c5251161092629286cf17c22af452d807101fe40dc44a814b0f4a209484f8175185a06ec4a389831879002602586290c5a18ac19987c50492148c00483ed17cd1f1612489ab0012012c316862b06661a7c3e687230c9701c407f85230d9e2aec1f6887b112a40dc3e588110f4a052c20c81750a2a25540c980cf071a090c75f8d83080a48dc13a8277024610b48d28d248493012c316862b0666092431589ce849326ac004804b0c5618a4391871b07da09245b581f701fe1494367906f112a21e412187a5104a3b1c4aa914905fe052c35782e50d5205c4246833f037613641ab8e910af63cac2b08bda849318ac314862d01fe149436789ca8013012c316862b066600241244463a2ce2122124c04b0c5a2642004c993132e0e5c291804b0c5a18ac19989ab11ba16fc3e6868106460fb407f881500de23941cb85230b0a1b3c3a3887b20de2254231864b108e209400482490b5612443e288511fc523964cb83ed0096148c4c983971356205403780ff0c5a1f3419188e508c70e5c29186cf0e8e21ec8378895055e211c4128462932f012c316862b144d264e025862d0c5228ba46ec6cf0f9a18b438d83ed13e616144c9839711ba26644cf86e51e22216442285ab0bde2674385898f132e0b9c6af48dd872e148c316832307da03fc40a806f147e0e5c29186cf0e8e21ec83788950c96190c423882511ba118e8fb848f03ea))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac8974be18c76438c8b84af9a1662f8457c52378a0a417a5f0c1370d720d343aa8725246e1b14924924a95f342cc35c834d17c218d439281370e9e1b141a6815b2082146429f853b0aea10140c58af9003e02bc0464be18d8a49245f0524d96262ef25f0c6c5026e0d340ad90410a3214fc57c80b517c149269248136a4971b1409b834d02b6410429f8af9015e073c8b752498a7a4102873c53921cd2a4e1a681531525491e28283eaa48b1b9c79d872a96271b9c3748b12a2871bcc3a99142a4873bf469e524186ca19943a1523f9a7a2eba91dc1cf1f011f6e2f686390fb548e626f8beea433044c89a4137a166486474e8136a43342cc362834d02b604dc90c90410a32153c0898499031a107c4b251e98df61b1c8f0c59723d1477e31583a9084547262cc822f0bcd46160ad8340a2a70e8c24c4f3b9e7612b245ac63b116944ae26f8a7ea1670d340ad8eb5068a3afc11e505ba2a621fa827c4e520b53f8e100821100593c468958a8c9df30dc4659c2c9058a17a2199c62b0d2d04de0ad8333069a1b1435f9219208214642a4854d15f202d40578be1080a3b4c00f90f1011a062c09e8136946718ac2154731872e118c8fb45078c762eec77c86008667141c398833322d2289e5818a828a0f0ccc3988507174d25f677e90aa916b17cc3ed4333a1120cca424c74d12f91f6e3668861111e22d443688550d1a09ac8824333a16621242838b79173a28b45cc8b87150207dc8f086e11cfa17cc5cd8add06660b9c3ed43339fce2f7c3a686cd1e220ccc31583210bde2b844bec65d0d2d21267f1923909c2147485986cd0a0e1cc44be91df19663c445158a331436289c37084610b0a2122788c1f7209e3f9c55cc6cd157132ce47591851dca197446a836706ca153c05f89ff85c21a6a4bec4e10a3a1b344be89ff145628cc50d8a350dc211842c282e70be6472438349ff8a3a1b3446185f323ce0ccc659497d8d9a2a1c5448f1114fe16142f984610e0e27fc4408a7b10ea0b944be52399fc6147485986cd0a0e2e445da8a8b08c2161443c86ef15cd477e3a692370d7225f27f1c507216647424bec15b23be0d3475a83450682275475f836703de25f47f14e7d8e0e39f489452378c56467a91ac74d1f8914c605488330a611f6e2c286cd08c21d8442087db21ca122417f4c558106063a5f0c15b069a0fe45f08eb2957f211469e4aa7957e2a9c62a523389b6406a377c2e70dde2192853d0a70e5d48c617a89d4a1ab115486a522d83e60c22550c6f5154148a62848710a43f044c280849492c32584882521d8c56271a882c5850c0104de09b84d2981f44144ea450782b63ae42838c0f21ce11c427885490a323b4c202838107c5303e0ad8731069a4864362846b08ee27541a2801d0a120ef46078a930aae11241f14c0f82b6303c28b521982b60d34820851915264092909c51d16f5410e74f91768a0f0d340ad8eb917c2142428386f521ce11c42a68d1b0a32326c1fc8eb297c3043c041818c8a0f3ae41a686d30a12141c4e3815b24321af436086c5068a0d0464d8ebf058202ec0e38a930cf6062c28b85e3083e0f865f083e08a0f056c1a692130d8a1afc361851920820fe421085072085484e0ad834d1936071c5499212a433056c1a6851920820fd45498556a427145c210818aa23f21ec2c2911ea3df0ea491851df8a9e0fd428b4f7f80b23dfa8edd1db08492ae655c88789abf07cc7524be19fba0f72522c6cd116927fe1cb880e90770e4c73447318e62357c7c890b314f91cc639890b31abe2a0240ac0b10aad1cc60ad89ff21661cc46af8a45102a13643874815869a2f840ad86d523fa1d2c39288150a52147453d8a8914d229fc22a86ef08c215ac41c883b103e20b424584ab07260efc28483e6a1670d340ad90b2902b056c40a8516a1670bb485951db82f60c2a8dac6f70e85466e1098ea4a2ff11cc86c516985da35328a5c2130b714176410905d091942ce75a8ea4a0bb03e41854d5f85f2357a6d1c52b169d357e3988eb914892f66021818c948b1cc41a6815b148a14a4549878f19361afc5ec4c9b868a424c1a04c4b876616e25eccbe722d12dd62918bd8954f18e462549ff8c5e0d341d589fe954313c438848df8756108a398c73115163e441a6815b19362dd4398905d1abe2a848fe8aa314fa138446f8529151229ec22a856b14fe20e4230881f091a122c07c839321e2063402085b891bf0d340ad89550a2e237c40a80b722d12a8e28f851d151d2a866af8f9102b6326c5ba87310daa29142948cf1069a1d5c3928aa303762a8428e84e1228d2a8e1a68a9322de02bc57c4aa1951e2a845538aa30a3e45fa6afc73115012eee31d86e90e55217e43088a10e551cc63688f9119362dd40ad885f17761cc48fe8b830a3a2ee45b98b9108aa136c430883902b60d3486a856b037614a40c589550bca145a398cc9b1f222dd452285291706147443088a1177a2ed45dc863b0e620d5c8cd4bbb90be2e725bac15b069a42ca55ec4450809217e0ad8c9b1f220d345ba91fd1abe2af46d184e10a3a1b44461904f08aa0c8486a81bb031203e442f4b758da20d340ad8c9b1f22291429490b3157a466c1ab91b50a3a13847948b7522962eea8dad1811e522e128cdc34d02b62a4c1a086c505e60bd47648519016a02f4769915b0aae) (ReplayFast.packedGroup 6 0x4d6621f8d06a6af065c0678784a6ab1b3c2928860a6a717cc8215351806a3c6a9a7d10704bd4d360d8833b1f313d3e8838ec0859f3d3c167534b86f610dc1e2534981e204d29a3c2eb06554d160d98164a68701a40338d44a683076c13587c2a67f0a8c1694e0d863a38326fbc6310b6937d66fa8df6a67b110c1c383dca6770e3c28c85150b724ce61c08abc919f188c46753378882194a1bcc68b06f2492a99ac3fd0a314cce29e8514a6632b5c1908a7aa65f04641884e218196388478d532d858e19da995c42f08b54ca6024821ea64f4b9c1b45325a50e00b4082830aa6470d2418750238eaa408a990c2130b1a0c2498fc7230b6d4c762f986cd22261a94459531b823212621c2c629042626ac74585b7061a0e14023810500590e3e36085150a320e3c55e53198486186a98bc6c50d7e1342988c4030a254c3e1638238a60339b411c52dd8a0a49ba903c585108e216c98085aca23f01247294fab907222842b586830e553dee2a58ffa9eab1b3488f4ef3854a481a76fc25b049a04da74ac1a702c9395e0688f7a829b00cc06f81690192053496e8f1a9c3b0c747794de7886e0dec1e14db784c6097c0f786169b17066c0944d1983463eaa61fc6130e112536313858f187d233e2c786189177195c34c479fa61e006449b478f8cae186200cceb90031129e280870e83031dbc78d4019a61e00620bbc59512b5006649b850900aa051400c893a816f1b141a04019816e02cc2ab8921004200642538123123a14ac68c878f129a01546db80571c3a051c18e81770302379c6c580c300623d52253c0b70166155c988891d0f1e11ac49084a71d2a40b446744a78dce11ac28a814b01f2016402b805509be395c70e8db7094e3b7c45d8521028e06ec0b8879f0ad922ee235902d11754c4698889209d2b059c02a8e95028d4c569879313924224dc3c786f10dea24ec988c52b12394c3e78388ea88cf037423384aca61b088c2e7530b83ee34f2917c51f245d4c26174832aa60b13fc83e4edfa60a3b7c18e8f3a9c1b0c6c7065307875e39a2982c05700aa36a618d83191b514c0e17487608ecf1d9c3835301a20a07cc1218296a03b207c72c50178696405a4b6c95b04aa272a4adc6272039253624e894d12b6136c4b64e33855238ca1b1c19d06c510e62948438a577188495d52418e9a49027fbc0871fed49ce1a89272a5ab18c45ab50578c5e415a6f6c34b1bd945b6312916ca023147c8084a6f8e9629ba843c63125a93ffe1a490709e2b1b448434e5d809e3c523ffc04f0ffd000e72e8ea710ee004c0018ffea1fb019c87e52ffa58204da97ec3d709e60fa297dc2dd04160902974c74f25d129be3788741059229ba97cc34f04160c2297bc6f70ce61d0a97ac5b51356456a979c34f0e494bc60f985b0a5df13ec24a50318cc640c2976c20b1d494bae15e90eca5d314f42be4f4b9e961a5a44ec89d22e1438605c80bb0cf50f6e1ed865f21c14b9e16c92e58cc21a6a971c6bd0d7e03da970c6290772428a96fc07d084d0e9e2c883a70b692d165a28a809c97392c0c352dd8f2e1daa96dc5db0d8d4b660dc836e9ffb144c28c8ffd036602fa93bceb324ed4b5e0998146a2c70eec8b152779cde49dc01652d58b26081c2db52d38caa198413352d18b26300a967c02d02ae37e2966c47307214b2e14e829f05ae099a964c52b1e054b1e8868c36a51f087494752c58356326a80cc247203109ce1238272a58714e484f52c1869a418295fc11322b14af61d3846d09314aee32a861895631bec55852b9a572300428f8bcaa57314742918bda980718a42db4bdda5061a6a5e6cbcd1806148c5ee52b783720d02516ca290a3a28b28c0c51d23014ad60ac818ca567056493052b1856e098a957c2b7057a1862956c2b704bd4aae1238328a55301242da52a783c20992729c381005910e621c8e52958f2b1c50c52a58bfa092a951c6c5061533c63688cf0a51f0d4494750df9a36437a812d0250a314a46164867e94cf4a4453352a1895243f294fc58f0c52236430e81e125154a761fc8422a53711e40ac929b157a146294dc5130a2a10140ac8ea2a533055428a5277a4ee042c1a6815701ee04ec0c4528f9d124a1c947529786fe4a1a94ac62904ca4a2c46c529381e21b1a563ca79048e2b1a948cc71048e2d8a947c10906154a362db86c306114a2e30e865b04bd4a26084802ca50f0bbc178802ca2c70d441d39162a50b06dc0a35283815e02c433f5281889a1a6a93fc17902f605228b1c11f22c549f659e835d15cd49ee0ac8518a2c7458c18782ef005949e6571864315c12d765ae864316b12f3628e851f179905460a88103038e061a93bce6f005a042c24a5275810e109a939c111062149c63689018a4df073c2bc526d8dfa1b1a935cb2f06ba2b62934c0e901d61b1a589c6dd1625499e0d685569933073464c5265831604f40c6526381de134a930c4790a2925561a9858f0c4e095430c815b12aa25641a1525f83720dc2012c019004a01641de83e6a4bb2dfc26e8b8ca4b711241f45259879e0fa2595c6dd0dc62caa92bd0bb0311494e1219252a4ab056c28c525387da1812928c0af015a0dc2927c1cf0afd492e2c285fe929f1b74450894ea4930aec1b8512f9fce2a1a7a1c8d50cba3b942a2869b06ca3d0a461c8c31511438e7f18308a167)) (q (ReplayFast.packedGroup 6 0xab41578d2b1a7617542ed94671a3a12a4a34c9591a6d519e09a80ef25253db60268897107e34740c990bb1a3d3ac606b8d211a6600d4a2285bf03e61da43b887731e12214c40d8f6d1a4a177469d8d390d0617d475893e526a30f7c69a4f6d83b60aac11344b599f6035c6908d33018202bca338d25096a51a411944b5818233ec06b8d2128ce34940578f6d1a5e12d41194f6d81ae348467d819500d2013469980c1016202b400184a926a2127469b87690ee61db441f881b28a20abc6958d3b1f521cfc3408f6d0aad12d60608cfb1a66035c69094671a4a07a40f5802b032a01340588c8107ba12d424e94291a6a4d4469b85690ed21db441894510a6a34ac3939250a8d332042178431086634c46978d3728524cf2a33c19505561ef2a32c5c11a71518e24e84a9288d512e0cc8d21289633eaa30d459017d517e3fc8e751cda34bca2ec5bf0791516e2638d36a8b3030472b54578c26146285bc33b037242daa2ac7bd1a49514e1e28f799ef23d42a28c069055a3c9a866cf572199513e1e2944d8b8e34e2a25cd2901a200d478d87690ff23d6c69d844d088e34dc6988de70952128468e813b1a69512601a9008a88f04d468e42499d320922a22c0cd1e35510e068868908b951063a68a08a39701a48e551a581a20acc9ac4eef8a1e34c2756cf1b19f5227e34285c3054a227c0348067001a349c68f8ead044e0cec16082690f7e098c3f885fb0c9d227e1528051113e1e0c8d28eef03ae077441a8d2304d2349c32788d7216a3b042fd833713a9501e2e19155280d50fe1658221047d4556000800d22a950f6035842f00bd3dae3b48f509caf3d4467d4e339ed63472700c7270aad1f6669c87d19c661704154868701a210c43ea87d10fb23c8c3f9881b217e0f2470086511cae11741ba837b0a5617ec2038d31157a34da7adcd2905521a1c0688d39287a20043b88f5b217d50f63eb82d2a8771a0c699543986620d4c7605437886a03343438fd11ea150d61a9807b031d50ce24a902d213950c63a690310d3950661708240a82b1774163844b282a50627aac2471ea950be175910ca78b18b416e93c4a82b50540da81ab09e6051aa16cb9509c22dea25dcadf06ba2cd225ac4bb096a1b1aa15ca1b144a0d7451c5429897e131444454158bba505499e84f30266051c0d681a7213d509e93e8bbca84b49f493584e128472b741ae8b32a8070d2ca0154218cee0902a0fcb8313be03fc545541d82660512a0dc74d26e15056a0a85dd058e112ca0cc3dd005608caa0bc5510e8950562ee82c70896505438d862126e219faa0ac5dd058e112ca0b874d282939ae0668e6b2655505e2ee82c708964dc4a0ac67f0c3a07ac1195413805607ac60183bca8230ddc85f540fa3e23162a06c4db1705037606e8e5ca81701241de4123807e048a9d1c0430daa1b5c9d15409808e048a9d1c38127454cae204932aa80f0acc02f54059d4e1dbc03047798ef2116a6d7c1612409004e3bf87ff00260f0a6d4cda91b5d500e75581b1067d50060e58578a7ff072c2bd53fd83e637b29fdc0f302c94fe60e79236a7d34fa411f53f787564f729b0c3ab26c1435628f90d4a7eb14ac255457188aa15c29f9c07101fe05d29f8c46109ba12329f7c4f720bd4fb61d78c2ea68303449a053eb8e9a0cca9b7c74d26dd4fa610582e28e8f1b343a34e858c663a129f3c6bf0d861782905c6bf24154f9669185a91a594de637b859526f1309e3178c26a7c71c743918b50a7c30eac21585bd1e2e35429efc02b00520bda9eec62f0b694f6e1059272a7b318b44e353d7820e04c42748144a3a70ed48e99056a7ab149c4305345805211dc490c519268a144a45ec9210a4222f24e7c9cf22ed4f4e1a5827f05760d140d880be940727dc28e8a02a7a3148428e89eea2cb10ac213839307da45929e7c34b279a09447f653cd805a058c6fc53cb84aa0bd40b18eaaa79309541a58ded278f0a7406a808aa78b0d3c1058296a78713cc0a453c1872e45da9dfc843129d4ef62b1819903894eee1648618952f2a5c55253b983e609029dbc221046d4ed629c8576a7670c8458d53b18e321c7c3504f019e0204aa9d7c32115b52a5e1cb8a96a75b03340658cc6a7573dbc2f153a9888a113430b53a585ba354277ecefd0b5532c67bc8060995f136465893a5195d4e9e35b84c721764cf428c53a58ac215a467453a3883e0ef29d0c0ff152d4e7e1198236a247160c891539d8aa63f5a74dc0bb0e321c7c74d539b8d661adc0d681a909a14e66163823ea72f199434c49958e321c7c4ca539587a60fa29c9c7190e3e418a9c8d2eb0d2d418e6aa906320bd4e3e38c938d83a615fa9c5c24706594e26374835d22354e1e31393858b2a18629c1c5950cce1862903c2cb240d4e0636b8e84a6ff14649bed1eb0a25453e31b914ea0ef41dc67a537b84a23aaa9bcc6670bc14dde10786310b6d4dd61da8492a5d71134975537387fa35ba9b8c6f90aaa1d129b7c6290d2d4db6226844520054ade0d992b6a6d71bdc33385e2946328c45d58247166d4cfe0658689267d4da6391818aa6cf1b5c3924f3b8dce3cec3974ecb9cb21184765536586ba0bac19453638c76180295dc59525754d8631785bca6bf039c075851490d717b431e86e510d54d7632a90029bab01a40338dd4a6b72ec459b835d15c1) (q (ReplayFast.packedGroup 6 0xcc46988443017e0aac04e80290036009c64082af0552349c69486151ad208cc2ef82db04be2acca33813e86630fb4155809d054200a400d8021004e32041198cfd0b2a400c2ef8d3b11b2187c31286271a720aa412f8d291d6650ec11a86c71a66348c67d8e6f006a39ac1de8d2c8557027415080db0042000c1558d3b056a0abc1548d2b1a4e34a47a08ebf06760c8c13d8d1f1a460b6c69c80bf19f600d4699845b288a34bc3b484490f2a366469b42b188f203da155c09d0542009c11982ab089634bc2238d3106f6113469b809d014e036c014801b004232042df83c50ff61e5c15883231d66366405080f51a3d0ac615586710542009c00182671a4e0ab41b98d2a855702741508021004e000c05f82ab04ce349c1518d2905623ac432642b185c219e2155c2a100420274014801b004e32047598479046602862ea92da813b0a84014801b0042009c0018d2505660ac415282ab1a7634ac6948d271a6602746b480bf1a4233ec0508eb306760cc41b7826123ea3c6469190c50cf619e401a8d370e7a158c23c85bf014e025c64086c70ba634bc80484591a62101c8c6436f9a4a0aac69382b11a56028419d82b31a7611e4a2b40a19a4a000c15082b106d234aa04ecd25056234ac1508003013a0dbc1598d3b088e34c42258d2f06f6113469b82ab1a4e0ac469580a701b60c8c19d8d1f1b321e64791944e813b0acc69d84471a62112c697837b089a34dc1558d27054a34a41588d2b0142027415080db004e19b4130826704f60c8c19d8d231a3e07646cc87990eba00d467d452d8b860acc11387bf10361fc429644b9806a088c0018d391b163c6c7b787690ede035c41887ab280a34841118003190214d46958197277a1ea40e28d371a6a156425c85570e760b1c761802701de03c48d382328a6b0b1c0018c8112b2494469b87270e7a10cc0cc85630a6a1274a3381eb0baa08ca6c5c44b08b634ba445c435056a3c9a3ffd4431a711e260648f1a83230abc95240e18ffe0f0a001cd330446000c2198d3728ee33ea001ccfb1a66088c0708d250006019c000800b1a3e06bc0d88d1d1a563d847f540039a66088c00180e11a4a064402f82b11a5606d40d88d1d1a3e3d443b487891f5d088e0668cfa800733ec00180e11a4a0ac41118d2b28f651f2001c5bf000634d46c5800123ad000e0018d2f01c234940c880bb01720f7c69c8d2d280e00dc69d8f7d00d201ac0338d271a62347c99e92010c2606c4a0d867e800734cc0708d250862000c68e81b5035234ac69082b1019e33ec0d3d44d0eb5000e699843101c234940c881a71a42033c00184a91a6e06e40d98d2b1a3e433c158831f00ce3972001cd33034e348421880cf000633ea0d3cd330862038469281a7035a06ac67d8d1f1a6e34ac06684a91115362e0708d2528ee34dc7a887690eda1e247188d2b036a06c468e8d1f0946433c6c551d781c2349402881911e1e019c68f81af0362475aa03c2b3280d51fe8838266a8ef03846928191036e06e468e91c31a55475e7198d2a9fb3099c785c323029d0386a3f878919f60384a3b8fd91a5634dc3b787ab1e1634849de8d329e1706a4a368f0a8493032c67d40e1a8fe1e240c881b50362475c68e90cf1a5e03840948d3b049233f2a40c2cb0481475e0c881b5036206e468e90cf23ae34daa3fc7691fb233ea169c2a905a53f660318fd91a513c2e0d481a71e1551f60da81b11e173c2c68e547b9d4e1dbc7a8547988663df2a3bc1b7035a501668e92a1a8ea348287ec4351a6521de25483c881c303840d588771a4135863b487891ac1038667d8d2b056a51d469081a7035a347c69b844121fa00d4691823501c2032c69450fd834e433ca028d6090ef06e469b84410362347c033819119f6032443b92a121fa34ba43bc8771a713c2e7858d1e85a71a14169547583764f96092813e81c3038403381910636397243bc0bb015a02e40598cfb012e0abc15a82a91a4e34ac69481e722ea06d40d881b91a4234748678d37046a348c01a8f1b0ed21dc43c48853046621dc8ec85bf094634bc69a83df27ca50ec2fa50fd80ce43f47be84a3006e34d41ef8d2ca8e7016405f82c505763494a1fd43f1a5114b6159842d0892110c3288d371a6634c4066943d0a5a117285fc5c119620f22124c1e71a4e077c6918023217e177475882491a5d42fe0f38d2703be348c24e802b00461fcc69784a9094a34dc69a844d1d321cfc25a8d6701b13e2e2ee87f388960f72326c2351a45128606b8f8a88b710c401a94450ee6206c3b888530ed21fcc3fc80cd094234ec34185c1217e117422d85f51c5e3c7c1bb851f1a62106c222880b1a6e2154295864d0ca20abc80644a1806a51143b487f9088e11346988d371bce12842548d351a3a00d4a22876f0f5604ec69093bd819a4ef2a38c2c7089619e2a37c6831a7151b618d8d1ca8d7018c6944fd9846a3f64691477d857e349c03482b91a520b1c69d804f0542034421a86870f0a1df43f887970c9e19442fe87291a6234dc2878d1f219e3db6193814e825b0684027831f001a3c9c79887b9002208aa006c00b001a04b2758ccfb1a72030401a8f1b0ed21dc475887d71a520a8c13582d10d1234ca758cd331d6210c421a8d2f0bba34ea758c0d71a4234cc06080ad006a16fc0348c811d6234bc717849d1eda) (ReplayFast.packedGroup 6 0x25664080950132349411880290036008400183691d6611e4051412980a20c7468e409980a2347418e805a812b34cc014809507ba11d40288d1d012e008464080991a6e12dc2628129014a06540d0819b1a4234ac68f8d6901e634a436390b70b02053c6934181806e39ac777414f99f634d41118c7f1a720fac7a8868907261dc43b987d710a6206c168845d04d6159443c88450e0a16bc2fc4129805202541ee805119f6088c24e8d1d01b651ec09440998446014468e81a3086633ec014809507ba12740288d1d012e036c09481810efd025602d80511a3a009c05e8233063a349202dc0511a3a013c04b80db00b610b42248443089634dc6988d331a76068c03582230f0a3cc440d84a31a6a0f7c6968d390d064caa02dc0951d4e1dbc67d805b1a4a0264a35412b84923d4204cc19d21fa053a02dccfb012a3a9c3b787911df6025c002805b1a5202640ce405b812e016a002d005000a089204ac0511a3a000c0e28d2b0456025405281a3032a066c69b8d211a3e03cc07a81931a4a04ac11490dd28e504ae0288d1d01b612740954229833a34a404b8029000632041ee85bf0ba608a469d87bf0d0e206c3f8845d0ca215647004193812a064a115c0511a3a036c09341c580a2347406d81a1024d06760288d1d01b6067415e82b905760adc69d8d251a56349c69c85c3232e3bec3c88fea833b014468e809701b6008400180bf0182035c67d8d21032a049c72e81819d4e00040c0419380a2347406d80291902068c0cd8d371a3e14340798cfb01460f7424e8f011ea1053e1988d3a80bf51b4028c05100be34ec1638d25059234ac1618d271f92014402f8d3b01da347c1648d2b0586349c193819301b6053c3db405f80a2017c69482bb056e0ae46958d271a4a06743db81c50b7e0c648cb41c5833a1edc028805f1a520ae469282bb1a560adc69381c51a5e0c6444241c580a2017c69482b91a4a03b468f82bb1a560adc693832701de0d1c31b80bd00520f74757900b1a6e34e439485c316b506760768d1f00a2017c69482bb1a560adc69383270326036c0a7c797029d017e0ce8d2f00be349402880bd005208c409883dc833b33ec02680ed1a3e09240c98067012e10fc3c187d704920b4c69c405f832601440768d1f00ce025c02f8d370882175412491cb1a4e0b0444d8d2a80bf43f41248193033a34ac67d819301da347c033809700a202f4014805f1a5e172c44d405f898e0f742df805e833b092444f8d388327014405e80af01da347c04b8021012a067c0ce8d371a563a641628d3b19f6349404e93591a5d0276001947280a30274692822b00a23484250943e80a314dc69d90fd01da347c0c985df0a6e34ec0108003045602fc060809d1a4a0144033809701b6009c05487830f3620d40e291cb0ca6349c2fd8fd88bbf14dc69d809d0baa34920e2c0ed1a3e064c393809d1a4a01440768d1f00ce025c0108003045602fc06080a90f36071469580db1e160dca2ebd35919f514de0e28d2b01e203b44ac851486df1da472b422b855610b404e8d2501da347c04b822b033e34dc22684491a7634bc6838cfa845703b468f809d1a4a10b4033809700a23c9c3b68e56838b08ac3cd81c501da347c1ab80f101de009c29b836f1a4d14de0ce80db1ed90dbea2b836e8a6b10c46994363898e1fca115c76f01da347c0ce8067012e02746928051055602a40108003085a51820e2c2ab1a7603b468f819d013a34940288067012e071429a878301523c9c77d88331e4608ac24e83631a5e172c1e580150ef50d8e24e84c70a6e34da115c0ed1a3e019c04b819d013a349402885350f0620d41158d3706c617562e18d3886c71ca404b93370bf60d8a115c09d1a4a01440768d1f00ce025c0ce85351e4e3c8c3c18efb00523f5469785cb06323ed4115453581de03b4220843f087634dc6978d311d5e4cf20e2cd3b013a349402880ed0b7e14d435d86fb0dee0d8c87e85fb0b7e34ec68f819d06ae019c04b8029003600840138783015220d43d586530e5234dc0e2844526da187c39186271bf2097a0e2c19d0042000c05f85570ab2074c0e28d2086c703b468f8357013a34940778097004e0dbc693831906c514d669d80ed1a3e06741ab809d1a4a014403380f101de025c06d802719021b1c2ca836f1a4e0c9c87e80a90f36053a1b7c267234609821b1c19d06ae01440338243064e465c1a38ad10f761ee43f78f270c920d8a157c43f19f651943af409d81e203bc0138c810466027469780a38bae177c363409d990203c407780270466028469d80ed1a3e025c1df809d19f60aac051819f1a6e11146988d330a6a3d6a155c2231a65028e64080a119f634ec21f85bf00ce1d7a04eccfb0042000c05f80c1190203c407780270466028469d843f0b7e03b468f8067012e1d7c0108003017e067c0c98d371a4243748768f5a812f009c64082a1013a0dbc69d8233012e347407780f10141025e15082ab06de34ec013809d046619a433382af1a5e028c06d8097000647640948d37093a12942ab8d350ae64f9204bc2a1004e027411985bf055e34bc05380970f263a9c401876f078a001c75645359a5e08cc11a85bf1a46512467d436f856a34ac15782ab013a0a84013800304664de41b842af813a0cc469d82b5055e34aa198c02719f90abe15080210006)))) (q (q (ReplayFast.packedGroup 6 0xc06080af015633ec0068c81025634bc25e84c30996131c69a88891a6e08cc67e83d91a7600b469c8441005e1a140ce809c8257000c0608cfb1ed61fe40d2849d025634dc00180af025a16fca10412d887a1fe41e4412b834a127400180af001a320426084c91d86222486e82330862517204ed0dd0291016e26f84e116ed000e67d812d034e34bc699805b000611242258d371a7606640d18d211a3a04ec69a855f286d000e0d38d2f033e349402d809d1a3a0684695800300b2434c693812b0ed23c2470e409d813a06960068003026904ae67d812b025902760d28d2b034e027469741a580b6069c69781a1034a0b4a02dc2231a4e016c0d38d2f00b204b40cf8d25054a33ec124804d00060774793806b1a62110c05f82c31a7608a42df91548453067c69285d51255088e02d812d033e34941528cfb049201340348f2703bb33ec02f812c838b0654690405b9a66071469b812d033e3494152824919f6077402d8d2b034e34bc02c84351d3234ea0eec1a71a5e00340018135098e34dc0e2c4331a65069e699812d033e34941528cfb049210c40d3419f833e0b1c69d812d1a661a1c21a82bf1a4e01a41628d2b0542015c1248cfb001a000c0e28d2303be1f6469781dd1a6e02a42df83d7026a34740d0877c83bb33ec026800d034a51e441f802f102e0aba0e2c03504d60b3c78d419f9a66015c09682cb000634e405f819f038a34bc3e882290465067e69c819f07aa34ba0cfc5bf19f604b412487d11a76111c6988f791e3d04b6694812d1a7106762af8fd1288904b667d819d0b7e04b40ce80030b86171c69d8d2f057a3dfa0cec19d00aa015c68e8d251212067402c805724160154001813f028a14140ea84f31a9a1e7a0cec2231a7633ec001819d1a4a067c7b88d2705563e8c3da419d833a000c7b783d51a5e0acc326419d99f60774096cd25025a08d469182b31a5e067469942b399f6116c69941dd844634ec001819f1ee2349c15587b51e120dba0cfc2b319f610b4155875b1a5e11242218d331a6e34c4341943d0a5a067c0d281dd1a3e34ac693833b21d60764691422399f6000c15e8d33017e088c216844b088e11346978d311a6e3c7c03588011e463bec80480351a4608d46928e310f6a0c9c6958d270cda43ac46b833b066e47d2193c0031c620dc469542d3a8b63472157c02d06fe0e1c696932b1a6108ae16185e884530b2c69d84471a62113469b837b00d6014c111842d001a000c0ef81e71a46349c151944b1e4e3c8ca3183c2838b34a434482490896110c69d8d310466077c0f38d231e5a349a0cec0a91a6e10cc11182351a4600d4096844b088634ec6988d390d063c6c73587731a5a206c22e855f26a102a6224812d0892015c02680031a5206741ee84c71a3a04ac3b681c5015202fa0e2c223058a0afc1638d2b1a4e34ec0d08069111506761bf8d2d006e0e1c6988e6b03271a2469c412d800603dc7b741299eca1f5207bc2351a4600d406b8d211a6603040068e6d0972349c78d8d3b096a1dcca378d1d1036224c7618d36815302bca10409781823c6a04ac00d00061274252944680bf09247b2405b9a3a068471940518b1e16ea006c05b1a5e025468f800d087a10dc7778d36801b02a40968d3b01ee0aac02f80511a3a025c06d800d03263482006c05b1a5e04a46928021025a34ec0068d3725d634a467d944d1de5064e0ca877e825b016c69781291a4a0aac04b85d68153017c0948d25001a34dc04a8d1f00a2347404b80db0a1e34c403582ab015234ec1648d2b03423d9a054c2ab012a347c0068d370a1e34c402f81291a4a016c69780511a3a025c2e5812d220634ac2fe82c11a4d017e155805b1a5e014468e84a51a6a12740948d25001a34dc04b805f032a06846908d2b013233ec9ac8d3a80bf014468e81291a4a0c740068d37012a347c02f805101523472094c00d1a6e04a415f8d27058e34ec0348097057234a412480511a3a013c1628d2b03421e1440480951a3e016c697850f111a34c2094ccfb001a34dc04a8d1f0a1e34c4013823300b634bc1bd82ab0b7e514a04cc44d0e7e359a02fc06b1ddd003604a8d1f01ea03cc02d8d2f00a234740138c8109520034692805f058a08cc0508d3b0132092469482351a4634e467d8035217d026604a8d1f00be42e4693806900a234740d1805b1a5e12a404b80db0efd017e1558d2b00b634bc06d80511a3a017c68c879310061e340068d25034612a40278097004e3cc4a28800f1a4e0f2c15f85bf04650036094805b1a5e026469d85cb00a234740d184a9012e036c155800d1e61026604c8d2900a234740d1805b1a5e12a404b80db057a0aac3bf80f7812a347c013806900d6349c07b8d308133026467d414f8c263d7204cc249013103de309816304cd02660288d1d012e068c3de4095812a34940288d1d0336025c15587bd19f50256155809501ee014468e814f058a0264695414f812a009c11940f780b634bc013843f1a760b1c11940959a66025415585bf00a234740cd806700b634bc027809708620abc3c28d3b100621dca3440a981b6025c72e40959a56052c02d8d2f00a234740108003012a0b1c054842d086202fc86e92a0815301441558d1d0133066c033804f012e036c0548ea700be049a04ad2e327ce178436080f680b7016c04a805f1a55) (ReplayFast.packedGroup 6 0x341e1a692ce99fb18849454cfb8c5a4b2a525c5211495323e365902099031bcc2f14c7f8a4a40da634c01b25351cc629187308ddf1b443774c4b8a3e36b25f9c74d22cd2d6e31890fe95a311a42894ab3808a3b6a3c1c04f03421e0a50fc2c30c26404a501c6290cbe0f548f249e98c5e237a3dbc5830bde13743db496991aa132477249098a3e0e5c27090769077046482743ef8a3a432c1f7448b88be1b0441d848a8edf1dbc19648d78a9647fc76990348ae3147c2b848ab8b0606642f68c8f054d227e3169380913704dc319919e9133223c3f19346912f18cc19e88ab1d65224e37d847109e6287a446c52b06ba3caa442c6d5227521de36f85ef222520fe0f08f5c906b153c7eb47b78f6e3962419c3eb1f4e0fa2418c751242920660a58518902f0d4c9ec480388d6486224bc1170762125a400d19126ad1ffe2c691ab0bc20b1c3de47f18d9e445a3f7c42115791f769a48fbb09291f6612883448faf0e7c24947d58a0a05223e8d05b0e0d1efe1b283428f7b113433d47bb841e4d8234fc5230d3d1ee636a8e5a8f6f323c2d543c384060f0a3dac73d1cda0cfa0b8c0ff0a4a05c23d4c46117251e7e4628a888f371e6c634864318dd1e6e31d863d18c91e667888bbc8f2f31b4639863918e1030e032804d018647023cacffd080202fc3c9c54d253109e603885271cf209e23c8c5950b32099a3c6c0ef05ed1dfe1d58e688efb187430b82c30cf91dee9c886a08edf01a4782475f872e12423aec2e905fd1d6e1a6815b13a91cf616282328cf306c41b846538c4a467a328c1110291014631180508c9b11fc741464985d621d22fcc54b08e241322efc1f710861f744f485ac8baf160435291330c31175607b86c12669066626d81988b8f39547d845c38d2a1a4c392456588d60ff49bf84988a6f1bdc2a286710e8114d602c92968a5b1b3c84044c9858a3f0a263c6f70e89130e7cf8744898306d41628368897b062c01f818889730114020818c8907091c78e40eb81d6120a25ac601224a0ca2251cf8525220cfa250d37d1f29116e01f808a88831d54846443389e63e1a1eec6f90e9a1d0a1eccae515ba219c56b43cb8c4a46f21e4c02b04be099416191e2878f167407b43c3a07216e21b7c62704aa0d2c14e433188aa1a2a193c62b20c10c7e316820d17e50b4e3a682d9272d0b3e97a89ab2072456c85142b38caa05da157c65b1f790aae1a79287061d0a9e1cb85aa854b0edc24c42a38b1a312a150c6a70a4a445a136c353031109260e98ff08453015c1638968802b00546b88d5304d635aa113c2271cc61a1471c42278d061a1c71f42258da2406204ec0570139088e234937482130d3c178810920e5077603885272435076636c92f283af0ea424d41c586a240ba0d3d209267506961239364833f13740cc419d87264bc20ccc461072e148c2454195a4ae04fa0c9c6bf1a9906060aa8556827706e42ab412d8c4e095430e412b8b3a097407bc3fd1f9d02a610b8121061d029e50185250a423002052c6250c6604da04cc71b0845025e3199274812b18c410791c680bf1e7c98a90de805f0b248774015802a388c1378e04802b09c41368e02801b19d433e84470c39002e31290028007107c3b14001802a34749f280010006035c69482a71a560a8c69382a91a760a9469280a7002a34740058d2f00be1da4a2f849d012a12a469a80991a6d002e00082a31a4e0aa469d82a51cea3492000c0151a3a000c0608cfb00020294006800b21b9003600a94048017515429a8d2f19f610cc21a8d371a761774054400585da4c8a000c0151a3a00140e2800321ba001402f87710fae005468e819b1a3e0004095800b1a5233ec85c8d27267e34e2002c001000a3494095800b1a52000c0608cfb009a3c3c0178037006a04b46964005802a34740028d2303b200343b48f09063a0892006c0051a4633ec01a8096800b03dc6948001002a34740018cfb025600140d181951a6e348486e805f0ed23c240068d2f234a256469d400d8006005468e81951a4243740d18d370336347c05880ab19f60034640850d027634b40c98180827701241bf802d03ae079411384c50b7e3e9a002c005000504ae03480671a4e42e468f40f7802a347400180c119f6035c69081950f79002e00a8d1d0006035c6908195000b030467d804d1e99000600a8d1d0006030467d8d2b034200048e18d248003005468e8cfb0006000469480d71a4234ac06082351a4600d444b8f1b00163582000c003018233ec02680151a3a34ac0d080011e4e1ee441f876901ee349418f800481ef005468e8d2b034233ec02680030182000441f876901ee34b4095802f006a04b669181df000602bc0558cfb001a08cc2df802d1ca60dfc69888991a5d04ae00a8d1d1a56068467d804d000603040008f0e81ef33ec01b80f6800334ac00a8d1d0002002c6b080f7800603047564097812e000a04ec1df2199005600a80f71a490056001801501ae0694095809d0ff234cc0d2849d086251341e440f7802a33ec11a8d23006a000c67d801501ee16fc69980d7034a1274717812b829212f4697409d8ed2017ea2c8002802b069400a8d2f098e34dc25e8d3519f634a402f88191a6610cc2af87fe802b34a404e8d25054a069424e812b0ed21fe4784944d044e00541e3412ba8d633ea04ecd29034a)) (q (ReplayFast.packedGroup 6 0xdc41b4873f0cae24b411f82dd0d260fa41f288d104c20e4c0078057047e0b7411e870d00aa0c8418e88eb194e084c28284f309fe4bfc49288bd123a1edc48c400f80b2015c02a8e191b56382c70f8d0d1c3609140d184a9087a03340074db180ae01546d88e128e1b24dc3a8871326261c327b9c6390d153db61e586c120993dae26e8e589ecf160c2f685aa9ecb09741a24bd9808e2f627b1c62704aa414c1a186b90d8606e43928f5312b52d7e3668b5e9ec3185c30e82c3269d3b3631783b523a903d607a90f089fb0ebc27e8ecd0e364262204c63908121a2a75dc6bd09fa3aea1eec66507b938f60dc917d06d53526277940081c31a0c3448e3c80273d0414b400f8026003c0704c2d80ca01ac6a447f580ce30b23c5c34b067d0e6e3c587f507353d6e36686cf18152c563708b149eb318b46aa4f4d89ee126a79ace6f09310dde1bb8f2580a610fc7924f31970e13745bc4f2d8d8e31d623c8f2c886710cc2398c7484db073c1364f2d88ee00b222ec4350d0e1172793c57f035a15da78fc74f0aed3c6e3a8869c9e1f04b4223895a9e170b2c9fe4f0997ea314c61c84db18393c16313859d04a61862780ce6d0c313bee1a582551ec53bce1a7820b062131365538c4c9ddf06c419c93fa9a6f166c69b4409881217fa76dc009206936c618e8db09d87057c2a6909e830f040c0c349eba406149429189ea9d63166c201861e9c6f39843428e369d5f31b463985ed18c53ab61b58eb319353a9e3a192eb0e893a4e9fd80b31a5a4a1a73cc39d253939d638d924e8f2f1e6c3cb4cb19f7e00dc6584e6b886e3dcc6f34e638eaa2856350842701aa396a45dc74d117526be3688a1502e9118e31889af210e456a153c523072e118c1534e5b884e3d642114e578e3a1c8c28290629c7f163c98341d789fe075a719c2dd1c6538e636690429c671c748424e318756348270ec667200537f60d59370885301b42144df38e3a1c8c35043d9818e0f626b3c3ab00a1358616e90849a7306ac26149af935e16d268dc243270d2b3631d912694f319ac80149afa072086c2de44d389a6270a472d0c71f411dd60ff820d0059134e4f0835d13610f6620683d8885f11a424943d9885e1dd2010c02109d61c741a5802106a64b0c7fc8d3902890086010847b06960d4c6b38471069e2d14274904f092612841f68dfd07b24fb478a43d9869e36641c9916127c61e7a010c0210df61b6c35d8d6706960d4c6d6834f04d233c43cc8a7923a2147444787e307b23cac294909f0296134c4728a751e6e29a2472c32126122b3a269c51d111e1f8c4d793091d250f661a78cf106961e6428e8861110249f4a12935b22324ddc25d402186960d3c6b380211b5a1e62010c471004214546b3834b06a60d3c1ec8b9d15161b444ef852110c22284294927d1db22b9a1ecc471004214542a685490a520d4c1a7871d0e461b2c36e8a7907b223cc430887911423b1c41091bf0c6e239464784d31f561a5c5c08a8913ba03fc248875d072607cc2d485bd1749239623880210a2a14a46b3834b06a60f6447994251e510f661a5834f07b229d41908ace89a71b2c1a9834b1386148443088a1237e18dc48586dd191e3eac6b08b3a87b329e40108353069e2b3426c84d307b23f0447243d988e2124c7ca8393069e0d2c6d685151a3611ec365854d0a9214a41f6886110f60c844508811237e18dc6fe8d6107b1134e23885150a52268c29084d31e512b3653c86dd0d9611c401085150a9a15242948353069e2b344d188eb0a42218464788a11f5646fc54486371ac12b3653c8471004214541a9832113621b7436585291ace1c74391852110c2323c4508fab237e18dc34b88c494f30d3c6b38b44804329e41a58353159a37cc29491eb1c623ca41a7802114ea134e1ae8a6880432b3453c8df30a521b2c1a5835323d638c443088a1237e18dc79486dd0a9a059401085492846134c26c8321191e3eac6b08ae489a70d2c1a98ff91be647ac53c8acd029614a42878e311e52508c3658861114246fc238872309a641f470e9139228d387631b84e107ae2cbc70e931924e138c61a9904f11e52b3653c834b1b5a0d3c7884a798696359c6d68bbd06a6052c6b3834f04d23a4c5ce89df15161484368888f0fc63cdc57349af94e626bc5668ab714f23cdc2908fac9bfb359c1a78fc123a137ce238834b06a63fe48224dad8e3a152c8fe86f91b5a1d126f7cdf31bde1a146fe4df38d121a0c6f94e2f8d9e1b4453e48f391e614947f94e2387fa109a70ecb7d0c862dfa702c4711e6a07542a685149c0714e48844e0188e2152c8fe86f91ff213426d6c1b1098536669988b729b171ff414a4d6b9cda08cc16388ce904f209c17f4d678e3a1c2a25dc4bb1751358678c8d3b8e3a1c8c34e4d1ba62a346a69cd2c30a723f9269bc59d113534d635f86b90d8a51fa699c6c30d7e1b148838f411eba178a22cc43508b134c61ae8f389a5f0d7476c4b158dc61b7458a489b820e045c01646538ca6226a219c6fb08651f7e37387de9a5b0fe49a24c69804e31a257cc5a115f134ae2929028886f10dc8dc449789fe125a694c63303b1349e2ee947081530d3c0544d258b2a4daa691c505271d30fe2238c3e8f1f18843c745378e9e14da690c6231f99347e37c939c9a3b18849ae4d1980ca4d0a358c6cf0d61) (q (ReplayFast.packedGroup 6 0x14ac28e8f3b214a429c07c9474a2eb31d428d44b18a56430c43081bb1056051c25883e89d2b41f48f6935f1ff23a540a351678dba049a8b1c62d1e321a825e1c5271785456e8f68445228d45662918bf88f2711c43c94db79b6e186a8a3c46b26fd20560568814a03b155c05f87550a0a4e32754c3bf095d119e80e88a0824f147429586cb111e225479591471ce220a441281970fbe4fc42308e5908ce12ac25681271d5250428aad23917f13dde3aa8f76a287094414b513ba7620282881c1212205126e2368e6f11360edc24d43338eaa0cca89cc75520bf18ac884877b20bd2ace5598498a26708ec02483e489630efc09284b0958b03fc5624bad8bde2eb288fc39f0059445e2929116a2334cf41f2511788c2008a881c10d0059418e282874f2102418a87fc6c10bc543f61cf889aa1df0dec79250ed8ce6438e33880bea1bf042c01649fb8a561b2c4fd50dd8a3e14745e150d3a05e3cb2823c477208d40a65d1909b175127ee4308faa904f118407f8827091926669e8852513f525b61a5896c81d703ac4cc447388e640a2345d3410d15138e22a8ed0885f138c21745d78c42175a867c4030c2d4336316835323994326043818aa18f18ac8d650c582d23cda85fc11922b142de31d8f78a1471654868466b8cd219ac05f50038cd2468422190028c0b441c132440f8b0a1f9c3f488450f96216c2d79225081e181240cc3ed103142062a393fea0ef408418650738cae1a5a836c2472209418e9c680bea0c31604796505d848e403282dc2d505b602fa822c34f265e0c2c10b82050d8a454c7f24e8f815e3a3a821c6f70cce1d222a9c553017d3e1e1fe8f86a0733a0477a8748a06f05240a281c702693df61a98f7c9f3f11847cf4f4391aa151c7a1408f81aa023a79ac461222d003e0078f34a063003c91e48f1801e23c2796c00f1e5931d60078c748867003c2194d37801e34da559c00f15653a9e0078ea68eeb003c3ba489b801e226a231c00f08c5395e0078e569d5b003c7564795801e1e523bdc00f0ef5225e0078896953f003c54f45c7801e171a155c00f055503ae00780eaa05f003c8f05029801e47a2157c00f055d408600790cca033003c88f402f801e00ba805c00f2861402600793d29ffb003c9e74ff5801e4f327f9c00f20713a6e0078e9a9fdb003c7f64feb801e4e4a1c2c00f07093f9600793249fc7003c81842cf801e0b3a683c00f1a0d32660078c989fb3003c93b4e53801e394a7ebc00f251d3d0e0078f429fa3003c9434fcd801e458a7e5c00f1fc53ace0078eb29bf3003c6fc4c27801e309a7e4c00f22b53f0e00791749ee3003c7b84fbf801e43b27dec00f21a535a60078d689e33003c78c41d1801e074274cc00f1d313a260078e88817f003c05f402d801e00b2737c00f1cdd256e32b874d12b6095436186bb1f963aac28787409f7718b44244fb589b214b27d8c62110913ebe2cd917e9f5b118426e905c9f5314f48264fa389b628327d0c1f322513e7e2c186eb24853e667cc85169f2f1b8423082eb00461b848894cf587da1d1a3e6c523072e242435286a70f9a16aa34fc69f19e93e1e3128e1c9eff010c7ce4f7d8c66021c14e4f798eca481c3464f6b83e60c327b1c0870319105e3418416992b003c37b874f192a14dc8fd82c9230d3c1e2ca86670c3d395637b86671af6387270fc00f0b1e0ff47e7825d1c3e31d41dc8d209c3f003c1fe858f1f9e097499a8e131d7a0cd41dc83a52799386e1a58f629c331b0c4ac86189c27003c99a8163209a0ff4310833b0b8e186c74c8e0b80f2109a4e5c255139604b26d8c615068936ae95780d505c5329e653833b266934362268f96994f18941fe80f70c3616547d4493ba09a4dcc360893787fa03dc9a685169263003c63a93110059245629e86c10d76144c3078914925b0d348364929801e3952492c53d1e3d2476082890a9233199c0bb49158a7a4322485c00f21c5241600782011fc6166c79648fd83aa23da45dc621117523ae333917c91a3189c39248bd90120fca1e1c00f07851c3e00788f52082094463a44c78dee131c3a083570c6e0ca435686008e1b165433386190e3645f234ac00f02364a22349c7550d2d168e23087f0887b0864318928c838b047c0e286c509310a9e313861883470c3c05ac6c5092902ce0f992088157084c904405f8726424202cc353010e18cc14f40578e9e46d202ac5251ed5008e2d18a0c8033047c1a892a30931003e00c800f016a02ac02b93e900a9006600c89370a121c3c389805e8033003c4988019125202d4055805900ae015411f81f305c6083c4928d3d108e221c1228c328033003c05a80ab00ae015411f82e3041623ac7fa914315420062007c05503e6003c494805500ae01642f48655125a46c449d920b0e1a02d40598023034608fc97c82130d261a5413089051df224941f289430b0a0e4c48585af06ba4efa0d1c8eb1e0e1c3202ac057047900963aa869c801f2414007870d016a02cc02b823d034601546d8837106d24fac48a832111d6084c7ff8ed5124a03e448c80250b06136415341a383461c32007c70d00ae003c482823d00aa068e2f781a280ab015c02a831b063236aa007c00f12090c7631688fc848b13641f4400f8e1a015c00785ef047a068e4928213064223aa007c0b50166016402b80231b62) (ReplayFast.packedGroup 6 0x148c4f340ef80aa03bc109911481df03bc2d4c8d51dca06e432e89ff0dee12c49208835017d12c646a8ee5037225a4199c369057608fa077c0ef00aa1b2c4ed89911362278444787e3034a16a44e140ef80aa16a438280ee862729ac51440ef81de0154365870110f20ccc1898b3f17522edc1758585217e4bf443287a917090c4e85f86cb111e1f8c8f5870125fa12c418989bf24d50cce43d87cb111e21545678adf15c6286c2c282470666447456b863700e244dc34d40ef80aa03bc2d4c2ed06923a947ff89b91d6a039c33082311c9a3f2a077c5a900aa280c120811909fe29b4449823f040208440a2869b015a39bc09a80ef2275280e3658861114216a43808a03144a09f43964a038d96223c42a8a3910f6211c38284bb0482280c0f98b3f170a2edc8728f97072644c45c94a39959e2b7c5718a1b0b0a091c13e86008b53015417085a91127046427f8149028a06a40ea45a985b226e436585a91126289659f8ae9147250bc5db49b985da0d2433ccea5133e19e475a48938d96223c3f1889323d62b7a449c7010d963cac44787e30e0a224c97e89b9144a28a47cb8a2a937326e4535cb2f034a2dfa4dcc6cb13723e5c0d28b8c93732ccc79d8b30912714a456c8893137116a6365887b0f96223c3f182d905961c141ab899f097650ac5018b3f170a2ba45db82eb04e6091c2d48275065a05b4296499f85da0d244cf8ea494071c0438286cb24d612ec97e89b9062626fe1ae9117166126e656e916715b5267e809833e92ff046498244b19eee14a4794405580aa18a45578a5f140612c44f287551aaa2a7c2828f2689630154557899f072612c43658895104a1bfc38291d11cb226fa258c05514be2abc4c7897f00aa445455781f30dfe1b2c3828ac523a1015602a8a6b09624cc4398c527134512c65358a690dc629ac39886ff0d96218427f88a114da29fc25887990cba3b9446a8f4313fe06e447e44b189fe1c1436584b1137129b637d846907ae4f5c24b918b2392447a4dcca8127de408c53692e707d20f547df49b39366147c4dc4a6b864226c402a8a6b14e3149c9984a6b864229ac5814a6da04643ec34d4a6b8e621b2c43d88471fce3cd427f805f21c91cc602a873117f238cc4c78a8f0a4e269a4c7c32117f11cc68ee873100aa263c8dc8a6b00aa1cc45438ab9266129ae3988705150616a45068461137f4bf453f498f8d9629ac5388895104a067c97e8a6c8e631cc402a8321136626ec4df898f03ee2ae2398c32100aa3cd438280ff15c62b7c3988ad69e873b9446a81b91e864c9a79aca1b03ee2b7a02ac6ff202a474480a80550a4a268c1908aab8a4a26c202ac6ff23a201544d183211e69015679a862b10921b2c1908a8726aa225443d882b104a211c97e924f24ea0e4c02a90e5155549d637183eb248e0f9426c83bf14fe2a34540846127e9493e927839324af015453f524f87ca0f5c53f8a830b52015279ac9b1249e1b2c92b83931e6a2a1c5388e9f9d3e439279ad2fd1e6a136426e84e122722c2a92bc3eb07ca13641eb8a691e6b1b2c07f8f3515b5493e50d8a6903ee2c0a719c5250a460c844d24bf997f22bac29389b497f3149429189b293334f444cc8bf8887b0d3c21e4d61a78a082c16e930097bb1b843718b0e96af18b416e8e3316ae083c6b0829f0e9a2f7287ed0fd052d490e1908b00a47b0b4c1195239841239ba90dc46f1d1148560a58172a40f451c83e52038c664d9a900c21324e547fe44d904ea3eb06cc2ab51eb945e2e8c0d28b34a3d328bc5d18b9517122cd479c8f45034947965178ba3048e2cd28f0c1550a7a130a8efc52511fd47661a489431d6a06c477c51d78642268a8eaca0d0a5a118407f8a6ca3971bfc5a28a13229a29d247cc52511f1470e63a815f0a3147061238a0d0d5644728dfc7551aa146d65178ba3166a46d44eb51bd8db2082c97693c51a660c228dcc321150503ae36c82ed1d4a3ffc1008211020a40bc07551b58a4a50ba84cc629213146c605882e296b738cc5ad51ad8fe63f543a051ab857a08fa8d3c3a527b9469616d8240a0c701fc2134f1f9932063a2a2d0630a8a3c7a8d0c74d0d2d465e05f919185c2421282cc629075610aa81fca9f21091ffe1d787fe93f714844fd47ff89ee41643ff846d08de15f2790c51f1e421f7a614d2d90a29309626e8c2497ab13745c74bc98e460b3a17dc46109ba0bec506858118510bee36582fa978b31d42894b7587ca4cf42114ab3978a2f542918bfa8aff15fc5ff851f179115fe28e8b748afb0854101802c8777471c38d913f241215fc1dd857c8fff16e4360849287bf16442c9910287770f7c3ff43a780360eec81f83a70daa16d436086bb1565042e0858498979f138426e8bcea30f02c44194b5384c20adc5a951839f923fcc2da4c69805231a284cc3af09fe42625eec7fd01aa2f72798cff90a35016e02d8f30896f12dc959517f81123c5c5ee517d957a002287ed217053540fe2de85b707763fca766d03f0aad13a61d383b51d9a16d42c9889a844713a41114e63816202ec0ea4333866618ac87e8e62a2af455c1f54fa788c21f121b6c7550a0a0fa41f5836d1f4d012e3aa83330c56012c7315119a3be0ea488c4bc58a3a147c5e250fd8c6e460a839c6210e9a41ca5f8c4df09c22fc2853c4ff20fa43f48484f3b88c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec21d3c04b0c5a225c1d388491ac2012c44b862d074e21245d84897812a1eec5ab43a780960e9c31682dd0696225c87e824325f6237c0f98c250c6e281e37f8a2723a24cc48978a072209347e0b09174984b012c16e869a9847058459a85170d8a4ada59ac1610a31225e02583a706960b74316869b166a4a447c283430f1639e444b4b3580960e9c1a592fb0c5a26cc97380bf11be08347599403256e0a0c0048426874f0e9c025831d13ca4bec46f81f316692cde4f28b358dfe289c8e89331157244ba46fcc9f00950e9e02592fb17620e9c97380bf00964e9438e82dd0d360f74042862d002607fc69687752386107c1f28f8b047d004e009823a87bb0b74316829f053607fc96943a780964bec97e8bb082bb0d2c014801b1fda37e4126815d017d03be10b8115000901561eb84f301de1b1409992b7241d012e1d38803074e012c02a88df21320f7246fd18906d90f761d38b3707ba02c444943dd80aa012c1d38b371daa0f7225bd421047d0f7627f83dd10650e9e02583a70c522fcc3a68055166a0b3c169801b096e464405f808d02a112de31483ab11be0f941f584b726792cd6025874d074e18a45f989ef059e0b4c0148405232e11e42a8815f0a3527be31493e0874f0e9c9fc8055074e27bc61181371d261b2c44a8825166a17bc5cb8b8b16da06645be4c2380aa0e9c025874d1be92fc69098b9493df01541d3813707ba012a3c9c7930a96130a1d3c05500960e9c4cf836c8cbb19744f7499f8a8213ac88443a78096015459b83a7133e0f7458d85ef17e230945fd43a7966e015402583a7133f0d241768fff1d4a0414100890b0f6a08fc16c82e1133e0d9c54f8fe30a9e2bce1ff83cd089d0e9e02a804b074e0f7461147c58d4e1b8c36f906f0f8a2bca611c9e51a3e17bc5b68c23072e2df268fc9e50d962cd65c48adf16f62e845d18f7516690f763a686f91a3e2f7454f84c3047e13241ee9420874f23cc025862b17e61d346a88a9f05c24fac31b805517ba0e9c0448a330726308c2f78b7b0d962e8c51791c11669308e3658b8b10f2208472c8b7c97bb13cc6fe92d69637308c8aa47c58f8a2c6a5bac6df17b90e9e00f87f3075a0f92085c629260e0ebc1d386c102163fca581c209230600a47eb404b9606012c3148b7518d20b3a5bacb0300aa18a41d583eb09e62dd2581c04b10062c0a59fc11f209d2c0e02a8b03167d37d68638bb09607012c59b92730422015458189911c66023472681c727f204dc6a682f105de37d459386cb1dca3b0c5358ab30bde47a2772c4f324b13b0e4478f2b1ce214a439686370d362a7c1e6844f1ca60f92749cab30bde2f4a726c111144a392a719c62b1cf12f4e86e915917a537d625d81278bde4d6a025c055024e1d5402586290d2635567a5844b178714141f4404b824e2cdc85f8055024e012c59b8e570a0a0fac1f48f8d06fe3f2c87b83bc966f01545d849ef978627ba093c12721320154581812711262ec2581d28313fd122e7e09118824f1c1437f812700aa122c59b879889172c0c4f286ff024e01543658b3723a22c6443088790bde22844108a270c520b3c245802922fa44bc3d185290a252cde176834913723a9416c82010f6a08fa581c12700aa18ac5818055166e2ec651385ef16312cde4dc8ea501720b647a482010d362d4c7a9894296332b841908a8494632c642708b00929f058c918478185da3052093c7050dfe01540938799176217bc5d48629070b0e1416741278f02279402a86cb129e18a41678a31166e0c8438b87ed06260e140934b3780aa1b2c59b438585e20e1259bd27915c6286c8908ace94632794518494f8f02279402a8b270d962184450894f14631b2c38b87ed10c22284593935b0e5a49e45189365166d1e0602a8b030f022cfe5d485ef17611e0602a8b0311e6015459386cb10c222843c0894f8bde12ec396864317451e061b58055164e4d6c02a86cb10c222845cb8f39171618ac4a7871d167e464c696862b10c23cac45085290e5a427c31b869b153e3b0c7e5890b06223a4c7758780967f1bfc36591d1168a21847958f3b114214a4396863713fe2e2c2798e051be92c0e82c9361008245fa267c471213e144c7fc8ed3099d2bbe77781b115d742741854ae9823e0d4400c830b11ab0ec41cf8fd080ab23544018054955f044c27f921908de40da551c32115232a8c54d85231521278609a813e93232644108820113c129ae56e851f0a3a2baa52bcb9f0a3a2e1251cd1d10a3a2d124f3c5e91da6279a46ac05527f2015409b84b111a9289608893c293230d447ed831102363f4234ac695061d235646a899100aa4bf46a6927302221afc36182f104223f2c1e885e10cbe198464c8e4b027e0234056813493c30d444f04a03837206d426749e78a261af487f499180aa26fc4c849e19fa21a5418549bf9a9a49cc17782f1042200b44d9c39d07a20f924c8c62b1092235602a81370dfe1c1438091d10f322d1497e81210642049e8e58a868243049c56d40ef8df60f5c7c4405580aa235485f80ef00aa235409088ee92d326cc290852715dd235607788d513ca4b9c7a192fd1eee48dc29d81ad2039235646a8505227123e64d8852515b1235647980ee8f5323e457e85211369048636c862b075210ac1f283d108d641d40908fd10112174c52b465d8a4a) (ReplayFast.packedGroup 6 0x115454682eb048e44341ad89470a521bdc1969039029a34424e4c6ff1689270607d8016936b13fc08c906491ff17d423a84eb8a0a25cc0818e75059d005e2fa84ea8027004c46189b5002e23fc00981111a9a4f6c57489911ffe16241e893e70c6e2e6c5d28b81167628d45d9851d1ea926d600986ff0bea1e7a00bc8ff08ea1b644da89c1002e13fc08c8893028a052453680ad01ae4d2409a823f07d20bc405149c1936a004c2c449bb89e60fac1f48ee50a6a26de7f28027121526d62fa8474935b14144d4c53924dd269638d871d052d23fe6ac88ff134a269e08c912c934b26940e78a2511fd269600982a30bea16224ccc3eb1dca0ef247fc6ff002623fc3cf49778a0a27024b9c1cf0fa9247660b8c1f149a06945a348ff91fe141408881cf06a2062485d814491ff17d400990bf054616222fac2130bea0c3418481051791071663085ef18d5047e08f81c50932087491c47d7873a26422fac6c305de0bc47e4914a851b0a348574589975a2e92151c47501f6008c97e82a30be616242c5cb7b0a4a275a2c4c5050be64bf43658879104220b45bd85f30e0a04945c442a38026008c28282a3170214944ee44af869224747ff42a38d9621e4410882d0e0a004c5c78b81024b4fc472c80f9072605141f381251d51008e23a80fb004503f610e82a281f716344fa914b26420e847e84023a5fa005c00987d70be626645bd85f308ea1b2c43c8821105a2b7c5c48b951cb2251c1c980f907ca3bcc7ff83bf236a0c6c2574017802627744cc801325fa2fd45c0847525fa004c5d9801316ae16fc3658023174a2e3c00b8f9711fd008e0098ae4802f1b2c43c8821002611847d693f105ca03ec07e8e830046162c2c4897712e617d4429801691ff0d2459d447588ea13ae6ac85f1163111d64de83dd08ea23fc52f87ff134a1b2c43c882109d6269c4d484dd1cb2263e1c9924689d71b2c52f89a510f220844c744758b1a1b5427586fb07ae42cc8e48fc908ea498c363498fa48e4bf41c9925723b923fe4de88ff09ee35642f987ff24220ea44cb8ed306421b2c4dd8b1d15e24f54450898f124a2c8a4c7c9f1187923fe4c788ff136a17c49218525135926d60098c47002614944e448ff931e23fc2f892430be226f492389ad072603fc382852c91ff004c47f498f87ba297c4c7870513690c4e1898b84936b26f436592fd248e0e4c4fe8879064220844db8e59136927f697e83dd0b7e2a3a4fac215054523fe38288fe93e314a481a49bd87ba28146ac85f1163237f46ac89bd13320f7438289a315021b2c4308095112a204c41c8a1314f61154917852913f927061d583ea937b26646ac85f1138227c41908b01137a28c407f8b0f13ea14b24f8c32113e24bf44bacac512ea2bf2562c4e109be2bea4f8c99913e20e4c56289b525fa406c4db4ac5a5fa26646ac89c10be2358456c49f19382266489f81f313621b2c5628ad8938335644f88d590be6266419092fd17fd23fe19088ff138227d61c9904a93832c144e080ff0a5923fe58289c111fe2c42274c62f09d127c62f985f12765266600989e513e227d452f85f3133137f652f83dc9beb03e43ea4bfb8a0a2492547c3211be927f62c686cb1da2292c1c983ed0b72144c101821518e927c64fa85f113e2147429289fc93e32fec29089f0934b2a3c4d3852313492a3e2928527151d37d65878ad89553138426e8aa89ac31b2c44a882501fe2c3c9f884e116152c3e3658895104a475407f8ac507264fc40f9913f161d356600988c2984b2c5c29089ba97ff2bfc4dd8bb111fe2c32500c393226110ce37d843291ff118447f443387ae462c8e4839d075a00b4098843293eb28044fa852117fd280628e852514012ec657f84dd16192d5e37086e316212cde1d792d481cb0524072814695a70b9c5694b1b960a17cc57f43dd80260f724cacf8d20411f5e5fa85f316350f7637f879f0be6289a1d3c3af13e5012e1d892228027012c16e8013048208340ff82679cde027627f849509fe1f5c44d401380960e9c009809d012e0b749d2915d0d3642543a68f84813b004c1d3804b23760e747dd8097010e0d4c16e80590d3642540ff8775013a0f72009c04b04ce004c44bc2dd04164f1419ecf410471099e0099169074d0276014801b1a0e494404e415d836e06d43a2409d8052006c1a9815d02ae0bd47568eab035619fa009c04b074e0d4c31682dd063e225c00980af015a02c403d899513fe458c14f829b0e9a0dc40ff8267047e4a0c68385db0bba281c01483e524ca0cf404e489785ba18b404a820f166d004e5d8804b05ba1a6c31683a7063e0d4c973865f017e225c00981ff02aa31d46ac8518912f0e9c02582dd0d36197c6ac8896966f08e47368296912f0d4c611889692eb1374585489785ba4b9405f467f8506062a18fc35301020c7a1d3c04b0c5a0e9c05780ad01620b7c8b18df30d361d341b8867f12ea01fc14f829b085607847ae839d1ff919fe1d380b1015e012c05691630e9a0b7c34d867f1be646f444b4a0787d20fac1e883bc912f012c44b83a705be37cc7ac862d140e004c0f98b36940f0e9c058804b015a458c3a682df1eb202bc34d867f112e4bf42ab863706e200245ab8243184a07cc5034c25874e012c16f824096af1e2c46fc6c50a250e9e02583a705ba225c34d865f25f6)) (q (ReplayFast.packedGroup 6 0x125653891b888df13ec24a8149028a11bc0e5813494e30c844be89a30026488c1c983a914e238e21efc5851df90ed61da83df13fa486c24c4bad92fa2eb437180130d9625fc02d88f31e792eb64be86e300261bfc1908b4513462eb42909112975b44ac5404b9b80560b743ba862d0696450a4bec97d168f073c282814711ee06dc7f84b1d945e3a2451a41a39e9a048410281a292fb1b8c4018b1d00261bfc3658b79170e2d14230811106a20c2c188801924020b940f98b97172a161c4be4b1d9006016c37180130dfe1c1c4408843103e2c745a391e716ad1eee6cc87bb14252d5e2fa91d0968f1b8c37f91e7167747445bd83511f420c4258ec0f902220c8453e894714fd047e744811e80bf017c71c4afd85ce2bf258bc53d19292c4635e91fa961f46ec729809685bf18b405782df1a6a0a5a585cadd15b22b8456f851d10ed2c065e3851f17f928a65148b8116fa120c5974afd85d629d23c0cba117521e048f54afb8e9a431a2aad15f08163dca2a9c5550aa52bb610993608a6f39f42c289cf03e60e4c29b4ae5857208ca567c6291d152b1616593b6821304242314ab98b0e191c98643dfa0ae0f7c8e941958d8a0652257c2ed095d2a8e3a79080951f1b4498147cd89c21f3222ec0d108b927d60ef89f4949b1b0428a4a35945e309a08fcfcd023d272e1a589ca8a87150c6a44a3181623a6a517c591234d28960338c2c94131b2c7ad49fd88da454a1f7c4e107dd1a8e3668878862f149c18b42a18d460a823cac4710f29128623884a093eb0074a0949f188d650ca4eec52727e5270631393c8937f1b4460249b796322eba472c5231571197e576851f161514de7be92531fed0f9e3aa8a0881f70e748c5401980320d3c07d8ef3022a26cc1ee429d873a0f9a07dc019012a3bcc08a834f04164cbc07d84f3140d08ae277874f1fa6150447281b5262d03ee00c89bf136e025497c86bf1de64bb41a7820b265e4f6c36c8013241a03ec8d282d51a6608f422d822b053a0e4c38d83e51a4e197a07dc019041626dc3a785370a0a0b5407d49bf869e46f24dbd2fd00322c5404a8ef3022a0d3c105932f27b6004c906911309b2281a4aec63300fe257232fc7431c7a0da21d8d147080a02ec84e915a85ab08c416a823884133d742f4419d808e0ef207dd081017e074c47b401981f6082400c819d217e1d54282924707d20f441d8905f07790ec610881151cae0c420cec0190962004c0ce92fd076223cc6a682f124e63f2c108811106a226fc1e890f127ce42ec32f866112f3326409f491d8d8a11bc2368fcb06190676574804a814749ac5c240198146004c48e92fd16ae00640ce87071102210c0098ba5170214944ee927303e644a45d9419d97aa2e0200cd0bf16ae004c4bc8ba50e0e220442189b713ba49cc0ce8018936f14845cd4979823226da48ec209014625e44e090bf16ae004c365888f22261f8c5fd8bd5123927065ab801313822fd488949c196ae004c4dec119222626de26c907c936b3f4c3a785411a9223924bcc0a30d9621ec423801307ae462c5d28bb3072645da48ec91d160923fe5cd851d1701224e7d092728e030d44188468b98a2147460d458b93220e8c00c4535a2063f2c18842a595e2147c58b419585de440c1528fd08147028c1a886d90dfe06540888d4d05e24bf481b85050eae1c944df8634832b028c1a886f70222353436192fd13220f442f086710ce632640ca44758dc61c1c44387651102215c73e858512f218ec5f0936306ba1a2a051c20901450c4e5bb935513a50bee1b38365017d082617684af1d4a00ac00f859707a2082417686d90ae1028e05182fb08ea2fec92392fd072623e458a858b0a6a004c8bb89cf10821f8c18984dd0a4a274a29ac9db0a4a2dfa275c74f0a7a4ba469c91fa88eb0bec0518475248e4bf41c98013162a444c36588611142131c9a9925c898f12ec814447597f60bea1eecfd1136d0bee05188f305f50ec658a805b22250bee051801325fa08ac1c983eb09b239dc88942a387260faa115c6cb10f22114430888100b61c1c35286a70dc216ac5068bee81472ba4051420993724764118822a814742fc025c11909fe05140a481a90db2224c06b823f0096488c97e8997269214d4051412187620e7c8818e6f25dd03d6100801681c3038471b40238d8e49a407a4017845e08f2009c0130be2008c00b85f51631005e00b8023041213ac1514017802617c400b83dd1631005e104801700460f7423a92fd12ea025409b8a5f14d6004c8ee912f2662025453487010d96223c42a87e30dfe2d1456d8acf0242286c67f82fb048e1e64294871b098d0f762fa80228413008c7c889b508e9008e00985f315be005e00b80130be6289c4bf8022829b18ec3ef40238046005c1ee40238412053400b80130be6008c5f88013002e04442f986cb111e21ec3f187cb1a9a49cc7ff81f327b6264451791eb23ca2ea41e8827727ce01b4339867119323932104c14d0a0a082415146518a0a08260e78650829b004c00b80fd8be217cc5d0401791fe053400b8f911379005e0a68017075e44fc07e82091cde4c6a2b8c6f71e59053600b8a5f11fe27045518705002e270437f92fd23a2004c47f8017012a27044de813706421b2c5438895107a209444787e314be272499891cb142629d453f8571245e) (q (ReplayFast.packedGroup 6 0x75c5bf81a313b6149423e8b3926aa444c45084d909ba2e3400c8453124a2eac5d98bb706ba310a23ec1d716fe149400986cb05da0d2443c8845061207cc00c90ab175511d626e91128347049437181a305460aac0eb8b7f00261b2c57c81cf02220d4459c8189029626b45c6846109ba1c1c44087e50c923cdc2c18bb7162e2eaa1b0c1250dc6004c5cc84c7024a2e8c15582a303af04640eb42ab824a2dbc15180130d960aac85f8b7f0a460e5c00c912317550c5644186a285571b8c0098b990a3e24244de8b7e834704940d1863305460d3c36c847d1f360d8436589db176e11d459c82ab16fe149400c831515924e22155c11909f64bbc155801d09350aae08c84fb25de27f4155849a88fb049415181a30dc6004c5cc847d098f479c5bf447d8232411223ad2ed0545068e0d1843d0545068e1b0812513b62dbc2938ba308ea068c15189a716fe0e5c00c831517562d7c5d941a388ea04945b78ba306c2276c2938b8d0546068c5bf83970f6e00645d541a3869e13ec08c81a288eb04945b78ba30dc6004c5cc890916fe270c1514361a7b60a8e092912e8457137434f412586c208ac576812506c211f415184c709de11d438e93b488eb150c23a44c784560a8c09283611fd212161fc84ae854711f409283611076004c371848511e60a8a242cb7b23ce2e52151d1131c721364151447d86c208ac0928d4d0d8626441ce83cf07f24b3223ad2c3085f3fbc57544098eae34a21efcd2d07b90d86115812500260d8426383df081213bc4bb86ff124a0c843cf91b90f32284c4d188b50a4a3f0453e43df845610bc4bb8125085e13bc0e78d651d3a0d8426386e300261bfc36583210f3e46e48e8879914262be423a88b515fa121423e83de885f049474e842e898f08ac2638269080e1bfc19087ba898f08ac319812500420d8400986ff0d96131c20484ef06421e7c8dc89a3124a1e6485b8fc123a2149443d44c7845618cc092836100261bfc04384c709de073c6b2879f237245943cc44c7824a3a7411586e30026224c8dc87071c1e14da22bc6f90f2510267e0840886c304941b0845389de380a1b0c361085f004c204c6e3059b1bfc1664361824a3f0411542cd968a479c8e8422b824a11c4407853909de3fa47698c93059a08ac4d683610e3a29c40f98925098e004c36582130e2e21ec4478a450fda216c738878086c314e42678fe90a723b4c2bd90db1ffd0b361158a99081204944078559093a1b8c00986ff0d9610bc906918f1e22218419093310f3e21b44508a1311da23a431d91270d1a2eec84d845308ae0b341b08530885f2a64092880f002610bc1d7897c8813049440784ef13ae10224bec42f072625f24ebd3f9101d131e4d3920c88133fa429c8009099d08ae515843d1456275c40781250dc6004c36593db241a444c430887910f621b4450884510b60064976831525f228f4172822b098e161471c8e8308fe2d942048b7c9457275c407801314f628ac90686e30d96025418e832110c22a24542884d0b0e18e42e7820f1507088411e4a2b901e04945158a7b93ae004c53d8a99241929ee365832110f229f453d8a83108a4f0254cc125135a203a538c5391d4a133a51ecb81174a4f045b84a2b8c62073c514d3c302060b3a4ebc80f024a10bc1c98e9d134e004c1d7897d86424cc48dc89a30a4e38e2407c013101e25f447789d714522da45bc86cb112621e442293c10bea50b2514c80f0dfe275c4be88ef002613642708b57285a27a61518e3893af25f44778125101e004c190883b13ae0e4c1d78e391505275e26c909092fb203c0928e9d0026275c5bc8b6912fa148c3658879108a49cc9e082132859275e37f86cb09c2224c5b281110a3e21e44228b571675270e08c8ef292fb049474e880f11271bfc5a284e123a1203e4be880f2402224a42bd11310ae2d9428f8b7892fb23bc37180132225224e0928e9d0dc6004c383888123ba215e365886123ce148c5b4480f8dc6004c42b880f172a2dac28f9112901f1b8c009880f0dc6004c38388811086224a42bc01310ae1b8c37f8b4523724744484933090af049437180131d3a203e47791128ae30e4c91143b98b1a15c21d2c6c305e20bbc2dd83a5077200b22e6cbc109be2efa24fc50514be0eac53889e8892b148c51e431395522a6426f8a9a824b0c4c2fa8bad12fa004c24a86e30dfe0c848e889a314fe149426e8707110221fc40f88290a0a049224acbad0ffe0c4e4be86e30026203c1898b8913ae2dec26e852522250c5636c834f0c5a3bcc976820b05ba4be41938115053e0b7c0454313901e12545d6897d0dc6004c3658bc9158a0c5418988810e0e13744e98a2b171e006429287db17150c4e2c28313178e11841a4864926aa270a18ac5850dc6004c3658b77170200645be86390a0a215c42688810b9a173c38383bf093e0c541f1839307bd215e42188572252357c5144ac58b0a004c365834f158a2f1c440870709ba274c97c852505ca193471c4bc7978e11841894ac58b0a004c5c080191de64bb410592f916fa0414362863917aa213443685cf158a1a325eac85722be0fb44904bc9892a2eb400c836c978f1614421887522520b949164a71a67a0f8a407c495217e2eb2155c205055512565d6897d00261bfc24a8321237247444d18a7f08c2149426e898f101d) (ReplayFast.packedGroup 6 0x3f923c0c53506220c2408a82ef0f022594120823d05b208cc4b489b31fc925a618482ef047a090416c82330d86300c1888115140d25961888781138614d41b5896912ca029ca1389ad0c91270e4ec8240935b17d4504886111420c241778265062204544d687bb1fc926b63cb86751c1238b46bc8a6704de310c530496586121b141888115020a25924b4c3090d8a0c4408a810513591e0618482ef0d860b941888115020a03e429a84d909e61e046018241047a282416c92ad04664aec00c80a7284e0e8c2d18968937b453462e4969969a4b1c52a478185ca1b142fa89bd284e25a40538a0910c222844b283a30fe21a9c2308781187526f636289ad80322596490840307b91e4e5aa910d14b90e8e1d18a4e86570cac59e453582324cbc18582010d8a0bc429a89fd0f2624841ff896488ff084c23f49a98a4a2e0a4d3cb13223507160e28eae933f3a34120497d872e2e0a4b4cc1d18a630e48528c7292a702e444984b6921702e4056887e824f12ec093942692130abc24d48f998da31242958c3491d30ae417143a3983244345a440b5816a0c2a0cac3a3032922f6875823e91671b3445948b58c4233f430b479380521e4a449c0b9015a0b8a43fc2e3273d20ee43088a10f03426c3c08c4f0a5630da407c39717d11f1631e8c448f770f441f447b787a24f9a32fc707191e2204421881f0cbd07160e285f10be6316a32fc5b10cbd1ea612f85308f27100c490478196263caa1eac0bf07aa0fa2381c3fb1f9d1a8e2cd861e8d3f409428a465f89223032326c3d1071649b2324ca6518de2d846298b29183a4534639458d89ae04e426644738b2a2ac4239802c8af74bdc87187428ae322f43c2454387f60f7229bc0cd1ea114c60068618893f0b0c12f449b9252186223fc629251911f6178813488eb1b641768f2c84f709ec8a244579c1a340a0cac195121503860708e671c761a1c72f44538d860e421f7cb43048e292213ac07104e90ed61238a4e86e74384226855685bf02f479742b7837204ec05e83728557074425e42a380b23df415b947e85433dec8fe83f902b200b2124c05922ba46ec04b81e125664062092c2a122250066092801915c5047e8448456803300641248977023d09261248125023e0a8c27782ab00322fe40e785390af61c6c5144249849217d400c4249824a0b7c15182ab0032047c1da83ef12ee1b2c38b87a710c2228427786ff23a226c46cc879f04921e6461e852914d2286c2bc81bb13b909262778f331fa61504164824905c6452425b43ef823e26b415143b585be006400986cb10c2213437f80950f3e126c58c820f0e06161c31c8a830b9d0b7e08f80190546267c31484ef22921a4c3aa8d5485470aac00c811f024a0a8c1f7849f17f10a8e15182ab024a004c1da847c81170b7c0458cfa85470aac09286ff05460fbc55591d087df2d1c08f42a38556049400986ff15b60a8c8e842ab823e1ffc00cc11f055600641f78125217e26b447c43ef824a047c00c82ab217e23e4092811f00320aac85f86d90026073c088835107de2c3457f8bb10dc2148c83f870715e20c9c43f92e9163e39c459184bb21350fbe1558351023e004c1da84748557006408f81250dfe0aac27783ef23a214944d489b087df3a744d885271f824cc2155c019023e049437f82ab23a214945a389b08557200c4d88527202a4cc2111c2c70e85017e56b8527136100660928adf023e14c427782ab00be049400985851c7229141c981f3044624941f7845308fe14dc172854300322c9a2a1c6cb0c9a444a29bc309061a1c8c38e811508563e747c0447f943a2c2445a8b0487df29140f98e390d96223c2c2834f06120b9456c83ef08fe1c0c3b0453185560ed402f8125002611f68898ad909ba2b6a111c12500be004c365887b108e088a23ac1cf022249cc0c481f32176254c73e42ab944e017c37f91d1023e049400982ab09de27a2155cadb05471b8423a422395ae4f0456c405f823e42fc08f8013144e13ec02f411f824a1bfc08f8223054613a43d48a391a9a0bc458e42a3823e049415182ab03ae11f2155c223024a0aac29884c78a3a2b72155c2a30446047c0928013107604641da89fd0b16309473e81951ed50a8e111811f024a1bfc51c8b450a4247bc4d84223823e049411182a3055611f411181250026444c36f84c68547088c151812508fa00645854531824a2b621f7ca45222607cc353831101f21fc2151c22303ae047a111c11f00261bfc11182a3168a224c8e8911307de1b7c1c98b19099f16349ee449b812a28fc58c42a38446049400986ff144e2d148e88e3923ce0e4c36f86e1163244c456d4223823e049400986ff0546088c5a28adb054b1b8426f91128547047c09286ff168a0a9426f82a2854b289c09280131c72444c1c986e1185e2b6a151cfc115b5047e09282a3054a29ac4b4811318d24af408f86ff168a147c99842a5824a0a9423e8013054a126c88986df024a131e00c8ae089371bfc5a291d123ce0fbc36f8393163244c473b447d95ba138456c43b580322dd2152ca050547049400982a314d625a474e81130cbe1b8483e907509b20e4c4e782a486c31f1488942a3824a004c56e8ad715be1f3456c85711c71049615185f502490aae08c83b483472c04291851d17ad04960928ba305560a8c371801306c2)))) (q (q (ReplayFast.packedGroup 6 0x211c5b983970b5638942d78d7303e600e221cce411c5a47c48878a66884b04f409c83cd003220c4a1343cd8c42166c86743b596b20e265308c6518da31248a68b24864f30646098643184106065ae8b62827304e41ce813d0272022c1c484390302478c00c836b079e2a841934389811604f409c91e30032509c5508181876a0b0c1c483cd0a32060428943b587f211dc28c842523b503ee07d851d189a2a9c3e2868a864f478c3cb8e45080e12741fc8e6b1c8d064e60c83b5169103ee07d8ab5158504e604593db0272064c1e7808b05860f341c489530aae144a0c9c3d10273022c1938139087210f422781930e21113e09c8327011610e4284843d805200ac7e48ae900324f6c95c89c307e510e6045813d07dd04e60458139084a3532217c0af096d10963628452881317b47bc43ef8f6e3532193c01f027a00a42cd84030c2e189c351802b04be02f405c89311376155a09ec08b132204f41c4808b05860f3c1f742c3870e264209ec08b027a0b0c193862b0fae108a1f9cb5518c62c8452e8c0b137a3102193c08b1322022c09e82c3064e0fcc33a8ecf0e360e7421143f38fae3fdc1e4c9910b360e461e48702864f0b0c09e86d90eae3e3c33a832701161f5c09e432781162644015801f0b2e31d41c842c3811604f41fc8990827b04f4161832721421af437a83ef8a26146422691f4878b1df405e87a8865702bc058867c85870fa40458d4d0d864f6c09e82ef064e22d400c92010d8a49cc0f984d909fe13cc50492b908ca0b0c1c983a2864f0fa40458d4d0d8a4f6c09e84f303a6482c11883270f7a144a193c08b1a9a04449ed8781064e42ec878432783a604fc90582310cd23262161c39113210a7615e82e283a7074c16391aa83a719f48d884b6827b022c4c8813987020f9206cc6cd07dd02460488b92816b184c132409195b60d74598408b8db21e0404592ed095e024405a80d906fe02647c789b9015e022421240d98122022c25780d9053903ee60f88cd183503ae0e9814681b3141405a8091011612bc01592ed05da1e0406c80eb256e347a075c4770a26155c05e844d23c626e206cc091011603ec25740b5812212140454091811612bc17686d901221c4c05a8bc30123022c97686af011612bc17686d9012202d61e783890c9902461f4808b095e0bb436c84f301221bf405a40918116024475292ed17ca195433089b88123022c97686af011612bc17680910db23b9437e8fdd016b3d5c1f2409181164bb4357808b095e00ac3c0859708ea1b6c1e8919b1daa282407592ed13ca02447ff80f91d4a0dd41768a0707ca136409e813907260e0419383c5058608fc06c82310bb626e405a844f0a5214b45c2886116f23eac5c042c38b7e224c11a8ef90bd20cfc1618d8305c617ec060881506550f162968b1b160d0cae6d48da708720fcc4038f230eda0f147a88456864f022c25783d107ca0e4c7ff919b0f023b5450384d90056165c23a86db13ca03e475281f30cbe2e0c2488823108e16c45d340b588ee3ac412d8b35017d022e05a843d016a4be435f9229016a082c64f808b016a082c134836b05f214141938019284e0cac3c087bb07b90c9e05a92f90f020bbc4b442d5a78e0a5a045c0b525f602d420480b504164be4177826906d61e0417c83270032022ca1382d506571e5c33a8e091a2a07ee01a80610ed61ec40fd8d6d03b638547368e2c85ab02d4105832725f20bbc3c0808b05aa469411e83dd0f6e43843de82291f310c9e05a820b193e1e0405a862707ba3bcc07c820b265e4be436182e50d8a100c30b83270efa02ec226842f0a350c9e313861d0486185c31b89e514120f441c88a0707263b9426c832709760cac450847f09762c543968ba886571f9440f832909222d0a193c9e514120c9c195847f8a5a269c610432b962a444c2f9852d17010c9e29680a2816b197423f865d06561b641938781065602d432e880f0a0a26641b644658032509c3c943a390f242a43f840398032299c032942706d60be41848e0705ca169401c826f03b60e8c4718a2303f61ba43d78e8308ca1d62349c6210caa1a4a32ec65d07bf1e041ef49ad89a61494051465d8bea0cac389880f135a12ec19580b50cba28244478e7117522e946218ba0935b0cac05a880f241a26b438989c380321b343cb942710f2223c4228e71139e43cc6388c21038a4f045f649ad8f0226b44e149d7a6b6049c2c188b29387203c4b2c30911f30bbc29a40b589f602d2407c80f016a1e0450348e9848223a411e40b5823202d2407c50506571abc1954781842243da1f7c6cf197a0fbc60346af94b214245508f1312a623dc73188328a6b0904572823c86571e04100821112ca14d43c08213042208044e1832b1fca28244f28019284e1e4c4478e7110f2208442281f31dca1abc4d38b130e5e281c47c85830c8616bc4078c1890772c4c41d49cf80322eba195c781042614d450489e513860064a13879310f22084422821103e6136427986af134e1fc4872864323e20cac1ee47f198322fa47d38c368d5f315c61d8bed03323082195c201042231d41098a09111e39c438b87ed134e2c4c31b872f0f6e14a418580f90a2a052c19586af0fe230045838b491a622fda3c9cb5516423174175879293871e0410889ad840225a67f28029080631d449049659a5a) (ReplayFast.packedGroup 6 0xd4438e8723008e354481e82e11cb6111c07880390e460d4400b8047069e1c746a882e11cb60fb481e863712fe1abc504834900664bf400c80a70279011e01c897f06a20d3c3578a09002e0d2438e87230146011c57a808a808f005c01c87230e3a028c03082e106a20d3c357897f0692040418382010602048437e8697008e3e340504047808e0f92090c4f3278650740ea410185c2037c29a823d020a045473689f509362424a0a83e4814700e41a8834f002e028c4bf89e50d5e282436c803307e60404100830102421bec4ca91308243269c58986371e5634ec294823513cd040601c834f002e00cc1a886af12fe2794391871d014628241f99419047a08bc093812f061a1b0c09083db020104be7c68351069204541de8e5307064dfa093c01700720d3c01983510d5e25fc4f287230e3a0fcc898812195ea269a051c03906a20d3c357897f002e0d24a1380190066028c1f780f903e6037a019c34f069203d4019410184822a7c0998e05027d03c61fe8f4a81bf23e418640a18db241da030c699273212da025cd5114660b8478b83890111011e99e87f3089600ac1c588b51e9500ce32a92bb255a34ea00bc03906920dac1a7835105f2028400b804b0e2614140238149028a3fe407880190cea1e5ca138d151b42377401980df00c21dac3c3810102da3dfc6bc40f180720d241a8804b0a0a011c0a28ff912fe005c2fa80a1069e1c8c1938201042204847c680f12669011e01c804b076a1c4c4bf80170bea02841a4836b069e0d4439182f906060c1c02381050112049c00c86750f2e509c68a8e091af207ec13782711c5a4ac471a4127824e24a401581e70efa11941de81f1046e39b4868404b8072005c1a7835100960c1c097844f029104be01c834906a20d3c2fa86af002e25fc0258301042208041838a0902de1c8c279812e809700e41a48351069e005c4bf86af0bea28240b780a10e460c9c0238105009505be00c87970115012e49481d2802f17d4050839300720d241b5834f06a21c74767804b0ab2141400b8a09076a23a40f98307042205240a2808903963fe41ea8231047e43ac14e85e906fe0ef420385d50032509c1e283e102de121c2928da11b3e366c3418a1087c300641f043c59b3a344c7278e49006611621dac5050e3a4e32025c0390e3a3b3c2fa80a107260d3c1a88349009628241e281f3076a006405383e1884a2ed21dac03906a2012c3918349069e0f1421c85f504220ed405043c5807202841a788e9048208f405780ad1d1a08bc97e83c5061a11f409f43c5902a02b41a88349020a46647cc4121a03224a41e2401781420e7c46a81210402005a1dac38107fa0ef200bc30d002e440a050c039069e0d4405087130d5d074e0e98619117222f411e40a1a48e0282092c15f0a29028601c834906d60d3c1a880a1024a006433a8797284e33440458131823210f2045c019284e029c0458861076a228487983f2824b115c01c80a1024a0d4436c8327060204c437e81491cc60f82098c0a1024a0c9c108820108ae00e41a7835106921c8c0a481451d1e04c449487a888af00e439180a1024a0d241a7835109e60c9c1008211060204be097813f089f3a3c74684b6825f1bf436c844f0d8204bc494444f8f521b1c05c934887df12ec4d689d6864f00e41a783490e46113a092c0a1024a0c9c01c8307069e0d243918105022a049c015859d03ce409a092c03901420c1c0928389803a14d2092c32700720c1c18180a10e460d3c1a486d9020a049c2ce81e70efa0e2424d88b904b211c411b8e8d0d8e051c26583e28147028ca13812509c250945cf432780720c1c050872306920d3c2798105022a049c015859d03ce3f82093c929064d049626980a3135a049c0929426814300e43918e8b069e0d441a483ef01420064a13843d0c92282405383f3226220ea1f9c019177902862ca80390e460fbc1a4834f0db20fcc10082110602115c11f88b90c3231d405044578b2a1c8c8758893255e1864746813f07ca46542e943f380720fbc1a78351061a0bc41f98241112644c44f043ef80720d2422b834f0e460c1c1a88241047a224c11883ef05c60f941eb8ed3102a3e62232d2af05c5115e01c834f060e0c0c00b87230692165436c8241047a4ab430c861d020a04542ed8a530059113e227830c88a74a1447b43898c1e0e240f8cc3f001a08b40f8444f8d860bbc193c7a9015e4abc1938f01047105be0c989f71b2e05bc6ae443d923a126221cc59514f243a430e412f825e3fe434f442f96aa091c52e44259d3e11921f9ce8f133d0fbe4ec842a83cf02f4058853105c6079c11b43cd98ea1452045cc1918424444609403980721944045418f831e0e76146842f01190e261958327853a4c3c43f41818272264209ed42708ca269c3a38c708073022c01c82ed13224be409b813982b6036623b84030a3100e60458991027a04e41e6889702720364418803881b30e84567403981160dac09e8139079a00ac132842507de006457489ff01b20fcc01c839307020dfc1ce8763257210e40c083270712160c43d88470b5616bc2e08e431c4e35d42fe826f14c510e61b58e511c5a39145338193076a171488d4039811604f409c83cd00322ba4212802b04ca0fbc4ff8375003e38cc1b580d907e64ae4046843903020c9c1c4858310f6)) (q (ReplayFast.packedGroup 6 0x467428784268243016c025839702420bc40eb81f311ca30dc0cc8c4e83af08f44748241046202b474689e082431b6418681f30402084483085ae81fb2914342827281e3098402540ab8096005c37b84ea80af1d3c333938711d6015c12783888097005c75c80ab00960d2436c8017246a012c17692f9009603f4078805b02422be45d340fd80960bb497c812101e2016c07e8017009602ac257853d208d04860558625002e012c17683490db212bc3c08543061200a47c78385120903c68cd804b802e02ac02580f103ae048408d8fdb05de0a820ebc0ab009603c4100821105410486380804a81e3005c02593db00960444078410d8a3a2e72078c05b0156012c57d8121021a0d440eb8a0906160c4417281f304162e0c5d38bb904261474078421398923e7c61541d7842618bc1d2830e8243012c05593db07910436055858b0097005c05581210e9a34a405581210e9a012c37c810d1aa24fac2798bdd05c20fa477281d509860d8c0a340df8cae4faa025c1210e9a02ac02d830703ae029c06f80f927d6012c5c1866310660e4c7da40df815634b4090874d1aa24fac16c82e10cc6037c05f8fcb0aa2057c930430786da04820ebc121091602aa090c12101560d3c1ef412183ae02ac0908115060d048605581d7136a048410883079a5a36b41ee41218df20c3418882ef0e3a088c09093c301ae08da0ebc05b03ae25fc4d489de83af075c0f9805b0bea25fc504887b108e0e720ebc3070156075c02d8bfb014d0c1e18380f90156075c2fa805b17f6282443c882117222e744a38b82860f0c1c1f0439d977248fc5d3430781560c44186872305de0bc418383b51cb60eb47294391957e21e2183c74f01560c4418687230d7e0bbc2158223046e035414e8fdf0e8504367998fd30a8219941b481ab130503f64b880f08157043417692f91d4a03f410080ab0eb504360868016832b496c419411f85920c02086c0fd27b63ae40ca805b042604341ce92b903e602ac1c8830701fa1d3408f439d860e2cfc07e4307832a0844109820103e6043402d80ab01fa353408886c50d7e486495c83910e9a088c1ce823f1c96435c7534195a4e603f2086c10d01f902ae055801683031b3c5bd40ab81fa02ac7bd8403132102ae055801681fb005c07e8ea50422080463a82131ffe0bb436c818121b21be42a58195060e167a0cac54b0df2084417686d9157624120c0ceb901fa0e8c752820105da0d2497c8181025e1ed475a81631f961b6402d8213032a08fc54f854f0cc62bca0cac6351f360f6a0c0c18101fa3a941088201032a0e8c02d80fd1d4a084c1ed43a39daa03f607e8016828b1b347b440fd83f63ae407e8145023202ac02d83a3174e0fbc0f98bb516e623945c143ef828a046408a823d0a6a00ac4fa83dd0e462fcc7f043a384264b4429a40fd80b6051408c80fd0bea0f6a1c8ca09111e21ec42a884707460e44a078d3d18de2fac8fb8c1c8747317462f8c5907e63c720d4c5050a89051675c80ab035225fc02d89eb14120fbc1b680df028a07cc26c8ba7074625f45b943f3885e31721f7c0ab035225fc02d80fd07b50f86779830d06221afc17782f10e3a088c4858237026a130c09f854f1d1e3efa0d4c21320ce0c4436286bf0d860bc4391871d0b7624841c084052672111c3a04145a30e05240a281a911f902ae75c805b12fe02ac07e818107b72ee45d38baf16e62e445ce88ab17050f5630e86170cde43a21e2c213061a0c44361931e84171b1435f820a872316bc872858318c9088e119873d04450e2e2f68bae8713151c1b440f197722e9c0788bae870f3a0477a8742870b1aec399861685871d34846420b8e9e4784999405b80b60d3c10583090d8a00643138017070a387437b89191a4a4de480182c304820b6c7b7855120862bbc28a438580b60d3c10589648707154494c437f938200fc1b7405b8bea016a1b0c62b14290c9e249839f07610c1e1c5858c860724a41c8802c86033c346144271805a100c2e341f19252433c016405b80b6005c839801883cf160c2e7418f889a1df2086c351022249cc0e78781031d016e02d80fd8a0a249400b405b8032005c086897f03ce0f240f880fd1322016c2018f7a81fb03f41b08a6b15661b8c8bd8857110107c600b86f70cce16540f889910bd600ac1c386a31d8239520f3c019021a005c0f382618dee199c2ca85e303e3165433386f711721c3430c84c91af5079e4bf81f103ce016c00b85f90031079e07e88f303cd08261c98ebc83e30064086897f002e07c40fdc4f31c0107c65ba89e50d962184440805b0e0e03f607e858883cf444c36f86e315c1018637b866700c1074e29e89151f5224dc58841cb9666147459741958a7a2aec498410d802e41cc0864181a0e6005a086c1811ffe03e475281f305da005c36c810d095e3b547d78e7700b6072c98e9113032a16220e5ce77174a2e245bd84610ece17c45d0819587a24de2086cfff06921b6447988ef1f1e0ff40868195013105be32a816d8b2a44f209ec3fd25be1e52099c24302961752097c0b904c200e2093c8a921e504068c983fd0ef903c65da87db146d028e29486371ed902867a082088117161428340618b2a434445c85e2808f0cfc1b88039867e06c41a24033a0b608ea00bc0390e46005c1c28039002e395c01c8017069e) (q (ReplayFast.packedGroup 6 0x185c7e7807d206111460ab834484eb1b040c7c92902b24cd2078c18f0c2d028e078834d03a61b0405140f18c4a0d340788d0f03a5082610483e304e9113e117829081e3056c078443da56624c21f7c87913da22ca1f1c15702060622080c62502010cce608809684eb478c868825d005908260878c5483a70ff492a40a387fa0f2c9b9815b1846343202bc2751a0d004e00b80a3002617bc2f980570dfe1e7c1f189b68147015c37f801701462d140e984e109be0fbc8e841d380ae405437f801723a21bfc00b80a3168a147400c805704120cca051c0570032028c0e9842f8dfe106e00b8798881f0ff490343ef9f8203d2051c72700ae006408b86dd0dfe005c8e880a323ce2d12051c0170dfe474400c80a30dba015c83d80f502ea13748b89113110214948eb83ef1435028e02b801907fa028c2b29207206a0e4c26c852922e239cc440863710860f2c2c085aa8147005c00c86dd0e4e015c37f91d123ce2d1483d80f509ba028c4d68c8e87df210c29289a1236e12242ef40a39dce028c44e43e38b2a19541e54117a12e13dc08b43bf8d9a07dc73d40398c4a0d2c12a836f010a01fc1f08eb31fda00e417d820b07ee186a1cec583137d0db612a804684eb09747f6400b8b2a18940ba822107fa34b400580f704a600b41f790630cd508ae042829e844302141d6916c82eb0ff409689cb0d820e7208bc3fd0c4a11ac7e083a9206a4cd40d98ecc80bf250449f878480af005c99886ff2352149c08b80130be617bc2fd870500ae0c843cf8b191206241c31088490d2605bc3cc8b4501ea1b2c29590c31e423ca478182b508a2200202bc1170bde17cc00991a90a4e015c0f986ff0d9629a45448a850c421a4c0b792bb00be2d1453f824303ba284c15983c914e905b61748ad2822f46a402b852703e61bfc7508393072e488c8e840eb87da090c30e4057802e0ac402b8a26814f1b84115408f872e123a02bc0190dfe1b2c00b805711de366404785f30bde1e7c58c92bb04861c5c3e780a7064226c4120809d05ba286a053c0192576090c00b89a304820b2c16e82751425023e37f801700ae2d1447780a70dfe005c6cc8321022e26c412082dd011e103c50d40a7802e1bfc02b8b451b3223bc36580a70f3e115407541178f3e115436580eba902420a053c6ff002e015c5a28d990f9a474447784ff14d21b8c4d180190d96090416e808f047a284c11080711b1a340426f886101ea21340b789b70b06448c2e885cf087e32c204ec0712449017e00b8a8d10922a1202bc01700321bfc1b68d99014e13ec02b832100be26c404e879923122a8c3ee80eb041611bc47b80f9022e06ec1338f05143601c44d7409d8dfe005c04e40578dfe005c6cc87310dfe005c05384fb0f3e36640b6879923122a8c3ee80eb08de23dc07c8117037605d458c805711d105d627d8aa308f600644d1820b04ce3c14509807102ea1e844228f67072610ba0b6c6ff002e029c04ec4fb0f3e05b458c823d045e0274234846d113611ba0b6c6cb10c221342f98583224639fc1c983bf07c5029e00b86ff0f3e17cc6cc91d1241a106c26e80a701eb4ebc53f40a78be6005c00c86cb014e2c64120816d059618dc07a405780320dfc02b442fa42229f21b6c0190d261d5428293b506d91096190897488370e5c199440f83ee01c46a942318dee08c21f9c6ed15710fbe00d91c2878700741e143e18b361c0a1efcebb09f90f763738f3a87b71b9c4fd43c98dce22321e2c0171f490ed60fb840e874b149441343a3866e38621cece13194e24ea0cdc19b0fe90e2606a9008870b45dc8e28c6686ff010c1bf907486fb4adc2ab4363a7be294a1a4ce5317890cce36588611102432c383433188c22a3a186d20720fa42441c083b086170ecc1d08d06860f221c3b28881101a0c1a021c9c100860dba184c52708350c1e433833107da0c1a0f8c66b03e10c1e31b88d885e3128c78c869a8563482400c42a1979601c4527428d8dc21f42127cff31e5908c62ca86c70e1a142c78342138cce233a002c37f0009084625c90f0841719bc33680be84030bac9c541fb8a3e147451d41d786fa3c92092c247024344348a7911c822b0104146410584860fb47d9405780ae006207ac6cb10dd00a60148bda81e30ff499a85170d821cd41e540ab8d82185a053c3972245012e1c98d208053136c5e84017802e012c37b8029069212bc3c0802b0b2e11d2014c017009600a42a58471014e3534959851324e60bbc80c9130814f005c0fd802880b73b043a14029809600a4767874b002d00a600b805b27b6016c1a88991005211dc1c181350096165c00f86d90dee00ac79681110f6e26cc09f86730ce243c40bc8f1e80b7012c02d834f25f23bcc36282ef05e21e0401683d102420f9202dc04b096225fc055805b014e012c37b80f101f2041408a902f01ea1b1417783051fa234b40928a09174e2e0c43c83d110420fa45b984d90ebd049689f81219ca64dfa07ac04b0db203d479640f180b625fc07880ab014e012c37b83c514122e9c5c18879108a20840908b731a5a04941788fcb03ad04964bf80f100b602ac05383c51412012c37b8ba7170621e4422882102422dcc696830b061a1c8c38e820104223f2c63a8bb5024a154410590bb0a320fb43a386370e8613041994125824a130a105c13f0562) (ReplayFast.packedGroup 6 0x21cc84d845f208202861ae81ca80b33ae404080f111e60d4c36985470c66021c73c809707ea028482d805903fe1dd4124859f02b2155c0c686f524d10286479835302aa071c864408b845a088a040ceb9012a1bcc07888f30da602040458f41035a1b042cc85970f22028405e81150172040208ad2b30a261dd41518114835b178c2f3844b0e11022e479835302b6022c3879041097a1b142cd408b848623cc29481ad03462f4c2bf8a6b01162f320d6c25102b60d4c31990c9035a166c2ef82f508b22c3a040c6f301e223cc1a9808102b623d41a1843d13a204ec0dc8edd20b63e548ae8ed2810303c400b88f304424acc04086c527be0bdc289877503d23df408a408191e603c411092b30de61b4c2c68081041a434a040c58d11e603c411080950de6005c36987151efa068c5e9857f14d62a445e685850dd20b9c31d82990d8e3cb422f808110ea219414a886d11422164165868f0e56492c2ad840b16d10a6695986f306a611ec817422184420a642c6c1ff13390a6637983530da60a642cb843d02b200b43ba847b81022f9c7a3443d8d820d4c1c790c90a3245740d683d787ea416a14cc3530d8e3cb428688b684431bcc00b83530da61b0c11082f702b249a47b18c6884431b0c37981e92392178c2c690e102030f5c2ab40f191e60d4c369894d11a21d2c52c801711e603c40808221041a07fc21e42218c4e0d4c14f8299010211ea080c01711e60b2c080845f044212061fe809684431c545e9857f14d62a445e68ab30dd20b9c31e85830bda3ee2080c5132532100482d40f18c4e23cc294841107fa03c436082210201104638a8bd30afe29ac5488bcd15661ba417385830bda21ac5a788a1108621d48e2848108222d922efc35300b225747b883f5012d0cce2ef82bd0665177e02c883f22b907ee36987510bbe07ec40b88f283f73f140fd45df91e60d4c51641338dd20d7439688a10fca4d940998f368bb728bc2be8a348ba72a7c6f945d194fa14745404547945e021c1a9854702064ad22e7ce1b11e91736128825d15f1171e126829a86570cac26a90fc84e3058c13845c38376435205ac0b5257516f63688860858f19d41638e6d0a6113de37686e51659135e07a8b9087ef1b3c9358cd086331b3427b428b90a617da122c0b51805079e80f8d2a82bf18f43748e711096310c18c81e680a306e47de40438b1e255412a805101ee010a076c629191a03b434d8447231a10142db865502be077c6b5415f81da08fa08ac405088e279a076c0ed022a143c3148c8d02be4acc2be41a78436081c016415f85ba03b408a8629191a069c122815f0af909167fc909d07ee1b5400b83550b8627fc65a41a781da04542878629191a2aec2be40ed874e18a4601918d241240f44568ed30b261aec36181150a220fdc28782b1257216f41c98fc926be03b418784d719e221e45c88821048a39645c141158c52171c2db8629191a069c38e81150515171e3148c8d0d82163c2e2cabd0a29069e0d386d50b85069e3148c8d034e1114145c51508f215f20d3c4050b1e348430c80491bf243aa08ac0170c521a5c8c68e690a1e142c0d388850516287c1c0877b1cd201242e0828b022a15f40c383548b833acc1a343f78c521d5484286971e92111c8c68e690b6e01241fb85c10ef63e021fbc50f07ee260a2e0c515040631d2014c02917950c2e0f1878c84c704dc131421183c218ac1088409075a010421540b583c202d43158459081208463bf858f16a502d605a8409008a010449690eb117208fa05ac6d50c5202d43aa92c108ad02d62558d2103c2084418590eb016a1a6a108c4ab03c234847e490b52872040c10844b989721022255c137254d115e0f0825f21d64a9c32d86210d3110260f08017043d09ce12382730f9244120e9c34d07fa074c9b98c230d82115a1cdc639081100f623086e50a3a14ac26d87df08ce491445088a3114e207c416883d128e12ac2b6803d10fa0f041cd42878d9e0a1a2d8c51f24e112fe0fb8fc683cb131425f81e48b5f02bc056836883131c8c0c445a59fba46b22cdd2c5234516362268f828b17009c00d821e8b1337bc6fd8dff0d0e37c22b2d40d1721151e843802d043628d224dd015214e11ac00e81e509351516369874b1d09150e3aa86290daa395c39245418b0e2ed229ec50b1e9d14b631489ab25c228bc016450787fa248205ace810c2202d494a44fd8a5245ca27bc6cf0da22a72245c627080603c421e447586a611d21c2c46b243d07165be851d172d04f6312813c831f07141c2411d823a2f6424c41018202063c24544eb875a020c8b64101831e040226ec63b10bd134e36684b087170e2c5dc410d821a2e0a23ac505039e021c23a44cb88c2477a233c4670fbd130e0fb88b289631bac31e84b0898307dc2c185ed116512ee23086eb0d610fae31e8f20833b0fac772819c896314ac42f44af956e401c552449597da0e5c61041fb83f6125452344a386560a7224dd10705a912465cd802c891741341e580f7266a20540d990308913140474b448783ee2a2a242cbcf0b990fbe0fb83ee88ff011410f43ef8d9a0fba23ecb7f0a3a2e6223dc253087911d60c5926f0a1e025a237c52316f111b618a870687ef035c47842098b2a4aec32a8d1d04123b7c1fb8c9884130d3410444598106271222bc625084e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bda0fdc52103f60a92124c5210c7a368c26988a11146229c3f2881f110620f4124803d049e2f8c12cca051795093e31e852109a6368c45087e5103e229c41e803d16ca0f7c5b5403d8a4214ac26d8461007a1234862856c84931b9c26f81fb0e0d08ee2c184c280ff13e436987531f1e423c235807f081d08de1a988d0845b11ac771830c84570d7483440e9869a0f8a047c523011d031e07480c6808b1b7c022421b804e0f0a108c8c31595008e391802283f7137c1ed41e98d9e21820bec6d5077105de88a83ba825b0fb48b040ef841e0ac2075c34b06d9028e0ee80eb062d02661a582d70b8d025e36888948087025c0214037851a0c6c44e4031806200dc6be40898b0a051203fc17d266901e615080712741012695485b6808b1b943758c3a807f00fc0968ebc807f012403f8755014604b4315808900f2396c024812d011201e403f803f008a0fd404c871d0e9a1d54004850f01de1d44678805900322184450852902ee2ebc27b82d903d20d5c1a18ebf046d07a6397879880f301e451941778e3a4b9c077ca77017d02660208a328113011409680ee808b04b403f80490eaa028c022809907fa1d3438e8a3305da02240578678808b012438e804520e100fe0969075023204b483a8177007e28ca0bbc12d1d7a03be31580ef084504b603f80490eaa028c09683fd1a3a086c0f4825b12be12da096c0490e3a07ec00b807f0eaa028c0bb874d0a5a18ac2138e5b01aa1a6c0969282840f109c72d80d5047507ee00b83ad01dd07a63158e2282ef009c4a740ef80921d543a6871d00120fd41fc850f01de15341fc850f1d66326a077c13b1bf1012603f80ef0c5601240ad834d03a605da024c0ef00fe0124108821a82ef1c9435c8eb4809307a4115850b01de01fc31581fb13de143c1fa822d02ee1c9410383c500820124519422d83c22602115c07f06c107a603f862b03f600241b040ef80fe18ac07786d51c3e300c97086c10d861aec2c98981049e058c55d8519068e0fd40dc903e81df03bc10d81e884431c9435c833e843718ac1fe85d5078e186c13881611c160aba0f4c1e900fe18ac0778a1502b605dc97f420780121afc1a381b90ba507a631580ef03f6002428781770e4a467c1fc83f50ef6174c0dc81b7068e170417a81e9076e502409f41e98c561a5c1f29415047905de39086b9068903be07783fd0c5607a40bb4205a56e326a0fdc6d9235d07a619a850f0e4a1b6400441778c5601fc07783fd130207bc0f683f502ee142c0fd81e90a7e2a7c8df41fb8c561a5c39f873b06821c8436341e980fe03bc1fe862b02ee142c294898103de07b475f83f504861a5c7a5863721ea1a7c09d92b71b5e1c8488380190db61bcc7788059063221ec42f885b18e2441463141778a2a002435b91ae81df18ac213807f0c5603bc8cf8e5b0c5603bc39280d51be503be31584270d6e495403f862b1cb603546a8407f8c560d2c0778177184607a416e81fb053e0a5c03f90310d3907ee0bb862b069607a439280ef03f60a0c21341fb85ba1ae41a5862b05361e2c03f8e990d3907a61a5820502ee07a461182071e321f4c04281fb02c618ac73c8774840f05dc31580bd0e9a07a4042834b18460dc473c8ffc840b05dc0f4808503f6058c31582511cf200b20fdc34b0a321b143ec8c7482ef03bc1a5862b0a1e0fd40fd8177040a1c920bbc34b0d720b7495b91a3068a3ef403f8176840b0b740fd83f90c561dd41a5829f134a0214128802c83f703bc1fc83f50a1e0d2c17a92b71e32354417a92b70036009c7fa874d1d5903be077851308ee07a40428abb092107a6315842681df2aec0ba834b0c5600241fa83f91a5203bc0b08f1903d2085c11541e99ffa00b419d8205134905de1a5862b05360a7c5198251203103be0ba800905da0fe455d834b068a0944077802c827b19ac0bb40cf8dce14ac23084db0d9e430c2d192c9112a217c7958197019e20bc21a82b501ba12b2096c23f089e0902068c54b2075025e2c7812d040e086c9e584030059020e06883fd0c4a109c04b813d010624a4181825901ed076e36085b30931032e06590c1006a3d7a0e5cf192109071e05782bd275506960268eed0f11032602680c91dda06920c8c1db032107163098e808387006c17a9053011101160228ea4834b00dc3c44127862612ba063c30523f101ce063877900e504363d681c281431b344474081993a1c9202fc3931fed01660e388f300b209a402f8137010200640e5847d021a3ae48508a570de602840d281c50fda190c09341c791e60164134805f026e00640e588ff021a3ae404082eb11e60164134805f026e295c23e80a10345017e02f8017010217441908eb90219017e02f805904d223cc051808100be072c52b813387fa18941ae81330c6e3db430d852904863b647a293648347091c31d8329096a1fb435288a9213504060ad82550b9d0166080851d00b2045600b91d08203016407dc017168903c663a927b0059016602c8a2c81a3056423c93348147028c09b405983f60162040c4c715b1017e8c0846f16d1016602c857f01e201640d180811566161c535801715220b9c75c8bcd11e631a407d846317a610442f685290202211c427885b0eca3d9c73f83f30bfe0de47b9868d0aaa10c473588090ab60344297805e82031ba44798715114a) (ReplayFast.packedGroup 6 0x66c497819f8c7624ca0cdc06b00d20a020c9c97b131626220c0c3530da60e1402c8181002e1d2c14287248303205c4998181124505be31381591252055401581f10915021e75c835327b2248c499808702de06060338069122e243449e901110161f8c197890682df040448b892f022e24f20b2c7510e9625ac0b28b3282d7356c6c985cb1afd05a6953826505de0c3a0b2c06b00d22a044b7896711b64494828415f8a42147c460411780d601940348c4b20924142083c93d17f6248a06fc017042102d637f8013003202d400b8107168a037c26b8e9d23a21f342fc933081bf02d400b86ff168a041c00c8013093a1b8426f87071102207c557805923a239643e683932662189427581d307fa45b413a8ff707aa090406f8daa816b02d437f801723a22d142708059085e045c18a9170822f004c00b80b50dfe474408b839726620e4c00c8b4509c210bc01b85ef0be626dc3cf913122da082426b808728560f7208bc0170dfe02d48e88b4509c2016421786dd003217ec0098167022e17bc2f989b70f3e05bc26b84610a560f7472c84671d960ad440e881f087e193c414883910c612b4473856b0f5606840e04117802e1bfc05a91d1168a138402c842f141645c207bceb3068900de01b80b59006004a01bc0170dfe03dc3cc80b5002600640af86ff02ca049c54086dd022e474426b852b08c229a401b85ef136e082499883dd12ae067a0b2c15f00b2059205ac15f00b202d40b2c32115ba2b6448380cf15b502d602c86ff04d20064009815f024e21dc0b289b70be61e7c95d80b5117208f20afc15f022d059637f80f700b2323c3cc4117822e17cc07b842f0dba005c166415f803205bc00b80590dfe2d148e88b1909c221da08bc017118503de07b80170032041c08b8b191f0e004c37f815e822f1bfc00b8107002603dc08b815fa6621f3440191d0822f004c00b86ff23de01648e886df020e03dc270846c820f006400b86ff0bde17cc58c8fb10f3d03de00b89c881c7289c5a08ac081bb39c442a872d220a31c206dc4e514a100ce01992228193004c51340338066189c1cf8469092e3a742728fc100421b5c06482c323fe094c78282d50cb6126c0f180eb07d2131474a40c9a09e1b5c010803311a20e7c23484971d3a139469b91ff1e0a032439b8ffd1c01032601986271d3a3f0401086d704a63c1430e840109361bec195403380660e7c23484971ffa3a74272822c80673f0427288d7006502860168eb326f500ce74e84e51f8200cc50180a101b60b7c06440db8066028482784e514060e7c74e8fc11136094492892491b150286827839f020e1dd2019c0331f823b4c1cf86d723fe07945684033814211a424b826707a63f0476986d715a250a401940c99dd242b43fe8fbd052902867e08ed3037240d2037c74d2109014e0af80a0809f35a4753403d8be62eba008cfe3017e1d0c15d869c8017148429586e70e4e12742ac800b080e115401e80f70c7a18fc320805319fe3cac430888f112a0f2476b835f10561f8c3d28813037e4044027801102960c940b5819b01b6312c22f83ed0a3500462958521001611542ac849d0dce101c01e80f70c7e19040298cff1e560f2476b835f111e1f8c44a8813037e4044393863d0f4a013c430882b02ce0c8c0088c4b083a05cc1f680c906ee03742598d0508be3cc2008c52b0a42002c22a8559093a1b9c203803d01ee18fc320805319fe3cac1e48ed706be223c3f18895102606fc80887270c7a1e940278167064601bc03881a5002234147fc8d0881b712cc0eb876080231e0c72e87c70022038c125832c809f059c191849d102a013c2ab84450892036c0b5841d01920ddc68b40db81b6045c7fc8de321de377a08bcdb521de36ca06dc4a51cba377c06d8164809f101c0d981b7022e369402780dd1cba05cc00880e300e21dba08bc16702d205ac0cd8d9508b634fa029c00b080e115407b86410c7e156424e86e70a56148401e87270302045c0df81bd00a604ec2ab8ccd036606dc1ae8cab0336328a029c4450892338466c806b00a60dec2b84117893a1c9c2ac81810016101c22a80f70c7e18f4373852b0a4200f46569267088a1124670811719b1060600584550a56339a08bc37b22024d2a07bc5210a561b9c393849d0ab21f7c42f88a7107a15bc6738167102a33b42268557036632ac0b4816b192e116c642403d8d021c9c2fd863b10be339c1b98cec8017002c290852b0dce00f4366885f079218ec571403d8016064c01e8ba30a4214ac373863b0302217a01ed0150491002e01e82490a42002c39381171d7a0e4c9198b7c80170924312859502ce0c8c1fe800b01ee22e421c8206807b064c12485210c7a368c26988a1114e1f9440f883d007a07ec393811716f507ee6d188a1103e1f9429084d30c7a229c41e803d032616fc12481fb0d02059c191852b0e4e12742ac8675049e21442588cf71a5a3f5466f83c1086e201c3fb839919ae0ea415b83f6849f301c8bc8c5c832709240c993f70d7648a20c9c24914be0eac2d081fb0d021c9c5d7863d1b46228445387e5103e20f401e81931a4219d20c9ca5f03f62ebc6d188a10fca0eac191824f26ca090c46784e925aa064a127ca05160d09261248b6d14b207ec4a4824f04b214842959355114234bc067424f83f614845f186cd0792)) (q (ReplayFast.packedGroup 6 0x246c48b8005121a026c4938945043223b40f388da813701ac0328397050e2044184400592721b4c034807d00fe1d447c789170c4e4d9c48d801f117e1484033806b00ca010c159892712560e5c2c18c7f142e23b40f9800481271b3438b407f869e0d2c01088ed121a247c46d87ed115234c4483407d80d2189c49c86d3003e019c03288bf12461d4c81981d9121a23b446d87eb0f4a34ac48d908f00fe03e448b852702e501a6497807d00d2024c4869365120d024e03580690fd2216c8078607125602544934087803e22fa03ec07d069624e44978917010e4f644994087927201ac31d811712461d4c27687b9123e140c49386e70aee161427e407d869624e40358069243a18cc6508923125e24cc828885b114a053448f8aa1127100be0b18204803f24e43898087003e04dc1a6892303a6245c28f801711da0a1436889c712663bdc808401f803e00bc033890d127a248c483835d1e6e1fb44548ed91a6214a47fd891e803f019c00f8529013624344838f371e8a34ba00fc02f127a2434017801f00fa01a41b5890706ba38aa00fc09b013e007c068809300fa05e4017806906d637ac1b5806909ea38a42b0892281a301f404d802f00ca01a404f836b1ab9027e483835d1219026e017893c80fb007c01780870da6019445c81c51d0e01f413180b902b2144430286f50de604d499e892b013605ac04f88c91aae172c6ba409f9af236046a084a90121026e043826304ca07bc05784ab00d601a442e817f02f6000c0b490750b760164493898b038101f600f8087038a22e4306861500fa278c491809b02f236ac640892b1c2e4cf42788933044e162407085691cc9026e04381c50c1a01f44f180651b26361c49986831b2101f63068087038a278c04f809b0c2a021c0e2801f005e1b4c03380691246034495681ed002e14443638f6d0dea1bcc03e892b0c7a244c4a585b1120103460178e8700ca034449986870d0635c2068c065119235da04fc6150c1a021c0e2801f005e05ec0bc89e3124636ac04f927f09ea162403e409f8c1a18540e289e31b56027c28490bb0285027e2b084f101c224ca04dc6150c1a021c0e2801f1246024c04d817913c636ac04f85630ac213c4730409f8b1224ca04dc093010e248c0e280651b12157c2788d8e812700bc491893d0a56247a03ec98d0a56258a00fc087003e0714043801f117200bc033807d04c612ac13280af03de145484f846b19020164495933d0126026c13281ef00ce01946a5892310ba000c48f85bb0a56005c0cd409b9dea4ac445c806700ca026c2e58d431b8a37046e1885d0d0e1ca478d898c813709940f78ef500ce01ac03280691a8e376442e80030e5216ec0c940939bd2371c2e58de080fb00bc03e806706d6241c486893d06ba376a03ec01f0c2a1834049892300fa1a5c49940938ea2248c499807d88aa0f2c48b401f80ce01a46e9801f1bae373c03e86d31246005c68c806700d2158c2ad8db9050a060a03ec7511baa1a0c499401f80ce01a46e9802f010e111c526801f0ea2373c049867b057a01f2049c7510e36346403380691b5601f66e48dd50d1224ca00fcd19010e1b4c0338069003e18240c18db9124615842848dd0803f111c68c806700d2373c49185631b72034c0c18421011a007c202402f810e059c049809f0136019c03487270de21d2c0878f3f02ca01f481d841501a2374c2d7802f1b72373c2b18533106e0432068c613070d01f60b2810f010e1d2c37886d3030205b446380d100fa01a40338d19002e18240c18db91b9e243449188ed0ace49c203ec01706c618dc03380691952346428585510fde2af4392807d083e06148768229093224ac99e8dbf00b2372c2e4911d125d0346068816d8a96019c0348165010e043c0c08d19033e373c39f850b1bae06e41ab8ca91e7e1d2c37880170da606941c7807d0842107c05f872500220aec0c28dc909321a1c02c88e1130a23ec0b6910d1221069603480671bae13246df8c8112564cf42e58dca833f043c043816503021cfc285806900ce375c68c874b0de2005c2a59335033e1864391828500b204742d7808c833f019c03485950b3a24ac99e8dcb0b96088c6df41818e961bc436983870c2614f44634165821e143c81d8a6f03620da2087c74b002e021c369810f02ca05fc3928285070a01620b2c165010e1d2c37880170da6019c03580691b9a0e1c7a782c1030236dc142846b00b10606035806700d2373404381650e96043c00b86d30e7e182c6f281831b76019c034890d124623b42ae927082cb021c00b806700d601a446381651b9a127c30581e11b7a234c47681f7130e249a0b2d03b010e043c3a580170da605fc2868725050a487c02c410f8e961bc4369806b00ca01a46b18a25070e043c81d88c70a1a182c4658f60821f019403580691ac642e45124087810e0d4c033806500d205940ad892d020228940c58d4504a209340c08c691932043c1ff8ea283030d4c0ad818b07ea32620b2c385002e01640c085450a8e12040cd81810a8a021c40b806b00ca0ccc0e08165033e36120b2c8170302151c2a281c10da63a140b28087034a143c28883f9036d07060338069121e49c454341b78a8a205c1998547034a05643698065126618ec6c9852b123e1bd43ba82a2834b019c0328069144a35141fe8c3f1a96) (q (ReplayFast.packedGroup 6 0x1d0431b86d30dae016435b85ed175e23ac02d8cf50a25027e36986d90f3d0036006809e8183003436b804b013f1b4c36c8158809b1b4c36a86d901ee1b4c0ab8a9f20b61b5c02c800d0db2013404f8fdf01aa135c8e88b450f3e118426d86d30db21b5c8e886c90e3e33fc5068ee11b31027e0ab905b0d661c6402786b30e321d0c31b86d90da61b5c02c800d0daa1ae439086b709ae038c8e88b4509b6027c85d813506821464013858b07da053c29a874700fe016a04fc6d30db21b5c8e8813f01f2168a026c6d30db21b5c02c800d0d721c8438c86c90e3e155c63d804d249a492466794270442326c7b890bb19d20304652853703421db404f885f0f31055e00686b30e32055ca0b86d50d721c8436986d70db2057c26b80e323a21e6426d80b507ba509c0b0834082bf1b4c36c8b4482b32d1436986d909ae14ac3cc415783721adc0d88514828f1b4c51b400da5fa003207ac33f0e86509c3cb8cd2819f1b4c33a879719f100363698147175e033c36a86d70db200348c7805901c6160c0ac84f319e603d411e81f3116500360ab81590da61b640a38baf019e1ad438f87990f3e18f467c82bd001a0b1c5a584a282b31b4c36c8147175e033c2f6879e828f1b4c36c89b7028e055e36a86d30db2038a0a3c6b50dae012c06780190e3e4abc29885fb093a17bc0ab8cf90cfa112c2238ceb085a3374672837b02b21fec40283f1081a322413f814682b3379c66e4157819e1b5c02586d30db2230c31e8798828f1ad438f8daa81ef02d407140cf89e6033c9ca8a9e81eb1b4c9ca82b90db2033c82d83e91d1a051c9d38caf1689033e9cd92d681931184377405b9486012e00c805b01921bfc5fd80cf002e03dc02c8b4523a21e7c4db84e10be230cc0258881103e138406780170dfe1e7c1838e591b3217e407a413b842a0ac207bc15f0032084c31191c722d607841d98fc9041e03da064c017019103be1798f6480b7050c00c805b027603bc1a68eb702be1b542c7821502723acc796413b97f602d400b82b1144d03be00c805b02ae057c31182ce80b7005c5fd80b5144e00642c7862301de016c1fe83d51acd016e0a180ef0032188c2c786d505620f5420184010afa080c10a815924d204ec878871d02ca127c02d41658032233c337897882bf2fec05a816882872fec093c6f1022a005c37886f7024e050c0b2815f110201640f4416b802e4cc20b2c143016a0064378801702ca05a600b8a2682cb033c3cf415f986626da0a1c059002e1bc467886bb028605a40af816b02da05940ba86f10df21aec0bc93f7186105e637886f7175e0b9c77f4175a7ee31720b2c16d02d6050c02c86f10dee2ebc37c86db002e059423084d682db1bc45c1416982d205ae3788ae682d31bc45ce816d02d605a437886f7175e1aec0ba8e69019e0e4c2a0817a82eb05a40ba81790de21bdc5d7858308c2050c1738059002e33c40bd839722a22fa20bdc46102860b9c09380590db61ac20bcc16b0e9a1bdc35d86570f1e188430b8e6d080227fc45d82dd1ee215447c982fb08ae08f20bac6f1174d05ae0b48143024e01640b5816d08c21bc417386f7175e1b6c0bc817518be160c1cb84ba82f338445f1417591562e9a0b6c6f1022905ae070805902d248cc0b4846102860b9c37886f7175e016400b8cf1072605ac8a88d2117d105ae1c981690286049c02c80170de233c469086f108c20b9c37b8baf0df21aec35e915118de16e40f983a5141e0e0c63481350b4646cc86a41698df21bc40b3c01709ad05961738e1082bf1aec35e83cb0e7641320a1c0170de22a2a093c6f102861be43788017084a049a0a1c6f90aca1bc45ce4029890a00a209dc01706164a4a092c1ab2491045e1b580ed253d043e3758330820f2d6c16e820f067901be087834b00de041c95b809505ba4a041a582f0821f0bd42314107820e4dda086cabb0691041e36080090a2501be318874d26ee1b0c35d8bf3020e1d141b38f1900dd041e1a5874d256e072a02bc34d00ad03de13082f502f903860708b81002e474407b8b8514b22a84389850916fa2ddc02c8b79020e134c5bd41078e262de45508b77002e38bc0708b8100ce0fac5b240f7802e3ae48e840e190620452008cbf30e9a0042068c1b3068d033e32b936e800b0014067409f800a222a04dc0050f09021e9c28bae80ff4e0c38f823080fb274409d406b8a5215da034d3f90169019e1d593dd0d761c42032c2e90249007e3148543069a056c09b81390b1e012412280f680171b3c7db400580fe00141908906800b005c00f800b1272140447686d1010e0014469806b21220e4c18b9015122d007e00b88ed0da2021c49c87a50e26248c29088948017007c0338065117e23b4695891a800b01fc0058939003e019c03282f9010e01f43a58005121a0d2c034891b1a5603fc3d08821128e1c2c48f4005800a041a03ec005127901a69b3920302be0a12005c0051272007c0338065020e22fc290801711da236c3f587a51a5605cc510891a800b24e4369801f00d201f445f8521000a24cc04d817507fa2434005891f08e212847ca904d0a0e139c0798529004e006c48d84730d9e24ac31e86e510bd026e002893300fa007c45f8521122e4044408922b00ff005c4764005803e22fc03e807f00d2189c49c86d300ce01943a893671f1e) (ReplayFast.packedGroup 6 0x4c3cd40f78026509a07ac013283d03ce009895081e3004c49a40ed80262cf2071c0131771037e0098a8a81ab004c53940cb80262b9a05ac013146d029e0098b2c8147004c56a408f8026277a041c0131431020657c8a5b004d01a636884e307260052029c0131769012e0f9913e806f0cec743401989721a52009c0130dfe1b2c01380190c46163c15881f30096005c7188d2102d60e4c01b80a3235100de00b8037011d012e00c80130dfe009c158862300960874581404b8dfe004c0138f91009600dc00c86230d9638c469082cf027626ac0b583930742040c06a879f12e62d1409680f0806f006400986ff129a009a009c037016a006400980070e9e0d4c0298d4d022202041884053806e004c05a86ff27f2073c28285a111861f542f992bf022a11d40b580a7033a135a01bc0cb006e004c03486ff002e230c02981cf257e17cc0b581150faa020c29180f907dd032e00b808f97be284a034c0690025020e37f86cb039e4afc9fc811501be17cc029816b050e0e5c29188470b5621e435588211bea023a029c5050032032c04180528197004c06580b48103073ca1a826d042e0d44040816f1fa10356904801f022d033e1758120819b148c0998d9881971414873805280cf073c2828b470a7215e2029c1cf08a64b72024c14b0449009e00b80e2801b059c3898167170e003402c8521070a274a006c16701aa2b6c0b380271d722e4c37480cd171e2e1c00b8a7f0da217b431e8b892452142435d8e910e3616d44d5804910be0034294810c804f2e1c0b380d50b7e059c0298b89019a2e3c00b8a7f0da214240338e9116ce009c22a80cb1719014e0668b8f15b6059c06780e1094e14042358489172640b45c589d30a42014a067c0cd171e2b6c0b3851d019e2e4c02980d594b22e2a067ceb902cd033641881668197059c4188b8f0a3e2b3475c8b92800f001c11b40c1800e169205ec00711a102c60039234813f001ca204023800e008a048c00707cd022e0038f9a810f001c3294081800e110203cc007258101d60038c0e80e7001c8194063800e222202ec0071fb901360038724805f005c6cc40278c460b3c0038d21075e00bc0a183a10b1e188c0249209004e11e47968eb301e635ac28a8735009900be69083a10e3a163c31180492412017430c81e1005e3fd48758063057e08fa031c6230b1e1864904894d21d100be90486230b1e017430c81e1009231d416083011a420e8490486230b1e017430c81e11f92012475981e1021a1c74017405d8b1e188c0248d2100ba26ac63a8959021a047a02ecd21074238c438e858f0c460124904805d01da196c7d981e11fea253412f405d9a420e8438e858f0c4601244d593771fea1ea49579398809b22f430c403592aa01ba018c6370c7a021a00ac0ff05fe07cc89f821b0a69003643088a122361f7c0484007800e00349d84007801a08fc00a80071cda00c400687210e3e0a5c36a87190da61b640718147002648ec05a4031802a001c36986b30e3200d45d7804d011600c40d486d700b21b5436986c90db21e7c1c880e2809b39b400686b50da61c7c1638619018100d638f80071cda1ad436b804b058e186400c40318daa1b4c36c80bc802b077c00386b50d661ae439087190da61c7c736932d04461cf43da8619003202c4026400780c631f400693ad002a09a404f806319d600c467c85dd19ba0f942df8f510ed21dac3fc8777269621c46728375000e4e8c03a8c8880630aa4343812905a10056117809f00c61b5439087190da61b5c38f86d9019a00542ee8ceb19f20aa421a8687006a32dc994829108fe00c466a8c8908560204710841300e6230c03c4035806a1b4c36c868704220aa436a86d71c4240140fb877318be302440d804b1656479c22e4015801a03349d6822f013e018c2df86d50db233ac66e805d07ca10c431b83932652400465b8035200a1da43b587f90f624d2c67293a3019e32fc00a80cb211607f2066c06318f9027e031800d1991018e04f800d00c6331c3418ccb0bba0332067c6131d7d0336006806318ee331c1f28cc3086203342df94531ea20dd4003837b0ed633143bb93a3190601d600686d50dae1b6411782412652502c134840700e9018e2df800d0daa1b5c36c80cf275a0354342868919de177466d83e5045e0904994826900c61da43b587f90eee4d2c67183812746502c4348c8681ab033c2df86d900c6230c1458770819f31e4344809e807b17b401e40c18f2e332c65c826b198102f62438ba681631ad435987190da61c7c73682230c321e5a02dc0190f2d003635b800d00b6110c224851280b7016c00c80b10019016e006805b016302c435a871f275102c635b84010a25016e00686b30e321c7c0588447088a1a5c02e874100b6033a058c00d016202f436980c114621134171805d04d22ebc02d805d18fa33ac67c8ce519ba14dc2e5876919761f0411a8e6d196e064465f405b8daa1b4c02d8ba681831adc289405b8da60e2a006c6b50e3e003469185051fd6016c06084650031030600685050e32030202dc00d0a0a3fac691871900b60306793905a80b71ad435986b90e421c64369871f11260b8c7ef829d08ca3dc40e380f4809b509c669400d8d661c6436986d902ae2a7c02680c1001a013c04f8b450db21b4c29486d50bb2038c29486b30e32)))) (q (q (ReplayFast.packedGroup 6 0xd342f28ec507f23ef46fc400381160284011834d0d8a11dc1a28eb513aa101412b85cd1d8a0744013818b000616ea050c34d00b602ec29d85150d8a326a045c023026e028404584011ade146422680aa81430d3476f834506861b0c9dd408b804604dc06c834d01de326403dc4bd01d200b202dc023069a022c09b815b01de013406c807b0802021c02d8c990979021e1a68edf0f7d01ee0ad834d1ade146439c80b680e702d407184c101bd016e02b802d0e724aca022c023016900fe1a6815b08d61464077811d08063f62011c023007e016c1b38365069a056c2a7804480b70d340ad8515256611dc45b80a0807f00fc1268023069a056c1a086c50a2a153c2a88045817e01ec64c818a807f0d340ad83428047019c011403580a6009c096805b008a03744b08841023e063a011c03f006a009c043805302b6106c1a68023004a0d0c1a082430d8a1afc36185190a2a0fb4769852910a24034096885b0196178445286e920d5008e0ad834d0eae01cc01183430682093414486c50316146428a84451931008e043815b08360d340688289066e008c0c540d186ae014c0ad834d068a1b1435f86c30a3214541f68ed3013e256445882c50bd604b2043c15b069a09540038343004a1d5a01fc087007e1d5a04fc34d24be0d0a01ac0d3006a0d340ad80d10f721d5c29f853b0aea12f40c5807b017e093404f83451fe61b1417985191ca637da069c9550a8e0d340ad87b901a21ce41a086c50d86146499c8df681a3056c1a68d6f25661454360838d01a5033e2fd9105004e18042c3812d0c060fb42c0834d02b6033c28c847708f20344069c6310142069c5ec85ba81a30d340ad86c5068a0d0416086bd026e3ad45fd853b03a205da067cd6f07da180a061c461091d0306033801c8027090c009938881730b7407140b1807a1e7a051c6d110f1027e1a680d2800b147400240238696166a00dc01b004502564fc802680fb03fc8e74065a6c642c484d40638c5a00941a586d1003a1c5c3f087a705ba00ac0a591a305ca013e9dc82fe805705cc065806d05ce42f414f401d8056023c2938d99022242fc00e402ba02a00760708525011d0046032809f003a00445fd84ff024d00760088bfb024e1be483980170b52065476d40118e9a00ac5f986a1009e1d3401586a105c216a400e86c500c60bd41798bfb20e604dc11e807d027e0574008407d802e11fc84c91f880571d34839801d05e62d4c391807d248200ac2d484b680570b8454f854f01290076839801d16a616a43a68223002e00ac391812f067e20d454f869b0e7e00242898f7b18ea0304899402ba0e600745a9874d17e61a841708a9f012a0d9c068401d803a18a44d5401da48216a425b92410b521d3417080950aa6030401f802b003a0f944cb83bc812b1d343a0874506ce3f8a03ec36701723b240d9879c80c7018c11140659d720194839805280cb032c076808300ca01f42d4812d17f61d3405a82e9002e3c542c38247012a01640a18120812b009c2c381f705d211ac4c987e710b2080440c905c8107005c06f406581da01f42d4812d0b0e17ec00b8bfb0e9a426402c814319e2019406a80830252033a032d099016a16a4096801719e2050c5fd80590b0e1d34032407d81da005c2fd81071e2a009c3a685a9025a161c31682dd1aa201f404a823903e6013401084d7041a07fc447814504ce045c08791d081330ba417380a2812b005c06f80990c42014c315862d002e02c406180ed1b32091c1748095004e0ed49558357048216a45fd874d002e4cb40ef874308fe4ca483a8126818718b405a40b18c42014c315862d002e025401385a91cda04b45fd82cb05b208d4119801d051e030a04cc017012a009c2d48e6d025a2fec16982330cee00740f5878f00a6026407390cd01620b2c170808d01be030e05a8d990196030c599851f01e5030e17381f7048e09cc1da8d4f1a16191c32292ab06b6030a079c3bf048e03b2073c74d16a2005c3a68355009902c62d482d32841026680a874d02862fcc16985a9046639b404a80990162174c0ae91a10c6e2fec02c81eb0f1e014c01386a1009e04fc0c28cf5084d02663a68017274a0d5405840958b5218a44d5923c80fb2fec3a68059113e03ca037c633011500960378025069618b43a69366804b0094037831d012a01f400b8eda812b00cc037402580de00cc18e806f12b64054928807d004a0404042d21706fd0096037895b004a0d2c3168099008e0ce48f6400f8256021420f802d001e039c0e1406f804a0d2c31691cd007e009418e806f00864aec09680270b0607cc02c802f01c20e5c0a2406f807e005c0f9805300de0252069c2f508a102560138d9911ca4742012c2dd002e00fc12a805300de009c2c28f1504860c7401280f3028e014a012c33b0696009433f831f04a20cec04a81b907990256316834b053e01ec84983670129009616e8024806b042401a40258c5a06ac012836b06d21d349cb4025804a06ac316834b02760754069829b1df6090c00b805300de009c2c28f150222051e13e911c827722bc0d581cd012a274464c40958c5a402a012c1ab0c5a02441b583690cca0092018c0950259004e0098030826b004c2b241338026493206ec01301b904b60098bae8253004c563411f8026125208bc013152d04460098970821b) (ReplayFast.packedGroup 6 0xdc021855919e2016444787e310f22084763887b10b6204402089470eba135c27984710a9647f42898a9502960fb4096930924e2312c8b0915f06b200ec13783970f6501360708037002e33c419180430ab2016443c8821028603d44a384d7008b13cc238854b09a23fe428a404397f603ea01bc01717f62d140208bfb01da005c01b8031003a010c44a882510261e940178001016a135c047807114960fb4026846b008a485428c404da3a203d44a34043802e1b4406f4037806e03b40218041002e037c01186d1003a00cc0178bfb08d62d1422a804707da144c2948cff1dae13640dd8452808f266c8b0404581f24c12021c023002e037c00e8bfb028603ec0218ed3008a03843688895104a251c00684710a9643e2022c023002e03d2021c02317f603ec00b80df0da2007444a8825008601f4047404381c2251c7bd800c8083005c008879e806f2534076802717f6189c0088017000624640588027123204b42c18017003a3c54008879f1b322d1422a887b108e1d942d68f0b0d2100c60148023026d00962e285188013005c012802301be00242388031011e01040064031801e02445a24009806200dc0078091004a106c5a28023011e008c01380df00820024366801d10f2208438b87e101c203d455681f3193d002602986cd0046007438b87e10f4e223c73880df06961364070800d01ea00243d1812d00aa2a542a480cb1e320b9c02740098a52158400481710296146a020c04109b64742020c4cb01c10096007802308d6009406f808f00c603e489a40258232003c012894304a248140b182ed015211ac0198091006e0d2c24c830f1ca609ec289928106f900de0078025069609541a1816112da19641578f1900863bea007c047008a4944011803704aa189c1a5800f1bda43f4020812b07c23acc016816320a5003e023804513a2008c01b800f002e0e24092924905ea06d4091813e808f01140118037001e09541b78efb024a4924a0181b5018e04fa022c023006e003c12a834b139625b43c58343088e01141b78efb018e135402380d7027e02f485d875709de0522022c25506960d0c021816104aa25b44e584470696189c09e84d507fa43f2021c2550f16015c4e5400f84aa189c1a580430d8618740228343009a003c02bc07708063aca026c2550d860a9c7878efb09aa0b6c023c1610279011602186271dde0e8c8f6400f801e0212021c2550c4e0d2c0759017280602bc92482c921fa3bec30d800f87f6003a01bc41b00a6038c31d8037006600c401385850d9a008c00e834b0266005c06f922b111e1d1c42f885b1ce20fb429488df00c900de0718031004e014c2c286cd004600741a58269064621ec44788790e2e216c3b28e711d8e20843d3841b0c764d8c3a38243002e037c04780e1006e03fc17f81f903ea00fc1ab834302960ab40b88c7f032e031407887c307b21a3a01fc6cd21e6446c09686a70266280424740318062415406f403185f200c436193768063010c029802301be1b4400e834b10c2223c45088550f3230540184001800200a48738136807b0b9c17c86d1003a21e405a80f51d8e450200ac6ad02890006065808305f200cc07a808305ce000400e80b501463b1c17f81f303ee009c96891150a69000607180b50066020c17c803d168a023c06586d105f2007404b87a510f23b1c01982e701ea038417f84ef03ee009c4bb82f905fe07dc0138d9922ae01c44ee8015000206ec0729408807b023c06582e70da20be400e91d101fe21e476382ff03e607dc013806926c2366201bc6ad05ca1aa41738065014d00d6044805280674fb453680db025a3a7406d8017003a037c06d8033004e1b3443c8845185e0e4c25f80b4805300643118002803f21ec904881103e6292c08281dc8037008c00f80198006006c00c811b1ffd00660118067026e006c1a6801902b600fc25e8087028600a42a78c9880531c6c8158d6e8033008c00c8067026e188400d807b009a009c366834d02b600fc25e81bb0f322d1426b852b21863b5c7848455005100660118067026e188403d804d004e0d340ad8035003211c428c80730c1244f200dc34d008a008c0338137007a015c00d800300f6056c01b8344807b011401e801b0046000c03d834d07a2011c8c2803793a2494401b8fc322dd011e19f8cb3008d006e022802300ce04dc001803d0b2a01ec03f86f704ba006c016805d26f101160118067026e04e4759403d80460d3401e840920f200f40338023026e0d3410f815b01dd00f60338023026e00f43108002807b3a943cf812d00ce01ec0268027008a00f411d80de80e701cc096407b80ce01ea026c0590046013409b407b814a000a00cc2ed069a056c06c80ef00320d1203cc0ad0392054c8b740758c7a04b202dc46b23da1464249853b1915014638d80230c4a0202026c34d02b611ac08e834d02b6036407790df21e1000e0ad834d009a022c050800301de036402886c508f20d041a2802d05820aaa028c34d01b203bc28a857500f500d636086c31b621462001c023069a000c36086c30d7601d2001c08b01420d3401180031ade14643628341068a3ad40288ec500463afc121835708d61af429c807900b616dc0d680348007022c050834d009a016c01180030a2a2a4c2ba818b097a02ac1a2809f1d6602bc1fc808c8157)) (q (ReplayFast.packedGroup 6 0x1c008800900260074013800f0d9a000407180930fda032c005804080330c74008401380020044003800900260004019800d000e106c07d800f005e147c008800901da009c36680148023009c007802f000e106c0008033001a1b34008801901da006c07d851f0029006e00d8011802e009c003841b001e00bc01080b501be009c0fb8001003a004423580008043023c05a80010066003436680fb1e4218dc010845501c6005c06f81f7192209e2010c08f00021b3400e80b51da20e4c010813101bd008607d80010066003429586cd1dae06f407881bf1e421b9c79582b500e2225440984190876026c4048ed1072a024c3e788910139006e95f8000802b0f2406540138226073c27d826d13e206bc0a040118d9a21e476384fb25de124c07c8393002a0bfa007d0150001001e00090150075001601681630049000600280e3000e0074000808305f203d400786d110f23b1c06582e7007a0bfc0598026801f020c06582e705f2001c07a80e10da2000400e8717111e225443c87e10fda209417f81f3001600ec01c800f091e0e4c4a68027073a169c008812c8017189c20d800901da004c9b240018016005c00380f501be03846788053003a1c5c44a87e1104a000435586ad0b0a161c24782ff004e04b41c9804a8003014c00d801719e2001c00e87170fc21e9c43c80df01ea023c070803b0046003400080210c6600d422f91fd0a96052c0b0851307ae00aa01ac01719e2001c00e80df112a209444780f501c2123c1c99131025a26fc0654023802e037c23086ef0195006e00b8cf1000e007444a88250e2e1f8443c80df01ea038407682e90eba07cc065800f091e45441c9812d227e009c2c280118dde44c4006400f81c2001c23080430019002e0298007003a002c08a86cf083600bc047863b002e037c43088a1003603dc003801d000a023c06f80f50d9e2254412841b001e00040068011128e2d144bb8026803703fc17c86cf112a209488d8c430d4e04b424783931b32133c01f802680231b3c44a8825008e0e4c230858510f6216c43088a10c761b9c3a38e8310be0fb417285290a2e01940a58723085231fa005c1150022014c0028007083618ec367801d01da023c0078001016a003400586e71e421e9c42f80fb0a52005c06f89dd03763fc2008c053000e106c31d86cf003a2184450822b0195001e002808305f21e7c00383230006014401b808305f247443cc83230006014401b8023000204cc368802900a618ec0018051069a00bc29182872236216c0ad89cd019d001e04182f923a20014041809901da006c07b80070da20be407180cb083602d437481a300a600d401780cd0dd2004403a911a806b1b44291800b050e446c3f688110c6e18f4149812d04861654467861f004e0fb41cb84171481001e00d80f7000a03b404186d101c6032c20d86e9000e00bc291800b22361fb431b863b0c7a0a4c0298d1b0259001e03386e9000a1b4402c87570022446c003810c8037020c00288c501060be48e8801b0106050c01d80ed01321b4443d8895108e2094065803500a6013405a83530a8e01bc01380fb008a17e409a4045808a0bf2026c03b0106026407681430036032c01a80530da221ec4238269009a009c9858061025901360768083003602640a180cb006a014c718803a806b1b4443d87cb111e215443c803b006a02d4112910d0906091c0a58357025a0134013862f238e176c0f9810304ee01b40c6818702a21c740e6857a809b07dc07e906c806b00ec1a986330a8e009c2c2839b025a10cc064800c80372fec02c40118dd2223c88d87e30c6e18ec9b280530486428a002c005018200142a18027002e037c02680ed0022106c00d8cf110c2223c45087e301ee032c14986e90486446c31b804f028a175c01a404f8a86009c3aa81f7016a18b488540058196005c67880e10022106c02680ed00b203ec002800d10c222841ae88991a5e11c40a585290a290136008801701be038400d800900020034230804d0a8601647d180fa809b009c00c803d0195006e00b80df01c233c40088681003602d400480ed009a1f8402780f50eba07cc05c8240809f006c05a80e10c96013c017404d80161c5c017864b0039006e0088055009a006c07b404d802e037c13480e1072633c400e80f5112a1c5c41287e1009a03b4000800d128e263c07d4055802e037c1348011083603841c98cf100aa007407a808f0e2e1f8402680ed000200348f986e70b4603ec79584d90eaa01aa026c04d0eb9015600b801108360e4c678805510c222849fc80fb1e72412c006405580ce0162002c3c90009013e1cb8094809b07cc0fb89f3004d011e07f80c2808b0ff402f404382860112020c46b09fe0c9c83e403b808600bc01d8041006e0c8c235804707da144c28c85290aa2013441c922f09b227c2026c043005e147c00b85bd01bd011e01d8043005e010400b846b008e11ac78a83af244100ee00b8d99009a0384041801719e2010c2ac805910f2208402080cb007603e402791fd001a066426d84611cb21bbc01390d5072616040dd81890b69013e01d80f9010601340708017006e010c2ac8cf100b2223c3f181430082052c0aa930906ae013c00690bb09b6170c09f404f89e611c42a593c3099a144c3a481cd079e0f4c10584048077032c0708083002e) (q (ReplayFast.packedGroup 3 0x1c203800302160012001c0b50016023c001851f0011000e05a800b011e101c01d841b01be1b440008033001a000c029802901da00540044003816a002c04780e3000200cc00684070076106c37380df0da21374294800323da0124076400b81c6101c01d841b01be1b440008033001a001c00587ff01f5002e293888f1ce2001c0a6801f00a50016000846b000e4c1c71f83a70b2616440ed88dd000a0ec2001c03b000211ac0018029069a00c4913815b00f2047402d853b0ae614648b79369015602bc04f400980024afc5a24007800e00440048013003a03b4013841b000200cc00686cd0016006400a80fa8017) (ReplayFast.packedGroup 1 0x4284800115423a5c38883e9032a1af499e85128003000c0038b370001000e00b80010006405401740038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34558 : (runProg 6 (evenMask 217) (s34558,get4 s34558 0) p34558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h54 h61 h64 h69 h76 h84 h91 h96 h100 h104 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z5039,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u109 Z1911 109),Z5772,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7506,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z3859,Z290,Z290⟩,⟨Z1107,(R (R Z5345 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,Z2878⟩,⟨⟨(R Z461 u12 12),Z4311,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1319,(R Z5468 u91 91),Z1319,Z1319⟩,⟨(R u76 Z2284 76),(R (R Z6729 u68 68) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u28 Z3080 28)⟩,⟨⟨Z689,Z4706,Z689,Z689⟩,⟨(R u65 Z1692 65),(R (R Z5614 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7021,Z2507,Z2507⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5218 u91 91),Z917,Z917⟩,⟨Z1960,Z5788,Z1960,Z1960⟩,⟨(R u126 Z2800 126),Z7631,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3882,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z5378,Z1129,Z1129⟩,⟨Z2194,Z6198,Z2194,Z2194⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z486,(R (R Z4442 u32 32) u96 96),Z486,Z486⟩,⟨(R u28 Z1398 28),(R Z5497 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2364 62),Z6886,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z722 7),(R Z4937 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z7144,Z2560,Z2560⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5263,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2834,Z7775,Z2834,Z2834⟩⟩,⟨⟨Z334,Z4079,Z334,Z334⟩,⟨(R u71 Z1169 71),Z5406,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,Z6490,Z2228,Z2228⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4527,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1496 u125 125),Z5544,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2433,Z6916,Z2433,Z2433⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4963 u91 91),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1779,Z5710,Z1779,Z1779⟩,⟨Z2619,Z7321,Z2619,Z2619⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3818,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1072 u69 69),Z5305,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u57 Z2086 57),Z5861,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,(R Z7845 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),Z4243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2254,(R Z6653 u104 104),Z2254,Z2254⟩,(R u57 Z3021 57)⟩,⟨⟨(R u109 Z641 109),Z4610,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1572,Z5584,Z1572,Z1572⟩,⟨Z2461,Z6975,Z2461,Z2461⟩,Z3325⟩,⟨⟨(R u65 Z843 65),(R (R Z4990 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5739,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2660 u116 116),Z7380,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z899,Z5045,Z899,Z899⟩,⟨Z1925,Z5776,Z1925,Z1925⟩,⟨Z2748,Z7538,Z2748,Z2748⟩⟩,⟨⟨(R Z294 u69 69),Z3863,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1112,(R (R Z5349 u32 32) u96 96),Z1112,Z1112⟩,⟨Z2154,(R Z6094 u116 116),Z2154,Z2154⟩,Z2897⟩,⟨⟨Z472,(R Z4350 u91 91),Z472,Z472⟩,⟨(R Z1336 u92 92),(R Z5472 u91 91),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6776 u68 68),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3103⟩,⟨⟨(R Z701 u110 110),Z4719,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),(R Z7030 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R (R Z5237 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u110 110),Z5799,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2809 126),Z7656,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5383,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6245,Z2207,Z2207⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z515 u12 12),(R (R Z4450 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5506 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3231⟩,⟨⟨(R u71 Z736 71),Z4943,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1749 100),(R (R Z5642 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2576,Z7224,Z2576,Z2576⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z5845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2839,(R Z7787 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5414,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,(R Z6526 u116 116),Z2234,Z2234⟩,Z2965⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z4547,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R u126 Z1533 126),Z5549,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u109 Z2438 109),Z6926,(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R Z3263 u125 125)⟩,⟨⟨Z788,Z4975,Z788,Z788⟩,⟨(R Z1790 u36 36),Z5714,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2629,Z7332,Z2629,Z2629⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3825,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z5866,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2863,(R Z7852 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4261 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2272 76),(R Z6678 u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u57 Z3031 57)⟩,⟨⟨Z653,Z4662,Z653,Z653⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5601 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2472,Z6979,Z2472,Z2472⟩,Z3351⟩,⟨⟨(R u65 Z851 65),Z5008,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z5748,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,⟨(R Z2664 u116 116),Z7396,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z5054,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1935,Z5780,Z1935,Z1935⟩,⟨Z2758,Z7602,Z2758,Z2758⟩⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1119,Z5366,Z1119,Z1119⟩,⟨Z2162,Z6126,Z2162,Z2162⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u76 Z478 76),Z4411,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1340 u92 92),(R Z5478 u91 91),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u109 Z2339 109),(R (R Z6824 u68 68) u104 104),(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z705,(R (R Z4924 u32 32) u96 96),Z705,Z705⟩,⟨Z1706,(R (R Z5623 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z7034 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R Z5242 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),Z5805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7675,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5397,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2214,Z6334,Z2214,Z2214⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u76 Z523 76),(R (R Z4458 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1475,(R (R Z5512 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2423 u45 45),Z6895,(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1753 100),(R (R Z5646 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2586 u54 54),(R Z7263 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5276,Z1054,Z1054⟩,⟨Z2032,Z5849,Z2032,Z2032⟩,⟨Z2850,(R Z7796 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4202 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R Z5427 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2238,Z6597,Z2238,Z2238⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z626,Z4566,Z626,Z626⟩,⟨(R u126 Z1545 126),Z5568,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u109 Z2443 109),Z6953,(R u109 Z2443 109),(R u109 Z2443 109)⟩,(R u126 Z3301 126)⟩,⟨⟨Z799,(R (R Z4981 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1794 100),Z5723,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2637,Z7339,Z2637,Z2637⟩,Z3545⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1088,(R Z5321 u91 91),Z1088,Z1088⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5871,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z2868⟩,⟨⟨(R u65 Z428 65),Z4278,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5458 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2276 100),Z6690,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z675 u30 30),Z4679,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5605 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2480 u64 64),(R Z6990 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3357⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨Z2671,(R Z7442 u116 116),Z2671,Z2671⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5206,Z908,Z908⟩,⟨(R Z1948 u54 54),Z5784,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2767 u125 125),(R Z7616 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3878,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,Z5373,Z1125,Z1125⟩,⟨(R Z2187 u110 110),(R Z6150 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u76 Z482 76),(R (R Z4430 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1346 28),(R Z5489 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6866 u68 68),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1733 u36 36),(R (R Z5634 u32 32) u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2548 121),Z7112,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5246 u32 32) u96 96),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z5814,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,(R Z7724 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5402,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,Z6398,Z2222,Z2222⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z576 76),(R (R Z4463 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1485,(R (R Z5517 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u109 Z2428 109),(R Z6899 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3247⟩,⟨⟨(R u71 Z751 71),(R Z4959 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R Z5650 u32 32) u96 96),Z1757,Z1757⟩,⟨(R Z2610 u116 116),Z7295,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,Z5298,Z1062,Z1062⟩,⟨(R Z2052 u36 36),Z5855,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2854,(R Z7830 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4227,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u84 Z1215 84),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2242,(R Z6633 u104 104),Z2242,Z2242⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u109 Z632 109),Z4579,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1564,Z5579,Z1564,Z1564⟩,⟨Z2454,Z6965,Z2454,Z2454⟩,Z3317⟩,⟨⟨(R u1 Z814 1),(R (R Z4986 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5735,Z1805,Z1805⟩,⟨Z2656,Z7363,Z2656,Z2656⟩,Z3551⟩⟩,⟨⟨⟨Z286,Z3839,Z286,Z286⟩,⟨(R (R Z1102 u30 30) u54 54),Z5338,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6010 u68 68) u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z2874⟩,⟨⟨Z440,Z4302,Z440,Z440⟩,⟨Z1288,(R Z5463 u91 91),Z1288,Z1288⟩,⟨Z2280,(R Z6710 u116 116),Z2280,Z2280⟩,(R u121 Z3056 121)⟩,⟨⟨Z680,Z4690,Z680,Z680⟩,⟨(R u1 Z1666 1),(R (R Z5610 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7008,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3380⟩,⟨⟨Z884,Z5025,Z884,Z884⟩,⟨(R u109 Z1902 109),Z5768,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7458,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z5040,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u109 Z1914 109),Z5773,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7510 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z3860,Z291,Z291⟩,⟨Z1108,(R (R Z5346 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,Z2884⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1320,(R Z5469 u91 91),Z1320,Z1320⟩,⟨(R u100 Z2285 100),(R Z6757 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u28 Z3081 28)⟩,⟨⟨Z692,Z4710,Z692,Z692⟩,⟨(R u65 Z1694 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z7025 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5220 u91 91),Z935,Z935⟩,⟨(R (R Z1971 u104 104) u110 110),Z5796,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z2803 126),(R Z7641 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5379,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z6213 u104 104),Z2196,Z2196⟩,(R u57 Z2933 57)⟩,⟨⟨Z491,(R (R Z4443 u32 32) u96 96),Z491,Z491⟩,⟨Z1447,(R Z5498 u91 91),Z1447,Z1447⟩,⟨(R u62 Z2365 62),Z6887,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z723 7),(R (R Z4939 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R (R Z5639 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2563,Z7171,Z2563,Z2563⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5264,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5842,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z7776,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5407,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,Z6506,Z2230,Z2230⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4531,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1497 u125 125),Z5545,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2434,Z6919,Z2434,Z2434⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z780 u12 12),(R (R Z4966 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u36 36),Z5711,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2620,Z7323,Z2620,Z2620⟩,Z3519⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3822,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1073 u69 69),Z5308,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2091 57),Z5862,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2859,(R (R Z7846 u104 104) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z401 1),Z4245,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2269,(R Z6654 u104 104),Z2269,Z2269⟩,(R u57 Z3022 57)⟩,⟨⟨(R u109 Z644 109),Z4611,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1579,Z5586,Z1579,Z1579⟩,⟨Z2463,Z6976,Z2463,Z2463⟩,Z3326⟩,⟨⟨(R u65 Z845 65),Z5002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z5741,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨(R Z2661 u116 116),(R Z7383 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z5046,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1926,Z5777,Z1926,Z1926⟩,⟨Z2749,(R Z7576 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1113,(R (R Z5350 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2157,Z6102,Z2157,Z2157⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z473,(R (R Z4370 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1337 u92 92),(R Z5474 u91 91),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u109 Z2332 109),(R Z6794 u68 68),(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z702 u110 110),Z4726,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5620 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2525 57),Z7031,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z5238 u32 32) u96 96),Z943,Z943⟩,⟨(R (R Z1976 u104 104) u110 110),Z5800,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z2812 126),Z7657,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5384,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z6273 u104 104),Z2210,Z2210⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z517 u12 12),(R (R Z4451 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5507 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z6892,Z2407,Z2407⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4946,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1750 100),(R (R Z5643 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2581 u54 54),(R Z7225 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨Z1046,Z5272,Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5846,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2840,(R Z7788 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨Z2235,Z6530,Z2235,Z2235⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z599,Z4551,Z599,Z599⟩,⟨(R u126 Z1535 126),Z5550,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2439 109),Z6931,(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z791 76),Z4976,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1791,Z5715,Z1791,Z1791⟩,⟨Z2632,Z7336,Z2632,Z2632⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5316 u91 91),Z1077,Z1077⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5867,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z2864⟩,⟨⟨(R u65 Z422 65),(R (R Z4262 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5454 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2273 100),(R (R Z6682 u104 104) u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z654,Z4663,Z654,Z654⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2475 u64 64),(R Z6980 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3352⟩,⟨⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z5750,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,⟨Z2665,Z7425,Z2665,Z2665⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R (R Z5195 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨Z2761,(R Z7603 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z302 7),Z3875,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1121,Z5367,Z1121,Z1121⟩,⟨(R Z2183 u110 110),Z6134,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z2908⟩,⟨⟨(R u76 Z479 76),Z4419,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1342 28),(R Z5479 u91 91),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6852 u68 68),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z707 7),Z4926,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R (R Z5624 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z7035,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R (R Z5243 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),Z5806,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),(R Z7676 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5398,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2215,Z6338,Z2215,Z2215⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z526 76),(R (R Z4459 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1476,(R (R Z5514 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2425 u45 45),(R Z6896 u104 104),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3242⟩,⟨⟨(R u71 Z746 71),(R Z4955 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1754 100),(R (R Z5647 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2596,(R Z7273 u104 104),Z2596,Z2596⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5281,Z1056,Z1056⟩,⟨Z2033,Z5850,Z2033,Z2033⟩,⟨Z2851,(R Z7818 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4203 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5428 u91 91),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2239,Z6598,Z2239,Z2239⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z628,Z4574,Z628,Z628⟩,⟨(R u126 Z1546 126),Z5571,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2444,(R Z6957 u116 116),Z2444,Z2444⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z802 76),(R (R Z4982 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1796 100),Z5732,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2651,Z7340,Z2651,Z2651⟩,Z3546⟩⟩,⟨⟨⟨Z269,Z3833,Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5325 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z5872,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2869⟩,⟨⟨(R u65 Z430 65),Z4286,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5459 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6694 u116 116),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z677 u30 30),Z4681,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1605 u91 91),(R (R Z5606 u32 32) u96 96),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2487,Z7001,Z2487,Z2487⟩,Z3359⟩,⟨⟨Z864,Z5017,Z864,Z864⟩,⟨(R Z1897 u45 45),Z5757,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2677,Z7443,Z2677,Z2677⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R (R Z5209 u32 32) u91 91) u96 96),Z909,Z909⟩,⟨(R Z1949 u54 54),Z5785,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2769 u125 125),(R (R Z7625 u104 104) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3879,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1126,Z5375,Z1126,Z1126⟩,⟨(R Z2188 u110 110),Z6158,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z483,(R (R Z4431 u32 32) u96 96),Z483,Z483⟩,⟨(R u28 Z1347 28),(R Z5494 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6878 u68 68),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),(R (R Z5635 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2550 121),(R Z7140 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5258,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5816,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,(R Z7728 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),(R Z4062 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5403,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2223,(R Z6442 u116 116),Z2223,Z2223⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z579 76),(R (R Z4466 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,(R (R Z5518 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u109 Z2429 109),Z6900,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3254⟩,⟨⟨Z758,(R Z4960 u91 91),Z758,Z758⟩,⟨Z1758,(R (R Z5651 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2611,Z7301,Z2611,Z2611⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3806,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1064,Z5299,Z1064,Z1064⟩,⟨(R Z2053 u36 36),Z5856,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2855,Z7831,Z2855,Z2855⟩⟩,⟨⟨Z387,Z4231,Z387,Z387⟩,⟨(R u84 Z1220 84),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,(R Z6634 u104 104),Z2243,Z2243⟩,Z3018⟩,⟨⟨(R u109 Z635 109),Z4582,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1565,Z5580,Z1565,Z1565⟩,⟨Z2456,Z6968,Z2456,Z2456⟩,Z3318⟩,⟨⟨(R u1 Z817 1),(R (R Z4987 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z5736,Z1808,Z1808⟩,⟨Z2657,(R Z7365 u104 104),Z2657,Z2657⟩,Z3563⟩⟩,⟨⟨⟨Z287,Z3840,Z287,Z287⟩,⟨Z1103,(R (R Z5341 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2136,(R Z6018 u68 68),Z2136,Z2136⟩,Z2875⟩,⟨⟨Z447,Z4303,Z447,Z447⟩,⟨(R u28 Z1291 28),(R Z5464 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2281 76),(R Z6713 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u121 Z3058 121)⟩,⟨⟨Z683,Z4691,Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5611 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u110 110),Z7010,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3382⟩,⟨⟨(R Z885 u20 20),Z5036,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1903,Z5769,Z1903,Z1903⟩,⟨Z2719,(R (R Z7481 u104 104) u116 116),Z2719,Z2719⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z5043,Z895,Z895⟩,⟨(R Z1920 u69 69),Z5774,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7520 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨Z1109,(R (R Z5347 u32 32) u96 96),Z1109,Z1109⟩,⟨Z2147,(R Z6081 u104 104),Z2147,Z2147⟩,Z2885⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,(R Z5470 u91 91),Z1322,Z1322⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6761 u68 68),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u28 Z3091 28)⟩,⟨⟨Z695,Z4711,Z695,Z695⟩,⟨(R u65 Z1695 65),(R (R Z5616 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7026,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R (R Z5222 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5797,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z2806 126),Z7652,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5380,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6222,Z2198,Z2198⟩,(R u57 Z2939 57)⟩,⟨⟨Z493,(R (R Z4446 u32 32) u96 96),Z493,Z493⟩,⟨Z1459,(R Z5501 u91 91),Z1459,Z1459⟩,⟨(R u62 Z2367 62),Z6888,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z725 7),Z4941,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R Z5640 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2564,(R Z7183 u104 104),Z2564,Z2564⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5267,Z1027,Z1027⟩,⟨(R u71 Z2018 71),Z5843,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z7781,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4098,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5408,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,Z6510,Z2232,Z2232⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z4539,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R Z1498 u125 125),Z5547,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4972,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1788 u36 36),Z5712,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2621,(R Z7327 u104 104),Z2621,Z2621⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u69 69),Z5310,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2093 57),Z5864,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2860,(R Z7847 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z415 65),Z4249,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1235,Z1235⟩,⟨(R u100 Z2270 100),(R Z6666 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z646 u69 69),Z4651,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1594,(R (R Z5598 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2465,(R Z6977 u104 104),Z2465,Z2465⟩,Z3335⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z5742,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,⟨(R Z2662 u116 116),Z7385,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5047,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,Z5778,Z1928,Z1928⟩,⟨Z2755,Z7598,Z2755,Z2755⟩⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,(R (R Z5351 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2159,Z6110,Z2159,Z2159⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z476,(R (R Z4371 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1338 u92 92),(R Z5475 u91 91),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u109 Z2334 109),(R (R Z6816 u68 68) u116 116),(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z703 u110 110),Z4727,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5621 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z7032 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3425⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z944 84),(R (R Z5240 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1977,Z5803,Z1977,Z1977⟩,⟨(R u126 Z2813 126),Z7659,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3911,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5386,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,(R Z6329 u104 104),Z2212,Z2212⟩,(R u57 Z2946 57)⟩,⟨⟨Z519,(R (R Z4454 u32 32) u96 96),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5508 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2411,Z6893,Z2411,Z2411⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4948,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1751 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2582 u54 54),Z7259,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,Z5274,Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z5847,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2846,Z7791,Z2846,Z2846⟩⟩,⟨⟨(R u7 Z341 7),Z4110,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1186,Z5417,Z1186,Z1186⟩,⟨Z2236,(R Z6581 u104 104),Z2236,Z2236⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z621 u45 45),Z4554,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1536 126),Z5557,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2440 109),Z6934,(R u109 Z2440 109),(R u109 Z2440 109)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u76 Z795 76),Z4978,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1792 100),Z5716,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2634,Z7337,Z2634,Z2634⟩,Z3533⟩⟩,⟨⟨⟨Z247,Z3827,Z247,Z247⟩,⟨Z1079,(R Z5318 u91 91),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5868,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2865⟩,⟨⟨(R u65 Z424 65),(R (R Z4263 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5455 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,(R Z6685 u104 104),Z2274,Z2274⟩,(R u57 Z3033 57)⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5603 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2477 u64 64),Z6981,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3353⟩,⟨⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨Z2667,Z7428,Z2667,Z2667⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3679,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z5198,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1942,Z5782,Z1942,Z1942⟩,⟨Z2764,Z7604,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),Z3876,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,Z5369,Z1123,Z1123⟩,⟨(R Z2185 u110 110),Z6142,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z2913⟩,⟨⟨(R u76 Z480 76),(R (R Z4426 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1343 28),(R Z5480 u91 91),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6855 u68 68),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u7 Z710 7),Z4927,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,(R (R Z5632 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u121 Z2544 121),(R Z7048 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R (R Z5244 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z5809,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2821,Z7704,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z328 71),Z3951,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5399,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,(R Z6342 u116 116),Z2217,Z2217⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z545 u91 91),(R (R Z4461 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R (R Z5515 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2426,Z6897,Z2426,Z2426⟩,Z3245⟩,⟨⟨(R u71 Z748 71),(R Z4956 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R (R Z5648 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2607 u116 116),(R Z7278 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z5283,Z1058,Z1058⟩,⟨Z2044,Z5851,Z2044,Z2044⟩,⟨Z2852,Z7820,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),Z4211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R Z5429 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2240,(R Z6622 u116 116),Z2240,Z2240⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u109 Z629 109),Z4575,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1547 u96 96),Z5575,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2446,Z6959,Z2446,Z2446⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z808 u96 96),(R (R Z4984 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1797 100),Z5733,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2652,(R Z7341 u116 116),Z2652,Z2652⟩,Z3547⟩⟩,⟨⟨⟨Z270,Z3835,Z270,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5327 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z5958 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2872⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5460 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2278 76),(R Z6702 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z678 u30 30),Z4682,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,(R (R Z5607 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2490,Z7002,Z2490,Z2490⟩,Z3372⟩,⟨⟨Z873,Z5018,Z873,Z873⟩,⟨(R u109 Z1899 109),Z5758,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7456 u104 104),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5212 u91 91),Z910,Z910⟩,⟨(R Z1950 u54 54),Z5786,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2770 u125 125),Z7627,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,Z5376,Z1127,Z1127⟩,⟨Z2189,(R Z6162 u116 116),Z2189,Z2189⟩,(R Z2928 u104 104)⟩,⟨⟨Z484,(R (R Z4434 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1349 28),(R Z5495 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2360 62),Z6884,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),(R (R Z5636 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2551 121),Z7141,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5261,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z5839,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z7729,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4070 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5404,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,Z6457,Z2224,Z2224⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z585 76),(R (R Z4467 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1490,(R (R Z5519 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u109 Z2430 109),Z6905,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3255⟩,⟨⟨Z762,(R Z4961 u91 91),Z762,Z762⟩,⟨Z1763,(R (R Z5652 u32 32) u96 96),Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z7314,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3808,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1067,Z5301,Z1067,Z1067⟩,⟨(R Z2055 u36 36),Z5858,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2856,(R Z7834 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z389 1),Z4233,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2245,(R Z6646 u116 116),Z2245,Z2245⟩,(R u57 Z3019 57)⟩,⟨⟨Z637,Z4586,Z637,Z637⟩,⟨Z1566,Z5582,Z1566,Z1566⟩,⟨Z2458,Z6973,Z2458,Z2458⟩,Z3321⟩,⟨⟨(R u1 Z823 1),(R (R Z4988 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z5737,Z1817,Z1817⟩,⟨Z2658,Z7369,Z2658,Z2658⟩,Z3564⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,⟨Z1104,(R (R Z5342 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2137,(R (R Z6022 u68 68) u116 116),Z2137,Z2137⟩,Z2876⟩,⟨⟨Z458,Z4306,Z458,Z458⟩,⟨(R u28 Z1302 28),(R Z5466 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2282 100),(R Z6719 u68 68),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3069 u91 91)⟩,⟨⟨Z684,Z4694,Z684,Z684⟩,⟨(R u1 Z1675 1),(R (R Z5612 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7014 u116 116),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3384⟩,⟨⟨(R Z887 u20 20),Z5037,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u109 Z1905 109),Z5770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2735,(R Z7482 u104 104),Z2735,Z2735⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z5044,Z897,Z897⟩,⟨Z1924,Z5775,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z7531,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,Z3862,Z293,Z293⟩,⟨Z1110,(R (R Z5348 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2149,(R Z6082 u104 104),Z2149,Z2149⟩,Z2888⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1331,(R Z5471 u91 91),Z1331,Z1331⟩,⟨(R u76 Z2287 76),(R Z6767 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z700 u110 110),Z4718,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5618 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z7028 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R (R Z5236 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5798,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z2807 126),Z7653,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5381,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z6226 u116 116),Z2204,Z2204⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z514 u12 12),(R (R Z4447 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5502 u91 91),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z6889,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3211⟩,⟨⟨(R u71 Z733 71),Z4942,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R (R Z5641 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2570,Z7221,Z2570,Z2570⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5270,Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5844,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,Z7786,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5413,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R Z6514 u104 104),Z2233,Z2233⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z4543,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R Z1499 u125 125),Z5548,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2437,Z6925,Z2437,Z2437⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z785 76),Z4973,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1789 u36 36),Z5713,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2623,Z7329,Z2623,Z2623⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u69 69),Z5312,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2099 57),Z5865,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2862,(R Z7851 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2271,(R Z6677 u104 104),Z2271,Z2271⟩,(R u57 Z3030 57)⟩,⟨⟨Z652,Z4659,Z652,Z652⟩,⟨Z1595,(R (R Z5599 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2469,Z6978,Z2469,Z2469⟩,Z3337⟩,⟨⟨(R u65 Z849 65),Z5006,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5745,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R Z2663 u116 116),Z7392,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z5052,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨Z2757,Z7599,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1118,Z5363,Z1118,Z1118⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u76 Z477 76),Z4407,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1339,(R Z5476 u91 91),Z1339,Z1339⟩,⟨(R u109 Z2336 109),(R Z6823 u68 68),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R Z3120 u92 92)⟩,⟨⟨(R Z704 u110 110),(R Z4922 u91 91),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z7033,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R u84 Z947 84),(R (R Z5241 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1981 7),Z5804,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),(R Z7673 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3935,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5388,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,(R Z6330 u104 104),Z2213,Z2213⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z520 76),(R (R Z4455 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1473 u61 61),(R (R Z5511 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2420,Z6894,Z2420,Z2420⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1752 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2585 u54 54),Z7262,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,Z5275,Z1053,Z1053⟩,⟨(R Z2024 u104 104),Z5848,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2848,Z7793,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),Z4114,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2237,Z6590,Z2237,Z2237⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z625 u45 45),Z4562,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1544 126),Z5567,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u109 Z2441 109),Z6947,(R u109 Z2441 109),(R u109 Z2441 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z797 76),(R (R Z4980 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1793 100),Z5718,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2635,(R Z7338 u104 104),Z2635,Z2635⟩,Z3534⟩⟩,⟨⟨⟨Z265,Z3829,Z265,Z265⟩,⟨Z1082,(R Z5320 u91 91),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z5869,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2866⟩,⟨⟨(R u65 Z427 65),Z4274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5457 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2275 76),(R Z6686 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u57 Z3034 57)⟩,⟨⟨Z670,Z4671,Z670,Z670⟩,⟨(R Z1603 u96 96),(R (R Z5604 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2478 u64 64),Z6986,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3355⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),Z5755,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2668,(R Z7439 u104 104),Z2668,Z2668⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5204,Z907,Z907⟩,⟨(R Z1945 u54 54),Z5783,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2766 u125 125),Z7615,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3877,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,Z5371,Z1124,Z1124⟩,⟨Z2186,(R Z6149 u104 104),Z2186,Z2186⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u76 Z481 76),(R (R Z4427 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1344 28),(R Z5488 u91 91),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z6864 u68 68) u104 104),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4928,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R Z5633 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z7109,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R Z5245 u32 32) u96 96),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨(R u7 Z1990 7),Z5812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z7723 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z3959,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5401,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,(R Z6394 u116 116),Z2220,Z2220⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z573 76),(R (R Z4462 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1484,(R (R Z5516 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2427 u45 45),Z6898,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3246⟩,⟨⟨(R u71 Z749 71),(R Z4957 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R (R Z5649 u32 32) u96 96),Z1756,Z1756⟩,⟨(R Z2608 u116 116),Z7287,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5297,Z1060,Z1060⟩,⟨Z2046,Z5852,Z2046,Z2046⟩,⟨Z2853,Z7827,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1212,Z1212⟩,⟨Z2241,Z6625,Z2241,Z2241⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z631,Z4578,Z631,Z631⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨Z2452,Z6962,Z2452,Z2452⟩,(R Z3315 u96 96)⟩,⟨⟨Z811,(R (R Z4985 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1799 100),Z5734,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2655,Z7342,Z2655,Z2655⟩,Z3550⟩⟩,⟨⟨⟨Z285,Z3837,Z285,Z285⟩,⟨(R (R Z1101 u30 30) u54 54),Z5333,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5986 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z2873⟩,⟨⟨Z436,Z4298,Z436,Z436⟩,⟨(R Z1282 u91 91),(R Z5462 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u100 Z2279 100),Z6705,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z679,Z4683,Z679,Z679⟩,⟨(R u1 Z1663 1),(R (R Z5608 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7004 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3373⟩,⟨⟨Z882,Z5019,Z882,Z882⟩,⟨Z1900,Z5759,Z1900,Z1900⟩,⟨(R (R Z2691 u20 20) u36 36),Z7457,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R Z5216 u91 91),Z915,Z915⟩,⟨Z1957,Z5787,Z1957,Z1957⟩,⟨(R Z2771 u125 125),(R Z7630 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3881,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1128,Z5377,Z1128,Z1128⟩,⟨Z2191,Z6166,Z2191,Z2191⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z485,(R (R Z4435 u32 32) u96 96),Z485,Z485⟩,⟨Z1358,(R Z5496 u91 91),Z1358,Z1358⟩,⟨(R u62 Z2362 62),Z6885,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z720 7),Z4936,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),(R (R Z5637 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2556,(R Z7143 u116 116),Z2556,Z2556⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5262,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z5840,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,(R Z7730 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4071 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2226,(R Z6486 u116 116),Z2226,Z2226⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4525,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R Z1495 u125 125),(R (R Z5520 u32 32) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2431 109),(R Z6912 u104 104),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3257⟩,⟨⟨Z773,(R Z4962 u91 91),Z773,Z773⟩,⟨Z1765,Z5708,Z1765,Z1765⟩,⟨Z2613,Z7320,Z2613,Z2613⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3809,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1070 u69 69),Z5302,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨Z2857,(R (R Z7844 u104 104) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),Z4239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1224,Z1224⟩,⟨Z2248,Z6649,Z2248,Z2248⟩,(R u57 Z3020 57)⟩,⟨⟨(R u109 Z638 109),Z4594,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1569,Z5583,Z1569,Z1569⟩,⟨Z2459,Z6974,Z2459,Z2459⟩,Z3322⟩,⟨⟨(R u65 Z840 65),(R (R Z4989 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),Z5738,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2659,(R Z7378 u104 104),Z2659,Z2659⟩,Z3566⟩⟩,⟨⟨⟨Z289,Z3858,Z289,Z289⟩,⟨Z1105,(R (R Z5343 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2138,Z6029,Z2138,Z2138⟩,Z2877⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R Z1313 u30 30),(R Z5467 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6725 u68 68),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3071⟩,⟨⟨Z686,Z4698,Z686,Z686⟩,⟨(R u65 Z1689 65),(R (R Z5613 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7019,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3385⟩,⟨⟨(R u84 Z891 84),Z5038,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u109 Z1908 109),Z5771,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7488 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34558 ok34558)
