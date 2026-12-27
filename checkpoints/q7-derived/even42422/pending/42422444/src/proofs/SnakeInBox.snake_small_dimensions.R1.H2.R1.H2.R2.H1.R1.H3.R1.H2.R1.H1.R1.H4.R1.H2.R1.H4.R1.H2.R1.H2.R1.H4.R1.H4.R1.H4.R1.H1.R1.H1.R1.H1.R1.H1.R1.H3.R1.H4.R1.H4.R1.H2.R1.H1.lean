import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s32449 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105931) (lf 7453223280784909303834) (lf 90117)) (node (lf 3422871587) (lf 126455380754476) (lf 3422871587) (lf 3422871587)) (node (lf 15369674949) (lf 1026937269984608340) (lf 15369674949) (lf 15369674949)) (node (lf 1908913) (lf 7305703361494888349704) (lf 1908913) (lf 1908913))) (node (node (lf 9195012228) (lf 981879282806915083) (lf 828759099465662500) (lf 9195012228)) (node (lf 59926672416811) (lf 819749695013699628) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 1103466580496564236) (lf 14698586323) (lf 14698586323)) (node (lf 16510599358) (lf 828747003226963980) (lf 16510599358) (lf 16510599358))) (node (node (lf 10537312389) (lf 1053958870366240852) (lf 909828291610361904) (lf 10537312389)) (node (lf 837769598262853778) (lf 864791189785149494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066955) (lf 1103490771363348516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 7453160227091591118868) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 9150566947541339553850) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134568224772871192612) (lf 7453151213295266594824) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424597) (lf 7231817313704694988822) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335429) (lf 85767678558219) (lf 7453376403172240179226) (lf 1335429)) (node (lf 6778298373) (lf 12483035194) (lf 6778298373) (lf 6778298373)) (node (lf 126457193447558) (lf 9150639019429028773972) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007219) (lf 8560145008904202862600) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 100064886964278) (lf 8560181053094384680996) (lf 95118293049477)) (node (lf 103915728511141) (lf 864785692227010604) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200348022960848916) (lf 1103475377126588436) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3383707) (lf 7010501415318493364236) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 119853210615819) (lf 972885284000301124) (lf 819742003734659206)) (node (lf 135802505339063) (lf 8486457137089800208438) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810651) (lf 1103509463463952426) (lf 1810651) (lf 1810651)) (node (lf 3309873) (lf 7305631310497920057364) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638221) (lf 8633913981795782049820) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292319) (lf 954868680561950784) (lf 12819292319) (lf 12819292319)) (node (lf 65428391780423) (lf 8191029983444245594120) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375457) (lf 8560027923010472411158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 8560036935707285307424) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 786504) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 8486529214475047567450) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 8560289124092278980616) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 981886979388424203) (lf 101166210727974) (lf 1433735)) (node (lf 7449468971) (lf 954857685445673004) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 1103486372377247766) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 7969759128750899150860) (lf 3293455) (lf 3293455))) (node (node (lf 14564139157) (lf 1035953267681312868) (lf 127555697754216) (lf 14564139157)) (node (lf 34638576050203) (lf 1116992771199860790) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 134703328641092) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 7453250299084138692628) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 1035913683047874588) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118368) (lf 8486529200181396406336) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908841) (lf 7305631303900850290696) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 909828289865531414) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 14630871130) (lf 882793495277371424) (lf 13221798021)) (node (lf 102816082665643) (lf 16643981398) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832672909) (lf 720650715424620552) (lf 14832672909) (lf 14832672909)) (node (lf 1121531563521933496) (lf 8559955859918876213260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 119852807815179) (lf 828759099868315690) (lf 10403094675)) (node (lf 11879702701) (lf 1053936877919010860) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210438565960) (lf 1103509462390210586) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326235) (lf 7969876222341210996748) (lf 3326235) (lf 3326235))) (node (node (lf 120407194837147) (lf 119857237147676) (lf 8560289158177139441734) (lf 120407194837147)) (node (lf 855786745484361882) (lf 1053944574500208698) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 828739306377019400) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7969876226739257507860) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 8412697168098940895260) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1026940568519524424) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609034) (lf 7010510420318724866056) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 7969903249436533407766) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155655) (lf 10469212171) (lf 7305658335394219212826) (lf 155655)) (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 8412697198885266473044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974931) (lf 855785093397463048) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 1035922481355735084) (lf 7969786163542802956324) (lf 352267)) (node (lf 26941055082509) (lf 819749696624312364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1103486371706159116) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 6051252709085342334988) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 119852807929867) (lf 7305793455477668479024) (lf 954848892909928580)) (node (lf 169328146415636) (lf 954863182198407222) (lf 169328146415636) (lf 169328146415636)) (node (lf 999920078253867162) (lf 134701181157412) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 6272586620770541846548) (lf 3162411) (lf 3162411))) (node (node (lf 10478164980977407000588) (lf 819740899860201500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405487) (lf 1116994970223116346) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909316706469) (lf 666607519023661064) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 6493974572352735019030) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 85771235885084) (lf 6125057710773940551712) (lf 1597575)) (node (lf 94569074278532) (lf 12885491776) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 1117012562409111638) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859795) (lf 7969876220142187741192) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 100064887046198) (lf 765703203500408870) (lf 774704907278172292)) (node (lf 846773498580123812) (lf 8486367059599694495788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117112149942421) (lf 1103492969312894996) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 738667312084975628) (lf 3260681) (lf 3260681))) (node (node (lf 14563860629) (lf 1026940571136852058) (lf 972886383511928902) (lf 14563860629)) (node (lf 7010591510958326464662) (lf 100062001283126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 134703463465030) (lf 1810589) (lf 1810589)) (node (lf 3473717) (lf 6272640663966070390804) (lf 3473717) (lf 3473717))) (node (node (lf 6936696433977169445004) (lf 864776896133988380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028272) (lf 9150539929242110165056) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 828747002958528520) (lf 128108608643271) (lf 128108608643271)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 12483387450) (lf 7305703374689027883040) (lf 2483200005)) (node (lf 819750800901554310) (lf 16643981384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698504387) (lf 1053967664244621408) (lf 14698504387) (lf 14698504387)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 1116994971498381370) (lf 7453367402570055188518) (lf 2214731789)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 1103500666028621846) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 7231916387398939181068) (lf 3227925) (lf 3227925))) (node (node (lf 14564139145) (lf 1053967666459263076) (lf 8560181067388035842110) (lf 14564139145)) (node (lf 11585104749883086422042) (lf 7822284280641524072506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 134703462858822) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7305703368091958116372) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 8043735265026314502172) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 116554675683400) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 720650714552205320) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 7231979443291280621590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 15301927012) (lf 8560262115688654241824) (lf 319495)) (node (lf 129205167038635) (lf 15301640288) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 6051207673089068548108) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 125353654517832) (lf 882806693443436586) (lf 14161207443)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 134702523744288) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 128653330300956) (lf 1044953868188581976) (lf 120409073901723)) (node (lf 12953559213) (lf 954865382027067450) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 7969624018563054534664) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7969885233938512265236) (lf 3342663) (lf 3342663))) (node (node (lf 10625612834976808796176) (lf 1116978477548699676) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 125351037239368) (lf 14161633475) (lf 14161633475)) (node (lf 15772434602) (lf 7969741112153366380552) (lf 15772434602) (lf 15772434602)) (node (lf 3539321) (lf 6125039693076896153626) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 819740897712504843) (lf 7305676349792728727578) (lf 548875)) (node (lf 12013887651) (lf 12214599734) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 1026937269984690260) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007667) (lf 972878683709308936) (lf 1007667) (lf 1007667))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 891813892295540772) (lf 1400971)) (node (lf 11068532859376786292772) (lf 9150404810258172526636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995624981) (lf 1103500665357533196) (lf 51132995624981) (lf 51132995624981)) (node (lf 3260675) (lf 828750301761896460) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 9328918614) (lf 7453376415266868084784) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 1026920777310076982) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 1103490771497566246) (lf 6510321755) (lf 6510321755)) (node (lf 3309867) (lf 7231817312605183361044) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638235) (lf 8486322014807327686684) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 8634112156672061128762) (lf 12953575599) (lf 12953575599)) (node (lf 1099004218327990436) (lf 6124994647185017716744) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 8560009908611962896406) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 1035913685262712860) (lf 7010501426313609642016) (lf 1335443)) (node (lf 1026915284114751620) (lf 12885688384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 136347495694422) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 7453376393276635529224) (lf 2040053) (lf 2040053))) (node (node (lf 253963) (lf 1116992772475125814) (lf 7969786164642314584102) (lf 253963)) (node (lf 846773498580074636) (lf 981879282807144492) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9002984002601856041108) (lf 134700107415572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149))) (node (node (lf 12416376969) (lf 1117012562409111563) (lf 972888582535184458) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 1116992771199778870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 134705745166440) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522871) (lf 7305658332095684329492) (lf 3522871) (lf 3522871))) (node (node (lf 8117414155484147122316) (lf 8486367050803601473564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 1053947873035206720) (lf 106115691421857) (lf 106115691421857)) (node (lf 127008828350631) (lf 7969687068957837836296) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 7305676347593705472022) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 891813892027105312) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 125358553464916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 9150639028225121796196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 105559559241739) (lf 7969885243834116915238) (lf 3288604689)) (node (lf 12819226795) (lf 1116987273641639980) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1103469879971020826) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 8560081960708442816524) (lf 3227927) (lf 3227927))) (node (node (lf 972878684649324680) (lf 1117021358502264843) (lf 8560262135479863541828) (lf 972878684649324680)) (node (lf 103916399583387) (lf 8633941019886220738618) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 8634031075386093895708) (lf 14966595743) (lf 14966595743)) (node (lf 6644342851) (lf 1117009263874179144) (lf 6644342851) (lf 6644342851)) (node (lf 16712016101) (lf 828752500516749320) (lf 16712016101) (lf 16712016101)) (node (lf 3359091) (lf 7969876227838769135638) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 15435874315) (lf 7969741127546529169444) (lf 1368199)) (node (lf 6862972516324592599178) (lf 126459138850916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 1103500665089097736) (lf 1728595) (lf 1728595)) (node (lf 208915397443676) (lf 7305586270103599759372) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1220629) (lf 116557561380948) (lf 1044936280029069354) (lf 1220629)) (node (lf 417811) (lf 7822257256844736544822) (lf 417811) (lf 417811)) (node (lf 50033349713947) (lf 1103500666699710496) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 8560262104693537964044) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539944263818) (lf 774704902646890524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 59930162520101) (lf 5534689829625983565832) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195211) (lf 8560199058696801173524) (lf 3195211) (lf 3195211))) (node (node (lf 12953329823) (lf 100067101294636) (lf 12953329823) (lf 12953329823)) (node (lf 55530236715075) (lf 1035953265466703944) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315742821) (lf 6494019600652427411464) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 7231844337501482516506) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235688476) (lf 891813891624452122) (lf 77978150488493595035746308)) (node (lf 3020202019) (lf 105565599039546) (lf 3020202019) (lf 3020202019)) (node (lf 98531217785703672605851654) (lf 8486529211176512684116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13651140118577370775602) (lf 7231979435594699227144) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 7305766427282834440228) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 837764095133827116) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1103466581033435156) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 8560009903114404757516) (lf 3326211) (lf 3326211))) (node (node (lf 10671546515) (lf 128652189450326) (lf 972874283917967408) (lf 10671546515)) (node (lf 11437512780695877238806) (lf 954863182332723254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 134702523826218) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 6272613642368306118676) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186381) (lf 837755298369716252) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 105559559307328) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616135) (lf 7231799291609604079624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178845) (lf 828752501456273430) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1089541) (lf 11543830572) (lf 828753601639006240) (lf 1089541)) (node (lf 56628540203047) (lf 136352327729216) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 1026940568519573594) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147495) (lf 909801898902110216) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 909828290939273254) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1053936877918814252) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1103473178237517846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 12416458901) (lf 126452897726560) (lf 1044953873154637912) (lf 12416458901)) (node (lf 16711688377) (lf 9150566945342316298294) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 1103490773510832196) (lf 14967070879) (lf 14967070879)) (node (lf 3473723) (lf 6494019607249497178132) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 85767678918684) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 1026926274868412480) (lf 106115557171361) (lf 106115557171361)) (node (lf 1044962122311188646) (lf 6493974564656153624584) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3359079) (lf 7969786155846221561878) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 704523) (lf 8560145022098342395936) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 786518) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13624713357) (lf 1103463281693196296) (lf 13624713357) (lf 13624713357)) (node (lf 206716307046488) (lf 7305577262904345001996) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5570207763) (lf 1116998270033264704) (lf 909818391576526886) (lf 5570207763)) (node (lf 35737416622125) (lf 8634058105779951190060) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 134702523695130) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 1044936278015803404) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 105563585773596) (lf 7969903275824812474438) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 981886979388538938) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 1044936278552674324) (lf 3260741) (lf 3260741))) (node (node (lf 12819095703) (lf 1026906483659030556) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 126450683002952) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084363) (lf 7969732104954111623176) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539315) (lf 7969885235038023893014) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205138888510980100) (lf 16644104312) (lf 7305676355290286866468) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 136354877866086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839151171) (lf 134699302109192) (lf 5839151171) (lf 5839151171)) (node (lf 16376365244) (lf 6051225687487578062860) (lf 16376365244) (lf 16376365244))) (node (node (lf 5704425477) (lf 116557561462868) (lf 7969903260431649685546) (lf 5704425477)) (node (lf 12282388643) (lf 8486340043499488362550) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1103478676735262756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260709) (lf 6272568606372032331796) (lf 3260709) (lf 3260709))) (node (node (lf 18143888236565) (lf 774704904257503260) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 1053944574500323386) (lf 35738356211759) (lf 35738356211759)) (node (lf 59930162274341) (lf 6493920521460625080328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342667) (lf 1044916484793237524) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910645915652) (lf 1117019159478976584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1648378493627318318) (lf 7969759126551875895304) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3506557) (lf 6272631660065350516762) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 6272640667264605274138) (lf 155653)) (node (lf 11208532131) (lf 128654404042796) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1053958868151484500) (lf 14295801989) (lf 14295801989)) (node (lf 1900720) (lf 7453277314084833198088) (lf 1900720) (lf 1900720))) (node (node (lf 1138699) (lf 981879286095626284) (lf 7010555471708161441828) (lf 1138699)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1103469879031496716) (lf 14295916739) (lf 14295916739)) (node (lf 1818814) (lf 7010456379322219577356) (lf 1818814) (lf 1818814))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 972878686393663536) (lf 14295474325)) (node (lf 3422855189) (lf 864791190456238134) (lf 3422855189) (lf 3422855189)) (node (lf 122610245066907) (lf 1103492970386636836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 8559964871516177481748) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521685) (lf 7084369465202851627036) (lf 51129505521685) (lf 51129505521685)) (node (lf 11732417495893935505438) (lf 1026922976333529146) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134568226422339960868) (lf 7969660047360073564168) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3490133) (lf 7305604289999667413014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597573) (lf 981870486713761803) (lf 7969885237237047148570) (lf 1597573)) (node (lf 10773348923200854310916) (lf 125356808634426) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15436669062) (lf 119853210615894) (lf 15436669062) (lf 15436669062)) (node (lf 2023651) (lf 855758703373565960) (lf 2023651) (lf 2023651))) (node (node (lf 10537246853) (lf 981884780365135883) (lf 1044925280886259748) (lf 10537246853)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200349672429617172) (lf 134702523645972) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761))) (node (node (lf 10805764245) (lf 119856096346202) (lf 1044942878038360132) (lf 10805764245)) (node (lf 101717107859607) (lf 8634031089679745056822) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1103489672657010736) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 7453205263087864905748) (lf 3375413) (lf 3375413))) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084410014100092207262) (lf 8412670166292385923136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 8559964864919107715080) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 12214951990) (lf 7305676353091263610912) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 15301640264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 8634103167064992415834) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 1044909887723470856) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 1026922976333217803) (lf 7305766428382346068006) (lf 1433759)) (node (lf 4228243495) (lf 8412670155297269645356) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 8560054939110678544396) (lf 3326223) (lf 3326223))) (node (node (lf 12416458889) (lf 1035953267949748324) (lf 7305793463174249873470) (lf 12416458889)) (node (lf 32439015923739) (lf 8486529194683838267446) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457348640) (lf 1103500669249847366) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326271) (lf 7969759133148945661972) (lf 3326271) (lf 3326271))) (node (node (lf 6375596059) (lf 1053928081825792028) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305052832) (lf 8634103152771341254720) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500755045) (lf 7453205256490795139080) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162479) (lf 972878684648833046) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1105927) (lf 1106016) (lf 7453376406470775062560) (lf 1105927)) (node (lf 129204361732267) (lf 14630518874) (lf 129204361732267) (lf 129204361732267)) (node (lf 120959836651660) (lf 1103472077786349576) (lf 120959836651660) (lf 120959836651660)) (node (lf 1121531563521802424) (lf 666609718046916620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 119856096297032) (lf 7305703380186586021930) (lf 12013707411)) (node (lf 12953460911) (lf 1116987273641721900) (lf 12953460911) (lf 12953460911)) (node (lf 16711885013) (lf 1103472079396962336) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 10469769244) (lf 1044943972583931974) (lf 102814874558611)) (node (lf 12953559227) (lf 1116994970222919738) (lf 12953559227) (lf 12953559227)) (node (lf 15772442819) (lf 7231754255613330292744) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 8560172037099036901396) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293663) (lf 9150566931048665137180) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 1035947767908483144) (lf 13624729795) (lf 13624729795)) (node (lf 109412288167125515646877738) (lf 7231871349203642138632) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 8560262110191096102934) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 10470121500) (lf 6494019610548032061466) (lf 548871)) (node (lf 11476983971) (lf 12214403126) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8486484175180238897236) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 882806691161735176) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 1053936879865249836) (lf 8560081973902582349860) (lf 614411)) (node (lf 59926672416805) (lf 8412535047308448284716) (lf 59926672416805) (lf 59926672416805)) (node (lf 981901281160872082) (lf 1103489670241091596) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3219847) (lf 6125039685380314759180) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 119856096297046) (lf 7453367408067613327408) (lf 1237015)) (node (lf 20669825044) (lf 100061330079798) (lf 20669825044) (lf 20669825044)) (node (lf 999920078253801626) (lf 134702523793446) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 6493947549655459119124) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875768844) (lf 8043600157037493141532) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405471) (lf 8486529196882861523002) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474179749) (lf 5682272789415183171592) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490135) (lf 7231844335302459260950) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 1026906486007955484) (lf 6272631663363885400096) (lf 1204363)) (node (lf 125355869642914) (lf 116561118134336) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 125351037239382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 8191237149027105013768) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 1026920777309929483) (lf 828759099599880230) (lf 253969)) (node (lf 792728653582860428) (lf 8633941012189639344172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 1103500665894404116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 6494001588452941152268) (lf 3293449) (lf 3293449))) (node (node (lf 10805764233) (lf 1053962166686400523) (lf 999907981276201030) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 1026920777310191670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 134703731900490) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 6494001592850987663380) (lf 3506485) (lf 3506485))) (node (node (lf 8117288054694580748428) (lf 8043645193033766928412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028256) (lf 105559559422016) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 7231817306008113594376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539297) (lf 8560036930209727168534) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 12885426187) (lf 7969786161343779700768) (lf 4630683653)) (node (lf 1035923583015338118) (lf 14227783764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246211) (lf 1117018059967332448) (lf 15772246211) (lf 15772246211)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 954868679756480523) (lf 7969876236634862157862) (lf 3288473613)) (node (lf 11879702695) (lf 94564443144236) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1103503964563554326) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 7305703363693911605260) (lf 3277077) (lf 3277077))) (node (node (lf 828750302433935496) (lf 1117018059967332363) (lf 7969885260326791331908) (lf 828750302433935496)) (node (lf 105016045559987) (lf 8043645209526441345082) (lf 105016045559987) (lf 105016045559987)) (node (lf 6913040483) (lf 1103509465611436106) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7453277320681902964756) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 954848889352650780) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1026937269984591944) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 6125057697579801018376) (lf 15638257893) (lf 15638257893)) (node (lf 3309935) (lf 7305766419586253045782) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 15301640203) (lf 6272640672762163413028) (lf 581639)) (node (lf 102816082649251) (lf 15435874400) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 6124994649384040972300) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 136348770959432) (lf 909828291207708714) (lf 12013756563)) (node (lf 450611) (lf 8634112148975479734316) (lf 450611) (lf 450611)) (node (lf 51133398278171) (lf 1103486373048336416) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522845) (lf 7969903243938975268876) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 136349911810076) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559197) (lf 8412670162993851039802) (lf 12953559197) (lf 12953559197)) (node (lf 57731139264581) (lf 8190984947447971807240) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457353) (lf 8560181044298291658772) (lf 3457353) (lf 3457353))) (node (node (lf 10625756950164884652048) (lf 8486529180390187106332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 126450683084872) (lf 15235375299) (lf 15235375299)) (node (lf 15772237994) (lf 8191102041038283653128) (lf 15772237994) (lf 15772237994)) (node (lf 3187075) (lf 6272613645666841002010) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 7453250302382673575962) (lf 286739)) (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1035944469373648980) (lf 56630151028807) (lf 56630151028807)) (node (lf 811091) (lf 999900281473581064) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 909828290805055524) (lf 1663115)) (node (lf 11068532857727317475340) (lf 837764093523214380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 1103509461450686476) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 7010483400919983849484) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044238822162438) (lf 125351037157387) (lf 7969885249331675054128) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 1035927976699035702) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 1103500667102363686) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 7305604288900155785236) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 8633895967397272535068) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 9150639005135377612858) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867796758692) (lf 6272568599774962565128) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440987) (lf 6125057705276382412822) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 1053928084040663068) (lf 7305649331493499338784) (lf 1597587)) (node (lf 125355869642884) (lf 125357211287616) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745221) (lf 1035953265466703958) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007269) (lf 7969885227341442498568) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 864793387331960843) (lf 855785095410728998) (lf 385055)) (node (lf 1433647) (lf 94564443029548) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1103466581167652886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301))) (node (node (lf 14563860617) (lf 125351037239303) (lf 999910180299456586) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 981884780768084022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 1103489673596534846) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 7453232284685629177876) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615890572) (lf 8633941003393546321948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 981890278326222912) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 6051252706886319079432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 828759098526138390) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 909828290536620064) (lf 11074084997)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 1663173) (lf 134700107522068) (lf 1663173) (lf 1663173)) (node (lf 1693419988264484952) (lf 828743704692031500) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1204243) (lf 1035933476472012864) (lf 8560181054193896308774) (lf 1204243)) (node (lf 12819226791) (lf 981879283209945132) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348809) (lf 1103472078994309146) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079))) (node (node (lf 972878685320429704) (lf 94568469331996) (lf 972885279034245188) (lf 972878685320429704)) (node (lf 105015911276699) (lf 9150449853951027707962) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913024067) (lf 5534653800828964536328) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 891813891221798932) (lf 3178821) (lf 3178821))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 119852807929928) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 7231862342004387381256) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391859) (lf 8560172038198548529174) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 15436177510) (lf 8560036937906308562980) (lf 1630343)) (node (lf 8633859947400709554314) (lf 128658162139236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 972852294557827080) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7969669056758351577100) (lf 2007261) (lf 2007261))) (node (node (lf 1946329107) (lf 981901273039798283) (lf 8560172049193664806954) (lf 1946329107)) (node (lf 3959873587) (lf 8043618185729653817398) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 1103509462792863776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277089) (lf 8560289126291302236172) (lf 3277089) (lf 3277089))) (node (node (lf 8043618171440365453450) (lf 7822194192156302082076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 981886979388653626) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 5682263782215928414216) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 909808495971876884) (lf 3244363) (lf 3244363))) (node (node (lf 12953329821) (lf 102266124582956) (lf 12953329821) (lf 12953329821)) (node (lf 55531042054213) (lf 1053967664244621384) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742765) (lf 828755799051681800) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 7305631313796454940698) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 954848888546885643) (lf 909828290133966874) (lf 1106053)) (node (lf 6778298403) (lf 12482838586) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768226848774) (lf 8634103163766457532500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023669) (lf 7305766411889671651336) (lf 2023669) (lf 2023669))) (node (node (lf 9887580933094851559428) (lf 954863182198259723) (lf 7305793448880598712356) (lf 9887580933094851559428)) (node (lf 103915460059301) (lf 8633913990591875072044) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995510293) (lf 1103469879568367636) (lf 51132995510293) (lf 51132995510293)) (node (lf 3449251) (lf 6272631652368769122316) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 136348502523990) (lf 909831590682116158) (lf 12282159251)) (node (lf 101717107957927) (lf 8043735279319965663286) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 1103489672254357546) (lf 6241820701) (lf 6241820701)) (node (lf 3178801) (lf 6493974571253223391252) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230797) (lf 8043618171436002656284) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 1026926274868215872) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211615) (lf 7231862349700968775702) (lf 3211615) (lf 3211615)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 7231871362397781671968) (lf 872488965)) (node (lf 10846928735012479320070) (lf 14227767368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098123534404) (lf 1035947767908532314) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8121147479) (lf 8191327221019652587528) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 102260353220615) (lf 972878685722574886) (lf 1302667)) (node (lf 7449485359) (lf 1116987273641525292) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1103475377260806166) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7010528436916257636364) (lf 3211535) (lf 3211535))) (node (node (lf 14563942549) (lf 128652189450336) (lf 118759604731992) (lf 14563942549)) (node (lf 136352328261814) (lf 1026920777310273590) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967062686) (lf 1103492972534120516) (lf 14967062686) (lf 14967062686)) (node (lf 3506491) (lf 828755799856988180) (lf 3506491) (lf 3506491))) (node (node (lf 4228128799) (lf 981870486714122268) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 1035933474257371200) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076843046387410583718) (lf 828750301493461000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 8560081966206000955414) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 1138774) (lf 7305793446681575456800) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 15301640278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810629) (lf 1103464381204840456) (lf 1810629) (lf 1810629)) (node (lf 136905775325369) (lf 7453151215494289850380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 116557292929096) (lf 8191327237512327004198) (lf 1812127763)) (node (lf 1369121227842879504) (lf 9150566939844758159404) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769429) (lf 1103486372645683226) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 7305766414088694906892) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 10469572636) (lf 8560199086184591867974) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 102261024423994) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 6124949611188743929864) (lf 15369789603) (lf 15369789603)) (node (lf 3293509) (lf 101165002768404) (lf 3293509) (lf 3293509))) (node (node (lf 14966579351) (lf 1053928081825906716) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 128649974693960) (lf 13356277955) (lf 13356277955)) (node (lf 59930565173323) (lf 6272640657369000624136) (lf 59930565173323) (lf 59930565173323)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 16643981323) (lf 7453250307880231714852) (lf 9740205138888510980100)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1103463281961631756) (lf 5839151123) (lf 5839151123)) (node (lf 16577716415) (lf 6125012663782550487052) (lf 16577716415) (lf 16577716415))) (node (node (lf 10182981046450943836164) (lf 1026937269984591883) (lf 8560262121186212380714) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 8633913996089433210934) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 134702523777060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309861) (lf 828744804740546580) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211743) (lf 981886979791339578) (lf 35738356211743) (lf 35738356211743)) (node (lf 13134568226422340206660) (lf 828743704423596040) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277139) (lf 5903651740395191353366) (lf 3277139) (lf 3277139))) (node (node (lf 2885984291) (lf 11543429164) (lf 2885984291) (lf 2885984291)) (node (lf 14295802051) (lf 1117021358502264904) (lf 14295802051) (lf 14295802051)) (node (lf 13503516619794991923246) (lf 828759097586614280) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539325) (lf 6493992588950267789338) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 9060483083) (lf 828753601236353050) (lf 286725)) (node (lf 11476967587) (lf 136350985551916) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 1117009263874195540) (lf 15369543813) (lf 15369543813)) (node (lf 1007735) (lf 7969786148149640167432) (lf 1007735) (lf 1007735))) (node (node (lf 106507) (lf 94564442800139) (lf 7231916400593078714404) (lf 106507)) (node (lf 59926403964965) (lf 819749695953223724) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 1103472078054785036) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 1117009263874179083) (lf 1044936280431722544) (lf 14295408773)) (node (lf 20669939748) (lf 8412580088802280210486) (lf 20669939748) (lf 20669939748)) (node (lf 122610245001371) (lf 1103503965503078436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 675621315348185108) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875818004) (lf 819740898920677404) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11732412989545260630046) (lf 1035930175722487866) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425541) (lf 8191020976244990836744) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539285) (lf 6051252714582900473878) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 981870490002604060) (lf 8560181047596826542106) (lf 1204359)) (node (lf 125905692565667) (lf 128655343566906) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 1026940568519524438) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 7305793433487435923464) (lf 2023635) (lf 2023635))) (node (node (lf 11610988677) (lf 981884783653765174) (lf 828755801064947750) (lf 11610988677)) (node (lf 103915728511117) (lf 864785692898099244) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 1103486372243030036) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 7969732107153134878732) (lf 3211529) (lf 3211529))) (node (node (lf 10134659209) (lf 1026940570868416602) (lf 107764488454212) (lf 10134659209)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810645) (lf 134702926594110) (lf 1810645) (lf 1810645)) (node (lf 3391797) (lf 720657311621971988) (lf 3391797) (lf 3391797))) (node (node (lf 103914386137229) (lf 864776895194464284) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 8486457142587358347328) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 675614718278418440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440993) (lf 7231871356900223533078) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 12483354682) (lf 8560054950105794822176) (lf 2483134469)) (node (lf 127005338427555) (lf 15435874376) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175328513094792527882) (lf 9150639022727563657306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055))) (node (node (lf 95668115947654) (lf 1035930177937129530) (lf 855775196047982630) (lf 95668115947654)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907479) (lf 1103490770423824406) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178773) (lf 828759097855049740) (lf 3178773) (lf 3178773))) (node (node (lf 14563942537) (lf 1053967664244621319) (lf 8560172060188781084734) (lf 14563942537)) (node (lf 11585104751532957909034) (lf 8634103147273783115830) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457315872) (lf 972886379418288198) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 8560054943508725055508) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1116978477548503068) (lf 4228112407) (lf 4228112407)) (node (lf 869299194036617376) (lf 116554004594760) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273498697) (lf 7969714090555602108424) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211631) (lf 1044936278686892054) (lf 3211631) (lf 3211631)))) (node (node (node (lf 73735) (lf 786443) (lf 7969885240535582031904) (lf 73735)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 5682272791614206427148) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 9060483144) (lf 7969786166841337839658) (lf 10403111059)) (node (lf 12953460909) (lf 8486529189186280128556) (lf 12953460909) (lf 12953460909)) (node (lf 16644776148) (lf 1103473178908606496) (lf 16644776148) (lf 16644776148)) (node (lf 3391773) (lf 7453376395475658784780) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 125354795368476) (lf 8560262138778398425162) (lf 120407060603027)) (node (lf 12685107373) (lf 954865381355978810) (lf 12685107373) (lf 12685107373)) (node (lf 15772442787) (lf 7305541231908302716936) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 882786898207604756) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 1026906483659112476) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1053962166686400584) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 7305658325498614562824) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473785) (lf 972859990266806294) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 828755800259641370) (lf 155659)) (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 8634058127770183745620) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007715) (lf 891813890416492552) (lf 1007715) (lf 1007715))) (node (node (lf 1155211) (lf 1053936880133685292) (lf 855785095276511268) (lf 1155211)) (node (lf 59926403915789) (lf 8486322023603420708908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1103490769752735756) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 6272613637970259607564) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 9060483158) (lf 7969876242132420296752) (lf 47832447049751)) (node (lf 1499191) (lf 981884780365283382) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 101166210834470) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 828747003763834900) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397525) (lf 819740900531290140) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 8634103149472806371386) (lf 12953575611) (lf 12953575611)) (node (lf 1099005867797004484) (lf 5903633718300100444168) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178841) (lf 7305631311597431685142) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335435) (lf 1026906483658555403) (lf 6493992592248802672672) (lf 1335435)) (node (lf 1026915284114751620) (lf 12885606464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 126450683084886) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728691) (lf 8560172030501967134728) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 1026920779927552054) (lf 7231916401692590342182) (lf 385041)) (node (lf 846773498580123788) (lf 954857684640268332) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002018649834406084) (lf 1103503964429336596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 12416458903) (lf 1053962168901124186) (lf 1044943977549987910) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 1035927976699150390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 134704671424600) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 828753600833699860) (lf 3522869) (lf 3522869))) (node (node (lf 8117414157133615939732) (lf 864776896805077020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 1026926274868330560) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 7305604282303086018568) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 828755799991205910) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 1105992) (lf 8560081971703559094304) (lf 4630814725)) (node (lf 1035927981061849222) (lf 119860995244116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772377291) (lf 1053968763756265568) (lf 15772377291) (lf 15772377291)) (node (lf 2023607) (lf 6124985642184786214924) (lf 2023607) (lf 2023607))) (node (node (lf 2214731785) (lf 105562176667712) (lf 8560172046994641551398) (lf 2214731785)) (node (lf 12819243183) (lf 1026915279752052780) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 1103509462121775126) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7969786150348663422988) (lf 3162391) (lf 3162391))) (node (node (lf 972865490509791368) (lf 1053968765702455398) (lf 8560181070686570725444) (lf 972865490509791368)) (node (lf 105016045559979) (lf 864793389479493690) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181475939) (lf 1103509466550960216) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 7969786154746709934100) (lf 3506497) (lf 3506497))) (node (node (lf 10805829783) (lf 8412670146501176623132) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1035944469373550664) (lf 5033730115) (lf 5033730115)) (node (lf 136904835916005) (lf 6272631650169745866760) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342703) (lf 7305793441184017317910) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122439) (lf 15301959780) (lf 828753601907441700) (lf 1122439)) (node (lf 129205167055019) (lf 15704342624) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 1007709) (lf 828744804203675660) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 116557292945492) (lf 972878685991010346) (lf 14161240211)) (node (lf 483379) (lf 9150638997438796218412) (lf 483379) (lf 483379)) (node (lf 51133398212635) (lf 1103489671583268896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178785) (lf 8560199054298754662412) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 6715389547731715719196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 8486457139288823463994) (lf 12684992669) (lf 12684992669)) (node (lf 57731139264549) (lf 8559919828922833928200) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490121) (lf 891794097462362132) (lf 3490121) (lf 3490121))) (node (node (lf 10805829789) (lf 8634103132980131954716) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 128649974775880) (lf 1613893) (lf 1613893)) (node (lf 129207784521898) (lf 8560036922513145774088) (lf 129207784521898) (lf 129207784521898)) (node (lf 3219847) (lf 828750302701420570) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 837755296490422283) (lf 7231916395095520575514) (lf 548883)) (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1053958868151566420) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 1044936277747367944) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 837769590141796363) (lf 972878685588357156) (lf 1155085)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076869) (lf 134699570544652) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293443) (lf 7305631306099873546252) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044239291965446) (lf 125353654517846) (lf 8560181059691454447664) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 1053942375476953142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 1103509463195516966) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 7453178241490100633620) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 837755297430192156) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911309487) (lf 954868679756546112) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 6493929528659879837704) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 6272631657866327261206) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 8560027928508030550048) (lf 1597603)) (node (lf 30239724199971) (lf 126456722931776) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 1053967664244621398) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007253) (lf 8560181037701221892104) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 102259413696523) (lf 882806693175001126) (lf 647199)) (node (lf 3288719403) (lf 1026915279751938092) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 1103469879702585366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 8560036924712169029644) (lf 3260685) (lf 3260685))) (node (node (lf 14564139159) (lf 125351037239307) (lf 1044946176573243466) (lf 14564139159)) (node (lf 12953526455) (lf 8412697182392592056374) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 1103500668712976446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 8560036929110215540756) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 9150449837458353291292) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 8412697187890150195264) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108013067185963206) (lf 6125039683181291503624) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3506533) (lf 7231916392896497319958) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 14228217940) (lf 1044936279357980704) (lf 13221568645)) (node (lf 58827831877675) (lf 128657088397396) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810635) (lf 134704670924888) (lf 1810635) (lf 1810635)) (node (lf 206716307161192) (lf 7010429357724455305228) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 7969903258232626429990) (lf 1543675923)) (node (lf 855780697969082534) (lf 8412697176895033917484) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 66526963769431) (lf 1103473178505953306) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 891813890684928012) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 100066027552796) (lf 8560289157077627813956) (lf 1269787)) (node (lf 105015911211163) (lf 954865381221662778) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 5682227753418909384712) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 909828289731313684) (lf 3195205) (lf 3195205))) (node (node (lf 12819095707) (lf 981870486714236956) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 6443155528) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 7305649318299359805448) (lf 1925227) (lf 1925227)) (node (lf 3424627) (lf 882787997719232534) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 15704580202) (lf 828755800930730020) (lf 1122313)) (node (lf 8633913991695816810634) (lf 136354743648356) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 8559964867118130970636) (lf 2007229) (lf 2007229))) (node (node (lf 5704425491) (lf 981901276328181844) (lf 7969885246033140170794) (lf 5704425491)) (node (lf 3691405347) (lf 837769592691966006) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961242) (lf 1103473179177041956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178789) (lf 5682272796012252938260) (lf 3178789) (lf 3178789))) (node (node (lf 8043618172539877081226) (lf 774704903586414620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 102261024538682) (lf 35738356244527) (lf 35738356244527)) (node (lf 59930430971973) (lf 5903624711100845686792) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260747) (lf 8560262109091584475156) (lf 3260747) (lf 3260747))) (node (node (lf 105563922088092) (lf 105564659515436) (lf 105563922088092) (lf 105563922088092)) (node (lf 11953868501719538221060) (lf 1117018059967332424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315693613) (lf 7305676339897124077576) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 7453205266386399789082) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1044936278955327514) (lf 1138821)) (node (lf 3020201989) (lf 116560715481146) (lf 3020201989) (lf 3020201989)) (node (lf 98531217821735768159698950) (lf 9150611997831264501844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007267) (lf 7453340364479616499720) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 954863185889493046) (lf 7969876235535350530084) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 864785691287486508) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731908) (lf 1103472078591655956) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3514795) (lf 6493992581253686394892) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 136347495612427) (lf 1044939579503476798) (lf 12282224791)) (node (lf 105015777091751) (lf 954863183003811894) (lf 105015777091751) (lf 105015777091751)) (node (lf 12839366271999406669852) (lf 1103490771766001706) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3211569) (lf 828750302298767380) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 837755299040804892) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 1053947873035092032) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 7453160220494521352200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 7305658338692754096160) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 704584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535098123534344) (lf 1053962166686449754) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121147447) (lf 8560262102494514708488) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 102263641784378) (lf 999900283486847014) (lf 1433739)) (node (lf 3154468903) (lf 954857684774584364) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 1103478675795738646) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244303) (lf 7305676342096147333132) (lf 3244303) (lf 3244303))) (node (node (lf 12416360585) (lf 136348502524000) (lf 1044957171689521246) (lf 12416360585)) (node (lf 1531963) (lf 1035927976699232310) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 1103500669115629636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 7010528441314304147476) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 85768350007324) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 1053947873035288640) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108013067185733798) (lf 7010483398720960593928) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391851) (lf 882806692101259286) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 14630838362) (lf 7453367399271520305184) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 15435874390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613965) (lf 1103466580228128776) (lf 1613965) (lf 1613965)) (node (lf 136904835801273) (lf 7969660049559096819724) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570224147) (lf 116557561364552) (lf 8560262118987189125158) (lf 5570224147)) (node (lf 1369129474381430800) (lf 1026915279752134700) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426865737) (lf 1103489671180615706) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 8560145011103226118156) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 8560262136579375169606) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 1026922976333332538) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772475619) (lf 6272523563778688778248) (lf 15772475619) (lf 15772475619)) (node (lf 3342661) (lf 7305793440084505690132) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 1116978477548617756) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 136347495612488) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 6494001586253917896712) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 8560181045397803286550) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188989884648439812) (lf 16644137080) (lf 7969759141945038684196) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 6863008545114027376684) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 666609718919331852) (lf 6107586627) (lf 6107586627)) (node (lf 2015454) (lf 6272586616372495335436) (lf 2015454) (lf 2015454))) (node (node (lf 14295408787) (lf 1035944471588290644) (lf 882806693846089776) (lf 14295408787)) (node (lf 12550824099) (lf 9150422830154240180278) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 1103486373316771876) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 7231799298206673846292) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521691) (lf 8486276978811053899804) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148527) (lf 8412697184591615311930) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568226422340206628) (lf 7231790284410349322248) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3375445) (lf 6272586621870053474326) (lf 3375445) (lf 3375445))) (node (node (lf 3422855203) (lf 11543511084) (lf 3422855203) (lf 3422855203)) (node (lf 15369543875) (lf 981901273039814740) (lf 15369543875) (lf 15369543875)) (node (lf 1648378493627121710) (lf 7010555456314998652936) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3383707) (lf 828752501724708890) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 10470088732) (lf 7231871359099246788634) (lf 548869)) (node (lf 12013838499) (lf 102266795671606) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 981901273442500692) (lf 125908377182341) (lf 125908377182341)) (node (lf 974947) (lf 792708308590264328) (lf 974947) (lf 974947))) (node (node (lf 221195) (lf 1026915282369413164) (lf 7305703376888051138596) (lf 221195)) (node (lf 59926403964941) (lf 8043600165833586163756) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569923) (lf 134702523580428) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 119855827861590) (lf 7305766433879904206896) (lf 117108525670533)) (node (lf 20669939732) (lf 8633941017687197483062) (lf 20669939732) (lf 20669939732)) (node (lf 999920078253867210) (lf 1103509463061299236) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 6125012668180596998164) (lf 3326247) (lf 3326247))) (node (node (lf 10478164982626875817996) (lf 7822239228152575868956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405495) (lf 1053944574500405306) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425509) (lf 8559955857719852957704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 6125039690877872898070) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 85768349646859) (lf 8560262112390119358490) (lf 1335431)) (node (lf 125905692565637) (lf 136351925076026) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1053962166686400598) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 11611119757) (lf 100062001020939) (lf 7305676356389798494246) (lf 11611119757)) (node (lf 103915460010125) (lf 8412580083304722071596) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530389) (lf 1103489670777962516) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))) (node (node (lf 12416376981) (lf 1026940568519524363) (lf 909835988728627270) (lf 12416376981)) (node (lf 100617327796375) (lf 981884780365398070) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 134703329247300) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7231862348601457147924) (lf 3424565) (lf 3424565))) (node (node (lf 121506572181645) (lf 7822284264148849655836) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 8634031095177303195712) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 5903651732698609958920) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 7231916398394055458848) (lf 4630618117)) (node (lf 127005875298467) (lf 15704342600) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1035953265466703968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 1116994970222805003) (lf 7305793449980110340134) (lf 1140957193)) (node (lf 7449600047) (lf 8634031084182186917932) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 1103492969447112726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 7010555458514021908492) (lf 3195157) (lf 3195157))) (node (node (lf 14564139169) (lf 1053967664244621323) (lf 7969885257028256448574) (lf 14564139169)) (node (lf 11585104751532957909018) (lf 9150639002936354357302) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401323098144) (lf 1103509465343000646) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3375425) (lf 7231916391796985692180) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 954848888681562140) (lf 6375596055) (lf 6375596055)) (node (lf 869298094524989600) (lf 981901273039798344) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500755017) (lf 8560009900915381501960) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244399) (lf 101165136986134) (lf 3244399) (lf 3244399)))) (node (node (node (lf 188423) (lf 1138784) (lf 8560181050895361425440) (lf 188423)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 5903633720499123699724) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 9328918600) (lf 8560081977201117233194) (lf 12013723795)) (node (lf 105564995961004) (lf 8634103141776224976940) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 1103475377931894816) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 7969885229540465754124) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 126454307012636) (lf 8560289168072744091736) (lf 120409073885339)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 8634112179769926238370) (lf 7453115184498247565320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 7453376399873705295892) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293649) (lf 1035913683048071196) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1117012562409111624) (lf 15235342531) (lf 15235342531)) (node (lf 15772434634) (lf 7453232278088559411208) (lf 15772434634) (lf 15772434634)) (node (lf 3506553) (lf 6051252716781923729434) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 819740903148535836) (lf 7010528444612839030810) (lf 286731)) (node (lf 15235080355) (lf 12214517814) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 9150566961834990714964) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007699) (lf 909828288926007304) (lf 1007699) (lf 1007699))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 882806693040783396) (lf 1269899)) (node (lf 11068262641749675245580) (lf 8633895976193365557292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995625029) (lf 891789700288266252) (lf 51132995625029) (lf 51132995625029)) (node (lf 3252619) (lf 6493974566855176880140) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 6443155467) (lf 882802291370393648) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 100062001168438) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1103489671985922086) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 7010456383720266088468) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 9150611983537613340730) (lf 12953575607) (lf 12953575607)) (node (lf 1099005867797004452) (lf 6051207670890045292552) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 7969714098252183502870) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 1026906486276390940) (lf 828752502127362080) (lf 1597579)) (node (lf 125355399856260) (lf 119859653066816) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 128649974775894) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108019663920054450) (lf 882780301137838088) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647185) (lf 1053942377691824182) (lf 7305703377987562766374) (lf 647185)) (node (lf 846771849111306380) (lf 94563771940908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 1103509461987557396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 7231871351402665394188) (lf 3178765) (lf 3178765))) (node (node (lf 14563942551) (lf 1117012563415990362) (lf 108864000081990) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 1053942375477067830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 134705074077790) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 7231871355800711905300) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939724) (lf 8412580074508629049372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421881) (lf 1035933474257289280) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 7453178234893030866952) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 7231889371298733047830) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 1138760) (lf 882806692772347936) (lf 9463472261)) (node (lf 1035927981531652230) (lf 14227865684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 1117021358502264928) (lf 129207314768067) (lf 129207314768067)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 882796793812254758) (lf 3288473609)) (node (lf 11745452199) (lf 1053936877918928940) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 134700241633302) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 8191147079233580695564) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429716) (lf 1117019160485757030) (lf 8560199085085080240196) (lf 972878685320429716)) (node (lf 105016045559963) (lf 8486367067296275890234) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806339) (lf 134705744560232) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 792714905660030996) (lf 3522881) (lf 3522881))) (node (node (lf 12819112095) (lf 8486457122796149047324) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 1053958868151468104) (lf 5570601027) (lf 5570601027)) (node (lf 16712016103) (lf 6493992579054663139336) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 7453367393773962166294) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 15436144742) (lf 7305658340891777351716) (lf 1237127)) (node (lf 129205167022243) (lf 16643981408) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 1103492968507588616) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 7231799293808627335180) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 116554004594699) (lf 999900283755282474) (lf 7748434236364146507923)) (node (lf 417827) (lf 837769591081353270) (lf 417827) (lf 417827)) (node (lf 52232909840411) (lf 1103490771094913056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 8191327223218675843084) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 6862963500321660567580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864795044787617948) (lf 8634031091878768312378) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 59930162520133) (lf 630578722004631560) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162443) (lf 7969903248337021779988) (lf 3162443) (lf 3162443))) (node (node (lf 106113677910173) (lf 9150638988642703196188) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734143692867) (lf 136347495694408) (lf 46734143692867) (lf 46734143692867)) (node (lf 129207784521898) (lf 747672312316477448) (lf 129207784521898) (lf 129207784521898)) (node (lf 3375485) (lf 7010483408616565243930) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 7305703371390492999706) (lf 548899)) (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1117009263874277460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 679987) (lf 101164197462024) (lf 679987) (lf 679987))) (node (node (lf 24740957921293) (lf 864791188308672523) (lf 1044936279626416164) (lf 24740957921293)) (node (lf 103915728511147) (lf 8043618180232095678508) (lf 103915728511147) (lf 103915728511147)) (node (lf 51133264076821) (lf 1103464382010146836) (lf 51133264076821) (lf 51133264076821)) (node (lf 3318163) (lf 7453205258689818394636) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 126452897726550) (lf 7969903263730184568880) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1116992771199664182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 134701315375142) (lf 6510321749) (lf 6510321749)) (node (lf 3440941) (lf 6125039689778361270292) (lf 3440941) (lf 3440941))) (node (node (lf 121506572230805) (lf 7822257242551085383708) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911309471) (lf 105558888218688) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273482279) (lf 828744803935240200) (lf 57731273482279) (lf 57731273482279)) (node (lf 3539291) (lf 6493992586751244533782) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 6494001599448057430048) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 128655746220096) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259970569) (lf 1117021358502264918) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 7969903241739952013320) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 102263910105146) (lf 891813892429758502) (lf 647215)) (node (lf 3288719399) (lf 1035922479140896812) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1103472078725873686) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 747674511339733004) (lf 3293453) (lf 3293453))) (node (node (lf 10805747849) (lf 125353654517856) (lf 999917876880851032) (lf 10805747849)) (node (lf 16711622839) (lf 8634058111277509328950) (lf 16711622839) (lf 16711622839)) (node (lf 12913148743045081579550) (lf 1103509464806129726) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440955) (lf 747678909386244116) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 954848888547246108) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 9150566950839874437184) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108013067185963174) (lf 6272613635771236352008) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539301) (lf 7305703369191469744150) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 1106006) (lf 7305766425083811184672) (lf 10000375941)) (node (lf 58827026554915) (lf 136353669906516) (lf 58827026554915) (lf 58827026554915)) (node (lf 1663117) (lf 1103458883646619656) (lf 1663117) (lf 1663117)) (node (lf 206716307161176) (lf 7231790286609372577804) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 1116998268757737483) (lf 8560199068592405823526) (lf 1812111379)) (node (lf 1450033) (lf 8486484153190006341676) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1103475377529241626) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 972878683977744396) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 102265050841116) (lf 1044942873072304196) (lf 50031738724379)) (node (lf 102816351084699) (lf 102260353335354) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772459235) (lf 5903588682303826657288) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 972878684514615316) (lf 3227973) (lf 3227973))) (node (node (lf 14966579355) (lf 85768350122012) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 125351037157448) (lf 6644359235) (lf 6644359235)) (node (lf 61030211084387) (lf 7453223270889304653832) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506547) (lf 7453376400973216923670) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1188959098322862084) (lf 15704612970) (lf 7010528450110397169700) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 128658296356966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107619411) (lf 1103509461182251016) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 675616917301673996) (lf 1810621) (lf 1810621))) (node (node (lf 5704491029) (lf 116557293027412) (lf 8560181056392919564330) (lf 5704491029)) (node (lf 12550856883) (lf 8412553067204515938358) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 1103475378200330276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195173) (lf 6124994653782087483412) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 1026922976333447226) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139018789) (lf 6124985639985762959368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293515) (lf 972858890755178516) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 11543314476) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1053968763756265544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076833839) (lf 7453250292487068925960) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473789) (lf 8560009910810986151962) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 85770967367708) (lf 7305793443383040573466) (lf 1204357)) (node (lf 6778363941) (lf 12482953274) (lf 6778363941) (lf 6778363941)) (node (lf 13356253318) (lf 8634112170965712289876) (lf 13356253318) (lf 13356253318)) (node (lf 2007251) (lf 7969849198544423469064) (lf 2007251) (lf 2007251))) (node (node (lf 9887652997285959254020) (lf 100061329932299) (lf 7969885242734605287460) (lf 9887652997285959254020)) (node (lf 103915460059277) (lf 7822284272944942678060) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544200349672429731860) (lf 1103473178103300116) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 136348770959446) (lf 891820490707484740) (lf 100615985488019)) (node (lf 105015777091735) (lf 8412670160794827784246) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 1103500667370799146) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 7010483405318030360596) (lf 3244337) (lf 3244337))) (node (node (lf 103914654638229) (lf 8412553052910864777244) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292335) (lf 954868679890862144) (lf 12819292335) (lf 12819292335)) (node (lf 56631493189671) (lf 7969669054559328321544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342687) (lf 7969732112650693017622) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 7969741125347505913888) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 14630469704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098123517960) (lf 1117012562409160794) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986798679) (lf 972852293685411848) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 102260353220619) (lf 1044936279760633894) (lf 1302663)) (node (lf 4228243499) (lf 8043735273822407524396) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 134702523662358) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260687) (lf 7453250294686092181516) (lf 3260687) (lf 3260687))) (node (node (lf 14563844233) (lf 136347495694347) (lf 122058139615326) (lf 14563844233)) (node (lf 34638576115755) (lf 1053942375477149750) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348696) (lf 1103509465208782916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162431) (lf 7231889370199221420052) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 1026906483658915868) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118384) (lf 1116998268757999680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108012517094375590) (lf 7231844327605877866504) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441003) (lf 891813891356016662) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 14630469643) (lf 8560172043696106668064) (lf 13221666949)) (node (lf 96218878664867) (lf 15704342614) (lf 96218878664867) (lf 96218878664867)) (node (lf 1810573) (lf 1103469878763061256) (lf 1810573) (lf 1810573)) (node (lf 1121531563521933528) (lf 8191020978444014092300) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10134659219) (lf 9060401224) (lf 972868786359828518) (lf 10134659219)) (node (lf 106114751783085) (lf 1035922479141093420) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 1103500666297057306) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 10469687324) (lf 972886378545872966) (lf 102815008792731)) (node (lf 846779546229620890) (lf 1035930175722291258) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7453367392674450538516) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627843104918) (lf 981870487116922908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 119853210615880) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 891795196973989910) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989885118226438) (lf 94567328710700) (lf 8560054952304818077732) (lf 1188989885118226438)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 1103464381473275916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2015422) (lf 6493947545257412608012) (lf 2015422) (lf 2015422))) (node (node (lf 117108525670547) (lf 1053958868151468043) (lf 891813893100847152) (lf 117108525670547)) (node (lf 12550824083) (lf 7822284278442500816950) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 1103489671851704356) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 8633850931400998748188) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 8634058113476532584506) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134550210374361710628) (lf 7305577260705321746440) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 828747003898052630) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 125355869110316) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 116554675699796) (lf 125908377182403) (lf 125908377182403)) (node (lf 1648378493358686254) (lf 7231916385199915925512) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 85771235328007) (lf 7305649328194964455450) (lf 85771235328007) (lf 85771235328007)))))))
set_option maxRecDepth 524288 in
private def p32449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c35286a70fd61fb43ed86850db21bf438486c70de20064959815b245a481412d80fb03d6154c23e83430c820a0428b9184a567021c06b817902b14ac62b18036a4db1ca438cc7cf0e3106ae067923c835306ac33b81a88e1f0704034831124d9109603984248dbf1c3c36f47418f3a1d02946d0b906223f023bcc7450ef148d63f586d88d7f035408744ed811e075c062408189e213b48c2404f809e020205cc6bf017148ce06492348da348cc04e46cb8f921b2a35ec0650172019435e87db0da24a3408752af84f60b6a956c3a703d14aae1888692a5531d7c35152a780e216bc211529187a64a42952c2bd24094a8e3b087718fda1dc2950c0910592031290ec0b9243a044294fc07105960312908c31124214a7601d809ca537168c2ff46c181721b0494cc79d0f9617fa94bd2490e1901ee05c86bd249201ea361c6c301714a560328110a527172c11752918bbe111a947c37303d14a361868248a51710c4347c0650d1d1ae635c80b8a4cb0d042ef84ef16fd481e903823c8fa71fcc3e986188e0b4994382528980ca00fc03b528785ca0f0a942d2490e3d4a0e06682b724214a060328041086e01e2914c3a705b9484603292290f3a1c1411d8013000a4842914c0650d561b54914527f84f60b9a93ed21f0db91a2e00c80b90d161a22388c79d0e211d5e3ed8756a4f708ac117820505591da63a28768a46748cc05c527980b20a7493bc20504511aee35d80b8a4eb1d2c1d6527385ca0ab2938c065018e026403c926fa4921aca936c0db021d09661a08258a4d7144423b852d09e947f603891fca4d3029c15752678112096239ac7f30e691c3e3e4870e883f01cc1ed841ea4cb1e7435b526385460b9a3a5c7e10e9549861658248a4bf195492ec6710fbe1fcc3f8469d8d3a1e0a8fec2cb23f9496e8d785408f231fcc3c847e18fc61f8292cc6c101711dfe3f9877e8e670bb418346a187521a84399525785da0c1292ac6c70fda1a92929c2ed068e1ccc3fe87dd0ca9494623a9184a4870bb4921524f8fd61c22926c1dd0189492e0ff85a304851c063ed8700a4931f6c353524782f207a291ec0692479491603380b9243a045a921c30523a60d1a920c7fd0e6548fe1829225a3da1952358d2250d611c2e3859225a44a0b6a91ec03d00ed48ee3f686b0a407480c16d51858c3219c48c287d0a4731fb4385523780d248b291ac1b702f602e404d92338d721fac357469781960a2416d4687811a013c05440078dfa1c1434386970d461d9c00347638d7a02e2347c0b90d721af4343868f0d461d8c003c00700f548c63ed8762a45f1c143ce8766a45b07fc11e522b87a6130c20e522980ee000c087522780a6463a912c7ed0e39488e04980c4a443487405c46938d2602e290fc7db0da1487636887db0d791a4e34986be8e431a5c3904007800e1062366c7eb0d9948560339214a437019c01f80cd243301dc900c0b924021a8a369c7c90dbd1a4e34986d3021d483690686fca42f06fc08747758fd61bf236dc7ed0db51d7e3f5875e8d171fb435d400b82b61b6c36f868b0d261aec3ba80b90016110a0b8c08f02e1485606d80b90d721aec35e86870d161a3c37686db0da207ac0ad852d0221484e36987c90e0548460878077241f1b34906c7eb0d45482e3f686c684670244119445181261142904c6970e091ef63f987bca40f1c1405c86970d8108ce1688274845708ac010823282eb023c0ba520583fe08ea0bac0e502e9480e05c871b24031fac35c51ff8b82180a8fec203049147ee0118035045147e602a918e8fdf1fbc3384731811e05d234fc69f0e61474e8e98732a3ef0834107862ea3eb19148f9c4e30c620ce4331469d8d3a1f9a8f8c36b0c6a19e28f7c1570309471e8e38732a3db1f7c392c7f30e491a6e3f0869b0e960ea28f5c2d7075147a631f8415098d479e31883370cc547963d3869d0e9a0eaa8e2c6312389478e10480368d431a843a351e187560c5c3a3872f8ffa1cba8efc5270cf146261b39188a3bb0d9c3189188a3b7148c33c51d98a7e475e3bf87f30f4547560f283aa8e4f1c9c1d5869b0e95474e3fe8722a3a30c1c8cdc67123361c9a8e7c5210cf11f563ea8618a39b1b9c3c0c7e30f011e3e3c787fd0dc5472e322867ea3931ff43c751c78ffa1f728e2c5cf0cbd470e27a91c18c321e4c3f187d4a37f131c3be87878ffa1e1a8dcd1b90c5d46f637391bb8fc61c9a171c2e3018946e601880330acd46de1688270a36b0b3c13951b38ca646c629f91af8fc21f8c3d2458d8c6616328d6c4cf235711cc24e4ee19dc20a2488651a9840a0a6c13851a7871a0d6a8d2c09307c611428d1c2db0dfa1fac38d51a186ca0d7a39fc7eb0e7d467e1b486788b5b1d942d4c7c90da5108621085a90b5a18ba8cec6710f62466e3f187f48413081c104862ea33301cc20f519783a214ea8cac0bf03e9464e31886450cc5464603983db0841463e0368080a31b14a48c5c36d0cf146262948678a30f19c43c791858ffa1fba8c1c20b04e1460632a857d22ff1f7c3d7c7f30f5d45f628884f4a2f703b40b751798c7a195a8bbc483090a00da8bac60b060945ce33482f306e60d12128c20b059e09428b8c5110cce14b423b84f2a2df45bc26a84d7173145be5cb84df175545b68b68b0b09be2ca28b6c4d509ae2c3a8b5c4150875) (ReplayFast.packedGroup 6 0x1cb4182538d8f061f629c5c5110a814e2628f8481095d4cde2f89336a70f120425953858a42029c0b381b0a707120420084b2a703137c32b537f8a924df62008590a6f71cdc8dd8732a6f309a48d0536f89a24dbc24f53778aae179a9b9c52326e54dd63d1853ea6e7059c28453718ab600da9b7c78326db1f9c32b536b8f02127a9b4c7df0cad4d9e08384b2a6cb156c2ac8036a65f1464997536389b6127c07881b326c307842a3535f8902141a9aec2e101894d6e1b28678a653144c99453598e960eaa9abc103095d4d5607b8188a6a70d3c33c535189a2195a9a7c4d126694d361b883aaa6974904371534984d217a29a3c14103594d1633886050cad4d0e2ab858ea6834974329533f84d20d6299ec38d0cfd4cee1b8867ea6730bb41a45337811602249955335a4ba195a999c1e107854cc633d835aa65f021c042818783ca061a996d17b0f261f8432b532b8a9a178a994c47509f14c9e034876724624824992c7632647003c11e5321811611a435c531f803e08a298ec1b701b613bc005531b8a42143298cc05d045d4c5e0e880c4a62b010c03380c926221afc989c6cd0d5d3eee7dd84311f6d4c460c0809887030ae41d38380a61f18cc117530d8082033c21b8078a61715742f35309808210ac983c419255201e2982d303222610d48845303885610bc8865301a602370c0638e96a60303340648d66a5ff074c072816c8d4f140c35352fd838a0c44087522b819e0af40ff922a98df31bc33c52b18aca4ac297dc4e70a754be6326867c87cf0f9c1f2862ea5ef0c44387921304753bb63008eeca51b4a3488d43bb877619e297ac47509e54bce36986b501354bc629681eaa41b07e4944920d04754bbe03781d901894bb61db8678a5d7155c2c652e98a221e62973c6af01354b9638886b70f9d4b8e0ee83a2a5c30d040e08158a5bf0a9433c438b8716031296ec2cd24994b6e1e58416a5b30db415752d783d6026c91d86eea5ab155c2f652d38d921aca968d20b01f54b3e91a815aa59b1acc04d52cb85da0d12964c30d07454b1e29284aea58b1bb40f492c3860a1c943a483a8a5830a9c33c52bfa4821fba95ec30d0ba20cea95dc6310cf1468e15b859b234608f295cc1110d9a1b1295bc4c3022d4ad639e8618a567126407d52a5822249f40ad529d83ba14ea94bc0fb252b1b2c3485291804e08a2915c27f007648aa941c5250cf149c634c8722a4d7016415381a1015149862c58408a4a71e2c3bd524b88be19e2921c099247b1acc917d24900ed48b61ed8408a457096c94b8076a45319c43a783aa87bf0f841ef862ea43701dc90bd20f23691c2e15a827d03f61c2c12d52158d4a48ec04d52078d620262902c529238b068433c4331a36e1c0c2d491b486530ca43138330a2fb48bc20c46bd80e21af23fec46f0bfd1fee0e192148017022c00546d1810a1b423fcc069240d1fde31e9252884301cc210400780d6001a3fac1b92435096604482588fe70ae491447f181164a423f6c06b24951fae233922a8fc7021493846bf83721afa027c06d009d1f6e03980c48faf06e494a47d583724a0a3e7c08525391f3633492428f970174114407780ca01da03ec06500f901e6032807880ff019403f45e38cca178a2f0c6650bc113ee33384fa89ef199c27b44f38cce13ca0acc08702b108ee034823a813b021404e409f810a027a12dc08904b5056e043815a82bb021c0ae441980d6106204cc085013111160458444882f01ac20b441d80d6107220dc06b083508fe034823e848701a4121423d80d208f2120c0690481045e03381168223019c088411380ce044a08ac0670229043e033810e8887022c221409b810a026a12ec08904b9111e0458446868b19a41a244f98cce13e227ac66709e91f26333917c869319a41a443478cd20d1a3e1c7e30fa91e263f187888f631f8c3d847a98fe61f5a38ac7f30e291b963f986e48d1b1f6c34646c98fb61b2235cc7eb0d711a163f586848edf1fac3e147518fd61dba3a7c7510e9d1cf63a8873c8e5b1d4439646eb8ea21baa3d3c7a90f4d1e563d487948f171ea43c547838f521e0a3b6c7a90ed91ba63d486e88f831f3c3e047bb8f9e1eea3b5c7cf0ed51ece3e787b28d331ff434c47b98ffa1ee23a2c7450f991e7e3a2879e8ebb1d143ae479d8f3a1f2a37dc79d0df511fe3e4847e8de71f2437946898fda1a223aac7ed0ea91bde3f686f68ce31fec33847d98ff219c23ebc7f10ce11f463fb86708f331fd433846198fb218623bdc7d70c311a663e886188a3b1e6428e447f8ef611fa00cc69900311a5634a80188d231a4400c468d8d1a0062344c68900311a163428018a36f01a495251b581b6019c90b51a9836e4aca8c1c07124c145ee333926a8e1302448da46fd812246da36cc0912351163e319858e849301c4124424d80e20932125c0710495093e038824e84f3024413c4271812209c2139c09104e509d604882748d8f02448c14277812209da32fc6310cbd12be31a84ae824301bc09040a9811a02a22c9c6330b2516463198590896b18d425a44b18c6a12c2256c635095912ce31a84b28cc318c433046638c62198a353c08f22f505be047816e82db023c0b64173811e05ca211c0730845154e32391c486870f8c8cc425180e20942140c0d1036e07fc04382b700d2035c0bc803d247a)) (q (ReplayFast.packedGroup 6 0x17cc2fa883325aa20ba40ec52723e10a3693983b7102618f4334808d0122207428b84db0cae1f7c39287a924ae0a341428eb8902719a4046808f115a204c1b588a1282e227428b87d90f0607cc0d781a90a4603c4a1948a186d60234047837d8a4e3dea04bc83d0cd2146478e8097115a22743f7942d239222940ab917b1141025e78e8519107a19a41db942b012e17d43d487df06fa45e426a88f086fb50ac1db883d1e3a146433480970bea1ea43ef86710e7a0bcca16837d068e055c8bc84d512150df61b8942d28560edc41e8f1d06fa02ec04980910a761a0431185ec86fb146433480970bea1fbc8e482f30c7a05dc1be942d120224b4835917b1231240617980bb1d260dc447ac53b0d050df633485f50fde024c047890104aa153495f869902ae11c498d88f4812f18f428c8669012602340418091011e25243ec87a90f4e1f7c32b84d5012e246496a8914812f0bcc28c82551d2640347d68eb921d60dfc1be809702f64fd423385429293024c04680910be6252496a89010a4a10042314f1d907a0edc78e4949a806252278ec51909b63c743c1848d02ee19a4046802b003a03dc084849f0c12195c72994050fbd3c7633487e70fb245e44564f0d9e3a3c340bd8e529d771f7c3928732876f0edc73d883c9d1b0c1c39687e90cad3a0e046801d012200b411782ae9cff023404882ac9ccb15f4457c7b30e5121861758306876f0edc4244855811a023c293810303611b0623486c0876f0ce443e942b24e60edc457880b10aa3a0c746485590160ed479e815710c2147ca0f885510ce051c75d84db1e3d22be1db942b24e602f4016824904f6024c04882551cfe0ecc9fc85eb115e20cc7be8e651d071494a0f4e65811a023c7328e829cff09541db802d04f6024c00e80911f2a39fc7fc822d25aa21da7cad27304aa500c7bec52120d50edea15801d005a0edc1de83b51f2a3cf473f8ff9261e3fea79ec0bd005a0924048808f1efa400c807831110853aee04680911e7a3aec0bf880a9ff70ee433c4f9587720ed41de80bd005a092413d8093011a0074048822910863e541a08ffb25aa5074841519ba336495a7cac27b003a00b411480911f2a507483bc6330cf10ede93983b69ff7095443b4c818fbe1c9492b43b799020234048808f076e41dca108ffb1cff0234047828304fa39faa10c3af1016055ca1094371d1941de1d783b7101609ec00e802d04523fe40ab9077284250de1a08e82a1073a8413f9082a843507ca168860a83b087c4364f098a9a15f2746c0911e123a340bd817f1e313a36784808d0122393c0bc8e8ca0ef02340488e9b02f640aa640c093011e19e430f941d0a1a202c430808d011e055c6408c9903023342835d42110653e5683b8f95062241aaa1ac475093d50ce24f8475114950b6049808f0a3e50b2939c52924e550c624f942f860e402e39687849ff739f4144900a9ff30234048808f1cf23fe413f8ffaa85b1204286527386d602340478f7b83e606ba77ac01d005a08a273dd2732851399673d83111dea3dec0c08e64a85702ec01581209cf702340478fe91e0e060473d52bf8cd24afc1a4542986d2023400e8091005a467ca13d30f055d3fae3e887b30af53c260468091011e39f47f581811e1150961579423803a00b4117469f862e1a7c32a52738cee02340489272a843055c49654158cd21ea2a01c093012217aa749c66928053a0e046808f1d263a0a7f7c63d28413c7e046809106823b040bf8f429d27505478f817f1d253a0e7418feea8430c5c32b869f8d3e1fa2a0fc02b003a0422456c093012217cc2fa88ad115d5076015801d0c6a0422a0dc03b00f249bc3e748ada5aa22b2a0cc1f30781505e44e84db11511a7634e849ea6d74dac3cc4ffda71a1272787ce9f02f63ff2741cf0f03023a0aa0ac17902f63952a09c2cf0416092aa08c437281f15dc521540da502502e907810ea8130b2c9fe54078c0e184c26354058e4a1ea4146830aa80717cc12a87ef24820d12108c211042618baa00d17109aa14b43c887a30a814ffe04482b524b14ff6101824aa7f701a40fc8684a7f30ef417353f788d20f4c2d1841c8837168c20d53f581b648729f9c08b08ce1ae29f8c0cb01a2355a9f7c1d506aa05b29f6c5d504e54fae0e780c4a7d30b2414a93e7840a09c29f2d17f0ca94f8e2a68580a7c34f24062808f06bd4f7e92e91789eef3d0c2ef8f76a7bb3f747ef859b1f4d4f6e15b82bb1e6d4f662778442a7af177c22253d5837e036c0ac53d3859a0e8a9e8c2cd05cd4f3e3d387d8a79b031c01d81f502ee026a959c04b25654f2e2ef85fca79302449e3c2d101894f162f491a4a787114c72d53c185a6092292ac4350932495403c53bf81aa036c7235255a4aa03ea0d1c1a303e94ef634486a4a43b019c90e527d837e056493e8110a77709fc0ff9266a77301842c5822ea76f018401b53b58abe193c3175111879a0f2c88853b3856a07ec13e825aa76311b42cc8418a75f074c0728120a44306e49108114a75b0d5437e53ab8a2e14fc3d187a50efe1f84251849f0852182432953a9870e0bdc1ac53a78a52029c0d953a58a9615f29d1c473099a127a9d0c6490ba219829cfc0e102d94e7637287a2a737120425653998a92179a9cbc3e308494e56318918aa727197c311858ea72317449a1538f85d6) (ReplayFast.packedGroup 6 0x1bc03180cf056e480c16d871d24761f3c72481b91c89222e05f807100de018c0128f2b1dee3ccc72680cf27b6119401d888b04f60db41b486d102da07d40df81b91fd1222e0388f371e66030401382710bd63ca413f85df11153c0605f807100de018c1b3836506c607d477c8f171e563bdc7998e4d019a06e49ed808b08ca00ec368923304fe3c1c1a88f289df301bc0318ef91e0a3d3c7928f731cc6033c15b81b90116119401d92189df301bc036806308da3be49808f231e023d2c72d81b9010a00ec79d4ef98b460b1423680c100de018c013808b07a64a942ea85df04e63be47278f391e3200ec06381b91e7701dc9249350833f03040398071004e067c7a98ca31e5a10ac7a8845308b63d5433c8f5b08ca0f4c16285a3254a17542ef8f3b04f20d94139419fa09e04ec06080bf00e601c401394971a5a42ec894842b224244ec229845b0cf211b416285a32262067c1e981f5254a0d8c2ea85df04f243b2a4bc34b28e95256a4a8439085e44b2a4ad129086244e2827c06f00da054c1a5807309ca12ac8279323a64610dc215912ca647447c2189122a09f01b403989150c0201c403780632926447c85a8fbd209e11b42d182c5019a06e42ff87c70e8a1c0499186c2a92701cc038806f00c610ac02090b71f7e414487f82c5019a06e403b86a30d4a1aac990923b0e42449c16e845703ca026c76a52618052006c930549190f24eac428548fa876004420e548d834a02a20cac02500360654084548b89561392a44c0fb290f123427254858b1650f2a41c03b247a026a969c18125a53fcea418ff302fe3a52a41c18102f23a12a40c67902ee068404d8ee6a8ff3dfc32c547d8a4251baa3dc44d0bcd51e615282e6a8ef0c441619220a8eb137c269891aa8e70d2c27254478c96511aa38c3d308854fd60df93f4a8df02fc012816f23121cc21bac475093a1df48e4924109ea05e48d481e906ea0d12a36c7df28d71c941824ebb9d761962a34d4671aea35440bd8d72a8cf519c6ab817f1b4d519e0c081791aa9516610f85f50b054b4e04d92d301f5514e036806f1b2e06fc0dc8da91b7606448ca544d858a385a983c017000a4c1a984c36728994b0e23991e891cb191433048db8672464a3d2c2eb2585159e1e5930886971e94a29945528b20cdca2088df069602fc29d848111da236c26988f68697009c322865f0ba218c406080bf005214ec2a991cf23960e8c1a5834f0c5e4c6c226856691bf237c47284cf1219237e26684d911bd51969388304a8c3134c42b5441a8a60cdc3d29440a8bf22bc18254418c8a197c038806d0036009c2e8822f288237a48388601007e3e5485890df019e0aeca2f8076a883191432f85d10aa601cc41f886f0472518c300944128c2444aa31c07300da38fc2d18e32a8c3006c013822f00e6033ca20909f1f2a4a24a2fd28505b551761b591cea8b71d541fa54598672514aa2bc30f25855156322867ca8a71e948c954518486484c08b544f86da029c15853a786da4e9aa26c52302ce06b2a25c725060d51261c68363078550fe8058732a3b3476424e47a589c650fc2718645099619743d2544780e601c42de544580e601c4a2147a580e601c44318857109a214428b84730a7e1e8c3d2877f0f1246b48f483f310de21a4a21c5550b75510642b8415109950fe32286610b9e1744014801b081201cc42b884d10a221bc434841507e6447aa1ec01b004e08ba929c63f24a647a2a13c675284d0e060dd8380a8770adc9935439856e1fe2003c007047947860df81c123c150de314862d042950ce13c827305ee50c61b2835aa8570f2c2138416a84307e4a0fc2c5047950762ae85eea82f16bc9fe540581ae05fc0ad53a98c9a19fa9a8c2bb01961d8a987c5030e614afe8fb8248a54b11142fd879d0eed49ce8c480a8870b07241638384a3e306fc06d8116a30f063c0545125857a090a875c0e90241420e0df80db02f24a92835c5a30bbe403e0ff823d0e0e1d142fd500d880e01742c85003a6b219627fdc195273d3fe61b193a88ad71c8c39686990fd215ac3294f95843e21a27bfc7df0f5e15ea7bec5150cce0bcc0ab91c29ef70d8c33c4f3d8c9619f278fc6390ca53c761f98eb98a9a15ea4a4c6090c1650c249dc64d071e1a0249bc1cf2791184e30984930b0124b622684629247155c13185e892330db405382ac922b449470b842b225d24466ef90b5085642da485d0a52172177c860489d9cf6025a2a1c52b0a85212626f85192669025e4248097113a21f2480c37111f3192c33f48f185123ae2456c52906d64aea454c2bd0d7122963238660913b191444e468b87a61a2a44ec89d0176228629d867c913b0edca1686450cc21484049808d005e00742e8840908c520ce180862e90534f3c2a04287a30e45ea04bc097115250ac1db883d012e49cc419942d1052248c05e808d012200b4047851502ae0bcc334900d1d023dfc14386710e7a0d1c1888249200920ce41e809724e620a441988f90be6146c33487a90fbe18f49a88910906720f404b9273105219a4049809111f224ec28d92d5126e20962fa88138ce21cb4419437d8ef60a363c1849c812f20f4046808f012e0a34409836b06f9204e41e8097102620941464833843e495a412d42d104a144433488330f521f7c31e865709be2062419c0930122))) (q (q (ReplayFast.packedGroup 6 0x9c3e581390c0216e478b8431085e43747f191690986168c48b4f1780e601c40378f6f08a63ddc21c909f20ca3f64868915f1e2e45627bbc07300e201bc8b190a121a63f74833915b1e2f11bc1628f169ee701cc037806d1ee604e43008f771c663f866cd8dc1097214f44864f7780e201cc2dc806f00da3ddc6cf8de928c6130c48b4f7780da12dc216890d0a7a371a7b9c07300da3834708842d0c0238527b7cf6f229610e48a64f6f886a10dc8ae4f3380e619e47948f330c023d7c7b2cd43086a34e27afc42b086210bc8a84f5b8c0252527aac5a328413d460ff87f89e9f17d410f830b1e9b22bc2c14f4b9e5234f27a4c2bd246d1f2e15087ca9207135c26789029e8f033c039807120de3ac401f8f43851248f43e74f3f838a484279dc36502d938b671a84271c593ce62138e0088270adc0fc828908253cde00d948c88271b4404e84130d661c0411e4f3380e601b46388c6d084e31aa797c6450cbd3cae91288609e5300a400d8f278c6a18cc2044f2582ce0bdc1ad45a5a80e1692782c5132869390e70a84291c1538be30583069b0b1f7c392886087af1f7c3bf84a2833f067c43143d586ce19e2189c0850116354422c8d80802b168c16287632462107400a83d707aa4914189830f0ca6250634c87dc887f192c2df419f817e01cc038806f00da018c0cf834b292e10fc6bf8d7b1ae236146c181471aea06e4272853b0a4a139c24084b308a611742008d811aa2022c23283d31282110c06486010ef235e49ed86c29c2f01bc0368d71037201c46bb80731afe018c3008d791b124f6c068846d0b46253c20e8011002a48724a7c765246216a43b1800d0221250603680711aee01cc6bf8d87288e23562ce88d5129d10fea4b819f00e601b421f8e0d028238ca21fc34b28ea10fa2eece43085238ba21fc34b033e10fc038806d1e0a377c6e889411c2a385c2d185dd0b9650f2782c19f069601c403681411bd23c142e084290b3a38a4a23894f2756235420088fc9e0b10fc0cf806d1bb201c46f4834b0036009c71e822f28c6172c2ee4ef98a9a17c42be494180da067c708834b0852522c705443f833e0d2c21f947500da2504708813b1b7525060a081391b8910fe0cf834b00da10fc4a08e1510f2137c0a08e3c9283085c2168ef9128221e42e488690aaa163a77cc07100da37a40a08dde9283167443748d58b8e17244a0488f804a006c2928529021110fe0cf8601087e050441ac07100de01b46ef8d971c2e37ec0fc81b908da168c0688801287110fe0cf834b087e524426f84d9120510fe037806d03c2054c2e0834b020614944478ef907da20d426f8659087e1db63b687e6906b20d40f288d49df302fc03684ad090214ec71d84271c55223e29286350cf2040c06080290036009c7bd8369075e02a4138888f095a118c31484810bd21142447c34b080223e42e945bd810e48ca0cfc5bd111e05040cf488f911e1704782842b085e3c2c32c87df0fce1c943d385450a7e144477c8f23842e0c2a77cc6011e320c2c066807100de018c01f8ef92196437c7d48453057606e403b90d526421a8a77ccef91fa23f94229846d0b463f84a1083d308863c6e3b886fe9e3301c403790b1221a44647dc908908a611b416291171e2f022c3fa4f1185864842785c34b10f13c1e2c593189e0b0d2ca3a888f069621e4039807121a21804889806f1fb2170432c87df0fce1c943d385451df31f541878306911f511c2de819f00e6223c77c84391e0a050409c90649e0b05040668437087201cc8a5845d1dce00ec03b86a52476026c3e78177004a006c084827b00e6006c013840104623e5484f4ef9869651d4039814122b9223e217834b033e16f40a0843100e243742ee85a322d117764a793ab0cb223f43f381030f4e20c428c853e8b7b0d2c038888f0b7a10ac218842f1e6a3d8c2298f7108ca0f4ca238f79058a168c952894f0bb217749d5865911fa1f7c20087af0af6250277bc06303724862653c725061516f6447834b00e63dac2de944710dd16f62e388788b7316f431185b8911f0d2c0398ca71eda51d403986011e92033c2e08ef7042e3c1477c867708be39641588289111d3be62e08ef89e0b00fc03880731e620b140378eff00c619643f387a70a8a14fc0dc851925121a8c352932124763d9c04d8f0188ae396277cc8790cb21f943f3876b0f4e10ec29f83ed0a2e1444428938710b93bde03880731e6218047a4806f1dfe170443c86590fbe1f9c39287a70a8a1f541878304994f067c215842f0e3a222e014801b0c6a18cc2048ca68e3b1804038801b004e222c7978f651e8e11b40678ef71df23d7c22a84570cf23dec72b836706ca02148ca871d051208a47934ef980e23cbc2d182c508da01bc77e80c1017e018c012802701160f4c95285d50bbe3cfc139827b06ca480c33c91cf037e14a40b78f109def01c47978f650b460b1423680c1004e3bdc7af83d3254a17542ef82791e7d3bde0388f2f0c023d1c0678f65058a0304013845508ae19e472b80851dee09c479f827f246e1c143e7488b8c02114c22e845b0cf23c044458f051ede396c7b9808508da3bdc0a38ef89e0b3c0406080270116119477b82711df2051c7a68e5d1eee48ac7a14ef7817e018c012827b06da0da40b681f50e3a3c6c7288f4f1e1600ec16292328e3b) (ReplayFast.packedGroup 6 0x3c405f8025127a35c46b288bd1b5a05bc0c7814c917b01b403980f1127a35c46b28c6d003635cc054881f08be241c0ab935b117935ce036807300de35c46b284cb01e20534036807318da48126b8c06d00e601bc6cd80d51ae236b40df92b9125d35c6021806d00e601bc6cd80d500e2379406080bf004a05bc398817701f61b1436486cd0d664bf40888e1b015606e41aa80991b8237d413d827f27f2380249ec4cb271223b2497c04302fe03ea492c0fb12071b2436e488b817e00940c8834f02d921e60c092d690d3006c01392c10451196e021831381924b4a0cfc06d00e601bc6cd8e0d033e38cc18985c10cba10f43b587e50cb221e2189c86300da01cc00a8e0d00de366c0cf8e331c6a0c4c32d84e490bb1634402c6290965196e43c85c90b8e21a4437840111150c4e039806d00de366c0cf8e3318da0d2c32d84e306720cdc295852d10a2030405f885d01ee1a048e7888f100d067e25c819589a6135c1a5893c802b01cc036819f002a06541898903100a01b449281411af92496492806d085205046c3492580de01b40a381411ae235d42618e1692070c4c0ca819f00e601c4037806d00c631a46bd8e0d1bbe365c705846b1c86071c26183cb0c02513448a8dfb0b4610743b489031ac2117c22b86791c1e3cdc835829f1be5240e04282b701961b0a402c1411afd200e15b82bd1be10c4e00a807300e20c4c40190b702823cc2401c313002a200c4028073028e05047904805862600540398f5302764142401c90300820c4c0ca8015033e01cc03181e1019a06f440193230c0201dc89794930d4611bc16288050d71200e0de80cd00e6018c0a088031eda11bc03b86a327e61ae47b380851e01245e144809c920701cc0ca8313223e00540a08f5c911f0d9c1d1488b8aaa16323f5c7e50cb11c7615b9232862710ac0cf846b032a0054039807100da018c18981c709861c7499190b50c02245487e85a3019e523c71b471d802a0654215843109960504445871d1ec50c4e0378fbd02823bf20cac195002a050418943d780de01b40de81c71b190c4e03683d7032a3ca41f680150996067c0378313098635c4218871d1e050c4e0cf83d7032a3ca41f6801509960c4c218871d0fd520fe06092ed25be0b9a41ac58b04591fae189846b00e201bc79a8f0308a611740e38f711cc20f4c3f593f71ef11fae063808b00e23cd40608063004e1d84918877124761d8c22287cf057a175413d82731e890c4e036846b017e01c40378063004a35c46bb831308b6114c22e81c71b0235441e988351b0e16743f587610ee2110c27384ef1ae61db40b78147036520d603680711aee018c3008d891af24fdc9189350900701c40398f31058a3db23e5c25522e51db605f80250e62104e1b3816e87af00540cf852b032a01cc0a084531ece119c1eb8f2908b6129428384e308020fb42658413124a24bc2e486590eda10ea209c07309de51bc78943d780da01cc0a08d7f08ba3964063803b010a00a400d840909ca197432d944500da01cc6bf80711e6201bc77f8147066e3c84437883f04723bda0cacf29033e01cc22d841308a60f5c7a9819500e6449c29590190a1613bc42e43d78826116c0368015033e0f5c6bd806d08a6383c79487cb1c2a498409d86011ba220d46dd47cb87a601b40378d9700e2377c23580630b3a1fac3b08771088613bc6d48195832a19e21ebc19f08d61174037843107ae3f1476c81c70986031c03890bf00de3f14229913500c64504162894f27ed0f5e21880290036104c20483ed002a132c2e8885110f2218c32c851707ad104e00a819f00e601bc2558f531e2e3bea00ac01508261f2c22d807300da1fee3fd8e0d086a447a3fdc42f084e382a3e5c413002a01cc0368e112252116c21591208aa718ec32b4413802a01bc036845b0a4a14a42a987cb0826053419c91948f9701cc0368d831ed210ac7b04553911e0052209c8df120623b200ac7cb033e005420985528fab19548f683068827030405f807300e201bc48b84131ed2444c6a18fd921a2457c06782b70cf2071c237813920ca1f54908830d228e0ebc1d18365069a0d3c79b90f520463b9c044817b0ff5104e6e2891708563d2c38e81391c7e104c235807100de009c7d490cb21be40fc2618f070576200c3fa90708827033c215806f00c6009c78b8f8f1fa206f4783845d1f3e39cc01f84129c7f10ac0398027260a412c7838f189c6f033c15b86b9243a1a8c00180769b8b245c0378dc508623c5c7f14dc5922e01cc038806f00c6444c7ec90d11ede033c0e382b708a611748ac8ee727e600ec639c6a300ed245e42b84d310c5154e00a8073033e01bc2a991291e2e3f0a2a9c073033e01bc2178fbf0972215a00ac19f00e601b400a8e0d122e384200acf330f96067c00a81390aa6245e25b88568aa701cc037806d1fc10056039807100de01b40318e051c66367c6f4846b038e130c00a8e3d08521674714845308ba38dc6b487eb019650ea00ac80300da01c46f48c7300de367c0398e3300c6170409c8e3f28c6371448b80d10aa6005448d4f5b885a10cc7124f33833e01cc037806d1afe35c478bc4c310ad1f2e039806d0f963c5c6bf8d83085a18046c34f178f963c5c218842f0c023dd278bc0731ed210e43008f6a8f97067c79980731ee63d6c039807100de)) (q (ReplayFast.packedGroup 6 0x21d489f91330bbe43ba41cc06d002a03c40378150906b071c1d9c4c302210a060cf842b00e242d435587210d461dbc3ba80c100e601b40138601122a43f423685a305760b6c91b85fb04f64fb4874419f802a02fc0398071033e00f414083b31a5242dc41a93230c0244bc87f82bb019e06ac35286ab24761c8416e83a503ea0fbc0bb86790136068476a4835833e005403983b31a520a0401e80bf004a116c22e8ed5018e01dc352923b013605dc0bf919520323dec0b643b38502067c00a8073076620e46bb8835222610e488a807308ba3b2c06388450d4a4a24a429086908b031c039806f1f6e01c4857803d004a48ec04d809d290a05dc0bf9087202e0a0c42290e3241a4fbc1889106906b35dc41c8281002a067c22e883501aa02fc0398071111e33bc6b9843921a606ac35186a50d9a48ec97e9149076a4f326b9c0bf00e601c48688d7303560ed4352923b279933be77484391dcd223e41a845b01aa033c794803d00e6030405f80770d461a94366923b290a3d1c15b92fd19de3b6c75183b5241a07d4186888f0cf133be0398027013602740bf891704f609fc6778fff275a41e241ac0cf007a01cc037801b004e3f6421c80771fba1a9491d845d1ce2027413d8289106a3e726bbc147050135d6144809899df01cc0378f9d2132035497e48398502067c00a83b310720ed4039807100de051c98280cf1ae610d47e690c719de450a6b9c0cf00e601c40378fd921a2451c677c2b71e7d20e61d9803d00e601c40a39305019e3d9441c90d103561a9491d8073232a0fbca404839819e00f40398071086a431c0d586a5247646541f781770cf2026c0d08ede876720e430083b2998b0a8445e4839877a0fbc05f867903ea0db406093f887df02fc29481f4876701cc7948d47086e34e2140c19f002a01cc140905107de41241d9807319de117c41f43b380e600f474a80c707664b340398e95018e20e21d9c0731d2a031c0378f8d00e240f40bb8ff30766415c647c1c51e210ece01280bf02da0cf4060807307664fbc821927f00e201cc81e81ff057a031c972926687df0054039806f05023e3406a8071207a067c05f802503560adc351924f0d9a4bf482b83ef02ee323c74a8ff327de05b4821833d2775323e00a819f050201cc1f7817700e240f40d586ab0e420adc067801b255e02a21f7c07300de3e3406a8071207a06ac35186a5241648ec067803d00c603ec647905b07de026c49e8e95208649e481993fb0116115c8314c8f80e6117404d8e94929b06e406a80cd007a018c35186a50d521b3435c920b0de61f5c07d81eb091a14c4a39484580e6009415b82c3057a441c9f790e28f1718ec263878b26d9200606080bf069e0e8a1ecc01501e201bc036814a85b302fc012801b03323cec0544281833e005406080bf00e601c40378025004e0a040dc81b7037606f47d38f831f963f6c16c876d069e14140b68fd706da06647ef82710bd63ec41ec85df288e4f744a642d9850206e40378073036e3e0c0378073198a0a9ea3e86788503067c00a80cd007a02fc039802505020a9c40086790a5214840b782d8907300f4917482b91be49bc0d5480181e201cc03786330ce63ca46628d39191a06cc06a818125a60fcc41542a780e6117422f86790c6a18c469c843509ca350a140c19f002a033401e80c1017e01cc038806f00c6006c01382811ae60a9c30083d91f4e3ac4857818111be3d1c0f486b3074a0e9c90f822921861afc1b292c887b31804066803d018202fc039806f00c601dc35186a50d561b3491a923b0e42237c7388ecb0d7e1fcc15b82dd061a3b6c1d283a3069e0cf440042a78502067c00a80cd007a01cc153843707b23ba2153c281033e0054066803d00e601c41538eb107b348f446f42a78502067c00a80cd007a01cc03b86a30d4a48d491d88df07b23b7c22982a687b301cc1ec833d06a220068d48e8487b3030405f8073004a009c138836d02da0b667f98806854f033401e807300de018c03b86a30d4a1b343ba923b11be39c46478ee91dca3af406a87d70d7e10e415e893d246e0c3c9f9847907b2494a140c19f002a033401e845d08ae0a9c03b86a90de607a41d2803d019a01dc351845d08ae0a9c07880c100e601c4037806d0036009c6ba8801100e4e9c1b38199029620e41148271108a35dc16c8281214e09f483742818cd203340398d791ffe41e412a82809af33e5490692bd0b2535de039807100de42bc7db9109210e035488893fa9aeb0304a3c4d73833e0054066803d245e1bc245ec01b25210f5606092ed05cd0a9e0bb801b015205e4066803d017e01cc038806f00c6009414f82a706ca05b48108fff2022407c8048f83079a4a2406a893d0d49067e036807300de366c00a8e0d033e22f46e081b901aa044436a87210d9e01b40398dc107aa35cc021804b1aca11747124d73a47601b4039806f1b3603540388de500c6237c6b2845d1c4a115c6b98e311bea0f3449e4d73803602a413d807100e601b46f282991c020adc06882da91bf060446f4d71853a02a21ead23b00da01cc0378d9b1b8203540388de518da03c40608063004e05dc9d38529120e359422e84571c4a38c402583cd127a37d41ea8270927b02240ff8688920f010c46fc0c9013522f6039806d117a051c71948bd91be01b4039806f0996) (ReplayFast.packedGroup 6 0xf411a809d028e03540d0823d0c02417a11ec431028e018c794845b0c023a64063823d206a19e415083d48343095c11a809d028e067c00a81a10502031c0678e8e8503114c0a38281086200f406a80631d1e413411e948520590a06218803d01aa06ac15b86a30d561c8416d82811d323a5ca42808b07a64fec744428184f603540d586a30d9a4bf4352923b086200f40318025004e08f404d827f02ee05fc14094851fee41649d69044850340c481593ef1fcd068612b819f0856005411a809d028e411c0d582b70d461dbc0d0906084af067c218842b002a00f403180cd0372095c22d845f07de0f641dc82f51d91095e066819f086210ac00a803d046a02740608063004e095c1ec828108ba115c1da86011a7e453c8ab867908ca0f4c2d182c5254a0a942ea85df04e643ca1dac45708ba06e400a80d5033e018c691910b0cf2022c23283d3221e0b6416290150d261aec35c817906220c3c34481f925890a0603183d9019a10c4215803d01aa0a041dc8ec9076a08f484243b9819a180477182f58302520a140c06307b20334218803d1e520a0436785a924761aa446f928905ea180433c83d505423a9a17aced1290a3a72140c4531e52018c1ec843101aa02fc41a86bf0fae4bf41a5830d081a10442728113094a0bd429d850d0cf20ee41408ec68773180497688011db90bd677986011d9d095e0cf84310856005411a809d0372033401e84cb01aa01c403183b907de114c407840f1d6a435c0c088df25a611941e986b30d5e1ad490f868d246a1d4435c86f3106a1afc17a8445088607ac12b851106e9103e2298f290372033401e80d500e2197430086791072103c755948725a5103e038880f019a00f42a2840e907311b423290d8901f02140458eb28a8b030403880290036009c15c82bb056a431475b90a925a60d34246827926ee1022207c0cd007a018c90c43ef80e2018c8668eaf0c02021446f90cf215a1abc23682bb0d710ee60dc80cd007a0354038806308ba115c8668d0f2192197441f86790116119486790ad05b20aec80386bb02f20ee21ecc1b9019a03540d582b70d46492436687750fae10542089324876b085c066803d076a01da1dcd20b29110ed60c080850372033403186a30d52253436686f3056e0b0c35f945703d108f604281f9047a4a2420693bc847b07e404280c725121a8c366877527f6044420780b3047908d60cf8f171e16218c0cf8235085e0054218807100c619643f387a7076a3d7c86e845308ba4594778846507a6031c08985470a32520a1dac015046a067c215842f00e218041da93032196454c0d582b708da168c351876f0bfd0ed60cf8235085e10c432c87e70f4e005407880bf00e2018c22e83b9271214ec1da840d0986104486d8eef022615121dcc06f00da214428b936102990ed600a8235033e10c401e842f01aa03c4037806d121a19640a687e703c21e9c2a28547106a145c28c92d10d9d08d611a819f0976518448642a788ae358a11ac01501e201bc036823502990a061d78800846b01b463880711bd2027400a8235076a0ee470f867906220cd40f98525113203dc407423580da067c05f801503ea0fbc11a8d69010a010c0bb81e118e201c46f480d50182018c01382811c76465c273867903220db41b38db104e206fca028df90dba1b4c0ff921f0d2210340884281802a010c06a819f098620d448688cd0d9e48ec905809b01f6032c28b83ad0a8e1e9c3a6423580da31c48e240b18c4a18b4199409d816208d404e86d50f3a067c03680711bbe01cca268915034311b494d409d833e01b403982350162390c1ec891508da18046fd80711bbe51340378d97002a035497e8e091c16012c63480bf00c606846b08085013a032c22a86790762514c0fa86b902ee4b9a0d0c45f0cf206841d89194813b067c03680b11c1e11940458015046a382c02583cb1c8601bc6cb80d500e2377c6348063012a02742318677289a18041538dfb1b52032c0df86ba846b0054036806f0162365c06a80711bbe31a40cf806308ba3584021845308b6383c23283d3022636ec04e86cf25fa08d470481bf1b52222c33c409d810a01c40368ddf0182018c013877124761a2449e844503f237cc2ea8dd104e609ec14a809d019637ea11ac0b100da018c00a80711bbe01bc6cb8c6908ba35840cf84531c1e11941e981131b76035497e81111c1212ec2618e111c2651048cb84e509024c6c44591ce8227010c04280d50372237c06486b30d5e487c34686b9046a043a058c19f00e610c405880c702264c8c22e8ed8822702c406780c7033e10ac30090fd08ba3b12058c015007a01dc0cf8431002a00f4060807300e201bc03180270d461a943a8923b01624c8c85f8fc501aa114c22e91351db211941e98445013a24f42ea827b04e643c2058c28107b21a9491d86a30ede005401e819f018201c4037802708ba02c47d18e6d08a618047e3809d1f823ecc23685a3057617ec2ef827b0baa09cc7d640b19e521a9490586a30d9a005401e819f00e201bc06a883908a6116c33c88450222044c05880b5037e21d480d888b251921d635187510ebe1a94038806307a6110c20e868909ce08dca379004908b005406a819f007a10bc06080bf004a009c261944109ca123425280fb02ee46541b1836902da09c498d85eb232e)))) (q (q (q (ReplayFast.packedGroup 6 0x50843f98faf1f360fbc7e442a780de3ca4661409980da01bc0388d9100c618046ca82b70d7648ec6ba80991b1e09ec45e429f818201bc0368027011202140438d931aa6362c14f835104e10a9629284b2847b144c23a849c846b1dfc3d185468343010c43c41138d62245a005c235002a02740cf81a1001608f408942818d361962089c147054e00a400d840909c60a9400d80290812123406a807100da010c08983131b69044e021809501aa01b403181131b8611941e982ef05ea36e49f88281037e07146d38dbd05721f1494d8dc885eb01cc038806d0c02371c2dc88d485df0b146e442a7854e3ca41f68147099601cc038806d00c6116c20082f50c0219e42dc82ef022631846e18dc71b9211941e9859d058a23f449c92a50a2e17649e7854685df01c403985b90086021406a806d00c636d46f38ded107237bc0dc81810192237c1e9859910f220c496986b30d5e0db41b385170d1a1d4435c8889118a0bbc22282c71d250bd6021808509960354038806d00c60bd46da8ddd1bce06e406488df08ca0f4c43c92d30d661abc35a8517243e1a3491a87510d721bcc41a82ef08860ad41ba42f5812a01b403181131b72370c9f882b708ca0f4c14081c728e50ae60368063004a48ec49e809b1b6e05dc9f7428180c6044c0218095010a035403680250d260a04188923b127a36f404d8db702ee4fbca3341138086021406a81b90192044c46f42a7828e0a9606a80bf00e201b4031845d1ace355c6ad808b08ca0f4c0dc82a51abe034415b85450502130c3b88d6b25f6110a152c3d308ca116c036807108ba356c0a38d571e52030403980270c024bb46b686790b3a35bc2dc8939058a4a9446981e50baa177c4188d5d06ce09e211ec4530015044e359923b243e0a0408880b7081a044a11bc50502dd002e0d08235013a051c00a80d5033e01c40368063047a0ed40058237054a06e422b82a71bc637fc6b182b701a20604483923b05010a9e22b81b901aa01b403183cb00960a9c295834b057202dc057846d050248ec46f8d6e8573115c0dc80d500e201b403182b91ab6357c62b82b701a20ee434982f5075e0c344009466857306e4038806d00c60604064811305ea377415d8dee854f012c1e5807100da018c15384c3082235ac0898dea854f06e406a807100da0444367923b11be356c6af8d6b056e11ac2a242a5846e01b46df804b085201b462f83b9075e115c6e4846d081e1db44008505064108de06a806d00c60a9c1e58237016e02d4057846d08220a9408886d50e820e042ee82b91b9117760368e06857301c403682b91bdd0e060368e22857302fc0368025074e0c441c081e9067a05dc0c0817902da115c6aa42a781aa01c403680631bc636fc6ff8e19056e06e406883a7054a07a40c082a68017067c11a81a1076a08f404e8147002a0354038806d00c6002c2ee846507a608dc6f18dbf1bfe386415b81b901a24aaa11bc0d500e201b4031804b046e36d46dc8dbd056e071497e83110d261b3c9f88689127a07e46db92791b6508de02580d500e201b403181b9046e37f46ee92fd06220b0c36786930d1224f406481f91be2357c93c8dce846f06e4214804b01aa03c405f807100da018c06882371bda378432e83a70572151415284c303d237ac0c084e50a76356c22f9386846f03440dc80d500c60adc3b186930d1a08dc47c886e8bbb01c403680631b86379c7018e1d0372034415b83110d2611b471c400b833e08d40d083b5047a02740a3801501aa0304038806d00c6009c0058dc31bce389c70181b90796012c06882b705021b6c91d8689127a07e46fb8dd70bba4eb41388daf067a05e49ea45dd84f60a749888d6687df0d3436c400b813a067c11a81a1076a08f40a3801501aa030405f806d00c611941e983ef0cea19dc1d785dd05b2002c02586ed07460c3443487d70d9e1afc8da8da68faf01c403680630ee21a2422285d50fae201c0ff81fb1b95201e038806d1bb607e46e647d78182009c14f82728ddb19d400d836524e5002e23280d5017e01c40368de31b7e37fc6d581b901a20adc0bc800b263a139c29d8e2a8bbb19dc23145458372034490e44a5845216421f7c19f013a08d40d08147002a01b41f784630ce614a4290852528de519c252834b0986207a252c4e50469103e036946700e2018c6da8db91b8e369c9f882b70cba06fc17a43ef88be19e41ecc63507ab18c427243b587aa0ed4045806d08be115c63743d5876a022c042806d18ae359c1dcc4550cf10ed604380850112030405f806d004a009c1da8d551aba0d44138836d02d90ed6043808b00da0b6422b8dae86430c8433e42818d9e0a0435d42f581aa1ae43629488854b1bc4376921f0d720a062088110847b068411a809d033e08f400a42578b5a107211ec14700e601c40368601047a16e42ee82570cee473ca37852908be519c41885990b4637b212bc06d0c0208f40a3867900da08f41ea80bf00da00941b682a506ca05b4a338806847b31dc2148c6a834308d404e8147033e0054215843104ae068422e905f047a1804823423d80e2117481d8ced00c6033c0d582b70d46117c22b867920c2417416c9321037e3fc20d0c257033e10c42158015007a08d404e814700e20684820903b1d16521406390290c023d0c81b41a184ae067c218842b002a) (ReplayFast.packedGroup 6 0x172443a47c5866a1f12721c5cf1c7f0cdc3304e3b8c82170c92f4dfd8c7237f271cc21f1c630bac1824e2f88e6127a715c3632575389e26884db18550fae01a802307d538961b381670a12388e30f86789c3f4e3c33844a586c60bdc1c3835a87d70fac1ee84a49c3b136c70bc0f71b1938261758e089c2707949144e0f89b63632706c5c31e3d36364a48d8c9c1747b43294e09842e0c12703c5550b96163a701c48902d61422700c627103d37f62e1865498df03dc6374df9873237de32686809beb234c2504df3a71a128a6f7c47326d537b617b93b4900320043404deb8be21ea26f4c47508e630926f3c6650a9a17c48ce857c9bcb0baca364de38a424d6c30d867c9bc3188c33e4ddda696200a6edd1cd1061375e399830705d62bda538c5c714e1372e8f686589b9315048d786529b8b149420193669b870da495d4dbd89be135c6174dbb86e631826dcc5250c6a4d6a6dbc63b117936d631f91849b671e449ba4db182aa4ce26d7c4db1b3e19626d6c0f1060d00a601484509b570b5c1d64da9a4ea195a6d3c4d5180136962f8932a9b4707b40624da18c6646326cfc5290fbe1f9c3bf87a726c5361e33285510c721f4c6c34d9d8f061ed26ccc3350655365e26d84d1185d3656175927110c1364e1968d9183a603940b74d8f842e16426c6c65711ab1f7c392877f11a9362ea3686589b131c9c4304d878fbe19526c2c7df0cb1360e3d487990fbe46ec71786549b0317342aa86470b6935fe26a84df178935f665387de8e970eb43a586549aab11cc6aa4d7b8be22ee26bcc023045d35de30d86789aa711cc6a94d75a672474c92b4d738ba2163a6b7c7c30f7e178a6b6c2050b2135ae07b88309acf13442678bee9ab70fcc8d64d578f4e151a11ac4cd01ee079411a88308183030401b4d5581ee354e31d936e9a4713642668bda9a1f1cb41834cef9b0a45e2662c78518df1cb44304c61a6b245e24a9c405044e16424a6d1bb060d24f68dd88609273019c910492f89b2136c5fa492d81ee128c805830a922f30042698bca922b173c301490d84160b3c13c49078c8a1a0247ec4d909b613345ee48f78676463c0a848ed839607d246fc0250189235624f88d38c2e0c1a466d25d0cb1231619d8d2c917b135499a489988d24a92447c1db02411fde33487f68227170c08942b981a20ae20d0c0c90341222e16192f68bbb18ec2ee488981ae24ba43ccf5f1edd21d62f88f1c90d31484496441b88da106a0d1c1d10345218e16693ea90af036c93e485180864c42422c3672709096615f82588fe703443f947f188ca1fc23f6c2c10fd91f8e01d87e2846f075c11b483f8086237a41cc5f127c520c628b93a2905707440fa46bf80ce1afa3e7c0c70f9d207e1b191a681db075c07643ef85a20fba353c1d70d4d1b1e16786c6900f168c0034803810e022499c48018c4e0d623ebc21f05251f1617b832a8edb0e3c9d4471d86e24ea2384c2cb049d1c16018801f045d0ef61de81f48ddb080c1264007a60e001a360c1ff22491ac602e81088bbb134423984c888232f2c07b89be870300ec1c040ed81da4c3a11dc1f9058608ea116c2050459103e2408508881b075c9cf43d78a2a47ba1dac561006d0ebe10587088703031c9214375a5f20e8a190c5630896179a189c953043e259217ac03d019e01da177c2ef174213445df42ef899a13545d442d984d20aa2153c2cb0495067e14c819580b602a2089c6390a963dfc32a409d813a23dc26a88ec813b136c268890c81330bac8c240638a96170c32a87df0f5e1f4c335857a802b168ca0f400b80e201bc00a819f0016018c04c842f007a10ac2188fa91fa23f8c22e86011ce63ee40638fe50b4652147cf89170e0a508204cc06f00da367c42b84b70329018e037806d001602740cf809900c6044c0a38d8c822710ac16c806f028e116c7c540638132002c0cf8015022600f42158431054e0bbc33c82a700de01c4031852128de116c22a8fa51fa639bc7c08fcf0c020214232871d1f690bbe22f82d988560a9c33c4113802a002c037806d0226354c0c08043010a01c46c88c5b0132067c0608063004e237c35792350ea20b6422d852108aa3664a378d9d079610a46c58465088a368c06b81b7246605642ea860110060cf413c42d980da01bc62d8678853f14a40d9411380160264036806f18b6492a04cc00b013a067c00a807100de01b4031814702260fb4215804b085236446c6829f1b4618046ca8da501a20adc23685a301320b6422b8d8b1b3a06dc360409980da01bc0388d910c02365415b8d8d01a20a7c33b80631aa6118c0c092330132362c1eb876d0a0a3682089c09d028e01bc036800b033e0054060807100c6009c0898d911b1a0a7c6cc845d08a6354c6ce8043030211941e988df0d5e48d43a88443088a139c2ea876d1b16035c0db923302b20af419e82791b250ae60c08d74822710c401e806f00e2051c15c845d05de3e1c7c88e670c0252140638f891f0a0a2415b811285df01bc22e8431007a01cc03880cd05de39d47d588df0d66492494481ab1f4233147dd42ef88ba1804a4282ef019a00f4038806f00ee1a8c35287752476237c7358f551ced0bbe01e807100de39a47c9882b1f2d0ae60378147018201c47c58fa51fa603343008fb51faa0adc0d585a30d461aac3ba8721246e)) (q (ReplayFast.packedGroup 6 0x2d043d6cf8f02ce3f8204cc4730a9a17c433282eb0c861eb404c4839982a305c5608bff2066153410f863b230217245e442ef85de477441c866b0bea17c40138aed159e3f8426d863b08e62a3c32b82eb0fbe1c943e985711c6120e617785171072136c0138fdf043e40c49ef8fff1fc22a1241cc2ef0a2e47740138fb30f3246ec3d888bd099a30dc568821f1072126418548bd8a2e47747d983670f3246ec7f08adb117a3b242a685731f0522f628b8fb30f3246ec3ec878315b611d424f80f1117a38c4823821f15a122f67d98b31152214b40aa85291f2620a23d2c5171b650bbe8ee82ef0f4a40cc0138fe1117a1444781904317fa087c31e84d51ce1009e8c48621004d40ce2fa85f1158d22f6819821f158e2af45418665117940ce7ef84d518062c643328e1e804f059c01347a586ce30145648c210bea199410f8ba91f1e1e9459282d723fe40ca5d4c15502ce411460747a59f1e2c943d28e3106e21ca41ae871904a60a42177cba9173e2a7c5d382ef0c76087c2fa8f090b862e9447c83991ce22bfa784c6531d2f45fc7844b478f0e1f72548cb4715222cc474b8b38a0c7191c2e78660a0c3402c250505d8c860bac3bd5059843e0baca3247ad8a9a199423986990f5a1c8c41c849b0611415e29d8906a09f411c3cc504b8a46412a826c5111eb9412e1b392baa08f0bac32187c29c87191c721458187da1602822c511050d410e28b8f06a083145c781503f8206138c2574ee98cca3ba281dc5170a22302281bc5170a222f1a81ac4d907e608f2819ce31115e3c22818c6670cca2b62816c21f28be3c227e1c6670cca310a74bd17b0f2a3b3a013c3671f863d1c1af835b004e0b4474b4d9d8942367475c502b8a564d34483428d89b20a32814c3e70849408e2c6806104513b3e3328ecea04318ec996501fa4161d8280cd1c909e90d2e295834aa02f0c741ac5015806200d42454fa7828e4d1a746c38d1f4d39a632b8e8d0fd203c43a78e6903594046295853ea0130bac8e8500783f61a3438692669fff18ec9a74ff78a561a027f0c3671fc13fc6313867e9fd314ac79e4fe782aa06a27f2d1b10cad1f2623a87c88f8b3fe41d7864d0f893f867c7815f1fc13f8e333866518793f8629d8df89fbf3ec439683050c22182c99a4fdb94a6171c51d4fd787fa16427eac6670cca30327e9c5290046028c2028fae9fa32d0426c8b169f9f0bac31e83149f9b145c2898c3e9f7f3efc5d04fcb987e11d460b4fbf89be2e527decb1d09ba2c3a6bfc04f029523f67df88fd1afe3ef27e3c2ff06b10856013821504d603127dfcfc71cee3efa7e4c511181d3f1e5ff8c1709ae2f227e1c08f005a3d1a7e0c5111b653efe5f784cf18613ef660284d317a136ce8bd852d1b653eee1ad835d01220bfa7dcc08f01220d7217fc2fd05fe00da7dbc55b04293ed6161920c9f4f0d6c313933c9c0338047d34fb38cce19946224fb18fd24d127d7c45108c53eb616482729f5711dc5944fa98c7618f45944fa7871a1a027b8c5271ee13e962968db322e13dfe3328f7e91a7234c27a4fa1899612d26d6c4710c2e36b27cfc63b09ae4cd23e2c3870f893e768cc85ba9f3718cc8c448bd8c7a22f26d6cdad09653e5e10482289f2b055427c4f7189c63dc27c9c1e103593e3e17b839906b53e2e17b839906b13b263338ec89f131ea43a483ac9f0f145c2888c0c9f0b044c5754f839c622d1a7c0c4c70f121e4a7bfc63b266925364a686050c223a327bcd1810fbe1854a354f778c16517a7b9c057015135f66be86589ee3040c25a4f6f81e2138c9c44f6d89aa137c5ed4f698bea3d727b3c9ed0bea25fa7b2c21f15ad3d8e10f89fc9ec3192427191e69ebf0b2c3014adb95b638e459c4f5d843e387a2b0c64f0ac218ba7aac21f14093d4e7a98c3f0a2a27a27a9c5110a32278a7a5c63523113cee31486251e753d1e1af835b05a209ca7a2cb3b0a222cd27a1c6350a4a3dea4d5c9ab0a2226b279fc525020612ca79dc2470b7d1d2e0f2874a9e6f18ac1ac4f35a2fe194a799c64d0c5d253699a87990c162532798c5550b961632794c3430b713c7e26b8aca9d133a2441c497b8be217cc4bd4aa78be22a9a78ec0f1099612ba78cc51f09023c5e0308f0b80ba12ca6b6cd6d04e53c1e58d851116393c0e55f851115813c0623b8abc9397087c52849c99392144428a89ca9393301c28c89c88d371a6c32a4eff85ee0d8277ec5f127ca3ae277dc2d71cd13bde23b8c049de717d43d44eef8c4e0d82146c3f31d720a343da4edd88e630a274ec21f13e900a674e80289d33146c76e40298052024c74c86829dd3467475c4d6d8ab635b2772c5130a2e30f2771c4d907e6127276ec5130a2e277a76dc06108113b3e2f987d89d9718e499a4ec988ea3ff2763c2eb0fa64da275ec21f1bcd2a9e2f98aa69d6f0fac2284eb5a85e128a759c169073a1424758c6250d013abe28b898c9b2b152c3208d949d3b148474e4eab85d6190434c4e9d8d0619f4312861b26a6142274cc39b1d2f0e740624e8f8b26163c20293709d170dc48f54da79b4e3042744c8af0615331666288309d0b0cdc9d04e7789a213745ea4e758c9238fa739c21f1bcb37948bc4e7185d651b432b4e6f8cae1f7c3d787251072126c1854e6d95da38ac5554e6b85c64cca734c1e10759399e316836090eb) (ReplayFast.packedGroup 6 0x430e2ae9348a163189c312816726e60d9c9984fa78a46059c1b38fa6a15f0dcc8424d579aae1f9a856c36706b540c623681f9206142a62939356a14f1cd4842509d82ae45ea84cd35b004d422607b8860a10b0bb41a3507d8a464aea251c51b094541d610b8d7ca0e319a4837c2ed0d3141ae392866905da1a643d4850f1b591a7634e8652862b0bcc1b98314a0cb0b94301505986ca4cfa402c8050b210ae602182b8a09f1444a00503f814e30c22f0c5f10bc12ff62918bfc9d33149c81f49c99d32272275cc5f11d710b661b282d890a30324428504d8a3e4e6a3fec2c70ff9411603494768d27019c3495043836e47824a7c067129d40c62d1917d0029408e0dc8ecea043021c9fa42df85be031280cc41522511f1679e88f90b961f127ffc0f70e653f9e8de87329fc74d6432a4fe187260e440624fd583ca14642a04fd180b6017c0d44fcb8bd21b1c2df4e3d811a024c2314e33811e024c2864e2990f238a47198e3c9f7f189431380ee9f6715641ff858c9d93144c76440c1817a0302622c6db0d49128623a84a096132c246224fb186e61c9a7d5c55b044a163a17dc2fb0e613e9601b81631f753e4e15782b105c209e2148c25505213e1e13e83a89f0707847f34f7f8a223e927bbc3ff090612ca7aec4011e613d3692b8f0984fa4b2a766c08f01220d7a478d0e111e241d21eec09307b93b060ee835a9d4b3a948728ecd05064222752cea504fa0a247604ea59d4a09fc83e4f01817a0b9a77bc2c90bd13b9612a83449dc33f6c73bc4db1ced3b7606182e684ef081413b4e6d8c56081c8114b6980624c7a1eec3dd006d1d0e3a18b5b09ba2da23a1c4db1cd917f62fe87450e853b3e06a81109d8f0b941584ebd9f562cca74bc2d104f12c267de84df16111c9e39383048337066c33c4e33885238ca56ccad91dba303a0b0c1610a112c265848b0f09b62c5a744ca4914ae13645374e718c9e39a43174e6f807a01e244cc5df113139b626f8b549cd30be47344ac995762b8c26c8ac89cd30bec01b484d8016213271bc0691c6d06b60b081ed035936ce0d981b103da1cc26cbc11d029936161768d8a865718b41954c459fa22c92621cfbf09ba136c5cc4c3781d20cca618c52908c5309e291850687170bb41758af487130e241c54c079b2e2f3c26b8c02980b3d341824717843e078c38b82908bc7094c2f14bfd82ce14321c0c2890701178e22085e28bc315342f042878a9a19941434ba98fd623e2596c39911f12c9e770909c95db40643f74ae586ce0e740af835a95b711d47804ad988ea3bda567c39b0cfd251e61584d717d11f2617587c927bd25162898b328f93132c25780f123a1157e7bb857c876b157c1da42878c7a0a1a2edc3fb0965079e2fa81e68b03125c2be43d18a2e2932177c4d509b62af20f3c21f0f32078e3d891bb06160c1407886150b0212ca013cf4b004d03e62f88f0881eb135481040998bea17c4576402781323e6c07a8add15b2304462485f30cca009c61c85131ffe30aa07ac0f5071a462430d867e81eb2b6404c8f9b14a2145c26d80f515ce009c56a847501f2078c7f08a8a83c719948bc88bd0fbe15442ed879115ca3fa427940f995ce19947ff8acc81eb2b647cd809914a20d9c56d80271f862b3c4a28947188603d41778b4481eb11d426d85171b1a03d407c863d22f20bac9ef88bd0fbe1fa4392877f0f221d3c2948e31047a0a2c10c83d1075a0ea4734868d03ce078c1bc81550ec614bc3e44acf9f86136c28b85f3164e0e643268f8f02aa3ffc99a8609159e3092593c5170be6136c9ef8a1295b7145c5e186650be63ffc5d64ad981323e6c8ee8a74959f3b3c3ca8ff709e92a4626d85171fbe1ea476485771b0920e610f8fde8fd73cf43e2d2dd0c051eb68e487c88ad71d4435744978f661faa24ace970cb10a1e175869906fa15ac3ee83050aee194a04cc49506ce02647468167050e3f8c3e283a5092e3ea43d68c2f1652308c2f8854d05d6144c92847ad81321f1414383a506ce3a340b38495092e3f8c26884730f5a2cfc59985f10a263ffa3d6cfe3117a15345708ee50bea4f7a24bcfe323ba313c6188fcb1f9a2d0424b854d209d12561b380991d1a059c1438fe30f8a477460a8c1715822ffc6038b1d0a9a3ea423b9058850f02643e283671d1a059c1c684950a2e0a1c26d87ad10722b3c5978c270bea199c9ef48398cca17c42a6883908ea22f45428ebd0b8623e459648bd8c7a3b1a41cd3df164d1eb626d851706ce3a340b381550c764cb43d685f50be22b623d6cf7f15b22cdc10f82eb060a1cb47d84287892a145c04c87c506ce3a340b38155074a47747d98497050e2b447ae8b30850f145c2398286892f17d42f885291cd90a1e7d984970a9a0a1c62244978f321f64823879522f62ce224ac0990f8a0d9c746816702aa0e3481984951faa40cc3d6863b09aa125c7c393348f5b2af458c904d17f9125e2a6863b09aa125c10f93351e1214442e188f91815125e55f8a8308ee45ec8238792892b0d9c74681671faa47745d48c0485df0d9c3d6409985de47741b3883901321eb424b86650be2125445e449795c230bc59f821f09a2379224ac66d1f52153424a821f15962a2426884731d8d12567378495092e3a2245ec7991ffe46ec5658e39165102668ee8367189e2b8c618821f0132))) (q (q (ReplayFast.packedGroup 6 0x34a4693843123f231a221ccba90c3a186c31882e105ca10e419d8d2723c246440109290887334dc5d486330c3a18c421c829925f217a468d8d41068634ec2ef8a730b9229ea21ccf21175210e420f8c6a88730c345d4841f0686322c69d86d11a6e10e4170880b0fb62ea497781d526064c0420f91b519b91b4669b82e1175209ec368841f1a811b4601d80c700ca202c3ed81b508d21b44163841f1a6534de7908ba90c3a19d417082e504f634fc63b930f23c24be403284530042007401c80611926353c6a585e70fb60abc063846904f206d43688397058e34da5d4c2e504f62ea403a8065086a10dc6a6930f061a4c4c09a8141028e4bf46578cf301aa1afc98a85a919260a641518d211a0e115c04481fb21ca352a989cba9086e34c2988c46f0fe92ea630e861b0c4219d41728ba918ee4c3c913804f1e4216d41578d472826109c6a6814902660cba5d4c63105ca10a45d4833b1a523c846344ba9886610a430e861b0c4219d45d48c6d1a860524913804f026616d41979413055d2ea640580731752108a987c631067634c2983c0350046509a981c3d919914c0621c86310c6a09ec981930125f2139469e53038d9e48ec3e7530187b2324297ecc5b086e333297cc05b23c14bde16093caa5cf46840ea8358a5a7075c27f81709cdb39b4115528f9512087c59d51b38a2e14644ae40eb81d605b20acc0db0d661abc35a921f246a1bcc8da928f02b10d2ea0191b306965152439c01d005a4b4a405c5c125ce202c96688729017202c2e3884ea59b155432592cd0b694b9e405886d0b92213a972c47309a2127a8cec0f72339471e8bc91c722e54b6628888e6a5af14942008e3ca5ab023404892d8a5a708a470352d18a5624ea966c41f1e61202e405802f23314b26017802b0915476628b8e3d07da4762962c08d005600740478109027206ba960c3631d994a4612485b69c27024c048941c9abf189c31585b49abb1464709480b9abe21f494892c52582202c046808f0b823cbc0a3884f08623572960d2c1258b17040a08f2ea583023404785c10352051c7974ff3817650b429d468b88ca1a2a27ac47709e93e2628c866903ca3e22789c0c72835373e05e80bb074623e26afd2b710fa1914046808f0b82197c3308141028e06a4a34880a9abb3fcc7894d599aba373c6ac827d1abd373e13f82831b9d4af605e80bb012e0e8a95cce4b0aee395a95bc01d231d4abe048808f25570e6477f479ba3a61e6a954c093012217b2952c17b03d54a6e048808f1b9937c6048808f06ca0d726e6c36306b935766ae8dcd051237c2948c5c111c94a361b59076a513149420088049a1f3ae477e87b70c16343a943c033090e445e98d91170a0d49fe5d08519134d3cd679a8eb8a4fb146428b89cc932f49f428a8513132d49f64cd851b16cd26764ce8b7b0a32266a4cec5150a2226724d5c9ab0a3214545d9527986ca49e41328fc6a4f300dc0b58fbaa4eb024404992d4a4e7156c112937ca4df0bc40798306a4c314643d4525585321a1a8bfd17f0afd49463d7946b0c2a15fa921c505232d32f63008cbc840307e4100830499f3180467c423f83f208fa91ec6310c6a23f291bd45b0d4948ce31e92251c613d8e7b18a6893971854182478d8f1a18d44fc478d8c6618d44e5475f8ebe1e32917c635149d48b695490d4a45749746fe52298bea4602910d23b107d482e5e480f7137947be0e28ecea3db18742f451eb97a203dc4e24ee98be23ba28f3c63d1fc5246e4f480f7182d02763188635018a027448d51e18c6618d491651df81ee256a8e9c7710885432e02590caa3a338cc29d51bf85da09541a451bd8ba246ce8a98602a35f1c243014e0183a2072c70051a7871a472a8cec51b23a1465631a836d23bd0fa61f4850108a1461607887330996372a206d31b081a141a8c0c21f1ef1458e2e78ba8a2bf149420084ac9d83075c760515b8c9616da8acc5210a0d455e31a851f0cf1454ea2a92dd2395454631d852d2365453e02f84aca29b46ac23991bea29709a41ae83590c5603ac11b85ec9d2315742f446fba2961bec748514b83023a428a3c2c304810cae312832a900f11b440346a1a2e60dcc350513f9fc21a02899c525096944c628d87a89e273c4c72c4f21a332008c8c74f139e4205ec7894e919d2205e47404fed884e12644db46fb82fe3fb2029c0531f2d1ade37d86b6a24f00fc03c512581b6044237ec2110df9447e01d8078a2330bcc1a3511783ae05b273ec089010e39f288ac20b059e0922889d3270832444600880170ff10c6603380690631443e226931a9ef33de42afc6070abd3de67bc8654a21b03dc28d8d8ca21714b49c5510980c208c2123c247045120a628c8828a20f1cb492b50f5843a495a879c369250d0f7603083dca1e313bc80250ef8b46166c89650ed84da098401350e98396023c06250e5879a0134348407b80ca01ea871d1f704994386048808d055620f286fc03d01ae05e4066815b188a01e286dc1c709723b3a86cc46b285501b6036924c87c70f8c8d293c50aba109286bc091059e031286ac46507a6105a13ac0d7036e056a109c27504e2084c2f350cf807a49521d8c3b10cf143360e392b6a1970f2c213849907e9432641f93130d7d431e2ab85e8a14f429c3a4440f8a3e103a862c733201620c27fbc3711fed) (ReplayFast.packedGroup 6 0x9ec1d18cb304b21c34924807919c210b21d1c1bb02320b94318819d06760c3401f8d111a7a0452093c30d024e0c8c64d8ca1194a327c06682bf24190cb605982e50c62067419d807501e205346cb806f0a1104e60fd830d236a1b3c36a9239241209641d140b3833a18c4172812d028e04e419d830d00360a6408c827b016632ac6508c971a2207ec1968177031e32648da88570daa0d0490483a3994a0c748db8c9e865b0ef447681b5039e326408a8ca5052b1b3c91c82588167067431882e5025a051c19d830d00360a6408c827b247a347c66481fb01aa02cc08786cf2472029c1de88ed039e337c12c8d3483db1b2c37c419d8c6a037c00d8295033a0a6404681190c420b84172827b1a3207ec651832d02ee063c0f691a119b248f406b8d2d025e0e8c69282590dbe4b821d1c61b0c420e8c94f832e865b18d406f801b052a067465182a38c0210b4151419d833a10e214acce9019a046400d82991a3207ec01f827b00ee1a9437b8223052a117469342958aee1804698409d9a2e01f202fccd71976339c066921a8037345c33a8119042e0abc06f863505c20b9413d829500360274084805f1e260cb2276c46f0d710cb63198c8b0c025044649409d807e19cc33a863102ee06bc3f18c830c02033403c86a30d9a027464481bb190e0cec0a08127061a324463f8d110229027664a8c930122187430d81d506aa1f6c1ba85b5191a13b42cc886e8037024409d813902460cb40e7801b02ee1f8c6488d110139006e31a8109003624da196c61b0c420cb488a8cbf190e349468580c706223ed214acd170cea046410b82af00ca037c30d82e504f60a5463d80c70fc6447c65881770d461d9c64d882b0cf91d9e0bb808502f632649f78ca503760b1c35c932108de32a411b8cac852b345c33a8119042e0abc339827b052a1d9c0d982a28ecf0b94318833b0c02024430e861b0cea0b840a387670fb616d469d8c63247a35323b3c6010c3a186c31086750396073ca188ba9121a34ec69b85e6852b321c3f181770545046668b81190ece0a5444c861d0c02324c31994230c360b8463587db0b6a50246314c6b8c36073c33f489984f63c4a3b3c11904f632140638d17283510e602b8108854718d421c411998d60a8c14c8cf7052a187417082d719f2046421685e91a120b0444c8d0108da1d9a44cc2a3053233dc04686730c4219d430f889898d70a8c14c8cf7011a0a54339861d0c4219d430f82e105ae02b40578cf9085a17a4684845d0ece226603987db08ae4c5c43181cb25ce340c2838d0519fa4994669476799fe34246838d0107964ec42cc92990ecd0a5617082e5052a03340638ce324c6320a369c05f02110a5608c86010c3a186c14a85950b6a19cc3199199068600d4011822f19fe1b4c14c84628da7342433a82af19ee0b0422b8d03079a226214ac601085a0b8414a94090496341c6848035084a34042cc8a44852b0464300842d05c20b943699263052a4c1c2128c631a7e4c3c6a78d151a42351c18683cb08da1fb42d1917c98c731ac52246d39a0e342467a859b14891426319867526ba4a84046942482331804216827b08ba350414a941b1909037e319863105ca0b5c069870518c6046406f80e10a120cec09c830d0da632dc6698ce3037e46d406685a90d5233e42168d07223e5034642845d19fd1b4e019801f0c6618d42048c63007e0b94318850906760c3408c813901c2037c31987050da6333c64e46d3819a18043694ccf85ca18c4284833b061a046407080df18c6333c66e4ce185ae32f2667c6332822333a66ec2e50c62142419d830d0232050407080df18c6337c68b8cc9242e449a667c435224e1a8c3668601199a46d46704c9d99ba486c66146d38c66338c679941119d91426012802b26ba046406f8cbf01c23364319870519f6318c012802b006219cc30f82e1193a07744318d2f0a1233a40668d291a4e333c36986a303f21b3468591b5061a460a694c033003e3c9a369cc63004a00ac17080310232037c319870519f6038466c8c9d10c633a40668cbf010e00fc03280d30066333c35186a90d9a1a143698835079a05ec6948d2b190e10948d282991d21333e68b91268da706fc2d486d30de60444978815a993b32fc30d8621065a34941248d0b03f2222a08ccc6300ea18cc38280d30c4218c430f82e51a7206d408c80ef0396052c19d830d199e327465b8ce3007a043c6a1c0cd1a7b16a430086a9085a01e2667c2e1006234e4310861f023203bc0ea861b05ca18c463180750396052c19d83330496165418681d701a600fc300842d199e1a8c03e4ccf836a1b343b7810f199e33043fe8cca9a730094015935c9a2f180421640b3861a02cc05581c5241a34d418e8d12918b18c44624c63803e463c6314d118c6234446b3922e9a2318c431a84cd09aa295a635cc6b0b3616746a44c6b9a2e16646884c63803e18042168c770c661c1463180330c6a1024a078c6a9a6f0d0c2da4d338c620cec6344ba98c361884368c11d066510e68ef8a3a885b0b945d484390da2187430d86210cea16d46998d3f1a7210b42188d3d18d6052402781331a760cba699c43923f218c431a84e51a6e34ca6a0c6330cea18d415793071db534eea099409055d34de318863511fa350c2188c709a6731dc6a3842f1a991b46318833b261e)) (q (ReplayFast.packedGroup 6 0xc7406181d70dee082ca0994330aba398c03685b48def075c7238e551c9e0d841a08a1e8663030c198824880db11b418680171c9201b472a86f701a21f8a2d7c46d08d21fe472c41df861a030c12491150406393c72580890582077c37c83311aa1077e18691151c9e0b0404480c30492080c7258021049e463c6a881df0fea398423685af1cb11f8e3008e508def06d4163846d0dee130c72f81d71c8e4efc04386928def253c49c808900230044727841d0b2a504a35ec1df1cc2354406680c30406505c9fe8e590b2a398c23685672772395a0efce631aa203340ef8e4703ae1a0a0efc7e3036a354404381df1cb21664236928a83bf0784085815503be021c3f18d5118f61af401a820f0406082c72584250b661fd48fb84690dee396a35ec7e31aa21af444cc4690ff30d0c72d46bd81b6021c0da80c30d791f8e0618d51015a0b0416382bb1c9e3954728820b03b207547228e470e02392c01f921b0ecf0c341244701a3fa0e5c9f446fb80ca0b142cd86b98ff21ae40028c72832701cc40580c527920b4c1668e4f1c9a394404481ff0486033c0c994388df3073c0ee8e492622397a37bc5e907d1095e11f8d50822b0764090406d85a6005c72481b9256e47e48c7806d1cae008472f83cb0496130c2ca8257022916ee21b842507b6395a121c59b1cc5004e2ca82cf1c9e0b2c7288e6300ce0acc94c93fe801f07140338311001e1d8c92287010026090a007c00d001e51422b6c243242647c2284c2ab04fa27da262c2b504fa0b6a21cce5b272e3962216c6011cc10afe04482bf0ec5106e0968e5287cf0f9c8cc441988da398a1efc3df276d0f660e28e53064639121dec2bb1cc50e8e0978e5c867f048472243318042463a14cd42b05310cbe1918e52865b177c9d987130e8a4bda18fc31d1ca50a8e1a18e58853f46d47234299a3f2395a14ac0891ea1005e0a18e52802b168c23692310e02106400b801484b3397411fc1491ca506762298e56832702ac2cd8f490e0e1d140ce85df0326396a0cec59b056e17e20c9c1b500e6166c9e48e4f03fe3d248d1877504fa1a8c72584531cae4c349138d5082c301fc6a8413da422391209cc367053d049e729811d826204d46a8842f1cb9037e0988e5281bb168c1e5846d0839017e332805e81671bec786406f8a46058202fc6670cd22dfa00dc01b00be02cc62f80dd028e01ba06ec01b18d202ce02f80b30286052491e8cf08167017c674923d028a34b202fc01b05ca017c1868d33013a0b9402f830d0c620cec0f086730cea328c05981b3054502ce172805f061a006c059405f87b2017c00d806fa47a31c202fc05f0c3a186c33a86011e4216d40278d3a80bf006c02f8c6500de48f4689406f8292342a02fc05f01ba01bc172801b1a66047428440dd80be04cc098923d1a59017e13d805f01ba037c0938149197e4c5409f81491945049e0a48c8681bf037402f82e504f648f406f4119837212ec08a40df8c36188446280df027a0cba06ec0dd00be006c30d862105ca09ec6998c5b18da315c19781b9262a31640a08c710976045436b87690c0210b420d8c7881bb017c00d86730c36188433a86310c6a0b9413d80dd06760ccc08c8c5b18ae4c5462c92c5028231c4039861d0c36180496e8c770b6e31e463a859b097214f461641198c36187430085b7231e008c21240df9922332498a8caa81bb006c30d862105ca09ec1978d33190e32fc98a8ca3013b01448c7405f8036186c31082e500be027419780b3809e34ca04ec6210532023400d861b0c620b84172833b06661f6c0ea804f18b6319c1988c5c80bf1804216801b009e186c30e85bb18c631da00dc601013a03340ce82e50c620cec02f831f063a0c3400d8299023200fc06f827b085a449c35186a50d9a1dd437b80b3047e16540fc91b7044634842ce85771a3a464468d40b38c6a32e435f91b5193e33540c98438813b067417286310676017c18e80b3061a006c14c8119007e339c67291b70eea1a8c04e405f81660b94318819d06760c3408c803f00be04d40a080dd19d6326c65a81c501aa043c2d486a9013903760ce805f026a0b5c06e8cbd024e067431882e500be04d406e8cc1057e06ec066811903f60224310861b06760ccc038801b007e09ec2168ccd224e1a8c352807b249e1bdc12c82230a1232cc2bb81d71986332c22c8467198d03760668119024e07ec310861b05ca18c40ce833b00be04d4199807102820c3401f827b03720a546298ca502720afc64c8601085a32bc89386a30d4a493c36686f724ce043c08a82230a120cfc06e87330ada075c3918cad098a1a6214ac0cd02320b94318819d06760c3401f8d3d0d7d049e1728631033a0cec02f8135028202cc186801b0532046401f8cbb1942339c6a186be80bf02cc1728631033a0cec186801b0532046401f807501be18d41968127029a10e40c9805f003601d431882e5033a02cc08c829906760cb4093814d0c6a037c21c8193061a09ec0fd8295019a0e8a14acceb196a0a5466843a3803601d431882e5033a02cc08c829906760cb4093814d0c6a037c21c8193061a00fc1d18cc12436336a1d1c11903f6006c03a863105ca0674059814d0c6a037c21c819306760c3413d83a31992337c14ac29523690e8e08c81fb003601d4059814d0c6a037c21c8193007e) (q (ReplayFast.packedGroup 6 0x5c7238025005601fc0dc81c51c92395498b919707220594476407f80fe037c731407f801a391400a8e5909763974033811f0ec61b0c924874500fe04762ff8e6280ff105403f825681bf005472c80b71c9a168c0088e5f002e391c0198089011621c47278e5b0a0a11442f2843e816f004472f8131059e393c7318089023e0b2c728818b001a391403382d31caa07143618779016a000429d40b5802e391c00a8e5909ce14143f88e5a8027067472d4011816a393400882d30261004672a80151cb2034c0068e450026433436b8769243e02d472681c70986019c08f80b7248a0afc00840b7831639441658130802702d472680b71ca2062c186800d1c8a071c018824d0026092205ac0b51ca2005472c8e630b4604c400a8e59001a391406982c9059a393c72a831101be433205ac18b001a39140e380151cb2130c08f80b50173168c73140b5a64e444420e40179cc6005c726800d1c8a06fc00a8e59023e168c2368131017239440c580b50622047472a40b98262005472c80171c9a003472281bf01a6000416482cd1c9e39540ff8341062202e43f68e5f0dfe1b6c97d815c816b00540da8e58802f00c405a801703160a9c7284017816a049c01880170325049e00a84191cb102d601880b505a60c7c12440b5824e398405a818b0fc502d62ca8e55024e39842d580b5002a396473181b588da064e0068e45010e06fc069811f0d2502d600a8e591cc611b40068e45037e021c033811f01a600cc18680b71ca2062c88a86bb24b2393c36d879d0682057427385e908a202d2093c00d002a05542e08fbf1abe16d431480ee823b0b341688e511c9e062c14a40e9801a3914012802b00024b7472a929f0622393206fd2130d8102de16580310ecd02d672d85df0bf5005e186824c802b00cc8cc400d9cc604c40068e5105920b2c7278e4d002a1bfc00b85951e91005e00a8131001a39441658e4d00d203947238017010e047c10586bb01be394c6a880cd016d00560728e470262003472882cd1caa0b247278341059639340ff8017023e034c01992390db609740ae85d50bbe139c2288e5a801b03a4073803318f6003472680151cb206d42124015801a39340c580df1aa211b472980e51c8e005c043811f00620c8c1268595023a1a3a006c033002a11b400640158316005c03480e51c8e021c08f87630066466472c81270029005e09880e51c8e03a4073811f006602ac05a81b70382392472a801705a6398c6a88e4d03263964403842f0745064e0008c7b03261084730420b88da11a421c41b58b6216cc3174131804a00ac00080c4825b50c41d78360823f000401582b311bd044633e86230bcd02fe17c8f3b0ac102e616284c30b4615b205bc12d1c9101b60668078807f09647908e590002489c725803f1ca247e495b8e57253e0f2c2138e4d2062398a01fd1f91e42396472b83cb084e394c1de80171c9203440988e45037212ec20c894f082d001690486c08003000473080051aa247e48c792271cae4ae40118593148610a4006d1991cb100060028d51002e39240008e4d0c02394415b80d10002393405c8e5f017e00fc043800d1c8e074c0ea8e451caa01b418880b6817302e40ed8e448173075c72381dd1caa000472683110e1e02de9098e55000239340028d51244e08ec725403f800a35440008e4d00d206d405c85a901be391401f8e5f03ba075c72a870f1c8d00fe0028d51002e39240008e4d00da4efc0ea8e55007e4112036c0051aa206d4088803f89720962002c0011c9a01a40da80051cc200fc72a81cf03aa07747248e471cbe0334043806d1cb202fc300841f1ca2395c15b8041243101b601f8e5503aa391c04381dd1cbe076472280051cc2000472681b508d6130c71b87e2807f001473087e3007e39140e68e49019a074c723808703b6397c0008e4d058601a40da87f31cc613b438d403f800239340028e61036a3c4406787e2800b000472680b7019a39240e681cb039e39147238e55062200fc44586d50b52001490486a900da16548a340b7816e000472681b5041639642ce843122260b0c72a811f241e01fa105c3431cb6022c0008e4d016e06d437d8e6283bf4a0409ec41f1cad02de73180af016e000472681b508de397c0ed81dd027a39520c5c0d1019e392400b8d50823f06d40ec81d503ba39149df83b31cbd046615d82dc80db01f421b84311cae464472c403f839a072c14f8e448003000401f8d51065e0cc201fc03f0002073472480cd00ca076c72f81d91caa06d403b924900da445472782bf017f11bc731406d865e000201fc001018602fc05d8c7b007e01047258e570406092c124864f064e047c1ef400180da3914000811880db08fc03641199c92073c72a81d11cbe072c72380c30232092c1248595061a398c8da86d50f3a1ff208cce49039e39540e58e47018602fc05d8c7d041a080c1058e4b1c9e0d841a08da303e228844ab8a190a32062c37586e90ce21d3414289f31b560aaa000ce631aa203340da85af03be04640008003007e1a4c72582bb05821af472887011c9d04660ef80cd036a046403b800d2815046603281b5019a077c90d92191c8e0b1c0ea8e5480db0cc400b8c7b029e0c6c19283e7002e053c72e8e4506620c347248e590976046436b876900da397c235829880db396419883250636) (ReplayFast.packedGroup 6 0x1b9a2f2cb6b2112267a2ddd00b061116e65b58b83133e0f7c5c744c78c7611dc2968653168e131a2dbc0fd020a00da1d7c1b7075d16d60db90de8b67145c77145b18b964b322d7c449250d16ae1b2914a852317cc148441b883623e220cc0c30831169628d9354830f14640c3456d88ca51c21a3c61d068d158629285da8a6b15748ad4509818e447a276c4b721b109d60bc8274831b147c9af4161831a0582270c0851cf905d60e9817485fb13343d2421585fa0852262c3671f490a3628b828c894717c46ce443f8cce2a4221cc51b0469018e31c8062885b17cc81644218bea1f5a20dd4470fd510661c888f4882f0da476341ad8a4606b2209c3631d190f8629c8eb287bf146c70e43dd8a4638921ecc5d500510f5e2e48a7087870f6c1f284b2877b141405b43b380ba478a1d7c0c9254906fe0df9124832f0bb44a0401583ae03840cb80148747141422840cb8196481a1a3c6230c5640a21a0c10701fe0ed2127c2d3049d0cfe31291588663185c1a3432f8a464262196c39301890c9e31c85c30bea4d02192d25b0aa50c8e172927b1d8d0c7e1b59156847f0dac11f431d8a2a055c576431b86e237da188c373223205e463042fb81ee128a17cc0f70a360612089c11307da37f43ef906b0fb90b6e29c811081cf039c18042cf8a4a12b2161cb690d610afe32485cf11f2239418e85b6855f42941a090b2854f0f5c9ce910a854718f492f429f8cd20bcc3e942998ae21f4a14ac7d10ce21ecc39689cb0af900960128629221d0a3e26a8552850b41b484683111f3109761768c0484b3155c012801310d201646b842578b8618e491f42498c7e1e1c3dc85a482e705b40b981d70a0d00162348004848b025413f88f084870b4c97142418a3624b211fc335283108ee235853d096e105c3af84e0815f1d843528417015e01e2106c4670a7a14d2105c0d7219d077e23393d8836b017402c81b0833b022c3454193817607d20c5c7990c1a15ea0bdc36922ad058607081cb02dd05762fa8716827b17b422c82ae8263192c32285d2824f11342f5411f89b64d02023c047019205ec979815a823b0d5407641198cd24cd208bc1dd11f103a61348365055d037e29292ba81bb100c15240d38c76308a05cc41306b1001e0038ed11d4e09f476140b783ae14ea05ac2f705f501f61b5836302d901ee147926d060901ce36f815a80e309a42f6403f806e15941378025889a17b200bcfcd1f92305a008c5270146100c231400f81a20092005c36b0785001e00390e70506422a003c28904fe41fa002c3cd27ad000e19d865d029900060028e59002e002c72d8e63000a3964000807300224f2472785df001e39340038003056e403a00bc5950845004647c8422801700141514007800a396444c8e62800b10640028001002e0c3419f800b007e3544001800f1c9a0adc05c818b000e10bc72e81b90022392200bc00f1c9a02e400182b704821c1c3a2811c8017398c00b8595007e3544001800f1c9a0adc0c58001100e11b400582951c9e4f2447c40178006003c72682b7007e35440c580651cc6168c23688710d71005627f816e801f005c1678e4f1cc6000c0c5803f1aa20054730800f1c961c2c26285df0e3e396c9248453261a395a007c003002e398c00a8e61007e35441698e55059e393c159807103160014101800f07ba395c21b930d00fa1aac03d872102321fcc16d83a51c9209ec12a8a1b0052009c415407d9d224e5c52285991cb101ee01f8d5108a6395c21b8a46801f080c001803f1aa2005c1678e4f1cc602f403880051cb6177c007930d1cae018401b83db07c239642f78431148d005600a807b2786005c1678e4f1cc601ec236800300fa0cb4725407d84064ee203dc03f1aa2395c215807d002e0b3c727800305ae01ec37685091c9501ee01f8d511cae10ac02080171cc611b41678e4f01120b4c72a82b30006062c01f8d5107b201ea03ec0171cc611b41678003031600fc6a885950b56091403e8e5b08a6159c72b407d9cc6393c16b803f1aa211042ef85ef148e10ac72b93b91c960aac13e8a02802f01c400092231cb601c4000844121ae03147278e630bbe17ac43b40039ca210b440580b50486000c437800300e601c42e085b88007202c2e0803f1aa2000403e80171c9a16e495080c51c9e000c7a487750d46077a00bc80b002d01f6405807d016b005c726407fa3ee092a03ece63101600fc6a88001058a4a840628e4f00063d243ba86a300fe3964236807c80ff00fc6a885bb007e058203ec431000d009615d8762802f000494f4015a54e3962009c5570b2100460a38e52800735440c58e5105960b247318e4d1c9e166c7a487070ed2000c72c801107a60f2c00940039aa20334724841b1c8a062c72882cb1c9a0b3472a83111cc6166c1648e4f1e921dd435187030b5202ac087800300fa10dc09e401188624ec2007c00100e2435c72786a30ede398c23492f6801b06f49f94005802a396420c8131002e02dc72680151cb20034722811f000a398c2d1800f1caa0b447278f490e0e1da49fb80dd0025001600b80b71c9a004472f80151cb2003472280d30156062c72880e90592045c7318e4f0daa168c0024017816e39340088e5f002a39640008017031604c472880e9059214ec7318e4f0b461b0478d80b4802f003472280111cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c17ec5130aa614b48d842a791d20cbc76588cd0c1a2fc211ec4d118f6321411e8be717be0f7c4dd423d91fa15dc11e8b99134a2e5c0ab82fc847b08f45f791eb138a2f740f282a6847b144c11e83df2416363211ec475065e26e4176863b0aa61f7c3bf823d0fa5321e42694030c36187433f867d0bd207749e34c85a31a186c00d944f1232081463e8c8384f231fe168867e98fb21341b6918d003639fc48c861b0cfe098c926867c8aef144c23a832f18fa14a42bb4c7d8a2611d41978ec90fde4dac1f691c901e231f42bbc2ed233a15da63ec36d014e40fc0d884411f2931ee5f08bf517d2144c26d83df1b1a26fc0788529231a0db40538a91003606c4156821702aa094c6ba4c798b82106c5f14c778bea17c455c4c759386385c5fd4577865e27147ef88cd0aee3ff2268cb6316ba31d454985f516b2144c268883898eb2d64289847516b60f7c4ca918d06da029c00d91ff1b5d31ce10f9037233531c6197919a98db0d0c7e5456f853e08f62b7823c98bf18e4176923f0af2018a576caed0c051f0e179863d0f85314e2e98602988b170c5224c17909a180ca0181110bce4b745cec6230cfd2bb6426864d27524b7433e460d8b82106a2edc4db119913462688b56880f443c22683550bd50f761348f3700e10d4e203900d09650cbe5768665182e314c1a983dd0c6231145ce8bcf0c1a241c2958bed065e348c2ed89c28c1b199460b8c45173a0dc45f68aed18a60f74318832f13860d4c5e783990c1a2c5262dc52126b5311657683dd0c8a18c462b8c528bb719b430780f718b50f761a986650bb62fec60383dd18a614ac33285db17f60d4c5e78aed18be03dc0788c7118890f7633285db17f60d4c5e78c5315da19b43078df9162a45e43ef877f093e0f746364c71938607849844c6d81ee270a62ec55d28f5176e1a988fd06a613942ed4c5591f20d3474845db95da315462985db0c46315e62b867e8bb751ec629435398a61204a168aed18ba31b41a9803f909a443c0b5803e86a7314c240851f06a6176a636cc5306a6120428f8403096531ae41c8ab298d3147c9c14c65a3aa3f541b8852b0d0531761a98c532712138c2658c1715da19945ce8bfb17b62fb414787e718ca1e9c62e90b113863f54633c52b0319317628f942d0902317442e4c658cca2fcc5fd8c530a3e0d4c9c484cb0c6a2bb4336866b26b620e455c4c5d909a1f7c3d787e109660fb431a8aed0cda199433585c103162fcc7bb84070b0a0bfc317435398a6147c2408aed01e2317432284e30cbe12b41f683530b8219b433286110cd60c1c39491bb0f66062c2e88bf286a72134322851f090250b431a87d7089a18bc1a9850c98c721349584c5f8cda1994335894d17f53176631884d18a650b40788c5d0fae147c2408aed18be14341a885ec98bf21345768c53285a03c462e87d718bd0d4e1a9867e98c7455c6294c5f889e16dc13785e898bb19b4332866b17f62fb45ed84d51299316e24f91d71fa9315e290844d0bd60d3433c45438a861a0a629c667147d305e3338c530cca2f9460b8aed18ae189c311881f18b30ef42f34c57a67a2bb2629caed071a314c5c7867e98a721346298c170a7214ac576838d25360d8c33686650c0a2fb462b8bfb1eda39ac6e44c57a34e2bb2629c84d0b82305c29c8aed071a4a6c1718602988b19b43328bed17b63db41924c1795da30161c6868297533f8433f4b8f8c4651ea5a3c7a31fa92bb63348a1a95d347942a34ac98a2a2bb2560c3fb059d2a4642680a7289e0b8429493a721d206c2538c3cb07e91a76302860f0d39287e10b8de493e744a485d89cb8b4644ea4a7c0f719892506239837c927b147c9c3493986ce3c92496c3731f0e45ca486c4d506491be617586f8815702ac03c48df9bfe3ce470248d3949229d42e28a78913318e431e8a1490bb1004292885c9117149c25a486f8c9a21ba43bc5d109c64e4a101c55b0406163a437c3990cfd0bbe1778acb09a22b02403ced9030241523d2c7a5159109f613e8e9e8ffb02140458e86817302e439847f986ca0d623fad1770965122631784878912121c01b425b83fe0af412d47f384ea31143af42678aca099c2f447f186ca09a415640b981720d823f6c48901dd1fae0678065057611b490c47e3961e2cf420a8b288faf158c2b285b68fa3320432947b98c6a4a0a3d6c38d06c60d620c6c02903191e9626e84db15651dd60de81c71f211dbe8a090ef217d1d9e2d681be8ebf00f406680768e8b136c506471f843e095a38dc0cd018e3a5238bc56d25464352387c269218d026604c8ae90be63142385c55106f91c1e1f385be8e07457c314937c8a8b05542a2470189a611dc29692528dff0db44b546b982ae1ae47ff853d0f5a1c8a37dd00b1e091be631e87d48def382c39946df937a14545ef46db84220aaa360c6810f4e14ac7ea4545a14e0eaa297c4530bcd0ad61b982f322f231847f787df0fd206f406a90230e6a1d3c90f917322320ea43788089056a05e484180d10a8a14bc0f546bd811a0aaa084c0330046042235cc15705f303dc17c46ab930203dc578469381ee05b20c2c515030a1b9c37191bb2392234a0b6d43f1e0903ae07591b902d91a3e0f288288d1749fc28d851713590be67f382f88c9335ec5de460d83ca03dc6c445fb934203dc5b745ef927a) (ReplayFast.packedGroup 6 0xfb45f3cdad11792f7625784ad01e227dc1f68f4e97a748a45594bd18a2245425e7d3a71df6513a5e6c36d24d11c1e5f584d517b106b6314862d0e0d04660d68119234e04640d6838d11f2174c5e68c0503ae104a5e6c38d25360b8c30141ef871a07bc35cd0b10cfd07be1c6800b03de23d2349cbe917ae03d45f041ad835a28ea309c519087307942a341ad945206b452084cd147906b60d68631023246243228acf08722134290935b07c2184c62b8c768c27148428e832f0f321e0434986b90c260fb471e80c4909b191433f9455073a14ea21ccbe917ae10e44df47f5909a1fd2244c84d0911121e42684868faf21343eb43b3909a0eca2dbc84d0b6d0d064268340876b21341da4bcb909a458a5e3c84d24452f164269278975321347384b9d909a4d925cbc84d227d1f1642687c4968f21348a94b2d909a46f258bc84d1f8d0b7e42682de962721347f04b0b909a43a2262c84d09890e2642683889593213473442ff909a0bfa55dc84d1f7527064268e8e926f213449b492f909a4a82474c84d279121fe42693e090c721344314839909a4d722bbc84d262d10fe42692dc85c7213417140c5909a031201bc84d006d1046426917685fb0cbc1518e3b087d0b6e5878b2d17d50a9e2e085c3083627020d6c119035a0a9c28b8a40854f23f419782a717ba2f5416d91890c422b942688b0b27be3da42f88aaf18fa2f6a153c4e511fa11cc17e82a717de27148f5883108221dfc2958b46854f18ec2bb85f50be231d43e182a712e11f0e9a482690c56188c2f591a1077a19f22bbc32f26690bf68c4862115ca134446241ad909a23f408c88e917ea2fa45eb85170f86383c17e8367231203c45f0861b035a2b3c06244d1873237e449c853a88230cbc79e8df917f2365458b42a79aaa2aba12bc52d0649046608c8a3a832f441c3db411982322f5c0cb8a1b17d210448624119832e046428e8a41147a095c2f88a4684af0cbc266847323be4daa08cc2630231065e51d81970232148c9ca8a1b1486290412b8c770a2e0a9c19784d0854f213463b832f10fe2ae455791630a9a11cc1768db5156d095e08c81970a464e544cb4197943604640cb8bcb04ae26dc1318bcf0be22f2428c892e84af2f446428256832f04640cb82630a3a286c19788fd054e15dc5ee8bfb08e617c48f5936a8aef14741978c750a9a17c434987ef16260b6e1ef89b884c72134a01844d024e265c16d826301890a9e0cb851d0f85065e08c8a1b065e32144cb82a718ee065c5f784d11575065e19788fd1072145c5ea8bed0aee11cc31d854d032d20e663b832f0f321fbc3f08577159215345898839155d2c4e19784730c7641ba564c32f1b6e2f6a2bbc55317a90a9e5fa8be90aee2ad45f985170be60a9a4cbc44d024e51ec109862318fd24be5e48bd1065e36dc5e245bf868616fa46ec84d06d6148ca0186790c362ea2412c6830cfa0dc43268c6116211f0e5fa8bd70822354a3a1cdb717ad184e2fa832f0f323ff46f987b1043e184a35cc9711ad62aba349c51d065e2f544de80f71bdd147628d85171379134628b881285f30ea412982d7123105f617990af06e63fbc82183ab01b605f40ad92350a3908f67fe8609266905b619c88e4823328ec50d8119047a1db40b68a3f115a282c4268475109e29044ad9163148a152c32084d11ef905b64568be1137e10440b686b917d108f651d823d14360be44dd8bdf01ee43145e942f99452256c520815705f10c762a5831c85f3079417c44d18a5a28f2196c84d1b9e458a18ec2f30c824ad4857423d823218c4197918d1436290c11e8ab117be17d4639423d865a27da08cc119047a2d545e58aad179240dc2fa832f102508f647e8119047a0cbc18e89c909a22f845f38ab10bea1e643f0876d22f22c32268c11914360c744e484d10d260cbc412897089a310440b6431d847a046418e8be117ce2ac4739828716190c7611e811914360c745fa8abb065b087c2fa851318e10c7623a832f063a0cb42fa876d150222f42b88de4887f18345f5432d8a260cbc3ec87990f4e1f8470693df065a14fc2958f3d12762c4a196c76d161d0c76426852906d619e430d88e90cfe10641964287871e08fa08cc23d190a1e9447e8287179e2f1c5aa8bcb17a226dc2f88515063a182408c4287847a23f43d28c85065e10fc1438be117ce26ec5f2851b0be22f7c3ec87990f4e1f847068b9717c50a1e143869313890a1e268851308ea1e948868286863b0cbc3a192d106390a1e19789c3050e17c41c788f924562702268c57709a11e964268e7b190e467c22a8fe1173a179a3a1c32f0f320c743f0852b1c1a3cf45898bf70a9a1f0a143c9c3050e2612268cbf5221a26fa21fcc85047a2d645b189970e8611d45b18b5d065e10fc2f88b610eda321c577919f08aa4e6445e443f88ea32144ca832f01ee4daa11ec23d16aa2f2c5e8843f04af095c55643318a2a1fbc92081571e7a23e4295837106622b2212bc8dd05da087c91482570b82106c5e6443f847a2d5464289b7178e055c5e88bc901ea2f1211ec23d087e2f845f38ab117be17d410f903709b63f7a21fc4d1047a0cbc289843f0f4a20942bbc92f17d110fe2bb843f0bea2aec55982fd155d15d62bc85751b1510fe289832f087e204c55d443f8a2610fc6354b979fd214fa2bbcbf517d2)) (q (ReplayFast.packedGroup 6 0xb5c3014bd78a363aba5e9c255238d2e36061853a96c310042c945899372296c2c44b5d8cd2199454d4b59a0823c0c2898ad28553504c1544a938c9a36620d9c05900ba06ca540c55528860f6c7ce495992b228640ab8a2e8b132a4c40589b90f8a2bbc32686331502162403083fd159218bc5888aef0c9a17043408b59091600c45588c3696b3202c586c53901892a06577880b16222bbc40587c50c9a1a042e08a8103b62c32549c9b90b82163c549811b101626e43e285c10ab62ac43158aef0c9a0ccc588c3a101892c3640580c495df0e7c9d44ab78802163255acc2725fd0aa612582cb05512ace535851714a51fb673b87ec95633d7c1254aaf88ea308a540c5930b1a18ac3118a8106652a4e40585c11383164c1fe89c082a3489c0a84a81a812180a52dc80b0b8221767d9840110ba1634521c55b0b6d27962e38a6a93870da44dfc45b20ed26ee28885171815154e2a987e70fd21e9c3a78fd51fee475228ec6690a3926e63a1897187ae31141eb8a429203084c2f5484d9eda2fb2206c4810a3e1032191c369064520a618985191ec5209631a84810c5d204e31a841117511fbe4eb910d17fd1fb652584d5149d1f361cf80c4872b0e541cb80c4895b14943e484af095a0fec2db47c98a4a120c20885b7080612d23dfc5270c520d0425747439016183238fd14f095d1b6e0ee80c48d270bdc1c38d930949170e3348ef28b7f146c6aa45bb873224e22bac1650fd915be26a8a5a8a3b19945c6440f88e603dc2dd849e86b749f428d89e4865b14744db851d0a322f22192c4750add06be1b680a70a5206ba18ec74f179d0bf688a8f28823303dc3ea40df8b7e4c2a031c11900c647d406f42db962619fa153c393018904b617b81db03ae04b419940df80c60464153863501be147c9ad848109c63cbc2e08bdd14850a9e031884d01bd079e296882881bf079c08c8063054e120474c80de854f018c14cc6450cfe4a74a2a40df86de037a0f3c11900c6290c0f3942d0c8a0a9c41c851f232a0a64240863504c616bc075850d09c641349c4845901fa16dc1d986da854f14e448381d5081d079e7b081e685333cf47f98bca83cf46541968a1b12b628fc0ab832f1452282c51e8a4508ee0c720f1c67f0d06189c3118c5906b5018e524806303c60d8c14c41e380c6046417e81e30bea079c12b8c77132e2ac20f3c06305fa078c2fa85f1023220740f383251526055c55980f5155d079e4e187a512e1078e0f1876d00c5078e16d82fd00c6046419782a702ee15d43a181e30a32079c7b48ab10a3e1c7a0f3c32f161a2a04240851f03cd078e5598bdf05da2c3c349821f0902147c0aa81e30b8614343df85430882315c5f64743865e2d645778c6b0902147c3e44575913a046431a832f02f6467c5ac8b0d0a1e0a8c0898c78854f018c44e82db05fa04642ba881d12e20a9c914471f865e2ac424087c88aeb05ec8ca89ba85b7018c3b68a1b05fa0cbc19282db02ae14542ba87ef248244641b888f91c760cbc7b48ab68d270bcc559821f0b8624043e64575865e204c54042db864a0bf40318119065e15d416d8971137a14447b442db85b6018a2e1cab30e3e2faa2bac81d1309150e325852f8aba31b4985433184aa35ba17ec06302322d7417e881d137e0c9455a85f317e6098c5f081570d250c9608c825700c50bf65ae806302320cbc5f482db137e14643f791c905fa2f84240876d0a3e1f2458842fda13a2f5a16dc81d0231095e1b487b880c7292451480630232095c3378f4b05320d9416d85f518ee25c455982fd18aa2ada17ec1e51bfa1f9c3f487a70e9e47541b8854285b7018c12b81191e9619bc4df8be903ca2fa45eb84d5104a14ac63a42998f72046212bc06304ae046414c82fd064a31c419782db1aba0dc447c8a4485b70cbc5598f6905b50c9619785c30c722f4c18dc51924bd0bf608c8f4b12b50a6631a832f232a4d6c28786710f521d3c3ef8dfd12b60a646db8c7b23a90a6647382fd05b5095e0318119065e2fa47a58743137d018e514811914860cc42fa825718ee2a4c559899705da2ac4557899509aa11dc55b857500c5095e2f8866f04ae0a64297826317b62fb47b6828f03ca1fa46dd83250e9e2c54295831b23a914be2f8852f17ca2f6c63e8bec8a5f1494a018267064216dc297899517d62f8c63e8bd8932b3cf4471c1170a7514be2e18dfd18be1f7c3f484710e6a1d3c259852f0c4619fc1b891d5210a055c5ef429985da46542f8832f138626f440c8263054e26ec4dc84d50c760a3c23b87d105321f7a12bd195132a2d6c5b081e504c62d645ab84d504ad0cc652181190662286c4718c8699030dbc33c48e38226238c640841b0b8246044fb4c8197d62adc5ec821f19020a3a089c54b0c72044a643c32f2336087c5598db7155d0cc65218119190e31c4643832f0ce21f643d4872d0f4e1f7c6fe8c8906621ccc64580f11e7a4e242958a4109963f52198cc87065e1ea43ef8dfd191229141978331147d322e1978beb1b6e2f62644c32f16b62d7c4808d5c990f46544ad47438a321d0a63ec15701e931ee4808bd898eb2fa41928bd691c750b496c88e298e70fb40788fa098e314645204c6b932a14645ad4c5784aa36925fdc0ef01ba00da5fcc38f257a2c4a5fbc217179d2fd67188861042e2fc60788bce97df) (ReplayFast.packedGroup 6 0x10f42b68da481f303cc07c863d137219543f4874f0fbe1c945fa80270d1503e60bb80f31372013631e80f91e6a013432a87df0f7a4cdc2a685f10fba1cbc39a87250cca0bac430821b266a22f42478319195211e423d9296821b0dec0868316831b06344dc85a6831b0e5c31e80f3137219543f387a70fbe15cc37a868b24663d8c189811f1faa2b34295852d031a2b5237ac6650c7a17c407c8829054515ce4dc80270ae61a2e5118bd313fd0e5e4dc85a701e646541cb806314d212744b24397937218f432a87df0e4a19942f883971e6919261b990af02f2479a2d3c0190add15ce2938bee89d70fb449e443ba5ae49cc3e4915e823f19945fc40f3823e26e48b7843b0ae61a2c2b4863d0ca61f743c387e50f761f7c392866510c238c43d48217009217cc70385a7211203cc5ca8b9f11962e942a8841509d63aaa2d3c9a51352269c64e89b08ae710ec4dc863d22de194c65a87de89d7169c23c93fb04021bd4111443b937218f48b786530fbe13ac4dc863d22de1494332843b0cde2fbc5dc89af10922e6a21dc9b90c7a45bc32987df0a4a19943d48bef0c922eb45cd843b1fd23f9221dc63d0ca61f943b58665178215cc20a83ed087513ae34584eb0d2319946f544eb97722e8c1ef89ae86ff0cec6bf411f8d22310c33289b90ca213ac272811f17420dfc55285f30c7a32ea1bfcbab0c7a194c5cc85290fba1e1c3f287bb0ca20db40538c9d177615544a9875d03624ebc47b411f89d618cc4dc863d0d22310c332837f023e17cc2948a9d23162a8254ec5290be6145c31e86530fba1e1c3f287bb0fbe1dfc23991ab07da38f45198a9d0f8a32745544a3386da28ca1bfcc43137218f432987df0eba1cd43928b9f02ee19947188861042e01244b8802719562a7c5a492cb267217cc1bf80d71b6e03ec28886c5a59e1b12275c69109d626e431e8c430ca61f7c3de87af17422eac5dc864908e6153475c8ef9053e0fb410b8b4d0a9e009a275c69118861d742754a33814e3262275c9b90c7a194c3ef87250cca13ac5d1811f1c622a9c10b897089d718f432987df0f7a1c9433285f11942047c275475d81e233ba348d16f0d22040c50f92888d2326e431e86530fbe1ebc4dc9195146511fe4eb85151845006631e86550fbe1c94430923300921f7439782eb06321ef433285f10a9a4cdc77e821b199644c415187d324de14541e78691003211fc3ae84d707e9332e02486550fbe1ef4332854d266e3bf410d87d301b20f3c94a92b2999308942c84cc79c62280c4968a24998719945088cb112a933062949076997f0db42879076997b15342c08c9f1d7132ee518811f145532e67188cb7842e4a2265ac7251c622f9c4304cb3803619e2658c519119928ce5198e9d1df132be4dc8a5b0f52317c9148c88995b145c9474cab9692095454f448f8be245e43ee86650c7a0bac2479334995338e427444eb974638e454f44e9809a4cdc2a686650c7a0bac430821b117a0c641e780d90d2a1a44388847f09d213ac2f08da5215e0b049334ca588563852650c5f11941328e58f922915053276239863d1939328607c854d1e6a327e10b83ed0a9d32762a88d87082a169c18785dc993711cc6c34573978215442b94bf98be649821cbc2a30a1e0e5a5f3c21701e24a222b9c7df0e4a1f746d68eaa898f105426343979bca0fb42b98be6825b0e5c0964a91871a2fe24b8c36d1521234e4b888d2898f13542634bd189aa2f421eec36507b916be29085ae8ffb021c3fe45618906158264cc5171b5d325e28b8d9e8383019490c419d80d6067208fc517023d05660e08158842b00b410a424585ae0912106c1bd04193256334919a851b17c41464bc59be22f1258bcfb9162d178e3d792290a9a3ae45428a7d07da18ec835454f979a178c81f43f187e2153c2bd4c9385d610b25f7c6590fbe1c943d786650a9a2fbc75c41ad8c4a06b2648d15522c210ac7204c8da29238842159144891f153477e848f0d3131e663c8c4899172c7c28b8b3a991325b428c8a88928b3c1c28b8944990f40ec608487f873a0e6c43f4c7d96462a0c8df8af098f730ac28c89d898f314644f64c77873623e263ac51714d11d163a28fbc98e303c449e4c6d98da145c28d89e698db304c28c89ce98d703dc9724c5f967614644c74c5985d62f7a62bcb3b163e38744c74c558c7618f45954c458c7a18e45a14c37a4ae38c457b4c2796fa14b45bb4c0b82d22fcc2858bff8c5a3b025f9c1690a192fa6014850a97cb19a43328a2497c72ee428b8ba297c3389c6d34bdd8a420f825edcb3d09b62c825ebcb3f0a2e2c8a5c8cbd7163a14644c34a5b94b62a2c2f88a8e94b717cc2fa8b4492f725ec7b34a47a0662b0c2f98c1a86b749f41ad8c1094032f6c8d98a4e8adf15bc534433185e60cc24f2c6690cca2e424dcc9e514b626e24f2c9e5148e28020f7c2e503dd2806500874317b92f7e28d80f71d6928064f28a01148f36844dc4a018e863f6c3a185890b8e137450a863d0cae1f7c392908912cd27963a18fdb1dc227941978a011482145c9ef8a470be627da5eecfdb065a256c70e8a409403162450549e58b12171c4f28a15140229dc28b86650be64f7a309c4cb2151183e2069388893b137c8bc87e70f4e184a11ec23d0c1e12725edc51b0a2e258a11ec23d235627ec2f98a5e97b3))) (q (q (ReplayFast.packedGroup 6 0x5445918d5b08e646ac5a283ed0c66462457d90710fa215246c7415182160064597863b13722cfc26a86530fbe19448ca8a8f004e2bec2e1818316890466914896c821700648b68119021600644dc86590fbe1c940a88b910402009c0c6833f0a2e08f219fd25715e106360858019023205445c889b90402009c4a284e702ee19643ef87350e4a0634192c517142106365418aff15e231f410e82ed0e6609541a280d70319080665f8b9082a326e400c86590fbe1c94287840102a2080418b8217064a26346be851501e224f459943258a3214444c58c711af90c5e96b928926fa03f40828b9c840310040818027251224f410b82010a2208f692b8af48403495c5794151a5ae10043ef872524e608042db80f10ab23c8c9be4119803245b408c810b0cde006433289b90cb21f7c3ee8caf004e0c5c0a88c8b19461534656858082a305dc11e8150862f19bc27385111e8a4a3c24a423d891a1cd439285e315162bdc6eb91bf21ea095406b92cb031b03ec1bb86c482a3178c5824119821600644dc916d0cde330c11e81190cb21fa43a787df0e4a19bc0818151179e063410b8f45108a30da11ec6590fbe1ef43d7866f172232f464541518c76040c5e78b2b042e3de208cc6590fbe1ef43d7866f16062c1428c854d0b023ae464f89828217046411e80190cca26e43a28659119a1f7c3ee877f02a2042c58e8b290b7e36844c641518be6006408c8745047a2a0c54285bf08e646ac31d896d07da009c7988a7d151a1544838410b9b42042c58c83df1311042e6d083170e8a19643f387a70fba1e1c3ef877f0ca20c942df8d5308e646ac07883ed1e620cec4c88d87060613944c29095082a054408585dc865b148483b43258e8a10e44c3431795fe2c041ef84731466260a11ec119003219445848119003219944dc86590fbe1fa439287a90e9e17c452d8b051676315c58f8a331b1a185c0788bf70609046600c916d0032046496b84010a4a19944dc88cd0be60c5c11e8a88862f26e400c86590fce1e9c3328119119a17cc328831714fe060c21c896c862f26e496b84010a4a08f6939820101e203f40828b9d20ea4df2100c23d1009046600c8665137204641008b3b0be23ea492f420189be018a08cc0190cca26e446685f114b62c1459d86590fce1e9c8ca8439131d00661008019023218f44dc86550fbe1c943f4874f0e6a331c51b42018032046431e89b90caa1f7c392802704020c4400c89688623422452a420185d626e431e87d501e2080432a87df0e4a32e2100c0190232080418889b90c7a48cc32a87df0e4a009c18b89ed15ce31e462481e521121d2c60d828b054630d47e18c6712190c5e4dc922915c225fc24e8ab8862318f44dc86550fbe1c9439a87e90e9e331a100c01904022f0a0c5c6550fbe1f843d7818a8403006408c8aab137248a20c3c77f0649046631e80191372046432a87e90e9e1f7c3729233042e0bac3ea8311062e080407b8c1523aa1d2c1b8837305ae2dbc1b282b1012a02940c3815528622aec3158fd6840300641008968823300641008311062e0bac31e89b9023226ca18bc2eb0c7a26e421d84cb0faa2f9c6f2431180320bac100863d137228dc3ea831112d203dc52a431192d20bac31e89b90caa1f7c39a87d51b72018c6de8311093a2e1a08cc119174d080631e89b9040219543ef87e90e4a1d3c5fa42f5a5121004939823d844e1fd2100c01917620db400c863d13722ef426a8653014e08045d38473192d080626a8103143e25c20f6c04f1bbd063632a87df0f7a1ebc2a68efd193e3be207ccc872076144c61c404da66e17846d282c1200d00660268019137248cc10b84cb0e061fb2079c4df09ae30b2026c04d01f2006407989b90cca18f432a87dd0e5e1f7c39286e50ca20bac91988610632085c0248e0709ca0cec0c683ed232244a40f6832d18da10548d987ee83db18f432a87df0efe07b488691ab12bd07b631e86550fce1e9c5278439138e273c20a89b6831b218431985690b2207b489086290a92188c45e90e301b20f3c85d83f90402293c3a98685265e206a026c177003203e42b4863d01e626e432a87e90e9e1f7c392865105d648cc4308bf5042e009c70384e5031a0cec11e91912252013428b84911b0e29aa026c04d16ca2db420a8b54847b48cc10b863d0caa1f7c39288610ad219942c881ed068e01345b28b6d20322d520c6c01901e626e491982170c7a19543ef872510c203e42b4877f0cca194499a85f3067606340f683ed047907b62c891210a92124c45e418d809a2a520c1c4010a4a040c83b8f3f127a4a242b08625090a3ebc935837f022a223c340417d88ee3aaa07cc9b90032036e31e86550fbe1c9443080f1196e48ca026d2330c7a19543ef872510c2012417587dd0e5e1cd45e98373215e471c18b80db03f6088c0f680fa803326e40c6804d00322f82026c0f9031a18f407989b90caa1fa43a787e70f4e1994328804d06b64cd40be910d13b211cc45e84e50bae0cec89d417d8ca2304460089cd23aa3f541b9852b0a5a154c2dc83d9067e3022026d2330c7a19543ef872510c201243ee872f05d60c643f4874f0fca1dac3de87350cca153479a9337009a324c10d848f0d2222f428c926f0a2a060c274847902fa400c6d486850d1a0de435187530e1a1dcc17a83f524ce) (ReplayFast.packedGroup 6 0x1ce08c801904c6061c13d85d5132a226408886550fbe1f9c3f487250e6a1e9c3a782d902ae0bac43092330442086c039864918ca13543e740738caa1f7439783190fbe1cd419380730a22497c2b887d301b211dc23e899910421a548b983150e22096a039c99b13aa45cc8578315021a096c06b807282af046400c8263132a226408886550fd21d3c3f387a70fba055c8b68c6482af26044c4898b132211dc0ab42d98232006413189950b36044644c811900320e2c08886550faa1f7c3ee873505b20c6c3248b7b16ea2e1433388d486370c9c4ef89e711aa275a16ccaf5167a3af40abc54b20e1044624e89ab169a2c0c4d68bb317762eac0ab854b08ee1dec7be87950a5613e42208110853f03a416c80a505fd061e08c801904c62654914829f030e195214fc56900c60a7c26f8f1e853f046400c82630636199c14f431b8fd21d3c3f387a715a625dc6328aa2853f1fa43a787e70f4e1f7c3c887dd02320064131829f063631944bb896d12fa14d44ba854b1d5613c407a431b94fe2a8c5548aa105d6152c380426384c651ec3148623080e19fa188c6510ba5046608c82a38b92062e2b4806282330a8c31a8525233e0a8c7a182a30a4a04642f8866524520c4431e8c8903150c4608c9229054617c4332831115320c6c4b743118a9a17c44248654830f18ec31e818715090a8e08c85f10cca0c4431e849b06360a8c527449b85462572188c1190be219943288b910622126c58e8b091961126e2f885d50e950c465c8898d0bb6261a151c63d0be219941518f2b09363bf208cc11904ae04643d2854306221f7a2a1cc070cb10c4608c87a50e4a25a41888958864f199c34f42efa39e057630e947a823304640ae9229140505767a180970a4a098c44786250c4618dc32585e70bd2094c58986830a5605744a98453059e0a9426580f11fca1bdc54c429f95be2a2456588d515a50576328856902ba0b5c6294187843e17d42af411982321bd4914829f12fd046608c818724520a7e56383df15c1061e2b481870c7a098c4e492290a860bbc3ae8653152a0a7c3ef41879722098c4a286670e8a150c3ae8949064e2c8208cc569023225ec8c0897e8233046413189c90c7a48a432a858112de25cc4bb89790fbe061c151495986d22cfc1ef87b916450f762f8926080e3113403883dd0c52101a4a9c9530a2214544bc495395a614644bb494992da1d74541494596362ccc1ef898a921b00cc0b748f789aa319247ac2f705b1062e466818b18e6184216cd0591d160b62303c0f7061615e46fa46058aba2ea20c5c18b0c0e18147f548d58a9605f2308cd830c0a18443ea469d85da103a1cbc481072d0dfe200837e8ac719b434e42cb8ac60b2a45ec483158122be2b08bfa8c27184c47e47018cce1c02452c38f1525223ea0182da881f146c2074047836e011a43cc4dd0eb916ae13485ab1001213617582ed140d212677e87df0fba0fb48354845915e5162414cdd1085642421dfc1f300150e261b182e307120efa402c08f0126142a0a8c36d02a11fee1b38f8a895f18cc3178a43095d1fbe6de884c8f9f2dd426f8b568f9b19a43328b6e8f9311cc83847bb88ee41c22f6c5ed06650ca67fc84a528260ca2083c527003e041c6d943299b220ca23aec0f712922354329474b81ee0f7c6c18665167d1c3607b906121111bd61b1838d03c51b162a892708d6f372c844469f8cd2266a09ec36504d204f2111c2230d6e1f3a345c1d701891a161448ee68bdb504c80b45e388a64dda2f0c5c1268626e22eec9fd0a2e27e22ebc08d0bad001e04880068baf3a9487040079016023400345cd9072314a2cdc59b145d001e00390e08b870e843e640df8aba037a2dfd33b1d250a7e5618abf158a2b6c14f418789b6061a227c44f119908461088c828b730e4447c444f889e497a2d3c63d05e61a7a2cdc95901ea28b2085cc690215083e1269115041e17a22ccc5eb0bce188c27443318be60cc20f3c1e503cd160e3018edd27a223d22c0c6670cd22a5a2b9c5c125d626e229ac97912ea45c44bb447988f214d22a9cc29106230fa274cc7f0923124433f449d8cce19a45a544958cd219945c94493846619fa037c53900dd1246971867c891f0074242c02f081238f223dd29d0cf910e6a16843888f3192c79e82430cfd00961298024889f18e431e8bda887b145c5c1429f8a960a7a21dc9bb1876144c609443998c620921ecc0c304e60d661ac81d506bd0f3e64683cf1c3210c48a143cf886e10a470d43978066147c22791168597112c2f642ad85964afa11ece2910f23d6c11e427984f20ab217ed30b05fa3a421bfc2cf25ae10421bdc52508c5060e3fd818286ef0ddc2cd859d225d0dde85b859921810ade74890c70ba501de15b807685bb41b47568283214901de06782dd250a01da1add0ff21fa10ac6fd434591324d0219fc03d0076000211ec8791c59060e0c1912084031734452418da25e43042ce914083073844215912882a3148c83b410ba5124b5c20085251eee3ebc02c87f524e602a200cc01902162cfc0a88993160e060c26a8b2e8307079428c89b91aae19620a8c01902162cfc4dc8b2f0c76135432987df0f5e05443378bd70a22040c59b893d07da10045a28583042e25c4a2c8a8e82a3042c00c8b2f0c7626e459f84d50ca61f7c3bf87dd162a)) (q (ReplayFast.packedGroup 6 0x145c5284233846628041e8806f04f617d414380970b722c3479e423388fa28041e8806f04f617d4119836b0a1e35dc24d8281071e19fa140c3d1046601bc50083270502322c62282f30caa237433f87df05f20dc439a8ee4893723744dc447d9402143c946443d80de09ec50085f50c9d08ce2878a01251a08cc34d88ad14010c6e63a8a5085f3312428b8c1a846701bc10f850f07a228041b592bb23b601bc13d85f50c9e0c6c46e860f0466095417c431b8a1e0c6c50042f9845633da16cca6d0a2e29520dacc4d0a2e307a0aecb6d0a2e2e120abca210a2e287207cc589245101be03781b5050e2802037c5dd036a143c07c806f02ba467a07cc1b5140217746d08545002e0c9c07c406f8bba06d4500850f233e50a430f86210c3601bc23e82df02ad0a0621e8b6a836306c41298db0836b15142ed85450bba06d4500860706da143c140866f1ef10a0610b8cb3289d06d65008da10c0e2f8c34d81b505020be416c8b8285f328046d085bb01f10b665008da117c20bb432c8ebb1b1612943f44281836a28046d0869b17c603e400c8c8b05b20be45c141b59402368434d8be301f2145c0da801919160b6417c8b6a836b145c5008da10d362f8c07c8607036a513c16b849b0cb20a043f483710e9e24e45e78b6b01e23aea24dcbe10d3506d65008da1036a127424d41b59402368407c836d0a1e06d40b38c848d37307428b8c4a8c0f181c2ed464f96e2145c5c446078b1228043038da1003603e2303c9b914020b6464245fd80de03122fac2d9004d0c961928a0c8a8b18c4500850f0a8a4e5450091db16b11516500836d0bb9131626792c289534c6c243d437090d0be61b982f8894b085c3a78bf085f3129407887330e461c94920874905f24b2a252c529014e0db49d381b103c21512237c52720ed0f0649d8f2e870f15242c643858ad6026a077c6290c5603ba19acfdd0cba3f62194c2c708de17f41c2423f870e08fc7fc82f704da4b04252832902d20312194c387066a0ca20e5c33506c60bdc96084a5070e0f040e58388892f3d5453a43d9806600d401383d8800b1de40024483a6961692225c36b19810fee2718a3a87df3c2434d426586ce0e647c78f8b0b76058c1fd83ef04de099401343fb880a004c7e943ef973a3f5c262413d8aae04f400943b5a33236021a0c77f0e4a44c418fc51b0c0d0a8e2e8816c84ef089c5e2420786de39b41b040e7840e039a133d3e90c05046e91391f90b2102fe035808b08ca1d8a050c2a30142037c32780be81bf0c9c00c40bf814218d405f8481063e50b46e2801901be099c5d440df817e50b4050831f003212046e2862b076a0d0408d40bf817e18a42a480df0f7e0d0426582a507da09dc4b8821722fe196213bc4cb014209dc2fa947e84ef132c24b8eb91405037e42a836d01bd02fe2b480bf04ce09dc0489423179a037a13bcdc50c6a2ea400d426787f63cfa05fc4830c5a028429386350ad20f9c2288011017e104471e84a9284625c406fd229107902fe31a80bf003502867a5801b0aba4aa49858e9128f6112c05086c701be18d46e2860481431574133836d0142204a06fc62501bd09c6115852904ee08143199077231212bc1f78271171a1a0a4a2c425047909de013827691ab235421484371b810a761128525053a16dc17a493b8ba2018a454c0891151245e80a82088487472c121945491ab416c2188dbe8e13445438482aa87b30f640b78f46911f093c8e548499daa35842158ed2905320a484747f180ae13c23e9d22506151f3e85b846b21791dee31f914c8e97156c66447458a42370a38fc63123191c4628d8c6a83cf199c0f347078c66193433f90c70cfa4ddc1d083990a031bf4280853a848f193c79885cb1c0e2a040308246895f155ca3d43ff8902413438f83ff159212ba1a3c3472322163226cc4d9122d1bde240851f0aae20941cb835315911af611891091e151a7e125901500fd1a761fe840515911a4e537851912d50ca6194864f0d25183e6108517189d176e537851714ad173607b8a5687a30f44527851314c50f4628883d08b5728ac28b8a308b37087c2ee4583937a2f545ad869d1791160610f8a028aeb14ec49d455f899e150a02cc0590151150e239863f06f914d617b839920b113c6054837a8237046c2ba44e982f245ea177cba70a2e2ef2079c0f30e0d041e310918c81430284083429d8a4a0b2c1fd844b053a118a15bc67f0db619f2080c0910d79006e193801900e614a415b80a702021fc400d935a820301cc15b836d0a520c9c00c856900c61724080930f0cf10406053836d0a521804133944f05de1c1411781011b65127600d918c8937029c1b6927b289d0ade2b4865100e60c9c00c82b706ce126c8c442b7932e160c09884e9056d126e0f1862110fd04663128629023105962408dc5221e0594631947a85b314a41b38e2305b10c9e039852906d60c9c8cf94291aee1884642847d95ca101e56780c482af24640ab944e864f2a44039852906370dac6bb867e86330c842f4826f006d0b662268bfc84b717a487680c4830f00d46bc4157840a320a089c11315d5046627485e882231134307410d87da15fa039c2a300e503a62b0848101ba00fa06cc36504d203a405282cb011a0bfc43f8b1680e7046400c86510ad2061ca01807306ca16ac861839d0b99) (q (ReplayFast.packedGroup 6 0x42dc1e98465099600ec796845b08ba3ab40648181107e1acc35786c9243e1d442228153032e04cc0d08fa3036e408c260832523b222220a9c00f1a16377c21890bf0c0219e4179890b00c2162c14d822c821342f401d8f2d0212054c6ef803d019a01e4352923b08ba056a0a9d1f902130424087c0c9019a07b47564109801e42e402390b708ca0f4c85a81090dde1b3c352803b1e5a012c035808b00f2377c0cb86bb056604cc7d180d5021e054c04680c50db6075c859900506f2491a0a9c03b1e5a42d4025800f2172011c85b846507a6042435280791bbe04cc7d18ead08c606040db852910320c92084c75500763cb4025818a808f00ec8cc842305f214841e1906309c9003e1a184571d5a054c81c803b1e5a060422990b50096003c0238ddf122204220a9c16108a6003c0a28153068624420a9c03b001e114c7968153200a05fc0a28ddf216a012c0844153810a003c01d8f2d025e3e8c06a9243217a071c58582b3068642dc3e784c3243a031c0a941eb906a130c36b876925b5072606b8179124a46a2007c161039240e40f590bd001e0ef4802400f839240e40f590bd00763cb40c090bb059e076c00786c90521003e378800e839342ec01d8f2d0592377c06381c9200a05fc10582d883930b2422081c9248642f2164c34305b242dc85d812b1f4612ec01d8f2d0796109c164942b08da430216ec12b1f450b2624c804328b61d8215fd0db0b5a13b20f5c03b1e5a42ec06481bd030214f40f584530de242d491884ed057d07266ef80c7039242e212ac03b1e5a07340e982552071072685d8ddf00763cb401e8d0b08ae11542298ead216a10d403c81090d4605dc0c0817f0e7e1b3481c900521b62c2c4768fa305660e941d892ff21660cf40e48382842748b403c40958636025416e906d051242ac164827b1a16180485f821323f2377c21890b72322381c18942138a5219e41b3845304250c6e18d813e864b019c01d8f2d0086026c2de815905661b6c859431b80763cb4021810885f3238c21142f39bbe41b41c090aa8273364409c8174836f00ec796818100863e8c06a81b902ae06dc36480fb107e068435784cd0ea23f042b682af9e4242da0dbc03b1e5a1acc41f415780763cb481192210d9d011e220845308ae06dc85a8ead0d661ad491d80850192487c3798047200a0d0c157404780763cb426580d7075e011c7bf81bf02ad0abe1de82ae85df408c7d142afa16e01ac01d8f2d217a1f3c0de81a70d763b3c1598fa303a62f1a148c03b1e5a05e406b90bb25660b620dbc03b1e5a115c0adc83f1d59003e5e3803b1e5a1b748d4800f215624bc16682ae801f00ec79680d7036e1b740ad84e7178e430414890b305a2003c1f190b6801f06dc043806b08da003a16cc45321690b3e0f0803b0996053a15fc343216d0a4606892ac850313b480f92b28383035441a41a7896e130c0ab90ba82a705146ef4041808201b209fd1f91bbd04a686082bb2155048e30090ab21820aec34b41098a12031c90a403b825200ec09d90388077054c094813f1bbe033401d90b50082048c0849199216e24441e58079034b1a943aa818a82c3115c756415382a604a409f8ddf019a05840d281a72575058601d90b5025204fc6ef804102ee054c756809b0d6649249408509217e24442e793971861054e094812309c900ee01d8129824642ec8c988fc8077048c27281250246116c247813f1bbe1174756803b08a6203c09d903902523e8c0dc84e5083e42dc5a390ab0fd64302092c5d111c9048e0e08123216e107c68582cf0c4a18b41f34123838222f485d8123216a41341484123838242ec2008123024a377c2178062826f10bc1404123824607048fc81528247070485d816108ba114c75690b9026e048c6ef8fa3085e12ec140d22d0a11058685d90b5209a465c0b08123217a40147d184b90ece13b20e0c4ab216a04fc6ef8041091a04a409d8fa3207206e40668281086e244485f834321724304300808b08d242ac15d81c08523466485b8427147a12ec25b8fa3217a076c29d4281819a010403c86a50eaa29c41fa90b70792466212ec41f216d09562da90048317062c1fb4233a49214220cbc1b902af04cc7d1406fa5321dda012c64528aa4b8c33f4017832e097412a801702ae0bcc119819700de00945f1821f1c7210b439485c10e322f64148425d85b209540ab801700de1f2c39b91bb0502495a12ac255002e0c341198197003217442ed4255846616ac00b8157032e01bc16c81b584aa2f643504157940201bc13d8197004e055a0cbc06f04f628041e885f5132d005e00b832482bb47ec5b4848a804b08cc1774017802e17042c48e750bb5005e17c80171d0a176a00bc06f0cde00940ae80170d3610f410f819727490576500866f0c624624140831b274a1edc396925702ad00960378a010cde0c6c10f82bf087629e4318815d05da495c12e872907da1c64012842d036900968e78869012a0664012842082bb2804037827b087617d40ae42bf80de09ec50082bf02ae17d41cc91cb002d0afe337806f043e495c39487b30afa1524176842d057e31741e842bf857e183a17cc06f04f628041e885f505f22acc3f6824702ae0a046c242f98c7219543ef87350e4a2804037827b07a217d411985ab02ae495c38e83ee850301bc13d859b1ec6) (ReplayFast.packedGroup 6 0x42dc1e9803b1e5a04ac6ef812f007a42ec09b842f1d5a02bc22e8755219642d2006c005207200240e690b7001a00cc85d84b7217a07d48cb876d000a40e40e6800f21d64ebc98d4033800a40e40978008801b001481c8009025e42dc85d84b7217a00346ef90b7217610bc00290390012073403290eb000a40e419580331d5a02340204065a176464c3094041873e15da019c0052072003c85c90b707a6119428491970d4624dc27387511216111a006c005207204ac004d0b7000a40e47d1800d001212ec0a290ba801300347d190b7006642f4002903900763cb40a290bb057e0022019d0b7001e42e41e984651f46010420e80330d9e1dc422285510ada1b543a0800d00763cb406a806b01163434860890b0bee16842ec922720da012434481fd00ca0204802406580d6003c85c808b00763cb406a83d300921a240fb8005207207442328771088a17542b684e7008e42cc0e2806503ea00ec79680492476001481c8177031e3ab410c809e80cb0e941c1833d03e605c2023c3551d2d00ce00790b9216e3e8c1e98465001a00ec79680d500d6001481c808b106a06fc8f790bd200a42cc913906d009200cc22287730d1a07ec49b90a48067003c68585d50065010601d8f2d01aa003c85c83d308ca342c3b087650ee216a42228835037e47bc2ea90bd200a42cc019c90b023a0d5433d8210801b3e8c85b800f217200ec7968ddf007a0104019800d21a900ce02080331bbe3e8c00790b9216e119421890bf00763cb406a80052072003c85c808b1a16117422d8679012a3ab4063921d2042071480290b303220ec447640418066377c7d1800f217242dc23280052072130c85e8041082a10c48cb90bf09ce02542b6806f2181010685b80052072003c85c919709ce11742b68ead04661dca019c03b1e5a377c01e8fa301aa003c85c90b707a611940029039216a24440f590bd232e139c2b687730eae062a006c7650ed216a435680ab1d9d00160208075000a06f400790b900763cb405680331d5a032441f81a10d661abc296921f001a408c032806d1f4500ce0208075008e00140de800f217200ec7968033216e043c05f8079243e04244884033806603ea03cc07500763cb402390b5009600140de800f2172043c05f9231249201e2056c0fb001e42e402390b5079a00ec796800508ce04a47568033216e474c09c407980f243540568dde8067003c685803282530f3441f856b088500ce8cc83e5004600cc22f8679033204a209cc075001e42e40028467037a022c035810f0d7503ee00790b9008e42d41e6800500763cb480284ef04ea1b843bc81de816702cc07d412982e64d6c05441098266069c17740b58b9e1392020c00f2172011c85a800503c200ec7968d0b2176042480280b509ce01046c8817506ce492c09c40b5a17600ec796800f2172001402390b50212401423383cd008202d43cd820c816b074c295800f1a1612dc9d790b72332108c1f293b51bda2ad405a410981ae05e427792b30167240c13a4075821201d46ef82af015b069c0024075808e42d403a8437016501d60238075056600ec85a800503c202b485b9199005e0314094814a815b02b400790b908ce102c2b38377016504a600790b903a643c412a4109815a00ec7968047216a012c00790b902123e8c0948ddf027e42dc4888212827f0acc8cc802f25de42cc16390c0825304247d182b3008e42d401d8f2d0252035c802808f03a61f6c85b8a3d084e053a094c129214a0b04860412982123e8c09490ab0566011c85a800500763cb404890c1058e42cc0ec87db216e04fc140814f826642ea09fc03b1e5a05dc0c092551d5904a615d90c0821300ec79690230212377c0ab815a821316a435480ad008e42d494080b3a17e02563008128808f078401d804723f2052a023cd0b23f20254802804709ce36448c48174808f04248fc8ddf012a40140668065001e42e40028467037a022c20f90b70166105402392590f3a17fc86040b3a3f202548028047001e42e48fc8ddf019a01940028467037a022c361879f0a6d011e0e9808f008d02566ef803b1e5a003c85c800509de1fca036c1331bbd011e15980c4800b003c85c800508d24302020c03b03c2053a002c005218100268fc90b4800b001485981bb001e42e4045803b1e5a0b1c00490b500823ab402180c9008e04fc032806c808f002485a8047217602540a98dde812b0104756803b1e5a06040648009216a001485982c70376003c85c808b083e42dc03586bb2476489c04a885080db480403640418012117485a4009800a42cc16381bb008e42ec00790b9011600ec79684990082377c05980090cb6056a059c00f2172022c02390bb000a42cc0dd82c70082377c01d8f2d009e3ab406492210d7501060328435019a48040204005808e42ec00790b900763cb40b090b5009612641e680051bbe10d491b8040800b430401d8f2d02c242d402590bd03ba23a485281e10582001421f808f011a40140d480b31d5a1ffc2de4005801e42e485285df216a42ac913906d276600143894161827e011c85d810902a710bc12e410980763cb422e8ead03020c6a023c109217a003c85c8047216e1194035808b00763cb40a990b5122210a40cb90bf0c0242ac86080d105761aec91d883f02b7013c7564153a17a042400790b9008e))))) (q (q (q (ReplayFast.packedGroup 6 0x5840b4833b08460024a2a402980524d0a004ca41007605840b4833b02ea0e2c0048109149e29ac24680170a563cbc2658149079e05cc1f6864102d505d60ee93d30c0505ce1a5852b079e0fb40b98a58801300ec0b0816906763eac1b881750b26163410b82270c46156432f84cb026a138c0a08a4f120e14ac004905702a209dc510858324ae1c8c3c38181167a0dcc5dd418194624b0c1b98b2882eb0fb41b8803b02c205a419d810906963cbc4838017149e132c2958175167a313461682eb0cca190c8d584730f0a0df439685491c62085c6b94175946205ac32082eb06e62f7c510836502e630bc4eb86650aa241f4557837c82e7453420a832f17da05c62a8854282d72ca43f1877a82d305a44728a6e82d3006460b801908a64baa0b0c03b0b8217442e5816114de0064009821724662cf431c86550fbe1c94182870f071505862e885c10b0a162c0b08da112c505865378a4126fa055a06dc7b9149d00ee83285d114de00ec17280db02c239ec5894161877e258a06dc16101b6170431c83690f72293c0ab80f71e562c3a0b0c161138615cc0ab8a4082c339ec42e40dba0ca2cf431e8beb01b6279c2e082e506d241dc293944f077e293c10b838d09ba056e3e88a2081b72fac2e08b3d01b6055e00b8879149d054e2ae947b1329053e2298012827f18cc1dc93768273155c9be8271218d04be319919e825b03dc52741278c721f4a091c52505e9043e7988d8107b60ed2084c4e31e5d033e7b590670ebe38d2025c0430096358a063d06720be10ac6e340b585da2bf2057c0bb0aea2272056c00d08a102ae11f832680ff37e4602801880c30bac2af40598c761f42014c267218d00561bb876e801f29e45308415149100360558521001a08ac83b8263001e00a45f48507069e3ac2007c00d015614842fa822b001e00543198f7b00c208a4016882b08020b0c5b491f907c203145968aef09ca031a007c52b0a42003405585f5045641dc3198f7b04c647ec04983a307d201642c385d1001e0bdc799405980b204a41034059840a02ba00ac05908c500361318521002a18cc7bd90771f3602ac03f800d02d60d3c05680291d62141a056c08f13821744290852b0d4e003e00c8a1714f6281451c86650be6003a006c521002a18cc7bd807f00323e6c05580ad016a285c0068a04816b381c29086331ef600640568a7926fa16441f68a1714f629244b58a570cca1544175851b0abe2982056c5d11ae6164c3148453263501fe03f8521015a38f41ca93a8815b0bdc290801520ee114c1fe8405015a38cc98d835102d63edc01b40ad8a42005483b845307fa101405680ab0c4a18a4281812d042a4aac5778272815b2014701850b0a0e00dc1a8943680ff00547cd8e0728264aac6fc8e070c661a9c577864d00fd005629080ab015a049c0138109019e112401483a3016a3dec0918015021e0e5477f410f80520fa4087882b08ae04ba087c0b5021e189c323824f06c1043e156891521c500560918521015a049c067802908920e8c05a8f7b015604240878019002a125a09bc9f1043e284a091cbdd015a049c067802908920e8c08480c5024618041cd82d4825f006419d896b1e1e40ba091c123025310fc30141239dde2b3a087c0cf015a049c014844907464aaa07dcff106c1000e001814a819f02b4084852101f6030c0b480cf0db6142a084c52101dd03ee0628c77018a02b409380ab15de2b3c31381310c8a1eb419d88d30032125c84b40ef803a50b424240cf82d2399c5f940b58cea18841af40ad815a11340148539016a033c0988ace819f024406240c78242053205fc51b0eb902d605580ad089a02bc1358091161a00a2057cfad0c0502b629080ad0cf20d441a6931b0c4a19fa056c61f0a422fcc30d8091080d02ae055852106ca19e483b8e83181602b413080c4815b18841b2887f0ff102ae6f183650a42141433c83650c423b04a1888e906bd027e4dc8efc812b02a47d74081880215cc5e8407983ca400c32c83710d821f9a03acb13239501be76e892e80db14a41b680a703622f32032caef16224ea2020caef056d00ee4e18f30806717441a540159796223a007c96b05d629bc349919d20121a3c78e8a56801b0c34311800d267a0cea006c55714f617cc2ad862b04f600cc7a386230cfa14ac0aa861d0c52155418690e3000a0bac53c86410aae29ec332862b0a922984814800d0b0a19e428784ff002a299c00791c28067188c99e8a390aae29ec33283670cfe25ac1b88d5d14dd003e239847714ae24f4533400da1de0632004c0bb03ae03bc01b4005800a00248cc83e5084600cc85a800d1bbe00ec21b8435217e42ec15280b4800b00248cc802300763cb40068ddf000a40e4685800f1cde14240678ead2156117c90292df0151003e00790b9006642d41e6803b1e5a00346ef803d034900ce20f8008801b001481c814523f2001481c82dd217642d4006922720da056c01d8f2d01aa019c00790b9079a012c045804100661a52020c00f21720f3401d8f2d0932012c020821b07f101063ad80338e42048a006c00d00763cb485d90b50932003c85c83cd0096001481c90bf101610cc0278ead07ea1d4c3ac86cd0d96436c44490bd200a0744415838925a6118a006c00f000a40e46858529238a118a004c00d000a40e4004800f2172) (ReplayFast.packedGroup 6 0x62431881eb0a3e4d6c7b0889483d7077c0c4812703d622cc45c932f01ee1b9c3c08831117d07ae0ef81c50c62049c1b2935b03d6225c44d932f01ee1b9c3c08831113d07b69ad81eb9f1e13fc6fc41df823a07140c488150c62316a0e9c8111c62208410b878108e6133482391ab0a9215c41f685911059062608e8809038a06247b781d883130624043808503a6293a0c4c1891bba4cba0c4c1c5023a049c043808511a2205c28c88030e761ba42d281891ede232a0e9c4831005071609388d7023a20dc043893f265e1b8c8e481c503a624c20e2c11d106e049c46b893f265e1b8c92088030389075657284d083a745ec48e411d90f6049c08e419ba236414c1d39100823b4774a2a819b0e3e04740e9845709c1074e322863123960774280419b823a0ef4a2a411d8e3e18c408e819b23961c7c322808701160224809849305a224020cdc199033504768e58645010a022c0448ebf0ffa18c437e82d103aa04741ba41c7a6521e3c2d24127824e071c0e9887a83b34dec40141d391b6021c04284e303a6242447088f308e6469c46088030e6e1cec3c086e90b661694493844b1045074e19c88db09c607343cb873d1006469c0e687930f121e0445c88bf116a11d429685b3098a230c1008870839b021c045932922e223ba0e3c127010e022c49f892111b6243c23b81c709c6005c27c8e2b0f2e288439e8802838f243c23b80870116143c27c87970e7a200c8d38a20838b00344634127810e02144328127038a231c40187390e761c6437481c7106e14642d28189120a03c449e81cd0c6a147c8cf8890839b021404484210802252a0e3c1c5118e200c39c87c10896252c99b88dd12a107161b1838d123a071435c8836838b021c0429157120a03dc6ed85a4824f22b4404851910121914043808523e6469c09388030e761ba42d28852824f19148f98087010a22e407b85a5239a191499e88b51172049c45f41bfa8060ada07cc0f9003506f6290919e83770e6c1308b17121a0d720dccf17045d06de51c896b03ca29ba0dac01f00624a4a0bec66702f906c631f8643142906b64228e3880b7102402d82b082f3108c8944127899e38ba082c8630cfd037e06f87ec812b149445e810b08020414826809481bf05e407880df13721fbc30885f1099615bc38185b1042e049c07941798996037c4dc81a502f21fbc4a38ee907da44ca0bcc1a502f2037c26589b92266042c3f783ed1dd2251a0bcc4cb0802222a06fc1a501be05e423f84d70dbd05e600b850f099626e4a169389209a03c41f687ef0df245b468789470e060ffc10b86370fa5037e265850f002e040c25a83ed034a1fbc33789b9080205e403180df1d723de491484d7050e1edc10b8acb063a2eaa0d3c7331441069626f84d5147905e620089468293495c5104129a10a05e4399410fa60a237a067cf4308024bac00c40cd89d2442a063c5890ca901dea0a906b002d01a62ab8ab6808f3a14271801705461744087806902c20d1c06385d10b1a188c3308149028204d40a3854925d6043c26580cd00ee17442c686230cc2156c2a492eb019e164c10b82eb0c8646bc71887230e561a643d384730a8e14fc5298047097e12f421b8d9a819b210c59640c782c2174426583ed018e4e446b985490c46198403bc0cd019e043c3188129142a283403b855e8253033c2e884cb0c860bac094894114a61c045268fa702a228740da89f8825329dc2a18a54819f199c3328be520962992066ca2b141228dc23991ab0cca0332063c10f0996085c06340cd8f064172063c5d1069605840638a53141a295417586650aa238c4380872d149a19c40a885f313f1031e1f6863123561e14396830500ef4624426406989c6005c15185d1068e05848d784cb11ca0d2c0a38149026a050403b80c70c7e01a4066895d12d20bac23986650aa2157c30c83ed0e5a38242c940cd8c7e07945158a3705d611cc84486650d8901a650481e512a9011e20a8f6b019e0cd48698e350d4606e406686cd246a323c35f83cf061e1c0413a9025011e011c09490f7192214c403440c7946a07944b34077818e0fb422e8077082a259c50a8c5914a501de833903d1b823e34405833f0e362d1c647904915d201da063c8d5018d03f608280fd072e2b2421c41a183b605348fc84b5096219dc5ff41978df621820c7c61f035901a603488a8831b1bb4384404b801a265a01ec03d0095062e28992f48303144c2504123a5ae048a0bad2d710b905ce332833082d702442eb41698a361c320b0c0630102213c5964125824a018c0b0895b01020cdc50582eb0782174426583fb0b260fb45ef416192b6085c0928a4102c2282c718872b0f4e0bac040816903ca1c9c1b889070a563f5426583c082d30ce45144161866e0202092c081024a018a040c169148229240b581730a4a018c7ae8401148a18e432a87df0fba1c946d681611436003451f8081147905ce524816b148228ec26d83df0cb2256c3ef87e90e4a1cd43a78063149228a442786331b421f148c489f7148a286c31c925707de24b41b893a9141505a6524816902d717042c489b914160bf403185730bc2100410b8ee11bc905a6524884f00c61f142258a451482256c31c83df0caa28ec3ef87dd1e8614942008725143636b40b0d25720e2085c9bf403b8e0a05ba004c10f0076)) (q (ReplayFast.packedGroup 6 0xdc39a8725100600fa01bc037018d004600881ca807f38c444a40378e4a45d2008c0010e6a1b940e280db0106021c044803f002203e402b855726fa085c0388127018e182431b860b006e1bdc1a488c080e31b9401f800101b6004407c805700e221c431c80c70caa170406740718dca00fc06d801101f23d7402bc123015500fe01f800101b6015c49a828f1225015e06d8dfd014221c201fc139038900ee06d801b039900460558885265e2032000c1a3007604340008011080208aa008c10d0e4a000410b830b01e20c1430b803b127a004442f80378f221c54043808b010a022427c866f0a2a0a4c406401186ce11bc1154001821a14940e2803b0c6a1c940008403002636b4008844d23121e4438a80870116021404480368023149439284031b5a1e4438a808701160214044801106f6015c49e8037807e10844408037101900fe043808b124e20b401bc51509f100060e283210106043406d852500761cd440187910f5e07142ea80870116021403886150c2e0bac01b826f082202a494487f5026a0fb42c4803f01c20004181857f1cf2249c1aa84fb1d520ca475040e18a4a020c0e2803704de1fd4043808b0342116478a8303200102a601b8083038a09bc2db40378106047405484e101c2039401b40a98106039401b80ff015104d60cd80da823b1494041811d026a116407287f48337006c45541358116022483d83031e81047604280891d360c0c00040e5838a020c0188565063101c608681c5010601c4314841104de17a40e24071821a1c9418380f12512020c03885250076071496384b3023a09bc01b80e508b2066c0d08134833702ac043808b2036461c1aa8163033e066a072c087010a039474081a186a21ee2072c083038a09bc392830701e24b1c03880e5026b04d445740e58106071413780370e4a01c431a86e506a20d540b180e50342181432685ec834302ac06d801b024720b49978934823b04342928725060e03c4259845d010a022c0448ebf0e4a0c1c078852508a612ca038c62d05d20c1c078856101ba0bfa01dc0ab021a1fa43a78725038a020c13482cb053e07141b2807101560474134821706160c1407882e926f241641ac8371075607849d3803a823b04f410b830b01e2048a086c735038a072c0868803117201c408e870f11f5047606d810d003616240e587e90e9e23cc3c8872501b6021c04581df042e0c147bc86170cde13e2086c1cb0fd21d3c3c886e5038a021c04580852652074c0ec810d034216941348823093a2462086c217038a01c422687350e4a1ebc06d8305023a071c00d8615207e162408641d98116021c3c8932903b2249c0efc1c501b602ac0d088f50035076639a81c501b6022c042844d00e2071c08e801b014e513c2c48eec83a7072c04580870f224ca437280851b42074c2d2882283a7098c0e241cb90a61e44043808b26520714025885e838b036c05583a50032020c03240f58b8e018a055c0ab01b6021c42f886501ea2162092c63b113d02ae0e2884b0156072c319945d01b6049442088650c7a4e020e5c0db10960c9c43541c58eda212a055c84b0fbe0714055873503a6072c06d411d8e6a1b940438085100604720e9c00d038d02ae05587de839b38c445540ab8f7a1e4439a80db0156071c0e5c76d064d071e40188c283431e4439a80870116071c40181a0838f1cd440188b88157036c043808b06c6071c99b80ab12564ca43dc88fe838f0d8c043808b124e4ca43dc88fa838b07140e581c703de0d8c3dc87df038e1c9437281cd1c1218cc7bd845f082d073604380851022169444d40ad87d602b20e3c0db0ca20d8c0458089071a1bd420980df0f7213940e38801077a43e20e3c3630c663dec37a8413001a022c042835708320f646b680ad08c23baa0e2c7df03471cd4401884683434ca446041278e6a200c39286e5010e021444a88151c62169410b937d117104762d2881481b7036c093884a81b7036c41d81a1023a4cbc432411d823a210437391bb1c121b9c8dd811d108206840e290891c72214c43b886a823b0714742811d043e21aa08ec0db034608ac0e280db023a022c04283371c86424c74f939708b21a1c414806283473a140e241a1823a20220c4c52d22e211dc31f841509a63e0206dc11d0116036c0c481a11046209c41091710f2e1cf44018db9102906860e2818901b6049c0d18921119e4cbc0f286e70dc61ba48dd92410e9a200c460886f114621841d580f106e2138c4839057232e06820d1c127109607144328515010e022c99781e50dc61ba48e4874d205613da0c4c18901b6049c0e3886f039a03dc0d181d91181071e0c480db024e071c0e6c8f3149e232c0e6878f265d071e04380850b4a068c37388a3237642220d1c087011602140e34189802e036c08e80870116208c413881b0cce4ca43c987970f2a46ec39e87d91006205443781d281b706240938087010a077c0f580db11660d948ab88cb0b4a03dc2f740db83be036c0e281eb031218c4093808701164cbc0f286e70dd61ba48dd87ab0e9a21847189089075a0eac078821705ae0dc4483852b1faa132c9c488b906ca4d6c15884ff09fa068c7fa40db838a07ac0ef8189010e0214510836503da1cac37485a501b507b643090891ede293a0f5c189038a18c40f58a21114e0d940f641eb838a) (ReplayFast.packedGroup 6 0x13e760853a808b004c1b2813d0ba2172c0448633008a1d2c2c882a90c56188c437817f20521ee419d801911fa27cc53c40458802005c00983ed0ba2022409e85cb10de006447e8138802705bc027827b0ad21744044816f067605fc38188fd0b96063476b804523f2046c3a580130c46320c0454045a12a00140fc804504463842027c5d102fe1c0c47e80890676172c02784232252058400781830bc600620bfc5d1062e13920b8c5391bed05be3008101820201920b4c04f082d04ee1b4832c811318cc0de80888213278c0c489dc81131064319919f05ca0da473d87a508b6031422f874b011209e2023c64d0b1201e2019d195024d002610b8a5d00122be417692570e5a1fa459e828f14f21744084813b1642103c6d0899080130bac10b8a5d00122d3c92b872d0fd22eec1478a790ba2042409d8da102d1002652e82171c621c8c920803322e6094c8638a5d003229e400485d1008e3cba019c2171c621cac3c187230c860bac0b78a79006627942e88109002e2db45af91ad08e60fb41c386988067085c0b7803314f105be718872d0fd20a3c510416d81ee065a0b5c66725d105a65158baf081e26c20acc5f1282905062e88053824e04ec0b58011015e018400c805307da04ac093801702723cbc09a814102b211cc0138169016105ae03080af00220064530885b165905665f28047036211cc1c58a6d0e1629aa0a0ca0f008e284209dc4cb1e5e23f209cca7914c2285c52b8a7b05d619940b8406182c205b4095834700a604ec05781270022112c27288fd07da005c09c89b914c2003c53c8a1714ae3514868859700c104e68ae90dd22d2003c2d18a53017e259a029c05302c104760628603059a19fa029c5931dea47ec095842500a6049c08e823c8163011c4b14053a3f2163431186330b2616343148052815f3a1409c8aef024e23f412380b1015e05040168ef504962294780816a815f18b4058886f024e23f40a0808f01263bd498d816b015e3c02058c64d048e049c577863301760e846fb853903a2076c34f8333016218ac08d815900ba365a0acc62b0d3a16420a7c3a10da1050657780c48277080c0958ab08273049c2724135949e011c5254133943a021c52a412b90e61f12093c401024a049c1bd812b054a3cfc7b9412b890211ec33f41278f7210040918011015a0dbc79f84811d6d049609180110c4a188c29284010f720d4c79f84f1015a0dba00ac64b0c8a29e4326833b0dda0052091c401024650b4826893d024a050409d860116260f12092c633024624f42408ab70b26188c02ec05d1f2d048e40e80111d6e043608587f106f5004600884010022431c2ab92750b2209c493b805d1e32043406e826d0c4a0ada008d377029e431c13882c30246431c2ab80110dea178c2c893e7095e1062091d275023b2cb427240118e0e49d4596833b218e1f14128800526ee4e5c08e8a7911fa004208ed275165a23f486392750f8a1c1c1289377272e155c2ea865106763d5c00291292276168c16285f90f8e492408e8ef705cd04762ab9103023606ac7084117949e2af45628aad098e2afa086d0c7027e4f9c20c836e81fb25fc05f8ac681e7137c52740c78b12196432888fd0b12196406f940310de132c06386390c6e03cc2978995232a03f49c440018002480a07fd123194a44b2060c0c10495039647485e90c3a4632070c6332505036e07b86fb0611033ea1192d48157103449e40a9822e3cf204dc45b2575022e30082aa81133804a24408785da16fa042c2e10c05014653c89e318522e046078ad90c7e03dc838877d0aa500e661c80f915a5008647882450506420200fc001009e3b648c7922723f2014484b91231eb2007c89e8f21225a11ac04286b30de2008489c8133028a3f143ba9055100e035426180c9057221440f4921d220a09ec1d282b305cd00861e58499084e0afc11d8fc50256415200fd18f004600e4913804f23f2463c00f802300a2021c01091231a62022489c8145035214a48c481d70e6214142314089884e164c03140879eb2448c76c8177100e05fc0a2812b03a2407489c8fc502de08dc2739135233244b421384bb0e2d00868c78023004200e68cc912c8043463c0288f5923f2448c01c801f003a00840278ed90796021c82a80c9011240740eb816f046e139c89a8465070a110a044c001009e3b648c78021003a47e489180511eb2021c82a80c90796489c84b803901ae022489c81331f8a432404d830d0d5e05649fd911d27820012044c4990cb5021e0a29139095a3fb2042d231243e13b489c813303823f12041c5cd12d501f60b7807d00ad01ee530896b14ae03dc862883115fa31bc3c2407187160c12036c53905c5015e30d91ce807f299c537852d14c100ee89e859d225500de078806c8023272c894400181b600043ef8011018e18ec42c40119082036c00087df006e21c46fe886b00220714387883b01b600043ef863d0caa178410b85c1010a02241758bd900f500de06d80010fbe18f432a85c10106106a008c84700021f7c06d80ab0112004431e86a10caa0b5c8ff401180021f7c06d8011024a1952008c089010e35d410b80db0bc204d2000c001042e00440d180d90389000601d8001006e004439281c501b61c3c03981cc8077000401b87251f3600ea01bc0110a6a0712000c00101b6))) (q (q (ReplayFast.packedGroup 6 0xec3918305231a3d5202bc64514ae2984537861b2312020c66240538c8a193450b40218c8a23f200fc8f1004209f4762400b803e022402d80df001601b402f801f089626e402b831700a616441f680af139204ac44c8653119a1f7c045877f05f6026c08b4053803e014c005844b00b6015c18b806d0aaa26e44e480df00be01c4466808b07be04cc08b405780b6007c22580530c66015c085805d094e025202bc06d003e014c319800b0eda015c2c3806080db014c99e405b8022007a02cd25d018d015e5b4891702ba20ca029c01f0022002c20c862700a6015c1b184130f5a09cc018807d1d8201fa02bc0530c6e26e406f86530fbe1e4400f8125002e1934325800b00be113c038808b07be045c52585f3181a42745b740538896007e00f836b0a5235dc02983930cfd014e00f836b001614a433c861b114101467b18148808b3b6c02d401f803e0da40228e83010a014415390f280a3007c022808506d23a0c0f880c4803f01443b683270ade311403180590cae1f7c39287e107ae007c0058327166a05ac52d86f5026e015a00fc76d064e018c0288053008a016491986f901e20c4c1ef8a510f1a14942b083bb25da1094403801f032a03fa02cc32714d1014e022860280a30114832876d11f20e34022809708350116188864b0eda23e41c6889d05b5002e028800b001a0114265811101bd01160298051285a01b48ff80450eda0c9c62a817b001a01647b1815a80b301143b6832718aa002c028942d0ca61f943b5805918be31ec28c82db0c9633bc4f580f100c613ac8b5405980a601143b6832718aa194c3f387a720210146290800b008a003413180b51372037c02c80170eda0c9c62a8051266902d61b48e831aee0b6a02bd2571bca2bda005c0530a72003402282870016015c04b806c80af033c16f400b850e07cc1b5800d00160f1c1db8b1280a7014c290919f100a186c5cb405395221a0a028c9b914b625ec35b8a46808b014c028863328ba01141b1838d00ae19fa022c0df0b82011400b8059027616c40578345011602fc4fc809b8be62952045c08b134217cc4b7408b85da022c2f989688117037c07e897512e6326c4be4071949e02fc4b140598cd219943e685fb0ac5014e09d801080a304ec02940458a3e04bc091400f874a0cec02280331d1213940078178808b285c4b5804514ce01440938009000a1f0c014405194ae3a242e68196808b29bc4b58693008a295c11a8a60808b049c25780048087050402186230aae005433e40438012010c2c6836d07da3cbc2c782170089010e004809b0b1900ee31f87c8805700ec00a804f00123eac044801d005600bc0c980c1084a463c02880591016024c046802b003a024404792d701161b4c0214051805e00242c9821700a2251402cd2d709c9014640588b7147a23ac47384d500b1010e86e915d1de243ec813916720d245947ba80c900860af40ff81c301ae067201dc0151e79001600a80091f56001479e824c800b022419d8005003200540048f3d14f2014401f84230075014602780890032014410b815100e1014600a80091bc2163a00ac5b1002a14ec06d832c802b00240278fab1562036c83b8051011202ec05a801901c6005431180b0802b0024044858d2322005405840e39f56164c2308f9281b7002433b80db0b1e18a431180e3017602c2071d1d10239036e00482a10c05014631680510cee036c05d91d081b70144004862b0b1a0db4027869d00123eac3158089105616348fc83ed0b1e085c18080e701c6052c0a6833b008b2adc0224051801218ac4df858c809f0d94004808500a2036c31586231d9a013c34080e1873a0312027c365009d036e004858d0c66116c9ad40b18c0619fc21f867c80a318cc62d4045899604d412080b112bd0026004805106ca248c0224051827e0022022c0450012161c36c85e880130024022858b0b0e18cc02880e101b6148471e806481c3002496b806481b7031c3ef8725042e036c174830481b7193431792c900c902d6326814e80a3002443780890ba201146d085cb14f200242c58587044a089c2e0863300a223245108b6317262d4c4d1855103ca1934530808b082a02d417484891702442c296818903ce1e842ec8248816b2d8c510870101b62e02028c5d10012368404480450b16161c1128227042e495c39191c900a22efc4da863314c2427406d8bb680a31744022821724ae1c8c2e58a79001236842c58587044a089c3198051189e1544530863f01b641c423b8c3e80a31744022821724ae1cac3d382ed1b4200242c58587044a089c31980510e4e0dc405a80db8a4216bc71e8ac90c9a122205acf53011615042958df68117132c1bf88fc80a3172c2e88a791b4218cc0f286ff138a27bc2a891cf0f72014438089dc801336842e88089008a085c0458009003201c60db8a1705d628e47d88a268013022c03880890b9600240224071808a022c05a8da1042e170431c86550fbe1c9403881a524ea48cc14e872524ae260405f8af0816b3684022858b04b2022c2e8821714ce038406d82eb0169038602292750539022e387808b05d200341b280450ba202246d082170032299c07080db9d1225ac06d8a5681170d9402285d101120cec6d082270e1e006407083651d9a00340458ec109ca00fc47e9136811700341b281bb0189) (ReplayFast.packedGroup 6 0x1fa43a787e70f4e2cec26f8c65131d00e631e800b009200ec00c81030ade195c3ef87350f22500c7a585990232110479f845900722ddc510917102ca00a201cc3731b763e0c88c40298532299c03e8029007200cc03f8b350c9a2bbc49482b680ff01fc0b08a670b8e01f40148039232a48a44418065150d01fe0148a67007246540b0807f0b9202849148ad680ff01f40148a6700724654019807f176a2cd456a8c41018e23e43ef87e906e20e6439287350e9e0ea47a68b7c80fb00a45338039006601fc186801928060204042807d0c1a3102042c0810052299c01c919502c217240508f6524650206533830d02c2171c00d807d808200a453380390a4e01fc33c83670c7a4654246803302ee2ed456a8b7d05da48cc1b985a70faa08743fb8fe301aa02ca039c041231901460209188805701049ad4029853201f45178029187e0144015807d0032031c3ee87df187a034c61c806d0be2027c2a68081144101460148c3f01a6277c03e816100ba30e4039806d0b92031c9d48a210fbe0dc4392873500a100a65338029012a021403980c70fd21d3c3f387a7133623dc5b9409580ba00a403e8019012a025c02780ae8137013c05684010219025e03e8019018e1f7c4cd8b7f07be047c5b38a97001205d204ac07d0032031c3ef8029010a266c02f8b7f07ba2df2042c07d00d900a61768085042e00a44f181e50e4e0dc41b993a9167100a692b872d0fd20cf403e80c7003200a40394085810a299a009c12700262d82042c0850117020c01d408580e625840d2804680e701f402480731669020e2f08703230a4a22040c3ed00ed01fe0058a6680fb002c14c8a6680db21bc036407b801a14ea036c04900e6284a024c30d00e601245d689af00322ee426a828f19de1f7c3f387910f4e03341318bb480930c3400c9403009203d401d86f901e201b460b80b108a61894152406d80921654188405182523f8a024c0510b820c3400c82fd10161704186807313d6012405886030882188c16b85e9186624bc12986a117160e7434185391882311c0f2904e80a30c3403980190c7a19543ef87e70e6a1e443d386f901e201444a189eb0c9200ec5c5816101d2297462084d7019a311a028c30d02a60062013c39905ee1fec13290ad24ee01440134041a47a18d43198673091e0f5430d82db00ca231201dc01700da00844dc80c70fbe1c943bf803b008201ec07b831f0c2101ee01c806d00f619944b4407b807200ec0368021018e1f7c00b87a90be225a2020c03b00da008406387df0072005c03d869113a100ee0368039007600ae0108651015e2bbc00a802b162237da01dc06d0042031c3ee8041007201f44e689ed13d6154431c807f001a267c01d89d880ff278423a907110de267a03ec07b00da26e406f80be80f7002c03689b90002293c51580df00f101b6328805d00820004031d40300b7174c05840418b6200e40318041004226e402d806d105e0192036c00b00da00040ab83df00f228aa02dc0411372018c036800b0002016c5278a2b00f200e44ae405b8082008406387df0efe1ebc4dc806300da00e400b8d5b017e21d44ed404180b6384c000804080b7016c70980011d2209b415b405b801600e4039806300da11e42e086590fbe1cd439280011bae016c748825326764b2a02dc5e50d550146294815f02c6059c047836703662c2c876839b04b618ac05c403980b6006c01080170016000433f9403016219f40ee85c10a56017403d849105a23a442f58c45088219543ef87e70f221e9c02880e517c214fc527818b00710146005805b0036008402e9403000202c42e0867f00f612441688e91188a19543f387a70fbe1c9433e91ed0a56005c2918be1231614fc028407b80b600840008acf037d016e4378c8500b6000433f83a10cfa012c29d406d89ba03ca02dc05b020e0754642405b802e031c3ef80270e4a02bc02987a900b601b42f88a9b00e3160492b406d910e019202dc0f90be629ca029cb5d01f21472024c5c1182e26e2010c00b00310006326864b0c6e0084029800b0032006c0008a4f1456195c3ef87dd0fce1c943c8872f0f4e016c58f8c19180221847188049171e3024296910b22f605f423b878b0392167c18a40018c9a014c00d800b0032008400b864b0c6e188c036866708ea016c32b87df0fba1fa43bf87910e5e1d3c24f85e7088213e427981c30a561a0c1b88071188e2cec4998c2b17723b2c6f28fcf18c214cc1d4823901a20a2c0004071a2e22cac5d682b501ee0bac42b8fee80b7014c326800b00b60062036c64d00160064036805b8022016c014406d8c9a002c00c8b8f02c2192c311861b1bd230e46208c25176a2cd41ef84150bd227843c5918904a6471c61340618c464d2202bc54b0aa23142029c05300ad0176008870f0051015e3228a5680a7014c322864b14f2008432686370c4a015c0148005092a285c1758a6f14c2281453d8081144e11cc2a881730e02494c2208a670a564562014c011001200a202bc64d0c8a285c029805b0022009c02b805280b7193432287c30009015e322864b14f200840068ad900b6015c4ee816d1851016e4f4816d187d015e175894f13c62714333852d24a604242a8844126ee27ba029c0530c8a29d2029c05305d619143258a790a96193430d8a6f14c2295c02b807b144e)) (q (ReplayFast.packedGroup 6 0x164018884d1aba10b40408032804f04540a540059b7201cc002804f014d00160b0800d0052011400c80ad00423a4404c85c50a96009c01780d9042e15fc3da8783206a00140c0402786e217142a5806d07e615e45278a2b004e079439382eb0732016a036c5690cce005c3cc8feb0f020fcc0368a4e815b0dc42ea80ac808b008c1b8801906aa09a40108665035e003403c80291b72013c05385f1008a11d40b080b3051a001405383f30166128a022c045149d02ce3a188d2815b0034014807900320084332804f1b72029c2f8879923761e040368a4f000a0fcc6fa406d814e40d4022ca2b1aba009a011c019039e01cc0fa4019815a0da404480230166011420b818700961154036930b0ba60062036c3690112011420b804b0a4200a4333821704ae005c05380210be241942e08294808b117c036402384ae0da41728089008a008c22e83228167095c27240ada44e05a2055cc95006d0016002891a814f001453a4057800a015a050c005036d027e0028a60801f0014007403f800a00fa04dc00512d502660028a78812f001424b4093800a285a045c0050929020e00280988103001437f4079800a3d4a038c005116101ae002891e80cf001446c405f800a2cc202dc005164901660028a6e80a7001443e404d800a2b8a023c005112500ee0028b40807300144644037800a289a01ac00515a100ce0028a048063001451c402f800a295a013c00513a500860028a7a803700140578098803325140b0400b82e20312002c00b000a00640578020803301740054005800a013c0054005800a002e00d886d00ca0062002c027006600bc01d8005018e1f7c392803112ae002c0238a188063495c10b8082805f0694013c005018e1f7c3928027006200d40188005018e1f7c392802f01e2069a017c02f000a00c406387df0e4a4a2410b8148806b258c09681a68063009c00280c70fbe1dfc4b18031149e1c4452c4031805e009c02e809a805f006c5344027800a031c3ef8725003629a4433802f004e28840a48217011500be00d8da114d1006e01d801b1b7200ba00dc08102c2006c06387dd0f0e1f7c3de87250f5e1624017827b00621484029866f07e23de410b8221006a153475c83ed0a9e00dc01c893d015636b406f80f108820c1c30582f1009a019c03584c9117500e600b8052806f00d400d80c70fbe16243d78eb907da00c4392873301e224f401d403580a6006c06387df0cda020439a8725005e00dc038801b018e1f7c39280350e6603c42c487af00a619bc018864d007100de01b8a2480a7020400d80c70fbe1cd4392802f00a6016c02c803716f1016602c805b010225a202cc05b00a600c4040801b0b1200bc06f80bf180605ec02c8a2c80b7006c06386910fbd014e0b080530cca17c47cf40538102006c06387df0e4a016c00d80c70fbe0204392805324ae2892029c0f100a60204017821712e225a2029c0530036031c3ef877f02c2356c26b803101021ebc2c4866b0f9a253432680f10071014e0b084d70062020400d80c70fbe162402f87a90be2014c5a8864d00f2288202fc01b018e1f7c0ac801b02c2135c018808100a628dc02cc64d0b1201e453640538a4201b401740318102058400d80c70fbe1c943ee802900be00c492b80590126014c2b88f9e8127016400d80c70fbe1c940188735005e00dc040805f012605644ed40938036020406f858914be17c46588a5880b3006c06387df0e4a00c439a802f006e00a404087dd0a22145402c80530036031c3ef87350e4a00bc01b89d680b300a428a854d12d100d60408a24806300ec017801b0b12031c3ef80810062017c4ce8a250be2016400d40318a4a0db405380350ac236cc7d7803107da3e4c10b9250806b029c1b685250f5e03c465382171f2600d47d783ed1d722892040c01b0ad20204a118064810300bc00d803b020200bc292804b052e17ac2f4809308a618a43eb82a480e329541a0896880b71ccc512402f801600ba029c63b0f7500e6240942d127a158406e83ed159202042bd402f807600bc04b836f0f7100be02d801b0b12027c3d7803b0a4e00e4a16808d005e3ebc07c83ed1d72223201cc01b15de00ec02d80c70fc2025c07c803914422a6c2f8816b016600a201cc09700b615a400d8053013e1c9401c85f100e100e607c803b01422bbc06387dd0b121ebc2b487a9015a0fb40898039016712042fe40ad9d723e1202dd403003615a4328803b0c9a028402d409f8fbe031c00d409790de006a04ac38d1b990216333847709ea18fc8e040818a92209203fc10f00fe02046e982891ac5020604082891ad2109c6b240819baa109c6ec407f80fe10d42158685213d01fe593842f21360a2476f4033806600ea01bd2570e66085c01b40418082473a03ec041076501de02080ea80db01048cf406980820822025c0410cf101260208c808073010401489530a22462456e8acb1442153431d8076800b00ec00c812700321944002800900d1006600d800b00722eb40058039160a18f40b08bb909be195c3ee87870fbe1e44024803b003201b40149195009501b626f852d08ee45c48f4844126162f0201cc039001600ec03e8af71e9601b203ec161001600e419e807d003217042e38479168501f601d8161007201f459d82ed09be04dc6c5407d9676137c62a8657232a) (q (ReplayFast.packedGroup 5 0x2aa00fc2d7005a001c001864d0eda007c02988390b8604146fb81d7035e00ba012c02d004a001c001864d0eda465416b8e3f005f029c01085f1013600c402c8f89006d00b6003800328062bb2012c0070006007c00d800b0052025c02c85110155007e0038e750005002e00380030c9a002c71f80528017001c0018aef0016001c2e18002800f007c1b287b9000e0e74011c0010cfd007e3018007073a1a0c05d80b10c4e030c3458361103e01ba003c007073601ec3414007800e031200ec0971bcd001e0038011809e0d9474140078122023c04a92af05ce500c00e802d000e085c1188043024e00840238071002e19942f98e1e8007004414c8011008614840778011168e01d4020803306de009c21181610a42008c1318645008651548e580b1004a090c1b885c1056608ac025800308e212041f4848701da118c02a83ed1fa2007c0a3803d045605846ac8ea5085e00bc7b18137035a136200fc22b003e00f64fc8a0313fa0a344ff40038a560dbc21185210c8a000c0c88e990a1a114c01e81450286198a01ec01703c208ac0bb816100b600f4031814700fe27e44fe89f513f61334574406384560584424801f01960d6a001c5390a560dbc2908063275e0ef47fd846323f2000a031c161035214340788453013a016e1158f7100b6197403f89f113f227f466289fa80b708ac8c984cb1052005c7b1853f0f462134a25404b8332115c05184a8806700442908dc300660b840124033802214846e180730c8a009c01182630086223c3019455004a14e441580bd00660aac0528457090e01dc25440338c8a489c38281210066120403481b880671ac4001402384c6004432284931906097c3a280248027009c1074011804e004412786ed235e19fc000801302610046013801100e6006419d80a10132108c0b08093013e105401b8031001e41441b988d30ba6008c88e4011804e026401980110456025c02586230bce4e5c46985d3214241cc2d190a28097004401380628067009c04c80210aa200cc09388d3014e025c0418e65009500ce00b8001006e021c019400f804e003c018404ba4ae00da017d0791d4609fc843402791f2009c16680a91e7a00bc02585b11d060312025c6770542381c41c804581de14ea017c8f9152223e49e880278c06173c054802700a60312013c6030b9e02a447c88e9005e0e44577833b004e489c00f82ab0065009e30185cf15de23e41c8833b05a602f405488e90b9600bc325804500460aac0c78187036a01f401340458456007c019402f91f20dc432580a9011a1f140588bcb014e170403280c508be115c0258391159e4c2c04580210be2) (ReplayFast.packedGroup 4 0x50006010c000852900ca515405d80448007001c013800b0006002405785d280170144000400980e60002002c00100a2000a000c0090006003400280090c8a000c000839d1141001600380270ba60044004800e80031a0c00091cb0022002419d4001816e00a40048003000a009c005805d0cfe004c0f180fb2396189431180010cee09bc04c85e70d7a110429d81db02c2029c2a58015050a00ec0c4805e8017001400385c10cfe00043228127004201e40054015814e024c10f82eb009a1c0401a40118012000c1c683630f72008a004c009000a4ea43b683990091002e00e80a6801319dc32693a90cfa0e84020853a800b00140058aef001206fa005c0050f86000a004c64d00c2000a002c00700121704013800b0c4e193400086450006001404c80210032029c02b8365005650c48ab850f02aa00a404f809b00b200fc050917b010a06143c983030f623be2005c00b00062b3c00880e10cfd002e00380090016009c2e9400b80163d840038009091e0192005c007001219dc7418064800f180c016800b0052001c001802705ae005c02180af002a022404c80211bee15441b885c300ce00e403583a908ee18fc8388746802f001c001864d1c7e007c0128017005a001c001801b012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32449 : (runProg 6 (evenMask 217) (s32449,get4 s32449 0) p32449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h84 h90 h102 h104 h107 h119 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32449 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3903 u20 20) u84 84),Z7314,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z5068 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1755 102),(R Z5755 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6832,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4223,(R Z7512 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1080,(R Z5210 u100 100),Z1080,Z1080⟩,⟨(R u121 Z2115 121),Z6038,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6922 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4576,(R Z7691 u28 28),(R u76 Z477 76)⟩,⟨(R Z1282 u90 90),(R Z5434 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2332,Z6374,Z2332,Z2332⟩,⟨Z3501,Z7047,Z3501,Z3501⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨Z1574,Z5564,Z1574,Z1574⟩,⟨(R Z2585 u58 58),Z6742,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3710,Z7180,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4087 u107 107),Z7377,(R u65 Z22 65)⟩,⟨(R u26 Z884 26),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5784,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2953 121),Z6854,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R Z4336 u107 107),Z7550,Z290⟩,⟨Z1113,(R Z5238 u107 107),Z1113,Z1113⟩,⟨(R Z2161 u58 58),Z6122,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩,⟨⟨(R Z545 u107 107),(R Z4623 u112 112),(R Z7744 u28 28),(R Z545 u107 107)⟩,⟨Z1374,Z5468,Z1374,Z1374⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6486,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩,⟨⟨Z692,Z4975,Z692,Z692⟩,⟨(R u127 Z1598 127),(R Z5610 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2630,Z6761,Z2630,Z2630⟩,⟨Z3758,Z7213,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4131 u20 20) u84 84),Z7421,(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R u57 Z3033 57),Z6881,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4391,(R (R Z7596 u28 28) u119 119),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5270 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z6198,Z2204,Z2204⟩,⟨Z3388,Z6978,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z588 76),Z4674,(R (R Z7768 u28 28) u119 119),(R u76 Z588 76)⟩,⟨Z1461,(R Z5492 u112 112),Z1461,Z1461⟩,⟨(R Z2477 u64 64),(R Z6626 u119 119),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,Z7112,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),(R Z4997 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u128 128),Z5638,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2666,Z6786,Z2666,Z2666⟩,⟨Z3806,(R Z7251 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4160 u20 20) u84 84),(R Z7467 u119 119),(R u65 Z71 65)⟩,⟨Z1051,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1051,Z1051⟩,⟨(R u102 Z1968 102),Z5971,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3119 u128 128),Z6899,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4483 u100 100),(R Z7633 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1212 120),(R Z5294 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2264 u12 12),Z6286,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3449,Z7012,Z3449,Z3449⟩⟩,⟨⟨Z629,(R (R Z4913 u20 20) u84 84),Z7830,Z629⟩,⟨(R Z1499 u125 125),(R Z5528 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),(R Z6721 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7148,Z3644,Z3644⟩⟩,⟨⟨Z758,Z5030,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5681 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2740,Z6809,Z2740,Z2740⟩,⟨Z3860,Z7279,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4051 u20 20) u84 84),Z7325,(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R Z5089 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z5762,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2940 57),(R Z6839 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4234,Z7518,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5215 u112 112),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6066,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6932,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4591 u107 107),Z7705,(R Z491 u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5444 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2344 u125 125),(R Z6398 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,Z7056,Z3517,Z3517⟩⟩,⟨⟨(R Z677 u30 30),(R Z4957 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1581,(R Z5570 u112 112),Z1581,Z1581⟩,⟨Z2596,(R Z6747 u119 119),Z2596,Z2596⟩,⟨Z3719,Z7191,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4096 u112 112),Z7398,(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1821,(R Z5794 u107 107),Z1821,Z1821⟩,⟨(R u121 Z2961 121),Z6859,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4344 u112 112),(R Z7577 u119 119),(R Z294 u72 72)⟩,⟨(R Z1124 u118 118),Z5242,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,⟨Z3355,(R Z6958 u119 119),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z576 76),Z4628,(R Z7750 u28 28),(R u76 Z576 76)⟩,⟨Z1388,(R (R Z5474 u107 107) u112 112),Z1388,Z1388⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6542 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3568,Z7095,Z3568,Z3568⟩⟩,⟨⟨Z699,(R Z4982 u107 107),Z699,Z699⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z6769 u28 28),Z2642,Z2642⟩,⟨Z3763,Z7223,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4136 u20 20) u84 84),Z7437,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1902 102),(R Z5839 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4416,Z7606,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,Z6218,Z2213,Z2213⟩,⟨Z3415,Z6984,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z592 76),Z4680,Z7780,(R u76 Z592 76)⟩,⟨(R Z1472 u30 30),Z5511,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,(R Z6650 u119 119),Z2507,Z2507⟩,⟨Z3615,Z7121,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),Z5013,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5665 u100 100) u112 112),Z1659,Z1659⟩,⟨Z2680,(R Z6792 u119 119),Z2680,Z2680⟩,⟨Z3823,Z7257,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4166 u20 20) u84 84),Z7484,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6903,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4492 u100 100),(R Z7644 u28 28),(R u65 Z428 65)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2300,(R Z6310 u28 28),Z2300,Z2300⟩,⟨Z3456,Z7020,Z3456,Z3456⟩⟩,⟨⟨Z641,(R (R Z4917 u20 20) u84 84),(R Z7851 u119 119),Z641⟩,⟨(R u126 Z1541 126),(R Z5544 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6727,Z2560,Z2560⟩,⟨Z3651,Z7154,Z3651,Z3651⟩⟩,⟨⟨(R Z779 u12 12),(R Z5040 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5687 u100 100) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6814,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨Z3864,Z7294,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4063,Z7336,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R Z5768 u112 112),Z1770,Z1770⟩,⟨(R u57 Z2944 57),(R Z6844 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R Z7524 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),Z5220,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2143,Z6086,Z2143,Z2143⟩,⟨Z3323,(R Z6936 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4596 u107 107) u112 112),Z7712,(R Z515 u12 12)⟩,⟨Z1358,(R Z5448 u100 100),Z1358,Z1358⟩,⟨(R u62 Z2351 62),Z6422,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3524,Z7060,Z3524,Z3524⟩⟩,⟨⟨Z681,Z4961,Z681,Z681⟩,⟨(R u127 Z1588 127),Z5577,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2611 u118 118),Z6751,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,Z7200,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4102,Z7402,(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5120 u20 20) u84 84) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1828,(R (R Z5800 u107 107) u112 112),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6863,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4364,Z7584,(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),(R Z5250 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2186,(R Z6166 u119 119),Z2186,Z2186⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z580 76),Z4643,(R Z7755 u28 28),(R u76 Z580 76)⟩,⟨Z1392,(R Z5479 u107 107),Z1392,Z1392⟩,⟨Z2406,(R Z6562 u28 28),Z2406,Z2406⟩,⟨Z3579,Z7100,Z3579,Z3579⟩⟩,⟨⟨Z703,Z4986,Z703,Z703⟩,⟨Z1635,(R Z5621 u107 107),Z1635,Z1635⟩,⟨Z2655,Z6775,Z2655,Z2655⟩,⟨Z3778,Z7231,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4150 u20 20) u84 84),(R Z7446 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5151 u20 20) u84 84),Z969,Z969⟩,⟨(R Z1923 u103 103),Z5858,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4443 u112 112),Z7614,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5283 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6234,Z2245,Z2245⟩,⟨Z3425,Z6990,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z596 76),Z4715,Z7813,(R u76 Z596 76)⟩,⟨Z1481,Z5517,Z1481,Z1481⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7129 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z740 71),Z5017,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1669 1),(R Z5670 u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u120 Z2703 120),(R Z6796 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3833,Z7268,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4171 u20 20) u84 84),Z7497,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5178 u20 20) u84 84),Z1070,Z1070⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6910,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z4556 u107 107),(R Z7650 u28 28),Z440⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5421,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2313,Z6334,Z2313,Z2313⟩,⟨Z3471,Z7032,Z3471,Z3471⟩⟩,⟨⟨Z649,(R Z4925 u100 100),Z649,Z649⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨Z2567,Z6731,Z2567,Z2567⟩,⟨Z3663,Z7161,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5058 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1715,(R Z5693 u100 100),Z1715,Z1715⟩,⟨(R u62 Z2777 62),Z6818,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,Z7299,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u100 100),(R Z7355 u28 28),(R u1 Z18 1)⟩,⟨(R u26 Z869 26),(R (R Z5102 u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1788,Z5774,Z1788,Z1788⟩,⟨(R (R u57 Z2948 57) u58 58),Z6848,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z268,Z4330,Z7532,Z268⟩,⟨Z1105,(R Z5228 u112 112),Z1105,Z1105⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨Z3327,Z6944,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z520 76),(R Z4608 u107 107),(R Z7729 u119 119),(R u76 Z520 76)⟩,⟨(R Z1365 u28 28),(R Z5464 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),(R Z6454 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3531,Z7070,Z3531,Z3531⟩⟩,⟨⟨Z686,(R Z4970 u107 107),Z686,Z686⟩,⟨(R u127 Z1592 127),(R (R Z5591 u100 100) u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2619,Z6756,Z2619,Z2619⟩,⟨Z3742,(R Z7205 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4122 u20 20) u84 84),(R Z7413 u28 28),Z35⟩,⟨Z935,(R (R Z5125 u20 20) u84 84),Z935,Z935⟩,⟨Z1838,(R Z5817 u112 112),Z1838,Z1838⟩,⟨(R u57 Z3020 57),(R Z6873 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R Z7591 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5254 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z584 76),(R Z4654 u112 112),(R Z7764 u28 28),(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),Z5486,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 Z2443 127),Z6602,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3594,Z7107,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4993 u100 100) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,(R Z5632 u112 112),Z1644,Z1644⟩,⟨(R Z2662 u119 119),Z6782,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3784,Z7244,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7459,(R u65 Z67 65)⟩,⟨Z1044,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),Z1044,Z1044⟩,⟨(R u102 Z1957 102),Z5958,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6894,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4464,(R Z7622 u119 119),(R u1 Z396 1)⟩,⟨Z1184,Z5288,Z1184,Z1184⟩,⟨Z2253,(R Z6254 u28 28),Z2253,Z2253⟩,⟨Z3441,(R Z6999 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z620,(R (R Z4908 u20 20) u84 84),Z7819,Z620⟩,⟨(R Z1495 u125 125),(R Z5524 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,(R Z7135 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z748 71),(R Z5023 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R (R Z5675 u100 100) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2722,Z6802,Z2722,Z2722⟩,⟨Z3841,Z7274,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4182 u20 20) u84 84),Z7505,(R Z163 u12 12)⟩,⟨Z1075,(R (R Z5185 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u57 Z2097 57),(R Z6026 u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6918,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4564 u112 112),Z7674,(R u26 Z460 26)⟩,⟨(R u121 Z1276 121),Z5426,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,⟨Z3493,Z7041,Z3493,Z3493⟩⟩,⟨⟨Z653,(R Z4930 u112 112),Z653,Z653⟩,⟨Z1558,(R Z5555 u107 107),Z1558,Z1558⟩,⟨Z2579,Z6737,Z2579,Z2579⟩,⟨Z3670,(R Z7172 u119 119),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5063 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1737 u38 38),(R Z5700 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2847 u56 56) u63 63),Z6825,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,⟨Z3878,Z7308,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),Z7320,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z5069 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1756 102),(R Z5757 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z6833,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨Z194,Z4224,Z7513,Z194⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6042,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z6923,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R Z7693 u28 28),(R u76 Z479 76)⟩,⟨(R u26 Z1296 26),(R Z5436 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2334,Z6378,Z2334,Z2334⟩,⟨Z3503,Z7051,Z3503,Z3503⟩⟩,⟨⟨Z665,Z4953,Z665,Z665⟩,⟨(R Z1577 u63 63),(R Z5566 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2586 u58 58),Z6744,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3713,Z7181,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4091,Z7379,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z5109 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5789 u107 107) u112 112),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2955 121),(R Z6855 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4339,(R Z7566 u119 119),(R u102 Z291 102)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R Z2162 u58 58),(R Z6130 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3351,Z6952,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z573 76),(R Z4624 u112 112),(R Z7746 u28 28),(R u76 Z573 76)⟩,⟨Z1375,Z5469,Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z6502,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3563,Z7076,Z3563,Z3563⟩⟩,⟨⟨Z693,Z4977,Z693,Z693⟩,⟨Z1600,Z5611,Z1600,Z1600⟩,⟨Z2632,Z6762,Z2632,Z2632⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4132 u20 20) u84 84),Z7427,(R u1 Z40 1)⟩,⟨Z943,(R (R (R Z5132 u20 20) u84 84) u100 100),Z943,Z943⟩,⟨(R Z1893 u38 38),Z5824,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3034 57),(R Z6883 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4399,Z7598,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5271,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨Z3390,Z6980,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z589 76),Z4676,Z7769,(R u76 Z589 76)⟩,⟨Z1464,Z5494,Z1464,Z1464⟩,⟨(R (R Z2478 u40 40) u64 64),Z6638,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3612,Z7114,Z3612,Z3612⟩⟩,⟨⟨(R u7 Z720 7),(R Z4998 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u128 128),Z5639,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,⟨Z3818,(R Z7253 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4162 u20 20) u84 84) u112 112),Z7468,Z88⟩,⟨Z1053,(R (R (R Z5165 u20 20) u84 84) u112 112),Z1053,Z1053⟩,⟨(R (R u102 Z1975 102) u118 118),Z5974,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3120 u128 128),(R Z6900 u119 119),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u100 100),Z7636,(R u65 Z421 65)⟩,⟨(R u120 Z1217 120),(R Z5296 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2284 76),Z6294,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3451,Z7014,Z3451,Z3451⟩⟩,⟨⟨Z631,(R (R (R Z4914 u20 20) u84 84) u112 112),(R Z7832 u119 119),Z631⟩,⟨(R u126 Z1530 126),(R Z5530 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2550 121),Z6723,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7150,Z3645,Z3645⟩⟩,⟨⟨Z768,Z5034,Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z5682 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2744,Z6810,Z2744,Z2744⟩,⟨Z3861,Z7288,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4052 u20 20) u84 84),Z7332,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5763,Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R Z6840 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4238,Z7520,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,Z5216,Z1089,Z1089⟩,⟨(R Z2131 u107 107),Z6070,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3320,Z6933,Z3320,Z3320⟩⟩,⟨⟨Z493,(R Z4592 u107 107),Z7706,Z493⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5445 u100 100) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),(R Z6410 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,Z7057,Z3519,Z3519⟩⟩,⟨⟨(R Z678 u30 30),Z4958,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1582,Z5572,Z1582,Z1582⟩,⟨Z2602,Z6748,Z2602,Z2602⟩,⟨Z3722,Z7194,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4098,Z7399,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5117 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,(R (R Z5796 u107 107) u112 112),Z1822,Z1822⟩,⟨(R u121 Z2962 121),Z6860,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4347,(R Z7578 u28 28),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),Z5243,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨Z3357,Z6960,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z577 76),Z4635,(R Z7751 u28 28),(R u76 Z577 76)⟩,⟨Z1389,(R Z5475 u107 107),Z1389,Z1389⟩,⟨Z2401,(R Z6546 u28 28),Z2401,Z2401⟩,⟨Z3569,Z7096,Z3569,Z3569⟩⟩,⟨⟨Z700,Z4983,Z700,Z700⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5618 u107 107) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6771,Z2643,Z2643⟩,⟨Z3764,Z7225,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4139 u20 20) u84 84),Z7440,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1903 102),(R Z5841 u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6887,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4431,Z7608,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5278 u107 107) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6222,Z2242,Z2242⟩,⟨Z3417,Z6985,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z593 76),Z4687,Z7799,(R u76 Z593 76)⟩,⟨Z1474,Z5513,Z1474,Z1474⟩,⟨(R u57 Z2509 57),Z6666,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7122,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R Z5014 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5666 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2693 120),Z6793,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3824,Z7258,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4167 u20 20) u84 84),Z7489,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),Z6904,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4508 u100 100),(R Z7646 u28 28),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5303,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2302,Z6314,Z2302,Z2302⟩,⟨Z3458,Z7023,Z3458,Z3458⟩⟩,⟨⟨Z644,(R (R Z4919 u20 20) u84 84),Z644,Z644⟩,⟨(R u126 Z1542 126),Z5545,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2563,Z6728,Z2563,Z2563⟩,⟨Z3656,Z7156,Z3656,Z3656⟩⟩,⟨⟨(R Z780 u12 12),Z5042,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z5688 u100 100) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6815,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨Z3866,Z7295,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7337,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5096 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5769 u112 112),Z1771,Z1771⟩,⟨(R u57 Z2945 57),(R Z6845 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R Z7525 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5223 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨Z3324,Z6937,Z3324,Z3324⟩⟩,⟨⟨(R Z517 u12 12),(R Z4599 u107 107),Z7714,(R Z517 u12 12)⟩,⟨Z1361,(R Z5449 u100 100),Z1361,Z1361⟩,⟨(R u62 Z2354 62),Z6434,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3525,Z7061,Z3525,Z3525⟩⟩,⟨⟨Z683,Z4962,Z683,Z683⟩,⟨(R u127 Z1589 127),Z5582,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2612 u118 118),Z6752,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3737,Z7202,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,Z7404,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1832,(R Z5802 u107 107),Z1832,Z1832⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6865,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4371,(R Z7588 u28 28),(R u7 Z314 7)⟩,⟨Z1129,(R (R Z5251 u100 100) u112 112),Z1129,Z1129⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨Z3375,Z6965,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z581 76),(R Z4649 u112 112),(R Z7756 u28 28),(R u76 Z581 76)⟩,⟨Z1393,(R Z5481 u112 112),Z1393,Z1393⟩,⟨Z2412,Z6570,Z2412,Z2412⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩,⟨⟨Z704,Z4987,Z704,Z704⟩,⟨Z1637,(R Z5625 u112 112),Z1637,Z1637⟩,⟨Z2659,Z6779,Z2659,Z2659⟩,⟨Z3780,(R Z7238 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4151 u20 20) u84 84),(R Z7447 u28 28),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5152 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5883,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6891 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4450,Z7616,Z387⟩,⟨(R u71 Z1172 71),(R Z5285 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2247,Z6238,Z2247,Z2247⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4904 u20 20) u84 84),(R Z7814 u119 119),(R u76 Z597 76)⟩,⟨Z1485,Z5519,Z1485,Z1485⟩,⟨(R u57 Z2521 57),Z6714,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,(R Z7130 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R Z5672 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6798,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3835,Z7270,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4172 u20 20) u84 84),Z7499,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R (R Z5179 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u57 Z2086 57),Z6015,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z6913,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4559,Z7665,(R u26 Z446 26)⟩,⟨(R u57 Z1248 57),Z5423,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨Z3472,Z7034,Z3472,Z3472⟩⟩,⟨⟨Z650,Z4927,Z650,Z650⟩,⟨Z1554,(R Z5551 u107 107),Z1554,Z1554⟩,⟨Z2570,Z6732,Z2570,Z2570⟩,⟨Z3665,(R Z7162 u119 119),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5059 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1726,(R Z5694 u100 100),Z1726,Z1726⟩,⟨(R u62 Z2781 62),(R Z6819 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,Z7300,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R Z7356 u28 28),(R u65 Z19 65)⟩,⟨(R u26 Z873 26),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1790,Z5775,Z1790,Z1790⟩,⟨(R u121 Z2949 121),Z6849,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4331,Z7539,(R Z269 u38 38)⟩,⟨Z1107,Z5231,Z1107,Z1107⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨Z3333,Z6947,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z522 76),(R Z4614 u107 107),(R Z7735 u28 28),(R u76 Z522 76)⟩,⟨Z1369,Z5465,Z1369,Z1369⟩,⟨(R u62 Z2367 62),Z6462,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3545,Z7071,Z3545,Z3545⟩⟩,⟨⟨Z687,Z4971,Z687,Z687⟩,⟨(R u127 Z1594 127),(R Z5592 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,⟨Z3752,Z7207,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4123 u20 20) u84 84),Z7415,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5128 u20 20) u84 84) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u40 40),(R Z5818 u112 112),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z3021 57),Z6878,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4385 u107 107),(R Z7593 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5256 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨Z3384,Z6973,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z585 76),(R Z4660 u112 112),(R (R Z7765 u28 28) u119 119),(R u76 Z585 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5488 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6606,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3595,(R Z7108 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z713 7),(R Z4994 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R Z5633 u112 112),Z1646,Z1646⟩,⟨Z2663,(R Z6783 u28 28),Z2663,Z2663⟩,⟨Z3789,Z7246,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7461,(R u65 Z68 65)⟩,⟨Z1046,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5962,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3107,Z6895,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),(R Z4474 u100 100),Z7627,(R u1 Z398 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5290,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2254,Z6258,Z2254,Z2254⟩,⟨Z3443,Z7002,Z3443,Z3443⟩⟩,⟨⟨Z621,(R (R (R Z4909 u20 20) u84 84) u100 100),Z7821,Z621⟩,⟨(R Z1496 u125 125),(R (R Z5525 u100 100) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),Z6718,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3639,(R (R Z7136 u28 28) u119 119),Z3639,Z3639⟩⟩,⟨⟨(R u71 Z749 71),(R Z5025 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R Z5676 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2725,Z6806,Z2725,Z2725⟩,⟨Z3854,Z7275,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4183 u20 20) u84 84),Z7506,(R Z164 u20 20)⟩,⟨Z1076,(R (R Z5188 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z6030,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3256 127),Z6919,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4567,Z7683,(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),Z5427,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,(R Z6362 u28 28),Z2321,Z2321⟩,⟨Z3495,(R Z7043 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨Z1559,(R Z5559 u112 112),Z1559,Z1559⟩,⟨(R Z2581 u58 58),(R Z6738 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3703,Z7173,Z3703,Z3703⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1743 102),(R Z5703 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2848 u56 56),(R Z6829 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3879,Z7309,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3947 u112 112),(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5071 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1757 102),(R Z5759 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2938 57),Z6835,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4227 u112 112),Z7514,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1083,(R Z5213 u107 107),Z1083,Z1083⟩,⟨(R u121 Z2119 121),Z6046,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z481 76),Z4583,(R Z7695 u28 28),(R u76 Z481 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5437,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6390,Z2336,Z2336⟩,⟨Z3505,(R Z7052 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R Z675 u30 30),(R Z4954 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1579 u63 63),(R Z5567 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2589,Z6745,Z2589,Z2589⟩,⟨Z3715,Z7188,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4092,Z7381,(R u65 Z25 65)⟩,⟨Z897,(R (R Z5111 u20 20) u84 84),Z897,Z897⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5790 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2956 121),Z6856,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4340,(R Z7568 u28 28),(R u102 Z292 102)⟩,⟨Z1116,(R Z5240 u112 112),Z1116,Z1116⟩,⟨Z2164,Z6134,Z2164,Z2164⟩,⟨Z3352,Z6955,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z574 76),Z4626,(R (R Z7747 u28 28) u119 119),(R u76 Z574 76)⟩,⟨Z1376,Z5471,Z1376,Z1376⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6534 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3564,(R Z7081 u119 119),Z3564,Z3564⟩⟩,⟨⟨Z695,(R Z4979 u100 100),Z695,Z695⟩,⟨Z1606,Z5612,Z1606,Z1606⟩,⟨Z2634,(R Z6763 u119 119),Z2634,Z2634⟩,⟨Z3760,Z7219,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4134 u20 20) u84 84),Z7432,(R u1 Z41 1)⟩,⟨Z956,(R (R (R Z5133 u20 20) u84 84) u100 100),Z956,Z956⟩,⟨(R Z1894 u38 38),Z5833,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6884,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4402,(R Z7604 u119 119),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2208,Z6206,Z2208,Z2208⟩,⟨Z3412,(R Z6982 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z590 76),Z4677,Z7774,(R u76 Z590 76)⟩,⟨(R Z1469 u30 30),Z5495,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6639,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3613,Z7116,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z5000 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u128 128),(R (R Z5663 u100 100) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2669,Z6789,Z2669,Z2669⟩,⟨Z3820,(R Z7255 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4163 u20 20) u84 84) u112 112),Z7470,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5168 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6901,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4486 u100 100) u112 112),Z7639,(R u65 Z424 65)⟩,⟨(R u120 Z1223 120),Z5298,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6298,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3452,Z7016,Z3452,Z3452⟩⟩,⟨⟨Z632,(R (R Z4915 u20 20) u84 84),Z7838,Z632⟩,⟨(R u126 Z1535 126),(R Z5542 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2551 121),Z6724,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R Z7151 u119 119),Z3647,Z3647⟩⟩,⟨⟨Z774,(R Z5036 u112 112),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5683 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,Z6811,Z2764,Z2764⟩,⟨Z3862,(R Z7289 u119 119),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R Z7333 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z5092 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,Z5764,Z1767,Z1767⟩,⟨(R u57 Z2942 57),(R Z6841 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4240,(R Z7522 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩,⟨⟨Z512,(R (R Z4594 u107 107) u112 112),Z7708,Z512⟩,⟨Z1341,(R Z5446 u100 100),Z1341,Z1341⟩,⟨(R Z2346 u125 125),(R Z6411 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,(R Z7058 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z679,(R Z4959 u112 112),Z679,Z679⟩,⟨(R u127 Z1583 127),Z5573,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2607 u118 118),Z6749,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3725,Z7195,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4099,Z7400,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,(R (R Z5797 u107 107) u112 112),Z1826,Z1826⟩,⟨(R u121 Z2963 121),Z6861,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4348,Z7580,(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),(R Z5248 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2183,Z6158,Z2183,Z2183⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z578 76),Z4636,(R Z7752 u28 28),(R u76 Z578 76)⟩,⟨Z1390,(R Z5476 u107 107),Z1390,Z1390⟩,⟨Z2402,(R Z6554 u28 28),Z2402,Z2402⟩,⟨Z3570,(R Z7097 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z701,(R Z4984 u112 112),Z701,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z6772,Z2647,Z2647⟩,⟨Z3775,(R Z7228 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7442,(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z5149 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1905 102),(R Z5843 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6888,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4434 u107 107),Z7610,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5279 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,Z6226,Z2243,Z2243⟩,⟨Z3422,Z6988,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z594 76),Z4694,Z7801,(R u76 Z594 76)⟩,⟨Z1475,(R Z5514 u112 112),Z1475,Z1475⟩,⟨(R u57 Z2512 57),Z6694,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,Z7124,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z736 71),Z5015,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5667 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2694,Z6794,Z2694,Z2694⟩,⟨Z3825,Z7265,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4168 u20 20) u84 84),(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1064,Z1064⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3182 62),(R Z6907 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4554 u107 107),(R Z7648 u28 28),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5308,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2304,Z6318,Z2304,Z2304⟩,⟨Z3469,Z7025,Z3469,Z3469⟩⟩,⟨⟨Z646,Z4922,Z646,Z646⟩,⟨(R u126 Z1546 126),Z5546,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2564,Z6729,Z2564,Z2564⟩,⟨Z3658,(R Z7157 u119 119),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z785 76),Z5043,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R (R Z5689 u100 100) u112 112),Z1712,Z1712⟩,⟨(R (R Z2770 u118 118) u125 125),Z6816,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3868,(R Z7297 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4067,Z7345,(R u1 Z16 1)⟩,⟨Z859,(R (R Z5097 u20 20) u84 84),Z859,Z859⟩,⟨Z1773,(R Z5770 u112 112),Z1773,Z1773⟩,⟨(R u57 Z2946 57),(R Z6846 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4315,(R Z7527 u28 28),Z247⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨Z2147,(R Z6098 u119 119),Z2147,Z2147⟩,⟨Z3325,Z6939,Z3325,Z3325⟩⟩,⟨⟨(R Z518 u12 12),(R Z4600 u107 107),Z7716,(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5450 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),Z6442,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,Z7062,Z3528,Z3528⟩⟩,⟨⟨Z684,(R Z4967 u100 100),Z684,Z684⟩,⟨Z1590,(R Z5588 u100 100),Z1590,Z1590⟩,⟨Z2613,Z6753,Z2613,Z2613⟩,⟨Z3739,Z7203,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,Z7409,(R u65 Z33 65)⟩,⟨Z928,(R (R Z5122 u20 20) u84 84),Z928,Z928⟩,⟨Z1833,(R Z5803 u107 107),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6867,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4375 u100 100),(R Z7589 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5252 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z6174,Z2188,Z2188⟩,⟨Z3376,Z6969,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z582 76),(R Z4651 u112 112),(R Z7757 u28 28),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),Z5482,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2423,Z6586,Z2423,Z2423⟩,⟨Z3591,Z7105,Z3591,Z3591⟩⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨Z1638,Z5626,Z1638,Z1638⟩,⟨(R Z2660 u119 119),Z6780,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3782,Z7240,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4152 u20 20) u84 84),(R Z7451 u28 28),(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5153 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5939,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,Z7619,(R u1 Z389 1)⟩,⟨(R Z1177 u119 119),Z5286,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨Z3428,(R Z6994 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R Z4906 u20 20) u84 84),Z7815,Z599⟩,⟨Z1487,(R Z5522 u100 100),Z1487,Z1487⟩,⟨(R u121 Z2535 121),Z6715,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7131 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z745 71),(R Z5021 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,Z6799,Z2719,Z2719⟩,⟨Z3837,(R Z7271 u119 119),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4174 u20 20) u84 84),(R Z7502 u28 28),Z141⟩,⟨Z1073,(R (R Z5181 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6915,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4560,Z7669,(R u26 Z450 26)⟩,⟨(R u57 Z1250 57),(R Z5424 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2318,Z6350,Z2318,Z2318⟩,⟨Z3488,Z7037,Z3488,Z3488⟩⟩,⟨⟨Z651,(R Z4928 u107 107),Z651,Z651⟩,⟨Z1555,(R (R Z5552 u107 107) u112 112),Z1555,Z1555⟩,⟨Z2572,Z6733,Z2572,Z2572⟩,⟨Z3666,Z7168,Z3666,Z3666⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5060 u20 20) u84 84),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R Z1734 u38 38),(R Z5696 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 Z2790 62),Z6822,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z7301,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R Z7360 u28 28),(R u65 Z20 65)⟩,⟨(R u26 Z881 26),(R (R Z5105 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1791,Z5777,Z1791,Z1791⟩,⟨(R u121 Z2951 121),Z6850,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4332,Z7542,(R Z270 u38 38)⟩,⟨Z1108,(R Z5235 u100 100),Z1108,Z1108⟩,⟨(R Z2157 u58 58),Z6114,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3337,Z6948,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z525 76),(R Z4615 u107 107),(R Z7739 u28 28),(R u76 Z525 76)⟩,⟨Z1372,(R Z5466 u112 112),Z1372,Z1372⟩,⟨(R Z2370 u38 38),Z6466,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3546,(R Z7072 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z689,(R Z4972 u112 112),Z689,Z689⟩,⟨(R u127 Z1595 127),(R Z5594 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2623,Z6758,Z2623,Z2623⟩,⟨Z3756,Z7208,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4124 u20 20) u84 84),Z7416,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1843 u40 40),(R Z5819 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z3022 57),Z6879,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4386 u107 107),(R Z7594 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5268 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,Z6190,Z2200,Z2200⟩,⟨Z3385,Z6975,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z586 76),(R Z4666 u112 112),(R Z7766 u28 28),(R u76 Z586 76)⟩,⟨Z1447,(R Z5489 u112 112),Z1447,Z1447⟩,⟨Z2461,Z6614,Z2461,Z2461⟩,⟨Z3596,Z7109,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4995 u100 100) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5634 u112 112),Z1649,Z1649⟩,⟨(R Z2664 u119 119),Z6784,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3803,(R Z7249 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4158 u20 20) u84 84),Z7462,(R u65 Z69 65)⟩,⟨Z1049,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5966,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3117,Z6897,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z402 1),(R Z4476 u100 100),Z7628,(R u1 Z402 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5292 u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2256,Z6262,Z2256,Z2256⟩,⟨Z3445,Z7007,Z3445,Z3445⟩⟩,⟨⟨Z625,(R (R Z4911 u20 20) u84 84),Z7828,Z625⟩,⟨(R Z1497 u125 125),(R Z5526 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2544 121),Z6719,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3641,Z7145,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z5027 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5678 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6807,Z2731,Z2731⟩,⟨Z3858,Z7276,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4184 u20 20) u84 84),Z7508,(R (R Z165 u12 12) u20 20)⟩,⟨Z1077,Z5208,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z6031,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z6920,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4570,(R Z7689 u28 28),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z5429,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z6366,Z2323,Z2323⟩,⟨Z3498,Z7045,Z3498,Z3498⟩⟩,⟨⟨Z656,Z4932,Z656,Z656⟩,⟨Z1564,Z5560,Z1564,Z1564⟩,⟨(R Z2582 u58 58),Z6740,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3707,Z7176,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1744 102),(R Z5753 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6830,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3881,(R Z7310 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4050 u20 20) u84 84),Z7324,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5088 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5761 u112 112),Z1758,Z1758⟩,⟨(R u57 Z2939 57),(R Z6838 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4232,Z7515,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,Z5214,Z1086,Z1086⟩,⟨(R u121 Z2126 121),(R Z6062 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4590 u107 107),Z7698,Z484⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5439,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z6394,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7055,Z3506,Z3506⟩⟩,⟨⟨(R Z676 u30 30),Z4956,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1580,(R Z5568 u112 112),Z1580,Z1580⟩,⟨Z2590,Z6746,Z2590,Z2590⟩,⟨Z3716,Z7189,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4095 u112 112),Z7393,(R u65 Z26 65)⟩,⟨Z909,(R (R Z5113 u20 20) u84 84),Z909,Z909⟩,⟨Z1820,(R Z5792 u107 107),Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4343 u112 112),Z7571,(R u102 Z293 102)⟩,⟨Z1119,Z5241,Z1119,Z1119⟩,⟨Z2166,Z6138,Z2166,Z2166⟩,⟨Z3353,Z6957,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z575 76),Z4627,(R Z7748 u28 28),(R u76 Z575 76)⟩,⟨Z1381,(R Z5473 u107 107),Z1381,Z1381⟩,⟨(R u126 Z2393 126),(R Z6538 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7087,Z3566,Z3566⟩⟩,⟨⟨Z696,Z4981,Z696,Z696⟩,⟨Z1614,Z5613,Z1614,Z1614⟩,⟨Z2637,Z6764,Z2637,Z2637⟩,⟨Z3762,Z7220,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4135 u20 20) u84 84),Z7436,(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z5134 u20 20) u84 84) u100 100),Z958,Z958⟩,⟨Z1897,(R Z5838 u112 112),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4415,Z7605,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5273,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z6210,Z2210,Z2210⟩,⟨Z3413,Z6983,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z591 76),Z4679,Z7778,(R u76 Z591 76)⟩,⟨(R Z1470 u30 30),Z5504,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6646,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3614,Z7120,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z5012 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u128 128),(R Z5664 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2674,Z6791,Z2674,Z2674⟩,⟨Z3821,(R (R Z7256 u28 28) u119 119),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4164 u20 20) u84 84) u112 112),Z7472,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R Z5170 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6902,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4488 u100 100) u112 112),Z7641,(R u65 Z427 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5299,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3454,Z7018,Z3454,Z3454⟩⟩,⟨⟨Z635,(R (R Z4916 u20 20) u84 84),Z7849,Z635⟩,⟨(R u126 Z1536 126),Z5543,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2556,Z6725,Z2556,Z2556⟩,⟨Z3649,Z7152,Z3649,Z3649⟩⟩,⟨⟨Z778,(R Z5037 u112 112),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5685 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6812,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨Z3863,Z7293,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4062,Z7334,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,Z5766,Z1768,Z1768⟩,⟨(R u57 Z2943 57),(R Z6842 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,(R Z7523 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),Z5218,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2141,Z6075,Z2141,Z2141⟩,⟨Z3322,Z6935,Z3322,Z3322⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4595 u107 107) u112 112),(R Z7711 u119 119),(R Z514 u12 12)⟩,⟨Z1355,(R (R Z5447 u100 100) u112 112),Z1355,Z1355⟩,⟨Z2348,Z6418,Z2348,Z2348⟩,⟨Z3522,Z7059,Z3522,Z3522⟩⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨(R u127 Z1586 127),Z5575,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2608 u118 118),Z6750,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3733,Z7198,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4100,(R Z7401 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5119 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5798 u107 107) u112 112),Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6862 u119 119),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4356,Z7581,(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R (R Z5249 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2185,Z6162,Z2185,Z2185⟩,⟨Z3372,Z6963,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z579 76),Z4642,(R (R Z7753 u28 28) u119 119),(R u76 Z579 76)⟩,⟨Z1391,(R Z5477 u107 107),Z1391,Z1391⟩,⟨Z2403,(R Z6558 u28 28),Z2403,Z2403⟩,⟨Z3572,Z7099,Z3572,Z3572⟩⟩,⟨⟨Z702,Z4985,Z702,Z702⟩,⟨Z1633,(R Z5620 u107 107),Z1633,Z1633⟩,⟨Z2649,Z6773,Z2649,Z2649⟩,⟨Z3776,Z7230,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7445 u28 28),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5150 u20 20) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,(R Z5848 u112 112),Z1914,Z1914⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R Z7611 u119 119),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5281 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,(R Z6230 u119 119),Z2244,Z2244⟩,⟨Z3424,Z6989,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z595 76),Z4702,Z7806,(R u76 Z595 76)⟩,⟨Z1476,Z5516,Z1476,Z1476⟩,⟨(R u57 Z2515 57),(R Z6710 u119 119),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,(R Z7127 u119 119),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z739 71),Z5016,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R Z5668 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2697 120),Z6795,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3830,Z7266,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4170 u20 20) u84 84),Z7494,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1067,Z1067⟩,⟨(R u7 Z1997 7),Z6006,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),Z6909,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,(R Z4555 u107 107),(R Z7649 u28 28),Z436⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5419 u100 100),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2310,Z6322,Z2310,Z2310⟩,⟨Z3470,Z7031,Z3470,Z3470⟩⟩,⟨⟨Z647,Z4923,Z647,Z647⟩,⟨(R Z1547 u90 90),Z5547,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2566,(R Z6730 u119 119),Z2566,Z2566⟩,⟨Z3661,Z7159,Z3661,Z3661⟩⟩,⟨⟨Z787,Z5052,Z787,Z787⟩,⟨Z1714,(R (R Z5691 u100 100) u112 112),Z1714,Z1714⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6817 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3873,Z7298,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,Z7346,(R u1 Z17 1)⟩,⟨Z864,(R (R Z5100 u20 20) u84 84),Z864,Z864⟩,⟨Z1787,(R Z5772 u112 112),Z1787,Z1787⟩,⟨(R u57 Z2947 57),(R (R Z6847 u28 28) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z261,Z4319,(R Z7529 u28 28),Z261⟩,⟨Z1104,Z5227,Z1104,Z1104⟩,⟨Z2149,Z6102,Z2149,Z2149⟩,⟨Z3326,Z6940,Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z4602 u107 107),Z7719,Z519⟩,⟨(R Z1364 u28 28),(R Z5452 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2360 62),(R Z6446 u119 119),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3530,Z7069,Z3530,Z3530⟩⟩,⟨⟨Z685,Z4969,Z685,Z685⟩,⟨Z1591,(R (R Z5589 u100 100) u107 107),Z1591,Z1591⟩,⟨Z2617,(R Z6754 u28 28),Z2617,Z2617⟩,⟨Z3741,Z7204,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,Z7412,(R u65 Z34 65)⟩,⟨Z932,(R (R Z5123 u20 20) u84 84),Z932,Z932⟩,⟨Z1834,(R Z5812 u107 107),Z1834,Z1834⟩,⟨Z3018,Z6870,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R Z4376 u100 100),(R Z7590 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5253 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨Z3378,(R Z6970 u119 119),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z583 76),(R Z4652 u112 112),(R Z7763 u28 28),(R u76 Z583 76)⟩,⟨(R u76 Z1430 76),Z5484,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2427 u63 63),Z6594,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3593,(R Z7106 u119 119),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R Z4992 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,Z5630,Z1643,Z1643⟩,⟨(R Z2661 u119 119),Z6781,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3783,Z7241,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7454,(R u65 Z66 65)⟩,⟨Z1036,(R (R Z5155 u20 20) u84 84),Z1036,Z1036⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5954,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4463,Z7621,(R u1 Z392 1)⟩,⟨Z1182,Z5287,Z1182,Z1182⟩,⟨Z2250,Z6246,Z2250,Z2250⟩,⟨Z3430,(R Z6997 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z609,(R (R Z4907 u20 20) u84 84),(R Z7817 u119 119),Z609⟩,⟨Z1490,(R (R Z5523 u100 100) u107 107),Z1490,Z1490⟩,⟨(R u121 Z2538 121),Z6716,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R Z7133 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5022 u107 107) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R (R Z5674 u100 100) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2720,Z6800,Z2720,Z2720⟩,⟨Z3840,Z7272,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4176 u20 20) u84 84),Z7503,(R (R Z162 u12 12) u20 20)⟩,⟨Z1074,(R (R Z5183 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u57 Z2095 57),Z6022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z6916 u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4562 u112 112),Z7671,(R u26 Z459 26)⟩,⟨(R u121 Z1274 121),Z5425,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2319,Z6354,Z2319,Z2319⟩,⟨Z3489,Z7040,Z3489,Z3489⟩⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨Z1556,(R Z5553 u107 107),Z1556,Z1556⟩,⟨Z2576,Z6735,Z2576,Z2576⟩,⟨Z3668,(R Z7169 u119 119),Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R (R Z5061 u20 20) u84 84) u100 100),Z811,Z811⟩,⟨(R Z1735 u38 38),(R Z5698 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2838,Z6823,Z2838,Z2838⟩,⟨Z3877,Z7305,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u107 107),Z7370,(R u65 Z21 65)⟩,⟨(R u26 Z882 26),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5779,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2952 121),Z6852,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4335 u107 107),Z7548,(R Z272 u38 38)⟩,⟨Z1110,Z5237,Z1110,Z1110⟩,⟨(R Z2159 u58 58),Z6118,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3339,(R Z6949 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z531,(R Z4616 u107 107),(R Z7741 u28 28),Z531⟩,⟨Z1373,Z5467,Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6478,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z7073,Z3547,Z3547⟩⟩,⟨⟨Z690,Z4973,Z690,Z690⟩,⟨(R u127 Z1597 127),(R Z5608 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2629,Z6760,Z2629,Z2629⟩,⟨Z3757,Z7211,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4130 u20 20) u84 84),Z7419,(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1844 u40 40),(R Z5821 u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3032 57),(R Z6880 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4387 u107 107),(R Z7595 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5269,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R Z6194 u28 28),Z2202,Z2202⟩,⟨Z3386,Z6976,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z587 76),(R Z4667 u112 112),(R (R Z7767 u28 28) u119 119),(R u76 Z587 76)⟩,⟨Z1458,(R Z5490 u112 112),Z1458,Z1458⟩,⟨(R (R Z2475 u40 40) u64 64),Z6622,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3606,Z7110,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z716 7),(R Z4996 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u128 128),(R Z5636 u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2665 u119 119),Z6785,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3805,(R Z7250 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4159 u20 20) u84 84),Z7466,(R u65 Z70 65)⟩,⟨Z1050,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1050,Z1050⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5970,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3118 u128 128),Z6898,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4478 u100 100) u107 107),(R Z7629 u119 119),(R u65 Z415 65)⟩,⟨Z1210,(R Z5293 u112 112),Z1210,Z1210⟩,⟨Z2259,Z6278,Z2259,Z2259⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩,⟨⟨Z628,(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7829 u119 119),Z628⟩,⟨(R Z1498 u125 125),(R Z5527 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7146,Z3642,Z3642⟩⟩,⟨⟨Z754,(R Z5029 u112 112),Z754,Z754⟩,⟨(R u65 Z1694 65),(R (R Z5680 u100 100) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩,⟨Z3859,(R Z7277 u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4208 u100 100),Z7510,(R (R Z166 u12 12) u20 20)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨Z2105,Z6034,Z2105,Z2105⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z6921,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z473,Z4575,(R Z7690 u28 28),Z473⟩,⟨(R u121 Z1280 121),Z5433,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6370,Z2325,Z2325⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨Z1565,Z5562,Z1565,Z1565⟩,⟨(R Z2584 u58 58),Z6741,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,(R Z7178 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5067 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5754 u107 107) u112 112),Z1746,Z1746⟩,⟨(R (R Z2850 u56 56) u63 63),Z6831,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3898,Z7313,Z3898,Z3898⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32449 ok32449)
