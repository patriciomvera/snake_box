import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060679720) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 6845792328) (lf 15235080355) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 118759605043288) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1007667)) (node (node (lf 79174032212100) (lf 123153356161035) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 139646433427558) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632368042000) (lf 101165807829024) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3449251)) (node (node (lf 1204243) (lf 112155286896680) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 6494001586253917896712) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 891809488611885104) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565)) (node (node (lf 1269787) (lf 918834384642572342) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 7453178237092054122508) (lf 175926223028256) (lf 175926223028256)) (lf 1153045214430691488) (lf 3457383))) (node (node (node (lf 1335429) (lf 100062403674123) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 1008918473160163404) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456714) (lf 1071967771921596490) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523800679)) (node (node (lf 112709673787525) (lf 774702703623634968) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600047) (lf 675621317093015560) (lf 7449600047) (lf 7449600047)) (node (lf 16577716441) (lf 7305658340891777351716) (lf 16577716441) (lf 16577716441)) (lf 3244303)) (node (node (lf 10201768082) (lf 119854821228584) (lf 10201768082) (lf 10201768082)) (node (lf 105565532897432) (lf 855785093397463048) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305051) (lf 108863999836230) (lf 15101305051) (lf 15101305051)) (lf 3522881)) (node (node (lf 4228112411) (lf 100063611879478) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 82473304850454) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 65427854647335) (lf 3424627))) (node (node (node (lf 2483134469) (lf 112155286896647) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1144026463994839116) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 909809593470238742) (lf 112713566560397) (lf 112713566560397)) (lf 208915397443676)) (node (node (lf 1187975) (lf 1143997876692123672) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 6051207670890045292552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568620961942) (lf 909817290051633188) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3391773)) (node (node (lf 12282224791) (lf 864785694508711980) (lf 12282224791) (lf 12282224791)) (node (lf 104466222563482) (lf 8191237149027105013768) (lf 104466222563482) (lf 104466222563482)) (node (lf 15101321375) (lf 8191246189211708604484) (lf 15101321375) (lf 15101321375)) (lf 3490125)) (node (node (lf 1318945) (lf 105561169920064) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 87970862989344) (lf 13624729795) (lf 13624729795)) (lf 130857656139946) (lf 3506557))) (node (node (node (lf 581639) (lf 112158239719431) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1008926170144309338) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 6272640670563140157472) (lf 7449731143) (lf 7449731143)) (lf 1153061708850118846)) (node (node (lf 2214731789) (lf 1143997876692516888) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 8781343808202534502408) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 882796791798988838) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 88520954912905) (lf 94566053740588) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 738671712144752652) (lf 12953575583) (lf 12953575583)) (lf 53332555735073) (lf 3473755)) (node (node (lf 864779649745617040) (lf 9371927879724791709760) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027628456416746422278) (lf 91269397872678) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 17114718443) (lf 83571944095768)))) (node (node (node (node (lf 548869) (lf 94563637493767) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1053962166686400584) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 891820488291565636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13651140118577370775602)) (node (node (lf 106507) (lf 8053899275) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 101164466003980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728707) (lf 7305766425083811184672) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 10134659219) (lf 139646433034280) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 7453232278088559411208) (lf 135802102669463) (lf 135802102669463)) (node (lf 999919527894007962) (lf 8781623053369664536624) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 981871590588432522) (lf 1053942375476953142) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 7453232280287582666764) (lf 106115691421881) (lf 106115691421881)) (lf 1859779) (lf 3441003))) (node (node (node (lf 1597575) (lf 105557948628999) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 1144026463994544204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 999917874464931928) (lf 44535388921925) (lf 44535388921925)) (lf 17114783927)) (node (node (lf 918813498284261508) (lf 819738700702728216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468655) (lf 747678911131074568) (lf 16040468655) (lf 16040468655)) (node (lf 16577667223) (lf 7305703376888051138596) (lf 16577667223) (lf 16577667223)) (lf 3162391)) (node (node (lf 1237015) (lf 8053899304) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 101164197216264) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826911) (lf 111063023091786) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 6375858207) (lf 1008906378935009334) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 101165405732890) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1925227) (lf 3424633))) (node (node (node (lf 11074084997) (lf 123151745351687) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 119854821228628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 112713499443340) (lf 8781623039076013375510) (lf 112713499443340) (lf 112713499443340)) (lf 17181671612)) (node (node (lf 1302667) (lf 1008889885857841176) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 7231799291609604079624) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 7305703377987562766374) (lf 66526963769429) (lf 66526963769429)) (lf 3522845)) (node (node (lf 48930482233367) (lf 1008900880974020652) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581245) (lf 909801896888844296) (lf 1581245) (lf 1581245)) (node (lf 17114587355) (lf 8191264204709729747014) (lf 17114587355) (lf 17114587355)) (lf 3293521)) (node (node (lf 6509830169) (lf 918839883945574464) (lf 6509830169) (lf 6509830169)) (node (lf 15235375299) (lf 747687708029403172) (lf 15235375299) (lf 15235375299)) (lf 7315742797) (lf 3408255))) (node (node (node (lf 1630343) (lf 123154362794068) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 119854821326938) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 747685504442744864) (lf 16040714443) (lf 16040714443)) (lf 2105599)) (node (node (lf 3288473609) (lf 94566053412904) (lf 3288473609) (lf 3288473609)) (node (lf 20669939748) (lf 6493974564656153624584) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357961290) (lf 909818389563260966) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244331)) (node (node (lf 119307280490633) (lf 9371927868729675431980) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117023) (lf 101165003014156) (lf 140200686117023) (lf 140200686117023)) (lf 12986944727638820388896) (lf 3244383)) (node (node (lf 8265006124671624741008) (lf 105561170165824) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165251) (lf 101166479474730) (lf 13893165251) (lf 13893165251)) (lf 17114718383) (lf 100064618266664)))) (node (node (node (node (lf 548875) (lf 94567329103916) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 123153356161096) (lf 11611185315) (lf 11611185315)) (node (lf 129206509478091) (lf 909835986312708166) (lf 129206509478091) (lf 129206509478091)) (lf 1859795)) (node (node (lf 1155211) (lf 128652189565034) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 101166210834470) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429731908) (lf 7969885240535582031904) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3293449)) (node (node (lf 10403111059) (lf 1144026463994478632) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 8781397851398063046664) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869901) (lf 104465953325118) (lf 6241869901) (lf 6241869901)) (lf 3244351)) (node (node (lf 156136825372684) (lf 8265060179407863906358) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115691323553) (lf 909828289194442764) (lf 106115691323553) (lf 106115691323553)) (lf 1859781) (lf 3178861))) (node (node (node (lf 1335443) (lf 105558753935371) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 1008918473562914892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 891813891356016662) (lf 44535388872717) (lf 44535388872717)) (lf 206716307161176)) (node (node (lf 253969) (lf 864774696976515096) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 882786899952435208) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 891813892295540772) (lf 16577716423) (lf 16577716423)) (lf 3326231)) (node (node (lf 10256524826167014998022) (lf 819749695013699628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819341467) (lf 7305766411889671651336) (lf 12819341467) (lf 12819341467)) (node (lf 69825364451359) (lf 1071975470918910040) (lf 69825364451359) (lf 69825364451359)) (lf 3260743)) (node (node (lf 14966595743) (lf 100063612026934) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 972862191840198682) (lf 5033730115) (lf 5033730115)) (lf 109412288176133265261609002) (lf 3539321))) (node (node (node (lf 13221601413) (lf 128651921014856) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 123153356161108) (lf 15772000427) (lf 15772000427)) (node (lf 5436465227) (lf 7453250302382673575962) (lf 5436465227) (lf 5436465227)) (lf 14093884496544902529086)) (node (node (lf 1433735) (lf 1143997876692221976) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 7969669054559328321544) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 891813892429758502) (lf 66526426865689) (lf 66526426865689)) (lf 3326241)) (node (node (lf 88520954929301) (lf 918828887621337132) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956087) (lf 972852292208951304) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587343) (lf 8191327255104513048646) (lf 17114587343) (lf 17114587343)) (lf 3424597)) (node (node (lf 87046201075363972919787536) (lf 981890277923520576) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 891802896105521188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1957999) (lf 9060024331))) (node (node (node (lf 40134926082057) (lf 9060679764) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 1144034160576233562) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 765699902952259616) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105537)) (node (node (lf 5436219409) (lf 1008906378532012072) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7305631303900850290696) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 7969885246033140170794) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 119309428072601) (lf 9371954890327439704108) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325167) (lf 909808497985142796) (lf 17114325167) (lf 17114325167)) (lf 123710025179297) (lf 3375457)) (node (node (lf 2885984291) (lf 1144019866925072448) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 891809493175287856) (lf 40136939708425) (lf 40136939708425)) (lf 1958065) (lf 9328721960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618512438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 128650914381896) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 1071965572898340934) (lf 129207314800843) (lf 129207314800843)) (lf 2023543)) (node (node (lf 1155085) (lf 864774695634141208) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 7305541231908302716936) (lf 4228243499) (lf 4228243499)) (node (lf 14967054547) (lf 999887084515360800) (lf 14967054547) (lf 14967054547)) (lf 3244301)) (node (node (lf 14161240211) (lf 128649974677544) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 7305703361494888349704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 972885284000301124) (lf 794717) (lf 794717)) (lf 3350935)) (node (node (lf 2214846487) (lf 981884780365381686) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 792716007721795606) (lf 106115288670369) (lf 106115288670369)) (lf 15168209060) (lf 3342703))) (node (node (node (lf 1089541) (lf 105559961894923) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 112158239932492) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 882787995705966614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1007707)) (node (node (lf 647199) (lf 83568521445400) (lf 647199) (lf 647199)) (node (lf 26941189365801) (lf 972858892500008968) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568621060294) (lf 1071957877390688292) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3244315)) (node (node (lf 10268893331) (lf 819749698234925100) (lf 10268893331) (lf 10268893331)) (node (lf 12819259547) (lf 7305793433487435923464) (lf 12819259547) (lf 12819259547)) (node (lf 15101321435) (lf 972881979022901310) (lf 15101321435) (lf 15101321435)) (lf 3162443)) (node (node (lf 12819095703) (lf 918839882200711232) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 101165808386080) (lf 13356277955) (lf 13356277955)) (lf 131407411962059) (lf 3391869))) (node (node (node (lf 1105927) (lf 139647305891912) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 139646433280084) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7969885237237047148570) (lf 5302214727) (lf 5302214727)) (lf 140204310388927)) (node (node (lf 1695919) (lf 9371954879332323426328) (lf 1695919) (lf 1695919)) (node (lf 450611) (lf 6125012661583527231496) (lf 450611) (lf 450611)) (node (lf 66526426767385) (lf 999900283486847014) (lf 66526426767385) (lf 66526426767385)) (lf 3211559)) (node (node (lf 119307817394327) (lf 981879282807242796) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732696719620923834398) (lf 8781650052977196253192) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 53332690051161) (lf 3277145)) (node (node (lf 106113677861009) (lf 105561170018368) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758931077) (lf 792724803814817830) (lf 13758931077) (lf 13758931077)) (lf 13503516619794991923246) (lf 123154362793995))) (node (node (node (lf 79791760605869320014209030) (lf 119854821228551) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915460059277) (lf 9371999954911015813216) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553310987325458780586000) (lf 855785095008075808) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907)) (node (node (lf 10805715081) (lf 105558753935400) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091763) (lf 828752500516749320) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 7305793455477668479024) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 7969822190145161576596) (lf 7527136373262611120182) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9371810785588483047582) (lf 1071938084570775564) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1013431976714764448) (lf 3514795)) (node (node (lf 12013838499) (lf 1053954470104891464) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 107764488765508) (lf 48933703852101) (lf 48933703852101)) (lf 974947) (lf 9060532264))))) (node (node (node (node (node (lf 90117) (lf 9329115176) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 128649974677576) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 122058139926622) (lf 1663051) (lf 1663051)) (lf 811091)) (node (node (lf 83572078723204) (lf 128651921014886) (lf 83572078723204) (lf 83572078723204)) (node (lf 846773498580123812) (lf 1144042956669255786) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 972878685319921696) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 1812127763) (lf 5637734440) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 828753600028393480) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253867162) (lf 909823887121399856) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717)) (node (node (lf 10404368998033136959498) (lf 100061195862070) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047604256) (lf 8781343810401557757964) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1859683) (lf 3539303))) (node (node (node (lf 1597573) (lf 100064887095350) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 112157031825484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 118757188632656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523800631)) (node (node (lf 112711552868493) (lf 774702704428941336) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 693635715602530312) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 7969741127546529169444) (lf 14967054487) (lf 14967054487)) (lf 3260687)) (node (node (lf 83572884127876) (lf 1144034160575987752) (lf 83572884127876) (lf 83572884127876)) (node (lf 12886417590) (lf 882806691161735176) (lf 12886417590) (lf 12886417590)) (node (lf 14832853197) (lf 972886383511928902) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 6375596059) (lf 1144014369366638646) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 972859992816943126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13208400242012121219142) (lf 3252619))) (node (node (node (lf 4630618117) (lf 9060384840) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1008926169741606996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 8191264178321450680342) (lf 121509793849485) (lf 121509793849485)) (lf 2105565)) (node (node (lf 1302673) (lf 918817892505059352) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 6124994647185017716744) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568218308758) (lf 972867685371740196) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3440925)) (node (node (lf 6715326495144419672198) (lf 9371810775139363586092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466222497946) (lf 891787498379329544) (lf 104466222497946) (lf 104466222497946)) (node (lf 140202833862863) (lf 972885277557784644) (lf 140202833862863) (lf 140202833862863)) (lf 3178833)) (node (node (lf 4362346527) (lf 1144019866924679232) (lf 4362346527) (lf 4362346527)) (node (lf 14161600707) (lf 972865490375082016) (lf 14161600707) (lf 14161600707)) (lf 130857655943338) (lf 3539325))) (node (node (node (lf 1122439) (lf 112158239719435) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 8634085152666482901082) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 6494001599448057430048) (lf 7449862223) (lf 7449862223)) (lf 1153061708849987774)) (node (node (lf 3288473613) (lf 819749693805658152) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 6051252706886319079432) (lf 1466515) (lf 1466515)) (node (lf 51133398212635) (lf 7969876236634862157862) (lf 51133398212635) (lf 51133398212635)) (lf 3457321)) (node (node (lf 101715631349909) (lf 1144008871808499756) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 747678911399510028) (lf 17114341567) (lf 17114341567)) (lf 53332287299617) (lf 3490139)) (node (node (lf 1008894837821472912) (lf 8634085138372831739968) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 972868788909965350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943823) (lf 83571944243224)))) (node (node (node (node (lf 548871) (lf 94567060521004) (lf 548871) (lf 548871)) (node (lf 3020234789) (lf 119854821228616) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385788735498) (lf 909834886801080388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651)) (node (node (lf 221195) (lf 9329115238) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 12349243515) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728659) (lf 7305793446681575456800) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 10403094675) (lf 112155823800360) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 747672310303211528) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 882809992917844030) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 2214813709) (lf 100063611781174) (lf 2214813709) (lf 2214813709)) (node (lf 106115691389105) (lf 7453250294686092181516) (lf 106115691389105) (lf 106115691389105)) (lf 1859747) (lf 3457387))) (node (node (node (lf 1204363) (lf 105562176553024) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 8634058123372137234508) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921869) (lf 828750302432985110) (lf 44535388921869) (lf 44535388921869)) (lf 2023607)) (node (node (lf 7527046280383705464964) (lf 8633895965198249279512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 792714907404861448) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 7969786163542802956324) (lf 14967005383) (lf 14967005383)) (lf 3227927)) (node (node (lf 30238247673875) (lf 128650914381864) (lf 30238247673875) (lf 30238247673875)) (node (lf 12886417560) (lf 972878683709308936) (lf 12886417560) (lf 12886417560)) (node (lf 69825498701915) (lf 118759604551760) (lf 69825498701915) (lf 69825498701915)) (lf 3162439)) (node (node (lf 10805829787) (lf 8634085132875273601078) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 882790199292624922) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 13221568645) (lf 123154362794056) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 1144034160575987796) (lf 11745468587) (lf 11745468587)) (node (lf 120960038027404) (lf 7305631313796454940698) (lf 120960038027404) (lf 120960038027404)) (lf 2089087)) (node (node (lf 1433739) (lf 83569729503256) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 7305586267904576503816) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 7969786164642314584102) (lf 53332287332377) (lf 53332287332377)) (lf 3178785)) (node (node (lf 48929945346057) (lf 1053936877918814252) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548461) (lf 7969903241739952013320) (lf 1548461) (lf 1548461)) (node (lf 14967070879) (lf 8781560015069509140550) (lf 14967070879) (lf 14967070879)) (lf 3342673)) (node (node (lf 6510092321) (lf 8633995066380284166208) (lf 6510092321) (lf 6510092321)) (node (lf 8338874188302428700867) (lf 765702106538917924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315742765) (lf 3441023))) (node (node (node (lf 1122313) (lf 9060532308) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786292772) (lf 1144034160576086106) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 7969741125347505913888) (lf 14966972615) (lf 14966972615)) (lf 17249067233)) (node (node (lf 5435957257) (lf 1144008871808172072) (lf 5435957257) (lf 5435957257)) (node (lf 2523172) (lf 828750301493461000) (lf 2523172) (lf 2523172)) (node (lf 104576584825608357357961242) (lf 972868784883367974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309867)) (node (node (lf 119309428007061) (lf 1008900881376870444) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 855765302456598540) (lf 12819292335) (lf 12819292335)) (lf 123710025212121) (lf 3277151)) (node (node (lf 1008911880453030032) (lf 1144019866924924992) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 113263053914246) (lf 891806194640404522) (lf 113263053914246) (lf 113263053914246)) (lf 140203773485263) (lf 100059182333963)))) (node (node (node (node (lf 286739) (lf 864791193073483830) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 1144037459110920264) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 108861583917126) (lf 120410282221763) (lf 120410282221763)) (lf 1859763)) (node (node (lf 1269899) (lf 139647037456504) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 666609719791681544) (lf 4228259887) (lf 4228259887)) (node (lf 1531274456747122770) (lf 8191246169420499304480) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3326217)) (node (node (lf 12013723795) (lf 119852807913512) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8191120055436793167880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761947) (lf 891820490707484740) (lf 761947) (lf 761947)) (lf 3277119)) (node (node (lf 156136825421836) (lf 918834386387435574) (lf 156136825421836) (lf 156136825421836)) (node (lf 106115557171377) (lf 101164465651724) (lf 106115557171377) (lf 106115557171377)) (lf 1859749) (lf 3162479))) (node (node (node (lf 1597587) (lf 981890277923356683) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 8634085144969901506636) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140365) (lf 101165136740374) (lf 51132727140365) (lf 51132727140365)) (lf 25233924184)) (node (node (lf 385035) (lf 864774699392434200) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 891794099207192584) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 909828290805055524) (lf 14966907031) (lf 14966907031)) (lf 3490073)) (node (node (lf 10256632915856673923078) (lf 7527091331768779194412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685041835) (lf 855758701360300040) (lf 12685041835) (lf 12685041835)) (node (lf 12913153249393756454942) (lf 7969876249829001691198) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 10671579287) (lf 1144014369366786102) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1071941383642529818) (lf 5033746499) (lf 5033746499)) (lf 109412288176133265261412394) (lf 3187075))) (node (node (node (lf 11074183301) (lf 9060679752) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 1144037459110920276) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 882806692369694746) (lf 5436465223) (lf 5436465223)) (lf 14093884496544902398014)) (node (node (lf 1695879) (lf 981868289704280088) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 8191029983444245594120) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 909828290939273254) (lf 66526963769417) (lf 66526963769417)) (lf 3195173)) (node (node (lf 84122774184073) (lf 8265060173910305767468) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956079) (lf 999873890375827464) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587295) (lf 999910174259544138) (lf 17114587295) (lf 17114587295)) (lf 3473749)) (node (node (lf 106113677910169) (lf 1008911876090396736) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953832472922519257092) (lf 909817294615035940) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 69826438324327) (lf 112159246352395))) (node (node (node (lf 79790579942186610048679940) (lf 8053751819) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511147) (lf 123153356210272) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412361) (lf 828759099197227040) (lf 53331750412361) (lf 53331750412361)) (lf 17248821441)) (node (node (lf 9731940489) (lf 1053942375476805672) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161703) (lf 720650712538939400) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350171) (lf 855785096081817648) (lf 122610379350171) (lf 122610379350171)) (lf 3522861)) (node (node (lf 119309428007049) (lf 94566053888044) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325151) (lf 81373256351756) (lf 17114325151) (lf 17114325151)) (lf 123709890961569) (lf 3408225)) (node (node (lf 2886000675) (lf 112155823800392) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 96766956011568) (lf 48933703852103) (lf 48933703852103)) (lf 2105521) (lf 9060384808)))) (node (node (node (node (lf 1106053) (lf 100061195714571) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 1144042956669141064) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 111060607172682) (lf 129207314768067) (lf 129207314768067)) (lf 8523817079)) (node (node (lf 5167751181) (lf 83568521183256) (lf 5167751181) (lf 5167751181)) (node (lf 7449468971) (lf 7453115184498247565320) (lf 7449468971) (lf 7449468971)) (node (lf 14564352199) (lf 8781623044573571514400) (lf 14564352199) (lf 14564352199)) (lf 3326221)) (node (node (lf 7748434236364146507923) (lf 8053751848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 792708306576998408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 999906881764573252) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 4228128799) (lf 1008906378532257846) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 101165137297430) (lf 141300197695665) (lf 141300197695665)) (lf 61029808365607) (lf 3482023))) (node (node (node (lf 872488965) (lf 1053947874981527616) (lf 872488965) (lf 872488965)) (node (lf 1333091880732508196) (lf 1144026463994691660) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114947084) (lf 7969876227838769135638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1007725)) (node (node (lf 647215) (lf 1008889885857742872) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 999880490264281096) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917878626533526) (lf 7969876235535350530084) (lf 999917878626533526) (lf 999917878626533526)) (lf 3277083)) (node (node (lf 10671562903) (lf 9371765739143089799212) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 7453367386077380771848) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862875) (lf 8781623061066245931070) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 14966579351) (lf 105558754000960) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 882793497827508256) (lf 13624713411) (lf 13624713411)) (lf 131407411962027) (lf 3416479))) (node (node (node (lf 73735) (lf 112159514853452) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 128650914381908) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 6125057710773940551712) (lf 6375989323) (lf 6375989323)) (lf 140204310257855)) (node (node (lf 7600842271574581133446) (lf 83570937610264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 828747002958528520) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987383320) (lf 1071957877524906022) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227943)) (node (node (lf 101715094462601) (lf 1008900880974118956) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732696719070564040734) (lf 675621317361451020) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332690018385) (lf 3359067)) (node (node (lf 123705863905425) (lf 1144019866924777536) (lf 123705863905425) (lf 123705863905425)) (node (lf 112163408068740) (lf 101166211039270) (lf 112163408068740) (lf 112163408068740)) (lf 13503584176538449985582) (lf 9060532235))) (node (node (node (lf 84122371432581) (lf 119854821228555) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511141) (lf 1144037459111116896) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 882806692772347936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3252619)) (node (node (lf 11879456905) (lf 1008911876090232872) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 7305649318299359805448) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 7453367408067613327408) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 7969822186296669536392) (lf 864791189650931766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 6125012663782550487052) (lf 1581121) (lf 1581121)) (lf 9445746397716005191840) (lf 3539297)) (node (node (lf 15235063971) (lf 112158239719496) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 108864000393286) (lf 44535120437257) (lf 44535120437257)) (lf 974931) (lf 6845431819))))) (node (node (node (node (node (lf 155653) (lf 94567060275244) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8053751880) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 130854232948846) (lf 58829979623499) (lf 58829979623499)) (lf 811059)) (node (node (lf 83572548509830) (lf 128649974824971) (lf 83572548509830) (lf 83572548509830)) (node (lf 792728653582860428) (lf 81373256704012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 999900283084193824) (lf 6107603027) (lf 6107603027)) (lf 3547567)) (node (node (lf 3422740499) (lf 123151745351720) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 7231871349203642138632) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 972874282441506864) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506485)) (node (node (lf 14698143899) (lf 1008906378532159542) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 7453223273088327909388) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7181492323) (lf 3359083))) (node (node (node (lf 1204359) (lf 100064618807350) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1053954470104957004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 122055723565136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798647)) (node (node (lf 112711552835717) (lf 774702706844860440) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 720657313366802440) (lf 11879702695) (lf 11879702695)) (node (lf 16577667271) (lf 828755800930730020) (lf 16577667271) (lf 16577667271)) (lf 3293455)) (node (node (lf 10000416900) (lf 123152148201512) (lf 10000416900) (lf 10000416900)) (node (lf 105565532897432) (lf 891813890416492552) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305037) (lf 999907981276201030) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 4228112407) (lf 981884781170737206) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545760) (lf 999881590581215254) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13208400242012121219110) (lf 3375481))) (node (node (node (lf 9463472261) (lf 5637734411) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 119853613269076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 972859988790345750) (lf 121509793800333) (lf 121509793800333)) (lf 2105533)) (node (node (lf 1433745) (lf 918817894920978456) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 6493929528659879837704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 828755801064947750) (lf 1777753) (lf 1777753)) (lf 3473693)) (node (node (lf 1253401) (lf 918828887084433452) (lf 1253401) (lf 1253401)) (node (lf 103366039781530) (lf 7969885227341442498568) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202833862815) (lf 999906875724660804) (lf 140202833862815) (lf 140202833862815)) (lf 3211601)) (node (node (lf 6509830175) (lf 918839882737614912) (lf 6509830175) (lf 6509830175)) (node (lf 15235342531) (lf 999887088139354144) (lf 15235342531) (lf 15235342531)) (lf 129207784521898) (lf 3359103))) (node (node (node (lf 1237127) (lf 112159515148364) (lf 1237127) (lf 1237127)) (node (lf 59926672416781) (lf 1008926171352268890) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 828753601639006240) (lf 13893198023) (lf 13893198023)) (lf 1153061708313116862)) (node (node (lf 5435957261) (lf 918828887084204072) (lf 5435957261) (lf 5435957261)) (node (lf 20669939748) (lf 6125039683181291503624) (lf 20669939748) (lf 20669939748)) (node (lf 52232909840411) (lf 891803991053746214) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 119307817394325) (lf 8265123224305089069100) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200686117047) (lf 765693309909024780) (lf 140200686117047) (lf 140200686117047)) (lf 12986944728738600517712) (lf 3539291)) (node (node (lf 1008911880453079192) (lf 1008911877701107776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027736546106405347334) (lf 999890386674237478) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16040943791) (lf 83571944390680)))) (node (node (node (node (lf 155659) (lf 94564845453323) (lf 155659) (lf 155659)) (node (lf 2751766533) (lf 123152148201544) (lf 2751766533) (lf 2751766533)) (node (lf 113813212455107) (lf 107762072289348) (lf 113813212455107) (lf 113813212455107)) (lf 2023635)) (node (node (lf 352267) (lf 139646433280011) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 9933119568) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 882793493264105504) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 12013707411) (lf 981896874993221672) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 7969741112153366380552) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 891817192172601406) (lf 6510321755) (lf 6510321755)) (lf 3522871)) (node (node (lf 156136825421850) (lf 1144014369366540342) (lf 156136825421850) (lf 156136825421850)) (node (lf 106115691389089) (lf 882806691430170636) (lf 106115691389089) (lf 106115691389089)) (lf 15772442819) (lf 3506539))) (node (node (node (lf 1335435) (lf 105562444988480) (lf 1335435) (lf 1335435)) (node (lf 100066766635142) (lf 981896877006602316) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 8191075027137100775446) (lf 42336231399437) (lf 42336231399437)) (lf 206716307161176)) (node (node (lf 918828891648401546) (lf 819738703118647320) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226795) (lf 101165002981384) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 855785095276511268) (lf 14967005335) (lf 14967005335)) (lf 3277079)) (node (node (lf 30238650343447) (lf 139646433427496) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819341491) (lf 999900281473581064) (lf 12819341491) (lf 12819341491)) (node (lf 69825498701903) (lf 122058139484240) (lf 69825498701903) (lf 69825498701903)) (lf 3211591)) (node (node (lf 10805829783) (lf 1008906380142968886) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 891797398547382298) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 10000375941) (lf 9060532296) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 123152148201556) (lf 129204361732267) (lf 129204361732267)) (node (lf 120960037978252) (lf 8191075029336124031002) (lf 120960037978252) (lf 120960037978252)) (lf 69826438225983)) (node (node (lf 1695883) (lf 1053925882802634776) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 7453160220494521352200) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 855785095410728998) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 48930482233353) (lf 94566053642284) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559213) (lf 8191264170624869285896) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 972886377069412422) (lf 140202699612367) (lf 140202699612367)) (lf 3375445)) (node (node (lf 53330676293657) (lf 918839885153534016) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 792723704303190052) (lf 1613893) (lf 1613893)) (lf 7315497005) (lf 3473791))) (node (node (node (lf 22541129293829) (lf 6845792267) (lf 22541129293829) (lf 22541129293829)) (node (lf 11068532857727317475340) (lf 1053962167626055770) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 7231889376796291186720) (lf 16040714439) (lf 16040714439)) (lf 17249067201)) (node (node (lf 3288604689) (lf 864791188308672552) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 7010483398720960593928) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 999890383050244134) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326251)) (node (node (lf 101715631349897) (lf 8634085127377715462188) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819292319) (lf 882786900220870668) (lf 12819292319) (lf 12819292319)) (lf 123710025212065) (lf 3318163)) (node (node (lf 1335331) (lf 1053947873974894656) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 909820593149919274) (lf 44535120453701) (lf 44535120453701)) (lf 1144045712696787118) (lf 9060286504)))) (node (node (node (node (lf 548883) (lf 100064618414134) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 8053899336) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 972886381096009798) (lf 129206375243971) (lf 129206375243971)) (lf 1728691)) (node (node (lf 1400971) (lf 139646433427467) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 828739306377019400) (lf 7449485359) (lf 7449485359)) (node (lf 1531274456545771588) (lf 909815091028377632) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3178765)) (node (node (lf 14161207443) (lf 123151745450024) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 828759097586614280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 909834889216999492) (lf 6510321749) (lf 6510321749)) (lf 3309887)) (node (node (lf 1302559) (lf 918834387595395126) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 999900281742016524) (lf 106115557171361) (lf 106115557171361)) (lf 15235326117) (lf 3285391))) (node (node (node (lf 1597603) (lf 1008911876090232843) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1008918474770874444) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1071957876451164182) (lf 59928820162573) (lf 59928820162573)) (lf 1040507)) (node (node (lf 385031) (lf 9371810764144247308312) (lf 385031) (lf 385031)) (node (lf 16040583343) (lf 909808497716707336) (lf 16040583343) (lf 16040583343)) (node (lf 16577716375) (lf 101166076264484) (lf 16577716375) (lf 16577716375)) (lf 3522841)) (node (node (lf 10256632915856606773254) (lf 819749695819005996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12684976283) (lf 7969849198544423469064) (lf 12684976283) (lf 12684976283)) (node (lf 12913288357932668928030) (lf 891817185193279550) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342663)) (node (node (lf 12819095707) (lf 1053942376416755766) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 747685509006147616) (lf 5570617411) (lf 5570617411)) (lf 109412288167125515646877738) (lf 3219847))) (node (node (node (lf 13221666949) (lf 9329115208) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 128649974825044) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 891813891624452122) (lf 6376005711) (lf 6376005711)) (lf 14093884496544365527102)) (node (node (lf 1433759) (lf 1008889886260592664) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 8781325793804024987656) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287234073) (lf 101166210482214) (lf 53332287234073) (lf 53332287234073)) (lf 3309861)) (node (node (lf 88520954929289) (lf 918828890037256236) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 8191327221019652587528) (lf 69823350956063) (lf 69823350956063)) (lf 9371954918371161129118) (lf 3490133)) (node (node (lf 123705863954585) (lf 105559962058816) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953868503918561476612) (lf 90169886244900) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 61030076833839) (lf 9060384779))) (node (node (node (lf 79791760533807327459983364) (lf 139647037456468) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 1144037459110969440) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 792721500716531744) (lf 53331750395977) (lf 53331750395977)) (lf 3187075)) (node (node (lf 10805715085) (lf 100063611633704) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 7969714090555602108424) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733439179) (lf 909828291610361904) (lf 121510733439179) (lf 121510733439179)) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 1053936878858616876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833775) (lf 972858892768444428) (lf 140200551833775) (lf 140200551833775)) (lf 141302345441441) (lf 3440993)) (node (node (lf 11208532131) (lf 981896874993221704) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 972874286468104240) (lf 44535120453641) (lf 44535120453641)) (lf 17181819056) (lf 5637472267)))) (node (node (node (node (lf 1138821) (lf 100064886947894) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 139646433427528) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 972888580119265354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147495)) (node (node (lf 81000834017446539126980612) (lf 1008889885857480728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 630578719991365640) (lf 4228243495) (lf 4228243495)) (node (lf 14564352151) (lf 8781650066171335786528) (lf 14564352151) (lf 14564352151)) (lf 3162383)) (node (node (lf 83572884127876) (lf 139646433132584) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 7969786148149640167432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761941) (lf 1071964475802632260) (lf 761941) (lf 761941)) (lf 3440961)) (node (node (lf 6375612447) (lf 100062403919926) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 891795199524126742) (lf 141300197695649) (lf 141300197695649)) (lf 56631493189671) (lf 3359091))) (node (node (node (lf 2483101701) (lf 105562176946240) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 1053954471044661324) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939107644646129676) (lf 891795194960723990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007709)) (node (node (lf 81605370723245044590002182) (lf 1053925882802536472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1071938084302340104) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621060246) (lf 891802891542118436) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3326235)) (node (node (lf 12282175639) (lf 864785692092792876) (lf 12282175639) (lf 12282175639)) (node (lf 12013887643) (lf 882780299124572168) (lf 12013887643) (lf 12013887643)) (node (lf 15101321423) (lf 891820483728162884) (lf 15101321423) (lf 15101321423)) (lf 3342667)) (node (node (lf 14966841503) (lf 981890277923422272) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 891800697082265632) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 3441021))) (node (node (node (lf 188423) (lf 981896878281670732) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1144042956669141076) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 6272631663363885400096) (lf 7449731147) (lf 7449731147)) (lf 140203773386943)) (node (node (lf 1187857) (lf 1143997876692369432) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7969687068957837836296) (lf 12282388643) (lf 12282388643)) (node (lf 15101272217) (lf 7305793449980110340134) (lf 15101272217) (lf 15101272217)) (lf 3260711)) (node (node (lf 119307280507017) (lf 94564845781036) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 693635715870965772) (lf 12953575607) (lf 12953575607)) (lf 53332690018337) (lf 3391835)) (node (node (lf 123708011454617) (lf 8265123235300205346880) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 882796796362391590) (lf 1630279) (lf 1630279)) (lf 13503584176538181550126) (lf 83565568262155))) (node (node (node (lf 684626317392527492) (lf 119856096542810) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 128650914381926) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 891813892027105312) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3318163)) (node (node (lf 11879587985) (lf 105561169854504) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 738665111048454152) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 882802289357127728) (lf 122610245001371) (lf 122610245001371)) (lf 3375413)) (node (node (lf 7969822190145161576584) (lf 8633941017687197483062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356162593) (lf 6272586616372495335436) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564941984) (lf 3408231)) (node (node (lf 11476983971) (lf 1144026463994478664) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 111063023648842) (lf 48933166948361) (lf 48933166948361)) (lf 974899) (lf 9328967720))))) (node (node (node (node (node (lf 286725) (lf 94567328710700) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 139646433132616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 891817189756682302) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987)) (node (node (lf 1138699) (lf 9060679782) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 738667312957390860) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1794259) (lf 1071957877122252832) (lf 1794259) (lf 1794259)) (lf 3383707)) (node (node (lf 5570224147) (lf 8053653544) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 7305658325498614562824) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 999895880608383024) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 14698111123) (lf 100062403821622) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 828753600296828940) (lf 175926222913568) (lf 175926222913568)) (lf 1925347) (lf 3391851))) (node (node (node (lf 1335431) (lf 100064887242806) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 112158239785036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 130851816718416) (lf 1679437) (lf 1679437)) (lf 2089207)) (node (node (lf 774698310208405636) (lf 819738699897421848) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 738671711876317192) (lf 12819243183) (lf 12819243183)) (node (lf 14564253847) (lf 828759099465662500) (lf 14564253847) (lf 14564253847)) (lf 3326223)) (node (node (lf 10201768068) (lf 123153356161064) (lf 10201768068) (lf 10201768068)) (node (lf 12416630936) (lf 909828288926007304) (lf 12416630936) (lf 12416630936)) (node (lf 123160135155916) (lf 1071965575314260038) (lf 123160135155916) (lf 123160135155916)) (lf 3227973)) (node (node (lf 6375596055) (lf 981884782378696758) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 747682210471264282) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13208400238163494748198) (lf 3408249))) (node (node (node (lf 10000343173) (lf 119855827861576) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 1053962166686400596) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120960038027460) (lf 999881586957221910) (lf 120960038027460) (lf 120960038027460)) (lf 1810621)) (node (node (lf 1695889) (lf 981868287690965016) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 828744803935240200) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 828759099599880230) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 18143619768329) (lf 94563637723180) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465551409306) (lf 8191246156226359771144) (lf 104465551409306) (lf 104465551409306)) (node (lf 14967070927) (lf 909835981749305414) (lf 14967070927) (lf 14967070927)) (lf 3244369)) (node (node (lf 4362346521) (lf 8265060184905422045248) (lf 4362346521) (lf 4362346521)) (node (lf 14161633475) (lf 1071944682177413152) (lf 14161633475) (lf 14161633475)) (lf 1071985919098699946) (lf 3383707))) (node (node (node (lf 1368199) (lf 119852807913479) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 9371954915616207143002) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 7453232291282698944544) (lf 14966972619) (lf 14966972619)) (lf 1148553160883421374)) (node (node (lf 2214731785) (lf 94563637493800) (lf 2214731785) (lf 2214731785)) (node (lf 2523186) (lf 6272613635771236352008) (lf 2523186) (lf 2523186)) (node (lf 50033349713947) (lf 7969885243834116915238) (lf 50033349713947) (lf 50033349713947)) (lf 3195179)) (node (node (lf 101715094446217) (lf 981879284820557868) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117039) (lf 792714907673296908) (lf 140200686117039) (lf 140200686117039)) (lf 12986944728738600517664) (lf 3162463)) (node (node (lf 1008911880453079184) (lf 9371954901322555981888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106338197510) (lf 792727002838073386) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114718415) (lf 1143997877296545816)))) (node (node (node (node (lf 286731) (lf 94566053412875) (lf 286731) (lf 286731)) (node (lf 10773096719422698307588) (lf 1053965465221333064) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416455883) (lf 972885281584382020) (lf 120410416455883) (lf 120410416455883)) (lf 2023603)) (node (node (lf 614411) (lf 128650914381835) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 972865488697360416) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 891800692518862880) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 14161191059) (lf 112158239719464) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 8191102041038283653128) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 909831590682116158) (lf 6241869909) (lf 6241869909)) (lf 3162431)) (node (node (lf 1279072873855795212) (lf 918834385179476022) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 141300197744825) (lf 891813890684928012) (lf 141300197744825) (lf 141300197744825)) (lf 15772442787) (lf 3539307))) (node (node (node (lf 1597579) (lf 918839882200645643) (lf 1597579) (lf 1597579)) (node (lf 100067236438150) (lf 9371927886321861476428) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928820162629) (lf 828753600967917590) (lf 59928820162629) (lf 59928820162629)) (lf 25233924214)) (node (node (lf 918828891447050372) (lf 864774696171208728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452267) (lf 855765302188163080) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 882806693040783396) (lf 14161600663) (lf 14161600663)) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 7084369473998944649260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819341483) (lf 1071957875511640072) (lf 12819341483) (lf 12819341483)) (node (lf 69825498701855) (lf 130854232637520) (lf 69825498701855) (lf 69825498701855)) (lf 3227975)) (node (node (lf 12819112095) (lf 9371954895824997842998) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 84672328106010) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261609034) (lf 3506553))) (node (node (node (lf 11074117765) (lf 6845693963) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 1053965465221333076) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 828753601236353050) (lf 1695823) (lf 1695823)) (lf 14093884496544902529118)) (node (node (lf 1302663) (lf 83570937462808) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 675614716265152520) (lf 12953460909) (lf 12953460909)) (node (lf 48933972287513) (lf 882806693175001126) (lf 48933972287513) (lf 48933972287513)) (lf 3277089)) (node (node (lf 1261056276323049480) (lf 1144008871808401452) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1564735) (lf 8781559980984648679432) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 999907975236288582) (lf 140202699612319) (lf 140202699612319)) (lf 3391829)) (node (node (lf 53330676293649) (lf 9371864829330008408128) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 101166076821540) (lf 46734412161093) (lf 46734412161093)) (lf 1639370194860736556) (lf 3539327))) (node (node (node (lf 40133852209157) (lf 128651921014868) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532859376786243596) (lf 9371999951612480929882) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 7453250305681208459296) (lf 16040845519) (lf 16040845519)) (lf 2105569)) (node (node (lf 5436088337) (lf 100061195714600) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680295) (lf 7231844327605877866504) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584816600607743361050) (lf 8781623047872106397734) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440941)) (node (node (lf 119307817394313) (lf 1008900882584829996) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325175) (lf 891794099475628044) (lf 17114325175) (lf 17114325175)) (lf 141302345490649) (lf 3342687)) (node (node (lf 2617548835) (lf 9371999937318829768768) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 101166882127920) (lf 48933166964805) (lf 48933166964805)) (lf 2105583) (lf 4832165899)))) (node (node (node (node (lf 548899) (lf 100061195714567) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 139646433280072) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 999907978860281926) (lf 129207314784459) (lf 129207314784459)) (lf 135255098540210)) (node (node (lf 1663115) (lf 139647305891960) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7231754255613330292744) (lf 3154468903) (lf 3154468903)) (node (lf 1531274456747122756) (lf 972865486348484640) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3195149)) (node (node (lf 12013756563) (lf 6845792296) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7231916385199915925512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 107764488208452) (lf 6510321741) (lf 6510321741)) (lf 3326271)) (node (node (lf 2214846491) (lf 9371864823832450269238) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 720658413683736598) (lf 106115557105825) (lf 106115557105825)) (lf 1613989) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 105562176798784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 9371954907919625748556) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 7305793441184017317910) (lf 59928551661581) (lf 59928551661581)) (lf 1007723)) (node (node (lf 385055) (lf 918817891968155672) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 81372987916296) (lf 1450033) (lf 1450033)) (node (lf 16577519767) (lf 972878685588357156) (lf 16577519767) (lf 16577519767)) (lf 3195163)) (node (node (lf 100615582834835) (lf 819749697026965548) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819259563) (lf 8191210127429340741640) (lf 12819259563) (lf 12819259563)) (node (lf 12913288357382577569822) (lf 7969885257028256448574) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457353)) (node (node (lf 14966579355) (lf 1144014369366933558) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 792721505279934496) (lf 6644359235) (lf 6644359235)) (lf 109412288176132714901618730) (lf 3375485))) (node (node (node (lf 13221798021) (lf 139647037456456) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8053899348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 999900282681540634) (lf 7449747535) (lf 7449747535)) (lf 140204310388959)) (node (node (lf 1695903) (lf 1008889887468552216) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 5903651732698609958920) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 972878685722574886) (lf 66526963769369) (lf 66526963769369)) (lf 3162407)) (node (node (lf 101715631349911) (lf 9371864818334892130348) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732417495893667069982) (lf 8781623031379431981064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1843297) (lf 3539285)) (node (node (lf 123708011454623) (lf 1053947873035190336) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 999889287162609700) (lf 13758931139) (lf 13758931139)) (lf 69826438291503) (lf 119855827861515))) (node (node (node (lf 79791760605864921497911300) (lf 119853613269003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 1053965466160939104) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7969786161343779700768) (lf 53331750363153) (lf 53331750363153)) (lf 3195139)) (node (node (lf 11879456909) (lf 1144014369366392872) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8781370829800298774536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 972878686393663536) (lf 121510733373595) (lf 121510733373595)) (lf 3211569)) (node (node (lf 7969714099905612644488) (lf 1144008871808794668) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 999880490532716556) (lf 140200551833759) (lf 140200551833759)) (lf 1153045214564942040) (lf 3490145)) (node (node (lf 11476967587) (lf 112157031759944) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 104465953882174) (lf 48933166964745) (lf 48933166964745)) (lf 1007735) (lf 123154362794024)))) (node (node (node (node (lf 1204357) (lf 100064618659894) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 981896874993287244) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634004080183119200394) (lf 999910177883537482) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147447)) (node (node (lf 95117487743109) (lf 83570937102360) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 8781280757807751200776) (lf 7449468967) (lf 7449468967)) (node (lf 14967054535) (lf 828753601907441700) (lf 14967054535) (lf 14967054535)) (lf 3211535)) (node (node (lf 83572884127876) (lf 1008926169741606952) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719513) (lf 8781442887394336833544) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 909835988728627270) (lf 761933) (lf 761933)) (lf 3506497)) (node (node (lf 2080595991) (lf 1053942375477051446) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 909809598033641494) (lf 141300197630113) (lf 141300197630113)) (lf 61029808136231) (lf 3391859))) (node (node (node (lf 4630585349) (lf 105561169854475) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 9371999943915899535436) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121509793849541) (lf 7969885235038023893014) (lf 121509793849541) (lf 121509793849541)) (lf 893021)) (node (node (lf 1187979) (lf 83570937364504) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 5903633718300100444168) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108004269683425430) (lf 7969885242734605287460) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3375389)) (node (node (lf 12282159251) (lf 8265006130714777223212) (lf 12282159251) (lf 12282159251)) (node (lf 104466222563498) (lf 7969876220142187741192) (lf 104466222563498) (lf 104466222563498)) (node (lf 17114603743) (lf 7969885260326791331908) (lf 17114603743) (lf 17114603743)) (lf 3457357)) (node (node (lf 8191210140627843104918) (lf 1008911876090298432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 909815095591780384) (lf 15235326147) (lf 15235326147)) (lf 130857656139978) (lf 3473789))) (node (node (node (lf 319495) (lf 112157031759883) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 139646433427540) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 6493992592248802672672) (lf 6375989319) (lf 6375989319)) (lf 1153061708850118878)) (node (node (lf 1140957193) (lf 1053925883742339096) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8191047997842755108872) (lf 12282388627) (lf 12282388627)) (node (lf 15034163352) (lf 7453367402570055188518) (lf 15034163352) (lf 15034163352)) (lf 3309863)) (node (node (lf 119309428007063) (lf 1053936877918912556) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 720657313635237900) (lf 12953575599) (lf 12953575599)) (lf 53332689952801) (lf 3440987)) (node (node (lf 123708011454609) (lf 981890279936835648) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151028807) (lf 891803995617148966) (lf 56630151028807) (lf 56630151028807)) (lf 110621361574202983892762670) (lf 83571943997464))) (node (node (node (lf 684626317392527492) (lf 123152148201483) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511117) (lf 1144042956669141094) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 909828290536620064) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3350935)) (node (node (lf 792721505079361672) (lf 1144019866924613672) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091751) (lf 7969732104954111623176) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 7969876242132420296752) (lf 120410684874907) (lf 120410684874907)) (lf 3391797)) (node (node (lf 7969822190145161560200) (lf 864791192066850870) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028272) (lf 7305604284502109274124) (lf 175926223028272) (lf 175926223028272)) (lf 1153045214564909216) (lf 3424615)) (node (node (lf 12013854883) (lf 123151745450056) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 12349243472) (lf 48933703852041) (lf 48933703852041)) (lf 1007699) (lf 128649974317067))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2234ec0bd1d2e1a7233fc05b011e19fc74c4eb58e461c841c34eb38d6e1cb2758c05502451e7e3cf877c8d3f02f439d869e9c030a5c7004eaf8e5a1cee3da873a9d5b025415180da8843025c2104eab80b602f434e87b30d1201dc0038e029d530b4406d4ea787320782212c09708491cae39587b30e8611fa752c067054a036a751c3fb08f11b3636681d09d4306840458ea09b0f155c6c346df85e21b7a750c10305e219ea74fc03b01393a760ab81e08d4b02f435285dd8eda1e5c2ee4e9b854617d274cc45100b60ecc1fa83e29d273a4c05e4e978f661d0c23d4e9580b60fd41f24e099c1202f2749c6a11c8601da353c6a701793a46326835a8263016c0a381309cdf157c7374e8f9c861d1a746c69d0179380e70182248f3f1eec3cf86089d1705ac08e4e8980b608d401e80729d0f0b3c1d34e859c861be2741c14701ce08dc14886de9c6b0df41634e0f8abe11fa36fc05b0d5e1db436f82230026001c70746af80b61a443578e349d03016c0a381328e271e5438946cb817a1b2c0e84e7f84b20b5273ec6ab0d71386e00c80bd1c3619da375c76d0dd539ee1c6832a8e4f1e8c3934e79874e0caa39ac7190e6938a671480bc9cef013c13b8e7583ee0852739c69f017935d605e8d7508f139c61cc832a9cdf02f423f8d759aea1a72736ce5d070d39ae07b82d49cd30e2c18e4e2583ea3892733ce430d3137de0338df68487023412146e39b921b8c3d646ff8f761bfa732c2bd070d1b8e3cd86e30475398e262857a9cc30b3c10a4e5f8e961c6434d4e13812203dc13e8e129cbb1ea438e467d8cfa1d2a72dc7a71b9108a615282289cb318bc72bc6410f4e1eec3dc4e558f361b8a729ce3305cd394624284d10a1e18c26fbc2a51bed393e3e4875d8f761d723d4c7ab0f51393635280bc8e9f1eec3a747c58f8e1f146f44e4b88de155236bc0f30dad392603281b90602050a373c0bd1c361b9a372c7b30dc9391e02480829c8b07cc2cf82268db71e8c36d46cd8d9a390e3d1868c9c830174098467b80ba19ea71fc2e51c67379c3174dfd8dce38cc161407f808e01fa37fc6ff05c91a5e3da86969ad737f416146878c1219046b5879c8ca71a1c3294e378f6a1b9a715c05f1c6d38a634e87b30d291b5e0488e288cff1cd433ec0bd0cfe1a9a33ac6d70dbe19d433e86890e6638aa71ec6a1017938ae71580769c771e8c3974e398dbe1db43994e3783e6089271ac073000a04ba719c7b50ded38c671880bc9c5f38bc05e46ab8f461aaa718c6ab0f461a82717c6a30d5a04ba33dc0bd0d4219ec35581349c5b02f435282c50df719f437d4e2b80120f8a6fcc0911bf11aa63d986a89c5301140534e1780ba385a713c05d007a039c0a38dfb80e602f46fd86889c4b0ac403382ff04511aee3ca86ba9c17382c36b4e23833e04ba710c7b30dad01f6031807c8d6f1ed435b4e1f8f661caa70ec0bd0d4219ec39783e09c371ed434f4e099c121a92365cdfb0d95386606182d49c2f040c70ac0bd0d4219ec35581309c27013c0534e118212050a707c12f00e638363548e0b8f661a226c8c0971b2138261118e078cfa1b7a702c7c90f0f1eec3c34e038dbe02f433e86a49c0307cc1114dff858237f605e86f51bf71ecc34e4df9809a029a6fbc1f5045137d630d8de30ca137ce0118035042937c63108def8ca21a1e3e286870f6f1edc3204d5f8c36357a6e4c61b0c5d1c362878dc88d0b1a14386468383fe080430b463189261d5431886830f5d378e6f187c49bdb04f418c4deb8c3a18b26f4c61b1ba5379e3d38de58f761bfa340c7a90d021c741bf4de38d0e1e943184de18e3e0dfa6efc7770d061c7c1c04ddd8c3618c26edc1fb006d376631186528e131f1c3844dd78e9e1eec3b94dd583960e026e9c6350ca5374630f862e8e031c041c086810e39373e3e287c70df937361738d938c82364c3804dcb85b20b9a6e4c48509251e863d086089b8f1b0c3a8c7ab0ea11ace34186b28eb71f1c3ad4dc581fa0b526e1c6090ebe1eac3d04dc186820d0c17082569b7f1b0c6dec7ab0e0136ee16982cb01b536e610282af04ad36de15582569b6b148c20b84469b6715946d8c7a90f561dd26d7c62306a20bd26d6c01f00660f6a6d5c1f903ee0d126d4c341068a02540fb82ad04ad369e1b183409b4b12cc255811a8107018c0414da3821a0472260c3c10981368604b8465078210926cfc6d70f661bd26cec34b06891c3e3d9870e9b37031c06b81e280ff018c07c816100fd366639886ad8f2a1ab26cbc0950689365606680d3006d364e3d587bc83f707e40fd86169b23119c2124d8f82e2137a6c6c46f01b5362e292844a9b13182c30884bc9b0f114423e4d8581f2018c0b6807c9b0703e4031816f00fd36060b181269aff059426f47678f661d9a6bec525089907ae06080cf03cd07960f580c303c935ee06a81e69af3018c07d80809aef018c0404d758f661d0a260c09708ca107225dc4c10c1a12ea6b9c1b103c2078c339856d0c9135c6320837f0f721eec38d4d6f895a12640bc4d6d8a2218e420285c909d219043ad8d6b8f8e1eda6b4c6390b9210142d94d678c821bc43cd87be9acb14943244d638c72144420284ee9ac314342754d5f8c5e19443d28d5d8f8e1f1208cc1190311356e30f86309ab318c46abc5fd05c935560fe82ab0461) (ReplayFast.packedGroup 6 0x1e142d985d10cc20d8c7b188388ff7213c7b888390ff619227bac6410bee18b23fdc089011a3d8c1a586c5101a1bc4136820b0ff53dc67b888770c4e0d8c7b9c5490cc53dc631c808b011e1edc436875b1eb13dbe128833e909f3dbc41c8f610d8a1b2439f884f10ee18e4320484f811e0224291885f087611d44274f6f8c4e0d8c7b6c5e10cc13dae291885e9ed307dc12b4f678f521e227b2ce570c593d767ae86c29ec714647b0c08b01123d7e0e5818e9ebb1ea43164f5b811e02342e885e10b6622127acc48509dd3d5e02f87331c76381c71e800f04493d5604880f501b53d4e00f82149ea3191c2234f4f8a46141a3cfc79f0b493d3602880a89e97108421283bb1af93a5e1f18e9700ed3d26149837d06ad3d1e01f83f107c63d1674b80749e8701140544ecf82223b3a7a0c02503113cfe2a3857f890e140227dc4fb023115e62bf86430af13cf607d8f3b809635da79cc1a505e204ba79bc4870a4214e42804ed58286128c0bf4e9d81ca010c218809c9bfb096c6fe4d5381fa3a726a4c58f1da9351e6a4845508be351a6a4cd5308a6352279ac147177d3cce07e81e09887310422a8c429e6303540f04f2f84fe1922796c53f0aed0c2617e83091e570f141e186169e531cd41f046e7811a0a643734f279c6e0922792c525088d3c8e1de83da873f0e7c1cb86489e43179c32f4f1f854e03f41c882d49e3b12142744e0b83de3a2470582229e3711543bc4f1980ca06e406d43938726192278bc6270cd614fc3314f1587fe01d4789c6930e9611fa74ec1ad1d393c460dd81429e1f17cc3244e9d87323a72786c5e10b853c2e15482d49d77019475d4f0989c2060a783c37905b60d121b0c36101b536360de8d8c9e0b158c23c4f03875e0f82780c5e301b5363615a8d8c9dff161c2e24efd8d123bee3548edc9df30a043244e959d2a1a2277bc3b907b53bd63bc86a70d121cd403b8ef380120f82778cdab04293bbe3b685da804f009c10a4eed9c8601da775c46d1dd30ee41f54e4581d20ffc7224ee78c121bf2772c04900f93b8e1d783e286430e341904ee18c4e197a76fc10902853b760cf81031c813b0639086409d471d0c23c4ea1809e03d414080a69d3f197415a8378871f0e3c1914e958d5204c2746c6f5058537f614781f11bfa09121dfc6410e420e021dec3bf077a185a741c1a30ef1388e0398e0d1c45391622b847a9c7319ac313853f0cbd38d603986890d523902714c7090df9389e28887929c1f0584701c04700f91b7636e86ad026937d60a38e22863718ac18e43138626183c18d4dd99c720f8a6cbc103026936060448e289ac3017c70146538c6a194a6afc0f11d2919fe22c867e8ceb018433a47c78332389a3e1c0eb1d451f0622a8e0e8f7f0a4c71a47bd853a3a823ddc0611c891ed631a8d5e8f67024c6cb408180d20202098c19902611eae0cc8e828f47022474f47a18c6a37d23cec6351bb11e6e0298d8080ef016c03b407380b601ca03ac05b00e901e602d80788b6f18dc2db45b38c6e16ca2dac6370b6916c631b85b08b5f18dc2d744ed8c7213b2274c63909d1088e02f8222813b022404e4245811a09120c1c08b03050f8e03083e28813023c20443e180c20f821f3c06107cd0f9603083e4844f017c113422580be089209ac05d026904ce02e8132825f01740974407811e101a124c08d0491102e047840a8c9f18d432744ef8c7213ba275c63909d51e6631c8d608ca318d432846558c6a1952123c08d048d1e5e0ab8ec08f2b1eac3d0477f8f561dfa3c9c7bb0f391b063dd86c080331e8c00c47798f663a3239cc7b30f251c8e3d987388e431c8c39047078e461c1a379c7230de51b2639186c88d6b1c8c35a47778ef21dda3b1c7790ec51d563bc87548e831de43a046c78ef21b1a3c5c79b0f151e063cd87808e7f1e6c39f47378f361cda304c7c70c111e163e387848e331c643cc476f8e321dba3a5c7190e951ca638c87288edb1db43cb46d58eda1b523b5c7950ed51d663ca87588d9f1e5436746778f6a19da392c7b50e491b4e3da86d28c831f0c32047b98f8219023cec7b90c811e463df86408cf31ef432046098f3a18222e7c7910b9d006633c80188cef19dc00c4e0180be3802711c10300ba388a76dc0f3008a01f2114c067045136e604a8db89b6f02546db441d812e1072057c091015d02ae04880aa883f025c20f4423812e108a118c067046108b6033822c845f019c1174257812a095a1f5c06907d5050e0328142810b018c04240a9812202a2053c091014d02b604880ac8233024c08c4189812606226bcc0491af1360e0258d829aab019c6aa4ed98cd6192276bc065035a055c0a14e11835a01940a88e109dab163401b468d8d1a1e8c37c82c69da71c0c378c79b0de13b461a682829d9f01940d6815502850b0614980ed06fa0b02766c23305853b2e35587109d931554763c4870a0d3b162f08ec38cd2199238ac76d0e290ea6321864707450e861d4864507411cf638c873c9d83019c0d6830502853afe0fa8ebd856608ae033822a9d7706b406d46a3826e046a05ec0bd0d461e543b585328dcf1b9c1244687855e17b2273c06300920202271c4e709c61a1a75cc6a3017936160248d849d6f009c01080809c5338a404e4e9587ea11ea397c08d0cf51a8605e86a10f461cbc74a4e979c3e)) (q (ReplayFast.packedGroup 6 0x4246012801b0245423e06780c103c52cde032806315a60bc459b4f939f261dc2846c7770a321592845c3510f3a42261bf87cf8e421f3a843c1471741421613882d4a1070d8c840c349074d41fe033806506de41f616d831c994f08dc11a8ca6a0f7358400b83e6a0f301940318c331652051c64050779c6e3eaa83ac68f0e620fd4839c3e1001201d27a4c19b1e9141c60318d77010a00740ea80daa0df0a446b046758cea0892836c25720d70b6c834c34b0681419e1d783ef07c141960f79063853e0892830c4791ddb3bb43a3505f8096020a82ecd9507d5416e23683ea9e4319a4790505981ae031c0ac81e8a0af031c062865d0bd94156220905387761072828c6290cc1413e14a80e31c7941363418230a09713940c14e9183520a847484d97833e365a824c05d034e3932823c0f5014d411624483c90c2d410e27e84c0a0830a5c113503f834a04d281ec0f31aed1bb612286ed0e321762805d00b0bb140ee7b08632a073185c81bc4690b720f2420f4f9586923e5281ac067045600b406d50278136409a819c3490c9140c63158616a05f011c041502d827a18ac81650058bf617f48024fff8c520d947ff502d890e14047c684c2a05718ac25c50298a1a14ac27450278326371c24a502586a20e02811c051015d347668e8b2f07e2349a810c4d30a323d9280fc4d31bd540760168230a037149480350198f261e9c3194ba997722ea40c58b68a02f0d3c78b50158c3e3962809c2e720231c1c3d8862ca01f36f4173485d8a3e144c42e500d869a024404a82cf050d2e1604d84051709402e3b68e4c9f173e2c32048238c3e187441150098a42078a803c0970122112a731c51509921ee433c87551cc54016249900385ce400638387569fff19b43314ffd8a5213aa342c84f0b610bde17b86850c5d3fee04b80931ff3121c2a485088d0b1a143d84ff78a5613aa7fac03b00ea399c3d14e299c520bda7f9c7a70e9e124a7f8c34d059e0eaa754cea90cf13fbe7c284909fdb191c1d54feb8bc217d27f4c2ab1fcf07f41154fe59c1a04ba7f1c2a51fb53f866f2879304ce0baa6f8c6350b96174c6f842038406081430b4fdf8c2e08141a24fdd811a0a3c7264fdb83ea08aa7ecc0fd07320b527ebc45d0766167c1f34fd58b3e0f927e9c41f084a148c2d94fd1811e116c3bc4fcf829604ca7e6c55b0a693f2e31086509f9303f47e3c1af01b53f1607e8fc38362036a7e0cd1907f634aa7dfcbff07f62fe23e2c7c50f493ed60328fb49f7b10ac2148b6c9f771d443c44fb99e8a0f827dbcb7502962d6a7dac06909753ece236865e9f6303d45b94c3b87fe0fec61d4faf854e0b527d6c7770f713eae2d682489f53025415680da9f4f040c5ae4e1580ba38527d2c057006d3e8e335865e859b0b341a68fa181460a1a7cfc28f03e2096c1224f9d81b2031c7cdceb704553e362328f8c974b2e8c5d2849f17393e660cc8e319c6204ca3bac5150eea1592055c0f701553e5e6de871c9f2b0d7416d833e9f2735743274127843a3332090c127003e04827c8c6c10ee53e3e15683789f1b0f041f54f8b8d9206427c4c05108823e1e1dd83da9f0b1d543dc4889890a12522a7c54f11113e0e295850d0acd3e062e8864e9ef704f47b8c62b09852216315831690db1e443c585b48a9f153c28e886c90ef105c79b454f811602240c8854f10ee022c04786c3110a1afa446c62b027a0c5a442c75b1b7a13bc406c60705cd153e406854e90ff09446ce454f8a9e223431a87b90d8e3dc2406c4871ef621fc29085390a0219bc324834b1019217e2c385be901b20342e685cb10be105c4424f7f869e0d027bdcf7b0f4e1b047b84f7d8a46105c2804f7b8a9e223443684c91bb93de66d8862c9ed70b5c17344ed8a5613b27adc4850ebe3aa63a884929d0f19c432447758ee61dd43a78e638f52124c2fd862c8a9f19a42a748218b16162401b45b3890e140a2a7c821110a153c43f85b310ee148429d8f6b1eb6140c74386649043153c43f85b310ee148429d8f6b1d8a1784281865f0c160cec2e045b38a9e21fc29f85b28ec30b2475445b38b661d843c5854f10fe2084292885f1dc202342e885e11ad22212410c8210bc23d6c44248218b661d94364875f0f52153c43f808b0112197c31488211112144c0c78d5b0382398a7adc5b30ec21e2c7ad85cb101a3dde1a586489ed716cc3b0878b0c1a192432f85e11eb622142e5834b101916ce045808f0b66120c7b588770a2613ba7b5c4870b653d662878f58907317a406d45b38a9e21fc41c853f10da147404580890afa15dc0e084c5031e16cc36186630f5218a44108d5b111116ce2a7887f107214fc436851d0b6621dc74385029ec339741c04e8786621922628c6270cc5213e3c587908b67022c04785b29073022c047850b0a4221dc2d9cf5910d9153e2d9863f0a9e20e47b086c70e3e1afc3ad81cb109e0d3c1c0484f909e16cc31f86270116023c33186610a521784276888510ee17247b5454f909e191c2d9863f0c4e1f6c045808f011202341b186630cc214a42378f770d7e1d6c27688770a4613cc278854f10be31445c085cd055e3d54743880c9eef18fc7b8c08b01120642427c5b30c4e19241a5880d0b9622142c385e10b820cbc33047fb84a217022d9c5190ff6221431b8627011e023432087b70d92) (ReplayFast.packedGroup 6 0x19ec55782ed07111fce03184df15711b66031806715520a7c1488abd0be22aaa352c57115720cb61f98ab6820f155c19686a5020e1a7e0318ab68b431cc471d86ad1c7a003472041078aae041a2cec6110c1612fa083c6a5020d04ae0e5883c820f0cb403181070db22d42083c063065a1a7c5944105852201647398e4d20de19dc70385a10b3a041408382230c1204ac3d2862d0fc91a9635287f310162a7e0b5909090030d3474347f3865a2a7c1fb87f3153e0fdc1f8832d00ce350c2cb8801157f330c11a8cea953f1b6419680691a99221e33890329107379417546a5865a1a940348c128d4b0cb41fb83f1181a019c5f0859717aa08d4352483782e2423a405c32d0ac22ffa3f9c633211a1eba3e9cd210eeb0fc468b46a590021dd43f94561804a006c092432d80d2019c032806308ee0cb42b08b2519a230c469283ff2136348c5fd84df1afe0514250849918fa16442cb81990c2e32c474486890d5204c4099810305e2315419c8d0c8ac31a941ff8561028a1f4c847869f212d1f4e2b081450d4a0ffc19680cf0182019440581e30fa5202e0a38ba48fa701a45de45618d4a0cb423984770ac21f4c70d83ff00d2019c4058bdf0b2e16440328ba5106e01a444186891d122f42441c06900b21aa47208133001a040c1788779175a301c14b833b17d520de0b88069034a067c0cc8c891896324c25084990672185a405c06918291f4e1fd83ff065a11cc23b80690fca18cc3d787771016159c26f87d31a7d207e30d864e901714543f047db882e16fa2b0c6a507f60ffc196847308ee1f6c3f286330f4e1ebc3a787770ac21fe628c85668ac3158424b87e08fd30bc414e8f988fb701a40b581631a7e32443e9c06500d230fc0cc806719ce165c65f82351d121a2435481310266003408182f10f8e316469b8297067633c2352c6a50db3134c26388708d4b0cb40318069168a1a940b58ab28d4b018c196806909be2d1234fc16b09bd0cb623b847508e60fcc1fa832d0ce217bc2f986690db21a9434f84e1019e0304033806500c601645868b03161e2b0c5888b0109fa0a54584808f0766101c39e86a703322b940b881e88d3f121c270806500c61f6c27e87e90d3e2b543e98acc8fd32d5c3e98b4a8fb70344067806900ca018c5ac84c30b3e18ac1bc8b37103d1a7e27084df0fb6066434f859f039620da34fc06300b22c7c5a78291011e0ecc34f84068fb7018c3ed859f165e05c457b47db910e21ac70486328fa70ecc7eb8eaf080d1a9623b847307e60fd41f6832d0c86191433886690bde17cc36c80d3019e018c2d98ec90fb61f4c35247db819e0344033806500c62b445868ac115ba18ac3de837916691f4e033806500c600a400d83db09be3e2420b8597028a0a2c3e987db15862b645888b010116067c14a8e168fb7018c3fc859f163e2a7c570829101121f523e9c88310d6221c40586370a2a18cc2e58e568db3034c067806700ca018c02c80290aaa2c3c5698b59053e167c36c8adf0116067c35387350e3217642d484251fae2d3236cc0d3019e15540318067161e2d642cf806900ca1b6459b87d3098618ac40f47d380ce01943068615063a207a36cc0cf00c6019c5878b590b3e0a7c06980d100d20194014833b06f22c4c176862b03e6410426186d90c2241dc2e0842516990cb61f683f500c60cb4352cb2300c60fb41fa83f3167e137c0b58e1a8cb70ecc203432d87ea11cc23a847700ce0194031865b09be051419686a516062cb456387d3214a15243eb8adb0fab067c70b46a58cb611dc23a847307ea0cb431384df028a1644033806500c6363c0b586a50932152430b82d70fae1f6c5548aa115461f540cc87bd1c2e2abc14f865d15791f6e033806500c62b9455f8ad70faa067c3de8e1715da0a7c32e8af68faf033c7a047d5811e022c3ed87d50fae3d642ce85a10c7212146e146a580c62aea196c4df00c60cb4596816b15750cb6014801b0b220f6c06980cf093212842aa86170a46192419684df028a1a94033806500c601645818ac70fa62c8485281a505e238c2352c2db06920c8a32dc0290036165c1ed83f507e611cc23b80d3019e019c032806316aa2b445868b2b15fe196c56085550c56148c3248389166a0bc440f87e91d0a08cc2f88b1c8713034406783888cb7018c0338b0d00ca2b44325865b1aa21974742886b0fb6221c3528633033238263d78777214135460338063161a07bc0328ad100b22cd433081a505e20a742f88b1d04661f4470446a580ce018c586805916ae3a1414f86a48cb7019c0318b0d00ca2b4431486570cb63a146a88b3487130e241bc46ff8dfe1e9a593caa51526062c55147d380c6022404787d3152a110459350a5853e0a4459785f11629428e84d8b24a14314542b3509f9bae125a74bc017000e3a5a70dc0691c3642761fa83fb1811386e034806315632acc1f68ab0825704b40958e1aa1370fd41fd8d12a1331a2470f83e09aa30bc440f4b5580d2018c5aa83f51aa1425e034806507ea30fc0a38c909e8f3a2434482210ef133261d78f469943328411c8cc89dcf3b9c1725095846608d458e4e8580d2018c5ab859f16892b1674282c29583034c067806900ca42542aa47f980d201940318acb15822b54562859f04661fe284ac487097d424e5568bb9028e2e6a36ec6dd044d))) (q (q (ReplayFast.packedGroup 6 0x2eb63098d12820b06ac5d64041808204121cdc05f07353a5e0d1904a9d2b11847ea4e8b854e3f22276c50d09d93a2614c82428f8303bc3e047bf81da1efa3ddc29b0f7534360ff8d0c880f1144203416f82de2f825eac1b717a93a160db8a9e9cfb19c47f84e3186a21e72715c1bd1d3d386e07d80808f47037c3d14da78692369a022c045207913ee0db84fa9b7316ec6dc4e178042008c705c25701b2107a33ac59f0ce9382628186150689379e06280c704ae00d420f4de388de0abc06d4dbf9b7e0b9a6e1c60f067d36de3d4862e9b530b6c18a4d51a0563842695c2a5045d349601883470d06121c0c44d1386820d1c1a58db89a1b0bec1164cf183ea08b2673c779195300441f04ca19ece18b2649ce0d00e90b0612d82c08ceb3a5c33a4c8d88de06f432e8554991707cc8204c898c4e121c2a484b898b315242d94c5580a60492625ca1f0b9a2562463c513118d30fe07e857898670d141388da8984f18ac259831898330ffc2b1847e982f03cc7a14c15808e04240a9811e95db186c5764c098ce217d2203c3b10852101a603c37906920d125f8c5bd1fa52fae0fe8db687bf328411b83de97c303e40424bd588ce13f42aa4bd1822239225d6d00903112e96011811c974306e41bc4b5983ea08c25aac25105052d3e30586110d060a9411547259cfa060a1e8c051014d010e1fc84310086039422983af20ce1cb471d87250e8e0f442658478969b0ebc2298e9d0d322d2e71d83e0963f012c03e4b1381f60212588c59f20c52c3e1f68b5295e3143c242849095df1d3c3b985688fa71e9c28784850fa52bb66f1864e953b07bc54e4ad78d0218ca567cfad0ad12a7e27e81888f8f06643e34a8d842a16623ebc089011e2e223e9c74f09211f1e0768e148db319a4324469f8c1a185418e46778a46112a1efc2351951009e00d8026873702340f9867680df2bbc57983ed15e10166037806300b22bb210fc3ed159d016602c806f15ae2a7c0318e1b156d040e176813280df040c1fd806f15ae01a46908a9f1825059617887aa820b098404e410380d201640378d1315ae2a7c604406f87ea0fc402c8ad700d23034848816b0fa50166014801b07b6059456b802500363a2c36c8063156e2b5c0b281030f8e1b640378105034e1494213845f098a019c10f839b16e611045f08a8d17e6306c04783b300b10e6e22f84270a4a04140d3821f07be2fca10fc7d707262dcc01d80df161d04160328ba080df1b6408187c708be059456b84c500ce019434f8ba117c22a340d3839b16e611142208c1b07661f5c5f9808f00b30a4411b80e900b22b4c71e814500de38ec08283e70026087c33d47d781a203041c982d50be63cba1cdc4270076037c1ef8bf30fae2c3c1c9c39b07252c3e0338be101a2030402c82d50be20964613829f1b011f5e06780250a46363c0c48bc103162eba1efc0df0076019c5f08059046e0f7c3eb46d982061f1c22f816515ae018c1fa86d90aae157c6c78aa48db3018c58786d900ca2a840d38427019e030402c8b3701de03c45528aab02e23a9a587c089011e2a4c2208ab4906f1ec431947c782ca2b5c0818069161e304c3e385570abe20dc5de47c780d2018c5598b1300ca2e740d3845501d6019c5ef8059163e2c4471e8e430db6165c5e8823503de3a243e38223028a2ef417682f1064a0e346034b378d4e1d2c23e4b1f89c201a40318ab3162601945ce81a708aa03ac02c8b1f01792cb63b78532963f0304034801b0112023c5b78c11088202a2589c06700d22f7c148829f17e217c460c4b1181a601a4044808f16de41546084b0f82ca2a7c56b4b0980d201943088b018c16130a57bc70705d52b865568bfb07ea2ffa0b2c06315ae040c033806500b22b8422f8af717fe2ca46198cd5034e165c0b28cb520f2320401e823501ce01cc3448e1f0d5204cc098800d002a3d1c1f34af795c2018c1fa8aed8ac22ab2570c0690ac22fea0b2c16521212b7e30a8add8c1e130a56ccad9164a0ff46894ad987ee0fbc5914ad7820614a47da4ad59bce0b9a569c0e9046e0a44566c7791c2a1a240028072958f0fd46954ac387fe3482560c2971c552abe11a8e0a8f8b1f146e44aa38052006c29283da87bf0a440f782611b0202741ef86990db6089254ec23320dd202e7198dca8fef2d242168a9c8fe70b6c1a047d98c5241fa369cc8b07ea3232352c2351969040e2b081028adf18ac83e43898bfa0b9a083cde51b95040e083810300d2304c2b7806900c62acc70d806717be165c1c48bd08adf040c03480631566304c1ff8c1501d6386c60b8065173a019c5ef80c1003615c42b5856f177a051c2cb8bd10c9200f40f782351d121a2c369820f04b2029c5b7818b04be2eb419a8bea865b2eb45de818b16dd040e196810702060fc41fa8c0d0d4a1f5e2cb8bd48d4b019c5f08389846a1fda081c32d07e20fdc1fa8c2500ce019429c8ba117c2303461185970ae22f543eb8bc1175e039c84381031d2a3a22196c10700c62aec19683890fb205140338aa900ca2a8455680590db22adc70d845307e62ae46c7849909422a942c88617033203bc3f48e17155e0ce4551438980ca018c35284dd02ed0cb6031832d00c6019c554806515422ab455c87f30a7e14e4352856b0ade2a9455b819901de114c36c87d70c922a8c04581030f7a) (ReplayFast.packedGroup 6 0x198c27b8da78c1e369a860c099051542d638287070eaa19042ff84949f43418c5e24ef986de18a43314d1d8b9242d25e2d0051fa92c261e08465083d0e3e281861520d103461a58b0901a2368477c8b0906960344614838f0c86110c1448213224a084488580971f42103401b859305c6367408c911921ad0e3e58480d11b420d2c77c91271eee2c240688c29225219a43378da10696435c7838189018a0364164836b056a0d140f3842505060a1c30a82d70c1e0eec1048c55071e12e402284c521e24304895912d178a29cc68e8a10978b14ac5e2512da0e229ea895ca7114d234745055129a24e0d3c7bb86690cde2c240688c292252274c4e889db21862762894cda10696435c783818905920d14141861505ae183c10484b9098a0ba438287070eaa1ec424985fb090a18b44ef50d79b4200cc21280d921ad449e584834b01a244966d0833f068618541718c2503113c1e0c48f06a247370c3314ef981ae10941e38c259df23092890c99906a2292a83fc2db06da0cfa77cc1b503722b741a24c25867e0d0c3078c2498530d2c33882cf05060a1c2218ef89003367419f81b5031103461a58b09012e104c20785231c12061c0c28f770cde44748538523012e0d2c209840f1c12061c0c2911d003641047bb866f100207ac068866920fe4484614833f09be40b41bc511d8ec244741088282a2430d2c2918e0900d2019427f8adca23f372437fc2d90dfd3e863b08fa1056a17d288ec761006e02941434fa18ec23e8406d4b7b811602242a78fe90b3e2dea6a8cd510975446e441862ca1df27b40e590eea203035c1bc477193da29b45418a770396440429585670ee61dc43ae8d5d205217ec6e950c193da29b454190c114ed3de67bc8566a233189c30b51178cd23142429c05910a520ae02c882aa22b0d446025113827612ea87ac6370cf221b46de87510b0643d25d2c0331749444616c82e8a21700a48854e6d9cda18b2887c4c50996441446f510d8c460d44328510b81a61092884c36f0c52199a854d0a90f95441e26e84b8a20b04f425d5103899213345075101869e0d4483689b4a1ff184430584b8a1fb0c5c87dc1b3022206227eac62d0f4e37943a78fd4a1f3181c24950f7a002124a87ac60505d21254879c209079a1662878c6ff0c653d762648f5d20c13dae7b59068a1df0d3c1b789b50e031c046e550ed8c6a423a875c35d20d936de30d8db70f110e263c986790f4e36f41c4862ea1d3411421250e78396064a83ad07509253d6e2638f5b21c53e167c28494978b072c5e24fbf9f7e2ab2872cdbd05d534762e98d1ca16b16144364f0f8286130a584c24b1612368485890b501ae11a478786430a4a10fc2fa827121c24392441c8830f4d3fce5418a6f099218cc2428ff2a1cb166430886130c16437426184b90312137c834813d06f1438e2429028a1c3189c7904c9d8a56174c64e50df806e0b8c83cc48b0c2d3c3e234840d01ae034c7879078a1bb130c25c813909bd436e26284ba9e1f0d2c78750d99bca1d3c86ac80d092941e61a590b1049e092c6d080970bea19a483c844d04ee029401b85990c22182c86a90d7a1a60de286ac2e320d2044426150d3891604fc7b850d18916046a83cc44120f142d6584842507920eec85f90b4a19f072c85bcdcb1f2e0e1a85ad0b5161210941dd83c9078e166413b844d0c8617d485b90cd0c1e196483450cd8c2e0cdc33150cb8cc6183c83450c98696431e3378648a18b03c434e50c38a561f12860c1cb0a56321285acb09084a0eec1e490b5217f09c42cc50bd839642ee1c38e5d0c5d42e62f88ec2a16b2c24212833d07760f241e390b50c2e189c85b4fc19f822caa85bc44d0c8640f285acb09084a0eec1e482770b3142ce337857ca1630d2c33882cf215e109401990b1181242cc1b18686a16719c416790690c1e198c81e50b1867606240d583a6a15f11a460450ad8992125a760cec1070536c66d885689613148c58485b2a15716142e985b6a01307dc2cc4f618e0e0b9a56ac2d915aa356a602cf611ab5300e1ec82130b312c268048b0897ef2fdc602864d180542a63d48dc8a01319bc8044ff18182028c7f850978356036a813c2cf18112c2658490270826025c84b90a780b2212a852c6791b7a372a84bc24f030e148c01b83d90899424610482eaa11f1e4c72d4f9980ba3e62813cb09204e4022436c63710d9423626384c9143141fe2628fb4a0f3165c145507197fe2ee42af8c02a04f148c2268413012e061c1279071049e061c291844d079a0604209809707b2410401b80c10ce2409c02c882b1b8e072c5e2855b178141de24b9075a0020baa838c3d9006e41be02c8842a0c713146444dc7a0c2371c24b50618396063264ec1cb19393e460e585691f220632827c1cb1771412e10e86e2a083042c092503d8d0e17d2813c1ab03cd40262918f769fe300dc226805705a20a2a584c40f012e09dc22080a316123f5e125818501b52c26584859898532f0c611855f18513f5640684929f9b18d430d8f648abb15742ad8563178930960d984c28abb30942ae8bc09f93072c5674fad8a3a409a7b3c0eb20c13b560dd8ed48dcf06843734f43809a049260cc0eb18312fc62348bf09e8303ac83a4f2f81f241c2753c089209d3a7e22a8fcc9abf0a641ad4d1388ae357a33fc0eb0cfd)) (q (ReplayFast.packedGroup 6 0x271e02780a8871f00a428e838e9357147c51344f58a3e2712217c51f14490e3e28c851f22522882014c029069603441c78b09085e19a48918ef921e20d3c4e38a010c6e13d451389d914a2172460244f589ea18dc4e289d50b9218748318f6489eb18dc1a589ab0b9219046b8870709ea0adc4cd828313930b647ae49ab9442272c4c744ff83960efa217c029069603441c78d1d09fe2c244e4842f14ba296c4eb861b184a18b43d884f52252293a217c63701a200a41a5838f139210bc51389d90b92190427a912914a110be31b834b1a3a13fc584842f138a17243c987a713b6186c1a58c250c5910be89486370696347427f8b09085e26ac2e486410f261e9c27a8dd1133513d638387210696072c1c1838705ae0adc27a82e4935728a4510898f039644542628aee885f18dc27f8b0905b610bc16d8a291442186c1c187b11b8618b2217c5c90c821e4c1c187a71b92294a014c34b01a20e3c584842f0cd2448c87889c700523e844d54029869610bc01489c78a421b62014c637085e0e3c1a5866922460dcc8788ef901a2347404b8dc71eee0c8c27b834505ae183c30982e31e42107c014802307761d840928599050e08247aa82e90e0e19042e49071138d371e31b834b0cd2448c1b98ef9012e3ddc27b834505ae183c3098f21083e00a41dd87610b320a1c104809905d21c1438386c70f6219040c985c9039626446e88a34907713245e2442f871e0344217883b0696272468e84ff161244a453b8c25178920ee894883a9b871314815483b8c6e10bc1a580d1071e272468e8b09080620ec51a8a7b0b9219043c887070f160b9c30285af0ba629ca41dc4ff069620ec30d8fd5184b13148158aef984a12e41bc8dc2907718dc51b85c9071110be068838f10760d2c4e4842f225e27b2217cb0903962bbc5418a3d0c6a1c044da82db221e36741c181810c82371c2178f9090770d2c1c780d1139220ea68ec0c501b20b2420f8287004602a24e4c671059e44941418287009e02a406285ed204d13fe30a84ff1b3920ee31b838f01a22c244e4883b139a172432087b90e0e1d542438d1d098a40ac6e5897e9a3b125c1e789c0907718dc264883b224e273a4e4c63716120d2c0e58aef1a3a17244e44d1d83962904380899505b634746ce84c509fe40aa380c3510e01347616d8d9d070606043ab906109261b0c303900e87071b2439081cb0696367419f8181069e3d7c1c18099056e0a1a602c34b0396272632087210d9241840c9818101320d0c143834f13912bbe264834b200a0adc27a911a93930adc1c1483b8b92398a27ac20905050e3e12080d116120d2c2019129071e19a477c90f11eee13d427b90cb069e20ec4e48a0194b6293c4cf89d71397072c8318c049393272c57789c914012bbe4ea8d1d138927264e48dd49397288468e8a4c939318dc38d871d0f261ea42e48a2312f31874317483b8cd2432c4bc883b135743bc53b483b8cd23be4865834f12f20dcc04b89cb056e26ac41d90e10ec126ae802837f1356041c38d49798cd23be4120840312f244ac2e489cd146a28e44ca81cb0b0a372c3818de50f161c6c2db83810ba20d3c76149798cd23be41208403225617244e582b715de271c4e48979099218746d8d0111b952bbe8028a311322187440549cb8cd2449420f83c90c4e43321c7d12901a20e3c57789cb14b6293c6d8906d13ad36c652e861b039640f415b90ba939709044e54aef81a20e3c89482410ce2272c4eb8a5b144a293c52a81cb1406134c23a8db11bd5272e20189cb1403289c68e8a56939718dc20189cb0b9234744368a4d0bf2408450049cb880628a45108a2321561e244f987a9203d0e3e894824f049603441c789cb147a2bbc7bb84f509ee29f485b89ed059e43ac89289b51aaa107c0198023077624ac50c8125043a0f3c5ee50b794ee2c240e5903d056e42dc4da8f6b9ee240ac09e84de95df44a453b867113da072c8468a19079e11d45778496939703441c7912913963ddc27b8f6b059e44b27b5d12d056e3dac4f1912f93de1324893c61b1fa93dae8028a790c3618bc3d387b11bca1c847b5834f06fd40162649005224d44b6892841f07920eec88185990412446e802911a939703441c789ca9ebb082417249cb8c8619c489487cd0b6606044e589e313de132431a861b0c5a3d943d386c10e9e064421b90ac9397272c31a861b22063d9431687a70d821d3c0c88437092d272e53c8a7f0c3a3d723e6ca3f139644b4519438fa25203441c78f7709ee1f342018241225d1f36127824b0f9a41b6167903c9d6b2ecc17587070f6218bc89847cd880640f415b82410f9a27345208a351472072c8558eb50f1d1f363e68a31139228ec30d91268f9b090430e91330ba642ac3c4878b1b7a1f346e58651069e41b44bc9127132144ce51b9127139d40f6892903ca26329042e98a3897672ecc5e3818b16f10e3e1208403071e44be2e4912b90da180c87a438f8c8619c48948241080644ac2f9838ea25727345208a35147242ac3c786c9225641821c7c38f1462272451d912d8c3644b21c7c34b0c3a44bc2e990ab0f121e3c3c58dbd0d921f34328834f071e06040c8809921220a2a897ca37139e44b67ae912b830216ca894c66f0a423dda893c4c9039639b2892c4690be9442e24781870a0543c633883630db2) (q (ReplayFast.packedGroup 6 0x2b3e4348e0b084926be04d819292d718dc28e802908062b3c068896b1e0e26bc7ae8f5f12de259c7ad894c9ebb18dc538897714f6287424285cb098e3aa24d7cf070c6e147420189af1eba20ec3c88948935f18dc28e8f910b9619e48958dbd0f5209046e58f95136626bc4c64f078a4a221a64ec03104ad25ae28e8acf01a218dc0148da1080625ac434842501b2031c06b84691c16191433781e71e0e32747afc5cb0f6e1d6c3c28dd114e6438c5344c9d92e625bc4b38c9d12813c1e31b851d14e225dc24285cb21ea19e41208dbd127e372c86989b692d7147456780d1005225ac2348869084925ae014851d159e034431b840310d2109406c80c701ae382c32186450cde3c1c4b58f5d8b961edc7e68785099a13246e88a0c92d7079c4b585d31eba095c49f82e321ae0cfa7aec021006204940538189176525ae28e896a9e0f18dc28e8f070b9619e43db912b0ea21d6c120893f003e0b8c0538345089a06041e68f59215a299a783c51d1f213ad616d834520fe0622567c02908462b3c4344d598c8a3652567c02908460eec1e48033084211a406b80d90696409c49f8241159e356428e84030cde44ac2e489fb148228b47ad8a34959f10842349027084600cc06b80d9069624fc0118125018e02a40c483bb07922b3c3378d59a17e4492567c2410a3a100c0f3912b0b3217241048f5d0c363ad24f7c5250aed26be2668dea927f062478383428f17400c24b420584823e52014c2050a4600a4334878b0c911e462668bc48f17189c62c83310cc510f616c86250c1100a61028523081e221c49f82050a46221c21e80290f16274c4ec89db13ae24f44dd861b0c6a172c810478b840a148c21e802908061e2c31a8791135e296c52885cb0a32072c320872113c7399448d49af805208142918791135e293c50181cb09a644547cb899e935f100c2e5861b0c6a18bc3d387870f2637444b8c51914991e464b0895b128e072c26991151f2e24d23c5ca5d12c6294c52f8a070c6e172c28c81cb09a619043c8867920421c84383878b0f5217e41c385b504b635624abc6351287172c84741cd839a2b3a49fc66f0aee24fc859443d840a148c21e90b30cde15dc443840f127f24fc2d984dd030a078249fc0c501fa17b42fa46058e42399221ec2050a46221c21e860513e21474201893f0c6a27b42e587910f1637444f4493f8052081429188871281181601482050a4610f428e84030c0a24fc4b786350a4629dc2e586410e0e372c7cb89ac927f00a4102852303961c044a1893f098a131c7d0898a927f072c49f8f971369250e2918f971271181628e894314f225c431b85cb0c821c1c6e589af05b618124a1c9771286131c50e494383962a0c49fc51d0c6e172c32087b90d921d540c68f5f092510f601482050a4614744438f61128624fc41d89e3137e172c21e493f907624fa4a1c9ef1286279c31b89569ec31474014840310762f142668a130c6a440c4a485cb0c0a190416b8f609f2f3e5c7d0c4871f1a40aa7cbd02d09bd3cc607e8f3105a91bfe37f8d5a9cc7082c7328f9705d5385e5f58da895df121c518c62b027a12f24c9c2af181121b610582ea8c0b18dc28e85cb0c821b2433c8dbd05d60b9c302886d0482097c12d81911ae206041a783468d6b1d5c35a814e92af172c731443d899a3f32102c029040a255c33488690879255e1a490f0840b00a4102851d0a162bbc3378869206610f6705841e840b0814014843d12be297451285cd21da296a21ec2050052100c31b8957087a172c3c987910f4e1e2c6e88dc914ad10f631b8951087a25724abc6371452297c52c85c90c3a396452f47cd809e02ba379c2d91b5d10f62e4893a840b081401484030de621a420f87cd147a25d454185cd013618d43dc8741087a0f3c50c47cd9462385c31a89931c16190c33789570f9a06042e6809b1f15385e5188e099c1620ec3378a789327264c518c671206614844cbd1031789264e705883b0cde25b249bcaf70c811bce102802910d2107c31b8403126e264c2e486410f721e4437987410f16265c04d8f8b087a06041e78957224a0adc137820b120d265e4bb8dd112e5264e31b8955148228e42e5893b8f221e2c6e849378c6e100c49b85cb0c821ee43c887070e821e2c6e5893b01363e2c21e8181079e255c7058f95131a37444c349578c861914704493b880624ec6e889931f2a382c337883b146124ee4cb8f951c1619bc7ae49378c6e100c49d89570b9219043c887070f16372c6e88e171f2a24da70bce0b0cde25ae41d896a92af255c33890330a42385a4abce0b0cde385a49dc63712ae172432087071b9624ec7ca8e0b0cde3e4641d89709ebf120c0c085029ebb20ec51b4e179076254a434c035004621a2705c0d9018e36526e8c5850ba616ba602c09b087908160148c050409371e1a482db06ba0d026e1c2af0be9365616a91249a3b359c1364c05806200cc7054a8d81361ee43a0843c840b385c102803510d30f241dd8a8c840b107c6ca820503ee0e3e1ed859880530e3c20784130052142c885834b180a38240c290c90a3a14641a5809710d24472602c0290a3230141c780970052142c1a5910b0826093c7f89129049e103c209910b012e21a401b8fd70a0618446014c058a3a00a2584c51d15df146428f8a20940317444e5c2b70be9) (ReplayFast.packedGroup 6 0x393e0a283288f2b0b6431187948f3b1454295896d1c9e1e7289cc0f108f544de3348662a26b19a433050518cd24142899c0f1052a35aa898d001092938a671482e4959f0b6c5678da89dcf0b64773512f857a24523ccc5fb0f3143e633c8dcd0ea243e27c9cf930acd44b6739873b080d373e6e791109fbf3f7c51d46538c42194a895c21d0b4944a625e84bf08d6155226ac4d5140918163028640a24f119c21051238912185a88ec1811fed073623a81cca22b0f3c7f7510f97d6442e17f833e9f1f0d147c78340a1170af48454dc186c63702884c6350c6e2a0a882c467083d43d60fb906ca1e313445e24db38c4e40f23a9c485080a131c1e78475092210e439f8752944b160c879495f9b6618b24a8c9510b9a17244af4951944a172c4a850ef827a0c6a875cf9517d60d748154ff7890a358a537c021006a0f6a519c63714dd25b62428ff692a725b42e485cb12a525b651985cd12d9433686690aea1c3132426684d111754376483820b1299435e31c8637148d434e30f861d1339433626584cf1421432e52984d3140d42fe4d684c7131542de85b89d2a1770af41bf50b789a626ea858c99b099a2612857c8d7117e131c46747df80b21f7a856d07f067d42ae6f985989367186c30f861d1365423e1a08343012a41fa844c093012a0d0a83fc2e105c600da6e0c343068202543078dc09b4f369c81e50718c7218dc5364f758f623dd2836c2a304ad370633683631b820d0c830c2af0cc136e619f8db90c2d40f633683630cc52036170858b0c2d073626a81cc89d72034275502da05a17242e58954a05b25d42e68a3ca05718ac6d4501fa1121942809c20b05c91bbe87286ee94df18d431c8a6ea0230b6c1b78340a01f0b6c1b7833ea013082c88850058f26400e38d83869fe7072c7bf81929ae30d3c6b84e179f2a0d7470b4fd584c20baa6a7d0190bee18048094d459a8a353c1f88b529f43220c3194f91839206327bfc6c30d9236f4320860105cd3d7e28c90608f0b026c3c24f5d838e1c0275ac327074938164d389df06a229c26dfc5190a262992567cbeb067d295616d8eb502160d1251dc34506820ab412b4a37857a1a0248cc613067d1e1616c8dbf03211dfe30d861d14751d7e30f880a8dc71e9c360818c8abb147c28c8a348ab3146428f8a3687931e243bf85a481a3072c81240298aba156452d802907920344434842501b215642ae895f14aa1d7c7ae8887215e297421f82b71c1624647ca820b0dc608744cf475f8aba15640148a550c3a03445238da10806275c56786450cde19a45278a5d0a561d7c4cf83510f891d7e16d875f0f5218b426284d7220a23323afc52b0ebe1f2c2768de903023dfa068c55d0ab200a4523851301a20f26014842310d200a42ae8559148e2894288842307760f2421084690806409c2cc8a5b14aa082430e862f0f4e37943ae911105ca267c303910909d229743c2852b149d37c61a88d7099430d446f84c298ba637447028fca948b292c2888a288ab315740148da1080615641a48f5d110e142c7048c29087e1494434842501b2035c85782b71c163e547af8ca11492297c4b08a51148a295a7afc2090b321844309860b068a43740c44ca18c6e3d7c2e58679194236f48884f5f92c6239c49a904b12b9382e7af8256948b172c5224e098842108c234902710d136de06b8188985342c46144ca1934626744cc899b148b14ac7c84559805215643348e0a92d7144c28c8a428d031a0431745598aba00a420187850ab227444ed89d30a1a14ac4b580d1127a27542e58f9092d7100c4e285c91f2227522acc0290ab21e163378fa08ab300a42ae8e09080615645248a5f14a2295c286852b01a23e442e589608ab33f542ae802908061e1431f85590a1a29346db8dd08ab318fc30d8a43148a3e446e8855919411e1631b855d0052368420180d110d22b3c212864501b225ac2e587931f9a1ee43db87c9098a1d8c3c28dd1149a291429590291c62120c815899c92d7186c4ad895d12b214ac4cb87c90f961d743c387a9205242ac316848312d53f5631b855d0052292c529850d01a2258c2e58a590c3a3962704c40308460f241dd88690b3238241048fd51492297c5288a2714ae14ac2e48f909fab18dc7f98dc90f4e37943ae82e50c0e400c2e48e271fa9400e50f902914413fce31b8a4b14a628a452c8a070a1a172430e84d31ec93fc66d98ddc9faf0b6c1a34fd5943e290c525851721d93e867048ace9f23374470289968abb00a42ae86691eba382e567834b1c16108421180d71e42449401983c90776183c0c48c330b313d76334802906c63d743328e0b1f213e5e323818906893e4623484209c1719a47058f769ebb19a41a483630cca448c23485e91eba10927b0c033127d3d7e2c590089aaf1c1c6ab4e0b8a160342704c66f06963ddc29284210846036406b8469224a00cc1e483bb204e42fc49f4c258a1e146c51749978ba61884327496b848230922aec029080625ac2ae886908463824783851d132e3fcc53c4e0990d2109428e84031c1619bc7048997932e29b453b8f5b1431265e28e89969c1314747048a829ebb00d412b477183961c022aec96b0a3a00a4201834b01a2108421180d9018e035c23480350066008c1e483bb204e0624092893f0b3209c4892866f132e079c3b8855d14ed))))) (q (q (q (ReplayFast.packedGroup 6 0x471628e8bc49ef303a456280769d27114423d46b58d6a125a6f4c6270cbe15246d8c46708392e6630a860f0979224e89285e30b7d21d628f90ec90e30d341678eb490d7015c8c3484780b63a4a421c683045920f622f9066904b025415580da903311641d983e09027044474247e7835a055c0f14135834e04d23f2c14717311f862c385c08c3317842e044cb81d201da0f5c2ed064d04ae28a883a81a7041c3e440cf819e07ac85380d30256135c26484c50c561f840328063064605f2095c0cf214e04ac067883d0c56189c41287011125034e42980cf1056132c85380590c32034c3f24619a14e186428580591076210a30cc61909951f9631388568c331864853862d0c1a14a43d386c10a061f8e0c08f5e8ac303c41c344cb8c32033c31584cb1b62204a265d0a70c3218b43d787770ff10e7620185be872b16f420f40d38a56211a067c0d30c4e033c40c8fb50aaa14a430c90a700ca018c012801b099615841ca886b0fc61f940e0839c872b3ed429486270c5618641ca87e10fce1454264862d069237a21cac39510df0194031802500360e760928176872b3ed429486270c320194031802500360704437812502f60e541ce486f8fca1f821cec1c10a521864305839d0fca21d461c85d10ba619248e2886e8fcb14542648f788ac3429c26580cf103203040328063004a006c0a284d702464742265c0d30c4e033c40c8fb50aaa429c060806500c621c42b091cf0fca132c8e8c1e31745473e7da860f00ca018c0bb817b071a0e541ce834109e6192240cc853214e131431591cf103214545e251cf8c3213146d851cd8a3a125a8e5c6130c160c628e4cb030b3e2c928e3c5e110bd3dbe1a58f6ea38b13c42df51c38ff6094448c51c18cae1a1a7a0c4531e81357e0d08d5e9a8f14a46a3513b8cd244ea4b5c51d12d52d561a58b548083038c02051a58a4246927a3c05f1e8d138e31c84e29a4b0b8469247e980be1fa2717c05d1c5d168602e85a09bb3167c6ec8b109f730fec01f80748263051c7a083f50d5a04c400a80051f713f8604587d49fab3f54132c63b04ca3f848014fd58f2619e438d8dbd1faa0e1a8dfc66b0a7e15f28dec5110cf1047e02a8dad023d46ee29f8578a37313742bc50618cc20abc8308343022e062241cc5e71071440e2a18f2086d30aa47e2436786d20d9c06d47f983961fe2501d1031406134c52751b7827e46d625f89c3097942de09f8318a0f30b7483c4137826e0c62858d0b1216d46ce6668235164146c62c59180a35f0b6c6f651238c56448a8d6d15b0be946ae6c78157097546a60d78f8e909741bc02c84c91095469e2f291930be9469629c85b2a30f025c8c351a38aaa2f548d0c1bd0681467e28a8568a33b02fc06582d4a3370c54877832aa3330b74818c4872061465e7648504a32b21a420f518d81b246328c9c2a30552170211fc2bd047d386606a8e18a323456c785518f8be2217a8c6c0c705a9462e6e38326a31306cc08881429ea700c47a95187877600da8c2c3bb224a10728c1c4230b120eec2cc475394be1d4c53d5181804200d41c74ba397862ae40a38ba28e2f176c38c8716a2ff39040068778a2fb21a420e517b859e0a2a6a3c45b1a8d1d4e5418a1d14821d4c53851798b5a09128bbc3c7083945ae23684ba985317246144f5b8a1a3d6a858d0b109a645aa8bac2bd124145ce158822aa2e30ad42f649c388d60faa4abc413088d22f64ab88bc8fa7270c3e94d01963633f41f88d00a2df4494210516d80b22be43f6516b93062614264898a9223173448851698b3e24a28b3c4df09714596483891b098e249a58ac62b1f1d145e483892708ea243a0e6c51703992be658a8af9194e327a8b1c20b0475248e48e8af11245458624c84a103f541e63159078a2bf2524264894692cb2bc44b250cd93663d9216ec2dd219912a64a6896f098e258224ec4a9093a185a8aec13702ed456e06280c70bd92c568ad8b14a19b0b7c01b49ffa19a22e426b89fea19b134426488ba95a7017c56950af8a2e11d42b444d5a19a42bc26a8a508ea717243a9515b847208cc58150cb8c56122c16f86169bd73f2c19149e19bd627848654fcb827a28c425d848907d5273e32a8fcb14d214ac53949c39386273c1e789da837f04ec0df4ded8c5637b285fc13d062542de85f89a0937f26fc4e089d9098e27924dfd0b7099a13244df4deb943a297c2638a7a93c313342648a128fa727c44f589db13c21f4c6f54b15998e329c58a515982823dc28abc9df0a5627928aac10d021e185a8a9c0c701ae07a28a8c4890795373e6e7910ca29f08746d750a983e61b9a7a5c62f1b9218744f54d8b924e08745394c39a152207a612c6590c2d0d861af8360948b309452248cd891a107a206cd8b1e9610346c848a1919a133426888a0919b251c26c88a2917b233426684d11179233650184d9119930de47084cf14392b2661c8ac907ea30da25cc4bf1e2212e2659c0c501860de2652cca5197216b4659514d936618b28a5c2a706f145261b78f16a28f18d431b8a5ca28b0d441bf4f2d8cd63cb28a1ce5f08f945062948578a27f1cec3a2513da27a143c2888a26a27b292428d8a2ca2770dc42f48660a0c30dc4830833e9d6b19c41d343ab8ce236ec1d546d18e961b426f4c6710f4a1ebc6ae87771bd2159c1a781c11d69) (ReplayFast.packedGroup 6 0x128c5ba4e9381de114479e8fbd16263a4c0cc8b5b02ba4ab2749cf3d16da03bc1d9845125620f8c71d87471d254ac679e8fbd25622dd49268b68a56303bc1d9806108a2023c78287450e861cec3bc84090baa4abe2f88b78a55b2dd4782923d0e8d4aae9408e469fcf0a34147829116ca3f9c5b152a987da2db402583f316ea4a0404152a7846607bc148845300c203c4063846f08d22ddc5b8808f254e2d7c0ce8e3d1c7620641f683f316da2dd49408b1ea54f023c22980611b0620643998e3b1c0e38f411181a703460bb45ad8ecf16b94a966c18b6701e208e401e80770d12387c9538b6324fe4a92953cd8316ce03c411c803d00ee1a4437d86891c3e4a8c952cb7908d220645b852a396ce08e407882951fd20b0c12d8b64a54303e47d88a931b0608e401e9298a53f0e2c5b4529786762d925f0d29717c14a760d78f32a537193474f529981d601da94bc16d16d14a56078847e9b070fd41f983ed15262dd46c18b6c9d9b096c7665293860a2da2948c46107c91bb614d86eca51f119c1e3528d85fe2da2945cb6506762d72944c4a316b54a1e119904d96c22dcc6c2c59f08c203c493f8a9316d22cfc6c28b7516be49941f9904d0e8d4a162cf84611c761b6c1f1801716214a0e5ba928182e62da293fc0f1053e08dc93ec3f50ce93c9e0cc8f26a4f716a42ec527989662dda793c4b316b51b7e5ad8fb70dbd204e2138f2716d606840d28b5d10262d6a793c467016202dc32e91710b5216f423d8b651e4e1d12839c39b16d1413671d83e49e8b128c5ba83f316e537665b4815b02be2a4c1fb8b7487370e6c5af8ed702ae04445ae81a10f770c845b5439b832e06740cd8b5d16ee2dac8c4814502b6057c2598a9316ea2dbc1fb839b1c76390c839439b895a12d437c839b209a2d8a1cdc4b306762d945b7918902b62a4c0af8b7507ee05141cd8b791c560dec1c58b67046e0b1a1cdc06d1d2a00247a2406d88c2167c0f9808d053e019402f8dd907c608dc11a872d0e6638ec39a8b6716c2381c34987bb05da01b471e9279028a055c664807516be2db401c8197033a066c5ae8b7716d6024c08884b5095a07ec19c83bd006d01b6073806d16be0e6c0808ed6a4f346245ae819724ef354c5af50e181f6350e042815b16d12d462cf83af08c20f9a121c25b04852cfe0b98e4693ff27fc59f83f51a8527fe1f683f116a1135626a89ff21c2136426988c8939f194430d89cea4eb129424d8616a4e712ac2588682972f052c0a68b96a4a70d2c929527188aa3c5225bc4b70c2d49be31584bca4db19a48fd526b9f7a303260dd26b183610b45b9526b886210a45b84eed81d63bb4749518184024602934c54b0981499e0238124a4cb114c2b183f308fd04ce0cc81329feb037c7fa5263a20a00a2930c3b124c1497e92f847aa4c310a474985ad24bf1d1439d8408a4bb01540924e9388523a4a92dc14502413c560758f14a4b3397c23d52579fd23f8c14448858656221292ace150b42005600a83e0a4a736740da833e91f707542bc489991f62262928c6130b76301a927c617066e171247dc1c9038e23ea44cc89d03962262926c0fb249705cc0425161a2c20852924c43f09e2478a511c51d0a3e288a773c61f1dcd491e04b809501260d0c1a386470c2a141a922c1c70f721b1c0c647cf8f9e38c28cbc0cd0192025c0499196a487024404a86450511097e12f825d179949061a487b286cb0d9478b44ff8a3213fa802c1cb200948fe34c923d9c76206291dc2db0f6548e604a809305b636727e4c5191f9148de04a8093246b0dbc7eb5233812e02542e250258e6a4092917c095012648ba918c09501260d2c1a1522f86920d0a759ceb31d2d48b62438508a457220c6e452298c6e172428f8792a44f0d2c912824f2159489601b8187211d488e2c3803304a20b8c3fd8eff1b3a11a40c3841ca443025404b8efe96ab09441a58b55243f0a2490ec0f70151486e19e8616a433152477052179fd22d3c2e052158a321e4a909d1710be948467f4833ea41f187c7199110a41b04f40bb520b84a23e52904c0170449481e051828aa40b03ac7dc520383ee21aa900c0290a01232e2a88f2089af293426b88ca91ab132426888d4a3ff076c2c0512b8c4a44aa6d3c1b10356369a6dcc33d09f636e28fec51d1b994136158904c878f0f1c27c8424997b080c12b4afd95fa0fdc65e4cff87f633fa83cd079006d0da62378368a3f7189c2a98662a34306dc8d051f9890e45da8fbc5230a0130b60cf8197034630b2579c0e901da03c45794c7581d6039c63a51f580b603a41478eb8a3e718ac09e84be903f14ac40f51f18a4206228f7c647050d47b6085810f0a0519d62308674a3d7037c03b5025833603bc35347998a5635743ad87990c9d1f3e3e79024978714743c94ba7974e2d8a5ddcb751762062c5e14bab9756062c5dd4ba7974e062c5da501da03a036a8edc03d23b547a601e8074a3cf455408e51e588ce13f482951e388ce414a8f0c5330202477e2708188a3bb0a4c36551db847201ca8ecc03b00e91f963f28aaa9bff02340458b7c93cf0234147825b1bfd1ca6394869a91b3004400b8d60916b23644f381c9116923660e581c711b1475e5a78fe30b313c161f98f04a3ab0eec882456588c6115c2b251d3882e3d3a8e8c5210a76140a8e7c2b3045d)) (q (ReplayFast.packedGroup 6 0x6c45af81b71f4e04cc5b7845116e20f0c2b181491e721ac43a58481084e49a209dcb730786065409d8e0d16be324c5498eab16d606e40da81bd16b63e9c5bb81b31c821ac43a587c0836706cc5b983c31c462d8c0ca80c3028a05245b48b751dca49345b08a9d16cd3aae5b983c3027606cc7068b5f1c462d8c02f8195053a3aac5ad81bb1cde2dda755ce2316c62dcc1e1829d1d9906ce5b983c31c462d8c04580b316ba06cc0da8b5b1d9a2daa649ce0d16be2dcc1e18e2316c63aac0458003001a2d740d981b516b62dac0a38c931e713aae7118b631f9e2de496a8fcf16f22dcc1e1813b1c462d8c0ca8eab046e4b427e7cb73078604ec7118b6300be0654904829f1c7a3aac72182351f722d847cdc59716d938365b983c30276388c5b1819517c206b40d581af15262d6c5ae8fa716d6022c14e82f11d5638bc11b92091beb4abc5b343c381d603bc7e7413b9bea2a4c5f08b5f02662dbc5b98e2316c6035c06183eb1f1a008c1dc83c316e2112403e808f1f7a051409d8b5b0fd22dac0da81bd16ba14245bb84e513e937d60998b6f16e6388c5b1805f032a035c6fa83eb1f1a0ee45b8808f1f7a1a726face2316c60a74110821b16d64b8c7068df491773ba45b641339c462d8c0998b5b03722dac14e819503662d740458b73035a2d7c07781bb16ee017c45d8a9307ea39ba45dc13316b622ec0ae8f9a9e070fb478148bb96e604cc5ad81ad16be06ec5bb855f16ea15e497783f3027622ea7cdc0c301091ef639583e482672dcc3de8b5f08a603bc0988a9302662dd4061924b16d11ef65b984531c461ef45b1413396e6114c7118b6302662d7c3decbe1035606bc5498b5d16d603ac3de413396e603bc96d81491c462d8c0998f9b25694bb60ad80849c1b383403c52e9894e2d6a971c1af03722d7c0a38b5aa56b0bc45b54fe581da03a47e7cb5f17c22a4a7cdc195037206d47f28b5a9beb06bc0dc81b516be37d45ad4e239c4603549788b689c6b11545b94e239f364bb471a8b7916b64ad40ca80d51526482497480e71c462dd47e786ad0d1e01cc01e8eb79fb62d8271ad2fd0186008471a807d25023ada71ad2e315262d6c0a38e34a5d3035411592e396be06bc0d581ff03fa0d1a711ca93256a039c0a38e2316f24bf40fa81fd16c22d9401e80730d121a4435486fb25c64bec5b552e3832a4ba27f2cfa71c81388e54992f71c4600f49718b609c47051c95a92ed01ce06547118073001a3f92711d20900b64ad40ca80e725da388c6fd8b5d054206d45b54eb79d6e2f840bc82fb060e4be47958f9ca5f32f840bc84bb1d6e0bec17f8fe9036e0d1a75bc0d50462030c75b52b581aa3e6c54992b524122de47ed92f8a5d339040da8fa69f37030c06a8f9aa56b065406a8a931fb608ac7f4822f16c24be45b282ed256a2de4046829b16b62da417f92e916e62d7c96380eb03563e9c71752fd81aa08aa71aca93032a07d45b0803d25f24bf45b581af037206d45af8b5b1f4e039c71a52fd83fa07fc1a792fd16be06ac1a352fd83fa2d9454981f525f22d8401e80e700e61a4437d92fb85824b4297ccb6104724b42977cb7525de2a4c5f08b5f01864be241ec83d0a6a1dac39852f9829a2a4c979c1450109482690492ef96ea3edc0a681ad16bd482690492ef16bd482606a814716b62da49048b6325e30c141175209a5f2051c5ad84a716de039c0ca805b03722dac15081b316ba022c71e86db1c764bc474a83e700e24822978c59f25e54bbe97c81ad035606bc5ad8b5d16d64bbc5b192f10f794be623192f716ee06ec7db52f788c2118c5b792f5893e2dda979c4a716dd4bbe0a38b5f00ba4bbc978c0eb16e54bbe0d78b6b054206c45bb864d08c606ac5ae808b032a035475c8713045e3fa41768d5f16c94bb617680d5045d4ba606a92e905da08ba975c3f516e54ba654980e716d603549718b6104722d9c2f88b7905424ba45b7822b1fd22d94939808d16ee118c7cc52e9854211847cc92e7811a4b967f48b64a5c703547ed4df59bea2d72970cd55011a2d9296fc2ed04614b760758846a5b749943a586b0a5b30a947f1822f256a2d82204c0fd1d750ec622883b10811419e22987471c76419a96bc02104554b5614892d0a5a7114c5b952d18be22d9a967c2b520b611b401780da9d9b069402e82f10dba38f433d86db0026089a36ec00d001e1b726cfc0f1051a0ac41568b6316ca36149438b611582367c76652cd9c9a1c541768f48a59706640cd92c996b60c345b542c3851e096c161527996e6114c22a927916dd3a067068e80a58f114c22a8b6f24e62dda962c145028e4b0e0a18b5a84870a3c1214ecf834e068c0ce8b5b16ba2d7c76792a5152539be22a8e6ea583127c5ba4d7580922d841198b6716d203ec042816d16be2dcc6ba92bf9f1a2dc28bfc7470e861aac8bf4d7588a2023c0778f3b010a139c6bb8b6d1f7a2d84011905b16f23e745b1805f053e08cc5b48b67249a056c5ba8b5b0ac60fe40cc8d749f3b3e741f552bd803a02fc6bb52bb80c603ec06d52b983360a4c3bc52b7811a0a6471e52b5846a2da41828b629f4b0ef47d252b380ce476c0398b61007207d401f8037077a2db2958cb69060a2d6a749d2a91d2548f60cc92889d2703bc0308451011e3a4c5b38fe7247a1d1c71e819d03322ddc5ad9265255b) (ReplayFast.packedGroup 6 0x9409980db165a2d8c25b80dd044e2dac02f8b5d0116006412083e30c2e138c32e8b7703463ae4353876b0e7a0e6c5b885bb8b7230ca271c133180e102e1808b6887c719641878c068737068c1d984e5081616a48b8864b0a6d0bce2338b7085df0ed4227822716d600641778b6906020e6a177c44f165a2d8c02f811116ba022c00c8eb91c9a1aec3b682ef16f20bcc232846716de167c93d802885e704445ae808b0032113c5968b6300be3ae435d82ef16f238f471d810116e23a5c5bb846b16de167c1d98f4507c50bbe08082f2844f04445ae8101044e2d4435d82ef05e711bc23486bd16ed0bbe5a886bb044e0ed40888b5d03422cb45b181150226040401984b71b4a0bbc5b88a851e123642177c033044e36941da811116ba022c00c81a1165a2d8c02f8113022a12dc72686eb16a21c4c35d834f020200c42dd8bd10bda2d94325865703e6357c74486170dce060c17982ef0b06172c27145bb80be16a425a86170b76283a6d2c227076a04445ae8b2d16c600cc0898115096e2d4435d810116ee1af45ae8a851867109420f85230a052a1602f85a90b7a283e8548b64896f2a145bb845f08b62dbc5b88a0f096d2d461da811116ba06845968b6300be022c00c92791d712a165b98453076f12cc5b74227844e0ed61e18b72844f2de40888b5d03422cb45b1805f011600645428bf11c9a3ae471e8e070ed638ec09c8c3316de167c5a88e9507ce2db400b83b7076a358411382f305de417c3048a930f4a0fdc038862d11b530ce0888b5d034212cc2538b7716ea193474f8b7297e3044c088846308c22ddc6d28b6e97a341a412b4b2da52600c411846bd9d2e2dc235cc3f525522a4a00cc019051a02d6018822a816741a45f5834680330a34012802b006204cc5b18291052e2d9c5b2801901661d8412b40b396c60a5c5b2829d16d60cec019802b004a007c83f829f16f200c42dd80b316ee122c86f84b5023502ce5b1829716ca0a7c5bc85bd16e20a745b5833b16ba0a445b3802b003200947458b5f16e602ec05b81010abe139474b8b2d0d7900665b1829f16f211a45b8846d16de0ecc2378b77004a2dcc14b8b6505222d9c14e8b6b017602d405981010066007c015907f06760cbc5ae84e51d2e1ae435e873d0816101c2d48b6d18662d840f78019007a3cf454948bb8cb216ec30b43298a522f447248b5d0202129c5b783f506522dc4759881886533924019830117a222ec5b3838b0651283e23485b91fa522ee14a828f16f22fc45b2467d816e06a41cd830116d50a6e232829b1175171e747929485372a4c01f855b24e108069398b7703fe080493a8b7503fa00d401083eb16f22d9414d808d0786031c2328b710b8e16b42988d77152514c62ad845700b60ffc5078e391e6e286c504847f0a6219f2899c19d1cdd3f3e2d68b649f4f115c5b94e81834a051c7d38e81169f0f0c03a83f507fe2dbc5ba8b4f24e93e9e01e8fe316c13ce622b82a11c793c9e5b581a516b6066c93b44cb846e132a772c453078633240a392889d5711e42138e1b8a6613023f4c46d02660aa495d801d1c351f56047845507862f845af8063026605243f48b6b0f7a2d9c07d92ce8f7b052402f808f033a11542b183c302660a4435387d51c2a1dbc8f08b5c8a671384299425b8786017c5f08b5f20be2db412d83ed16ee1fbc73746a1856a018c09980fb07164af41bc85e701b50f965b181ef16de2c4437086db1c0e1cd4230829f0b3e017c5f08b5f16a20f9c1f28b6d0022012c3508b7716e60f0c1f98e4d247a2dd2350cbe116be067471e80dd1aed0c36073814d00e9005600a81a9034e06745b58b5b16be4a7c1fa8461061a0f0c0998f3302b22dd42ad87bc861b167c5b1830d1a5500561fa83c308c2018414d808d1d721de435386ad0d121cd4350859f16c63f8c6958b6105da00f403b92d916b6005409a46a1811a0a6c230806107861a82706c29b22f1096e5f08b5f1d262dc423380970266096c5b380fb1d4a17c45b1859f16f1096e12d92ab16c208cc5b48b6302e60f1e0428083018a4b5a12dcbe116be48f47068fe7056e2f845af8e9316e2114c1e1806100c6082412d8eab16ca0f1c5bc859f13cf3fa45b143c7818a119c2de915b078e195c1018257104b0d2c145425b88ce025c22983c300c204cc06d825b16c6167c5bc8d8d055e2dac5b2837d13cd096e099882505662d945bc808d04b644ca755c08d04b635aa2d0c5a107c1388e4e188418046386c5b38fe717c22d7c07683c116e2023c1dc8b6d16e6112460d8451093e2dd42b183f908f221043a18f270ef138369558b60836704cc146829525762d9a09dc07b064d04ce0ca8e2316c62dcc0998b6f078604ec5bb81bb037a06dc5ad8b6b16ba3e9c14e82f1011606cc7178d4388a24afa0d9c13b16ee06ec5ad81b315262f845af813316de0524960413b83662a4c0998b6f01ae030c09d814500fa324e01183ea827706cc54980c30276350c5ad413b96e611540d98a9317c22d7c1e1813316de388c5b1813b036a2dac14e82f11f1a2dc40478f98827706cc549813b16e6388c5b180c319260a445b38b69249a2dd479d83f916d9324e5ae8b7308aa0f0c7f041b382762dcc0998b6f01ae0fec45d413b96e604ec22a8b7702662dbc9608e2316c62dcc09d845516ee06f45b581bb16b6))) (q (q (ReplayFast.packedGroup 6 0x4acc1888b5a860b051c95842ff9a5603f45af8b7305832da4081c2ed060a0bfc17d8b5b1d022daa040c0c51fb62d8434886fb0d121b9400c84b716d6040c5ad83050f2e02040cd8b5e82071a2437284b716d603147ed8b610d221bec35481a50206020606e80c5010208c46aa92c716ca3ec41608b5e896f03147ed8b6105fe08c46aa81ed04862d92230c03d01ba0c3403b8b5f047203f45b343e7846e0a447f280190266390c36d8079076e05147db83b585da050a190cfe508fd089e5b6803f07fe08dc77692be826b2d6c0d286de822b2dd41fb8e2519e22dac1828b5b1f6e069492a40b58b0e1662040c05b1aaa2d645b28b61011a0a6401e8dfa80fb06747e8401986422dbc9698b73003204545af4019844e01f45bc84e3026a2ddc1da80b516c60c845b7808116b6017400c802500562f841b48d8315262d9c77a83e70e661cd47038693076e04b403c43e786422dbc6c1807d16f204d45bb822717c22a4c0408b5b003201741da84e31dea11bc2308b5d006620641f08b71002e13f4409841c844f01f45bc80b516c604d45bb8025005604545af8be106d22a4c11b8b66822b01f45bc84e3076a0c845b7808116b60064080801f033204c470a85bb152501f609a8b77022a0ed41908b6f01022d6c00c8101003e00ac09984b716ce2dcc1138b5f033204c454992bb01f6119c03e8b71028a023c70a4227844e045409a8b77004a12dc5b38b7301022d6c05a8b63076a00641908b6f0b3e3b345b5802b17c23f141c88d831526119c8c68e95046a2dc43998b610eda09c47e785d8844f2dcc1908b6f016a2d8c2cf83b501022d6c00c83e703322d7c5f08226896f0c845b780b516c6167c1da808116b6006494383e703322d7c5f08a9324fe2dca08ac0b516c60c845b7808116b600641da811516f2167c7668b6b054e2d9c6cf8b72822b02d45b1808116b6006408082b5055e2dac5b281a505e21cba05ac0b5054a2d9c7f2808116b60ac45b581a505562d940468114826b00c425b8b63026a0ac496f813501022d6c0d3846116ba006408083b50cf6023494b413596d604040408b5b0a6e04d435584b716c6069c02e83b5256e4b9229bc4b716c60bb4018822c896f02045ad853705e212dc5b5453786422dbc29b8b790b3e02045ad81a7003204041da86dd0cf512de25b8b6708c22d740408b5b003204041768b6907160cec5b2808d076a069c7278e148a6f12dc5b3808116b6069c00c810102660ed42718e150cf614dc0a282f116be2dac1c88f3289c711845ae803309c514de25b8b67076a02045ad81a70032040470a867b028e2da417682f115261a845b544b781022d6c0d380190202007c7f284b715262f845af85371c2a16ee0a280828a6f02345b2846116ba02045ad810106762dac17881351d963d2225bcfe501022d6c0d3832116de11845ae8019006608dc1f3859f16f212dc271c08d011e2d945b884690b7a061c21244b781022d6c00c81a716d2040470a867b028a051c17682f10f762d7a1f3cf5711b20f9a230c02b004a02040c08033003e41fc86843e396e611545bb432180660c841f5439b807e0f0c776847b16e2109c821432187360bb40408b5b0032040400f803101b2031c227846b08ca08c45bb8b7116e62d8c0d3808f07860bc45b58b691c2a051403e83211526051c5af439b81022d6c00c81010736113c235846516ee2dc45b981a7011e0f0c33d42ef85de01da1dbc23709960bbe0038222832f11ac2328b7709ca2dc208ac019020200c433d82ed045902c60f48b5e810304540408b79055e044415a80b0810304540408b6702220a9c15180b182260d1a040c08116c62da401883050459020608a80c5003e02c411b9287152602045b740b18162045406c811116ba022c019819716ee118c25b8fe50b3e2a74826419797e2017c7f280b1022a04445ae808b0032393437d8e07032e2dac1778a9317c21efc5af42ef8162017c0888b5d0116006471e84b316de0bbc9424197855a2d940f98b11076d02c608a80d9018a04445ae8019004a00ac05881a3032e06845bb8b5f16d636345f08e8b05622de45498b6716c608dc2598b6f0cea0bbe1fb92ac822b0bbc08a8b6f073700cc1f54115822a2de41cd802b004a04cc17780db01ba2cb45b1811116ba022c00c859f08c20f8c5af81971eae41ea1f1c0dd17c23ec4113cd830cea2a4a08ac133044e2dac08881150226138c29b83e30c2e04fc92843e389c60bbc0998111022604541138b6b0a6e0f8c5b8839b0056009406d80dd16ba0064080830f06f20dec6dd8b67058e1bdc35b8e97096a2dda1f1c5b90b7a0f8c30b453789c60bbc113917116d5138e015802502660bbc06d80dd044e2dac5968b6300be04445ae808b022a044c00c80330c96196432e861716ee068c2dd8b7108b6139475c876b0a6d0e6e1778033073612de1f58b6e873700ac012813305de036c06e822716d62cb45b1805f02222d740458019020200cc1cd8b790b3e4a1c2308b6725763a2c5498b5f16e6065c5b48eb91c9a19fc180838b0d761db45b88cb30306192c27085df0b5210921cdc02b165a2d8c17780250266036c1138b6b07362d9425b85ed0be216f45b38b7316e208dc5498be11d262d7a25bc113022a00c432c88bb0c2e095c19782d10b260a2a1cdc0330222044c08a82ef0056) (ReplayFast.packedGroup 6 0x2dc45bc8b5f16d60fec047829f033639ba036cb7307862d9c00a806904b604cc5b480b11d5a01b4227846b08ca11b45b08b7716e22de40f7808f20ca0a7c70381031ac102c65b48b7307862d9c00a806904b606cc549805b02662d94046829715821b6c70380b10ffa036c227846b1c9a2ddc081c67d20922d6a058cb65011a0f0c0d98a9300b60aa41538b7916d63c9c79c406d96e62d9c00a806903662a4c0998ead0b2e11945b68b71004f00fc1fd8eec802b040c5b7825b03662a4c0998b7307860fd4229801516e23a6471d8747004e2d9404a8ea516c617c423d8b791f7a0a7c1f28597046a2d82013cb6f04b606cc5498b73002a2dc474c87331c0e114c1e1806d01622d8c14b8c8b004e19fc176907316b502c60368241020604cc03382a51f2a4072036c01516e22dbc5b98103026601b45b182a5206901b612d81b315263a643968e3703e60a5c33f85f116d22de47938e0d054e39fa013c45303662a4c1e1805b16d20e2c5b58f2705e24adc36d8c8a802b040c09980971d4a2d8c5b98b6f03662a4c2f88b79053e0f9411a8b61002a0b3c0138dba802b06cc54985f116f22dcc14f83e5046a2d842f981f116ca00545bb806d0c9209ec6f987e10b2e1134882406d83662a4c14f83e5046a2d840f88b65002a2ddc5b4845307ea0f0c12d813324922db41d78cc900da05147db856b1dca02c20f8c2a32109040e5b7825b03e2191c08185f116f22dcc179925716c50bce12c844f03662a4c14f83e5046a2d841388b65002a07cc17943e583662a4c1e1927c878f0b045af410384b617c45bc81b315262dcc1fa83c3231a113c02d801902660f1c5b18fe316c22da41cc838b16be2dac081819b1aaa4b145b291e91c864ada1e3c1b315260fd4227829f16d20e641c58b5f16d6066c33f8b7108ce2ddc3e0864d0bba1d220f8cb6f03e20f1c8c641f184b2096c22781b3152617c45bc8b730be61924139827b16ca2d840f8801505e71bb45bb85ad05e50f1e1c98b6886b30fd494c425b96e60d642f88b7904b62d8c2cf8b6f1f1a2dc422e808f00d20a7c0d98a9300b6006409983c3078e0a8c75682d508d609c413985f316ee2d84324823503de00f41f28b750a6238f46fd86db028a088c79982ed0b774b145af4531833a069c5af8b5b0ae641621f2c3ff0ab63c4c94c43c787860d642f88b7904b62d8c2cf8b6f1f1a2dc422e808f053e06cc5498b6503e616b41da8b6d07723ba44e1918d16ee09642e18e0d0a621bac5ba904925d10ed622e83fb24c10d6612d8b630be20b2c5bc8b73053e167c5b783c302663e9c1bd81b31526016c1da8f8d08d62dc45bb808f253e2dac32681a91d721c4c1ac420f846a07bc01e9299041e1b5434843b580d2036c01783ea84b704cc152903504b646341a5925684b734ac7f48f9484031a0c11541b396e6195c5ad820116f206cc5b7905b1f1a00d4011884116e23af40418b7716c61f5494141b383662d9c7f38b7307862f845af865716b6066402e8453076a2dd41f2814520be391c5b68b6107da177c71e8e3b078e16ec5b1823304b5177e04687ef16ca08cc4f343e597c22d7c32b8b5b16e60f0c0d98b671fce0ed45ba84530332177c1f292548bbf06cc5b38fe70cae2d6c5b9845317c22d7c0cc83c3076a2dd400885a107cb0fb45b6928120bd0ed6229819902920fcc2ef801124a908060d98b671fce2dcc1e18be116be195c5ad819900ba115c1008b6f076a2dd40a4917f24c90ed65b78b73076a2d8c94383e48bbf05241f985de8403080433ac08f257d08061008e2316ed08065b983c308ae195c5ad805d03662d9c7f38be116be0664353876f0ba22da41008b630abe2cdc21386751c362dc233ac1b316ce2dcc32b8b5b17c22d7c7de87bd20be05cc5ba420196e63e746868201078a448c11641b3a57a19d45bc81b316d119d65b98be116be04cc3f4867516de3a4c5b841b39e7a2db407d8be116be4af45b98d7725e649340118b750ac60fe40d98b6f1c463e742bc86a083672dcc5ba83f908ae0f0c5f08b5f0cae2d6c0cc83dd1d260ebc2d084bb16e2119c0d9465796e6195c8708b668d4324146ba8b628cf71cac1f0467588d20aa495d46578cae2dbc5b4815b25da020c0638c928caf195c5b6804b16d2056c0414657875e0fb42298b6917c22d7c00c813302b6050c72482ed16d60f8439887131e91177e0cc85a08b77114c1f68ee287cb2dbc1da8b631b0a0f945b043b5a5020f1a177cb6f16c60bbc5b085bb16f249fc1f28a9285df0a4403083c3089e36145bc846908de2dc45bb808f07661ae470e8019026606740d38b5f16b62f8454988190e661cd4703869300f20bbc0a283b48b770a4415b846916e211bc5bb86b9011e0f0c22792a7152600f49528847033a2d7a29bc2b716f211a45b8846f16ee1ae41d9808f00c20f0c22781f503fa2d845b2828f1c3a3b3c0d381a9259112de25b846d09c7080411544b785fe04cc81a431196d20c445b3810316e50c4614c8241011a0c1496580e705da019c02d8019056e0c4411c8b61259a07d422784e30b7601d425b8b6d00ae14da2ddc44f00ce006401c803f16da14de8c38ee916e211645b744e38d121c3c7a444b787e20ff471a8b6f25ea2dd2188cb67251a2dac18880931fad0c4618292cb05da3f9400c82db1e921c4438a8e430d5e)) (q (ReplayFast.packedGroup 6 0x2dbc0cd829d07ea339a036c12d16c606cc549806d046a2d8400a806901fa2d7c5b980dd0b2e2db47dc85f10d262de43a58fa7010230645ba406d825a2d8c03e813d05da040c710870f002a01a407e8b5f16e603740d98a9300b601b43ee8e011c862d942058b6b03360a7479c835b0ef22de4325915b08a216f45b841838abe14d2096d29300fb01a400a81b3152604b400a806901fa2d7c0c18b6f09662ddc0ce8b7308aa129c5ba856303662a4c61f810301ba016c03e89251352153c10c877880fb005403480fd16be2dcc0c18b6f094e2dd42b184b3187e2ddc08180dd03662a4c02d829b16e201f410d822111e1060e0818e1f00d22dcc0d98a9307ea3a549574103802a01a40d98a93020604b617f8b6282071d0c344801500d203f45af8b7301ba06cc549806d046a2d840408b75029a02c67dc8f9a8103005403480fd16be2dcc0d98a93094e128c5b78b7707ea1f02036c01500d203f45af8b7301ba06cc549808116ea129c2518b6f16ee0fd4229819d00f201b40a2829d16d20ca45b5408187fe053403c406981022dbc2538b7503662a4c03483ff16e501a60408b6f09662ddc2538b7503662a4c5b3806916c6005406e83e70e8e2dcc22a855b08fd020604086891c3e02c45b3806916c60a440d98a93002a08dc710801916e603fc22983e1002e088c1768ed716d102c60d992eb152502060d98a9316ce01a45b18237002a037400c81330102050c0a28dd900f102060d98a9316ce01a45b18237002a037406080bf00320bb4315808116ee12b42518b7507ee118403b807916c200fc09681fb1f4a2db2040c29103662a4c11b801508be01b40ce8b5f1f62360c1ac83b700123ca4370406d802a03740d98a9300b62dcc1fa806c80d3006409980692526050a036cef500060d62034c13d028a2d9c00a80dd018a06cc5498b6916b22d8411c808123b5005600a8fe502062dbc034818300da11ac0588b7680db060c5b9810316de06cc549801500da2d8c0cb8b5b034e2ddc24f8b751dd2089a0cbcb7300d2040c5b7806d16c600540d98a93094e12cc5ba8b7707fe156c1f387470641060e5b9806902062dbc00a806d16c60a440d98a93046e3f940c18b6d007e0fec33a8846830701a40818b6f002a01b45b1829103662a4c7f2805b0772060c71e810316de023c5b884651dd1060e0818b6f07d61b6c0d98a9300b600547f2806900da2d8c148810316de11945b8808f1ce61adc11b846b16ee3f4437a82c706f603640f48b65026607c45b581f30c960de4176833b04462d740098197030507ce00a806d16c60a447f281b31526016c034810316de11945b8808f0d4e1c643b7823716e611b45bc8d6b04b211ac5bb80d903d22d9474f85db16ea16a424d84a5197907c600a806d16c60a447f281b31526016c034810316de11945b8808f0d4e1dbc11b846b16ee3f4437a8b7308da2de4163837b0c9a1efc74f853516d22d7c5ba855702e2454a0f4cb7300d2040c5b7801500da2d8c14881b3152608dc7f2805b011a07cc7ee8e3d0dd6390c09a8b6d07723e3482d8b711f562de209ac03f07f64a62096c019026605140a182fd16d101a65b98e3516ee00540368b6305223f940d98a93046e04b40f4813516d6040c5b7806908ae11445bc8b71012e36320f4c3e30206127c5b7412d82062dbc25983e2822b0bb400c8133028a04b4961410396e60f7400a806d16c60a440d98a93046e3f94099927f05de0fd42298b7902062d9404a82af01b601945ad81e90fa204520f4c1a503e22daa081c06d16c606cc5498015046e0a441fa927f16f20f7417781f302062dac15a81e903e22d6c78c809316ba068c5bb865d094645c41f385a90dd209220f8c0190266067c0d38b5d16ee17bc198864909e606220f4c06d16c6023422981b315260fd400a8291046e3f9408ac05b1de9040e0368b6303e6023422981b315260fd400a8291046e3f9402d8ef508a606cc54983f5002a01b45b18291046e040c11186e11c421a2426580091e51040e0d28b5b002a01b45b182911fca0bb4839406d83662a4c00a8fe500da0a341598b7905562d941588b6b16e607c45b783f502062d8415b8457011a04cc678831116be2da408a8171181217d42ba81e883e32dcc03682ab16ca0acc5bc80d9002a3f940d98a931dd22db47c683b516e1040e01e823900ee1a4437d82c280db01b45b940b182062da2036c06d16de005415b81b3152604cc7ed8b61007a08e41ac86910df64a8c1158537206901b6271813308da40d200ac1b315262d9c00a8b7300da2d8c15284b680db2dcc5b3801500d204cc0f8806d08ae11445bc8b710552025c06d406d96ce4abc5b3825b00da2d9414b8b73078606cc549805b0546023471e86db19160bb4353876f03e22da400a8069003204cc0588b71012e036c1538b6b05e22d6c0a1815f09662dd494d8b7681632d9c12d806d16ca0a5c5b983c303662a4c02d80b1054707c40368b6503e62da45b3801500d2096c09980b91e4e0a9c1c580db0be20b5404b8b7904b22dc42d686ec83e301b45b2829703662a4c5b48b7307862d9c00a825b00b6113c235846508da2ddc5b88b790162040e33e81a716b502c62d6808d201501b60d98a9300da2da411a8b6116e60f0c5b3801500d2016c0998ead03e2165c235846508da0e641c58b6d16ee) (q (ReplayFast.packedGroup 6 0x2cf208ac11509ae0ff41fc8b4289af34f41ff8b38822b045469f44cba146348225bc66f13dd0ac6158822e89371534790447b83961f3a239c24f06891196314901105b60dbc87e44619e2e005471c440b87c614943378f7700523c9422583e780a2411a1f2c4dd09750f8e33785250af9045608a8d4c825b0d34338812c879314740c643c78b0a174c2d2426f8136147c6b3826e8787173490a43b79ea631521dac255040d0c5e22b90c484030c5c18c82b104010ebe6328c2f028e2c0a1d2c2b104610e6e1ae82db11190b561b182d520790d6e2a48aee86631524194c4871ef90c863a784948623114c23d430789a63772182cd490b890c066818cc1046633a217fc05910a61ed442b413188a604c2179c4d308e614b47f842ef86ce49b441c42d58cda0e941d183690cc10b1e59e842b16750b0e07a80ac858319cc81942ab80b608dc1488dfa85530d2c128922310010a8e3439171067d0a7e08581ab03110a6e02680a8852f17ec7b242698bc2096e3139134849314ac7c942438b8a0a242349054845308a41218ae9046a318a121c23904662b92114cc5f15c608dc62d422784a208961a58288844719bc6b242219b8e3e541ae81111fd20c7210dc5e51e0107c60f8861b0c3a29aa10cc44d08960eec21241ff8bee40620f9c51d1d5107c630e8a610c3a187c8a489a483df235426b41e9812e119c7e141b398022e6c0a58aac832f170421241339d7a1702097cdd10b0a0f22096c2cf074504564ff83fb1689040e2e68a8c8183173404d851f1a3902ee1348ed305c902c66c99008810309442e2407d8b1e095403cc4170b8901ce28e851914a101b6321844680d3184c3058314803311540d48778802b0ad47e3401382160622007c0ef1e35003626a8c00800f001c0068b6305220a7c6fa400d801a2d7c00380bb03662a4c0078b6b05262d9c5b982c100250036003801501fa3f9c5b34007800e4b4c5b78d4316e5001e006800716c6003e9468015018a08ba003c1b31526001c5b081ef002a0374006800f00321a24710822300e61b940408b6704862d94112806916b601b419d8f47033e2d72039c00716c207bc00780190d123884111800d002a03740d98a9300b6045403687788033001c5b081b3152600f4007806916b6005406e80c700e6051c5af8fb1026a0d6403e8b6c800f003c0348b5b002a03040d98a93003201e40a38b5f1f6202c4344813516da001c3708e070e6a040c046808f16ca480c5b8410383662a4c00a806916b6051c5af8fb11f6e03748248b77093e2dbc1fa8ef306b1001e007801500d22d6c0d98a9300f2051c5af8fb101621a2409a8b6d00ae001c0068b69071a051411182ed0649001e0d98a93026a2db400a80c1017e00640f68007006e0d641dc8b6e816300340d98a9300d22d6c03c800f002a037402d8e2100da1de408a819f1c024a2a03cc00f002a03740408b6702060dec346800f002a03740d98a9300e601e400180b0820702045b3800f001a01a45ad801503662a4c03680b1033e069c0cc8b5d16ee2d7c7d880790d121a4c710874b02062dbc93f8b791c560bb47009296820700540348b5b03322d7c7d881a716ee067c5ae800f018202fc0d98a93003212ac081812d07362db2096c057077200dc25881fa820700540348b5b03322d7c7d881a716ee06cc54983ff258101e600a806916b606645af8fb1034e2ddc06e81b3152601e46c183ff25822dba058c08116ce01a45ad81b315a62a4a040c00f001a01b40348b5b002a03f45af819901ba06cc549805b1599003e006806916b6005406e81b31526016c11b823516ce2d8407e8b7316be051c0cc806d0ef21a24007406d811a022c945400f802a03740d980b1152500360348b5b002a037406381b31526016c5b581a5001e2d9c07e8b7316be051c0368b6305e22abc0068b6080db003c5b3806d16d6004e0d98a931bee2d8401e801500d22d6c07e8b5f028e2dcc0d280dd00b608a46aa81ff16ca4adc7218b4e801f01b40d98a93001e08e411b812f16c207d45b1400f802a03740d98a9300b601a45ad8b6b034a003c71e86db0d5602045b182f1032e004c81f408180da06cc5498081007a2d840fa8015018a08c2040c06d00d22d6c5b581a503662a4c02d801501ba003c3bc868901022db40628019026637ec9628b5f16b2040c5b0408183662a4c01f812c801f01b45b5806916b6005406280c1003202340478003001e2d945b8808116c207dc4358b6d025e04b43448e21032e2d645b1419785e2088a097c015018a06cc549823704622d8a096c01501ba06cc5498019026604d40398fb10b750206036806916b62dac0d98a93047202045b182f10fd50206970806d96d601b40408b6282070054063812c81034b9c0348b5b034a005406e80c503662a4c02d87790d122dcc040810316ce2db409a82391d6d040e0348b5b034a06cc549805b002a03743bc8689018e030405f801901022d9c07f8b6905f60c1c0818b61025b4a8403e410383ea3e92040c01503662a4c07e83c6801b00343bc8e2f0d1200147dc807516da0fd403ecee916dd003600a8b7300d22d6c06e81b31526003409785970d5a2db43478fb880db01a410b856e80d3005406e81b31526016c00c813300d203f45b98b5f0206387c93c806d258a05341828b6916ea2d8c18084a716d6) (ReplayFast.packedGroup 6 0x16fa5b3c98309a2229a5b2c2db037606dc059831c96c743ec18e4b61930227dc10e890096bf0b4c2fa47d98c4e19a43ec4b5d8c4e3dca5adc5130a3e27d25acc0c51af52d4606380d703c110b62168a9b953610ac2148b8c953734542188b90858f0b1c3fbc7f7085210c454d442d972634a42168d1684b71a4412d4b4f81ee02b2420c4872401006e00d88409527006c54949ff803627fa4f7c01b13dd0b5600d82d4941f006c5074531803614c229bc01b0a6d1fa600d87e888c3006c230430580360c120f4c01b03d1086e00d821a84b7006c12d4b4d80364b3a435c01b10d5005600d8014968b006c9134b4380364892410c01b10412cf600d90de9677006c8564839803620e21b4c01b06d12ce600d9186965b006c8cc436180360d8216ec01b05b90eae00d83aa9623006c83f4aef8036423a574c01b1d592aae00d8fc49547006c7d4476180361d8254bc01b1ea9282600d8dba81b7006c06d4037803600da3ecc5e104a21f62501c7870ef926f600d89bc8fb31f6432f49cb9df2262a4dec53f1e2e38e426e83731072076c2bc48cd838e0e1a40ac53b23a2233428247ed8bc214ec3f688151d8a183430c833b23a10a5e14b8fee923315247ff486f8a4a12dc2c0840d01ea411c1e880231b21215e2f08e388fb33c343ec86189057161c3ed88570c1a17bc41548578036105c2c385c504aa474c4288db5066a0f641eb922490a7255c003463d8c6a18f430085f71ca62872428c01b23a6061c7be841706760c142e18d8d014219da426c25112320202057c0af2046013c05a484b85c604e4446482b803648842c387df105636d23b7c523082e01e419d85048c7b1dbc31b884b143218f42628a030a423cb231ec63d10971dbc36fc6690dbd20ae03c83d904aa0ccc4ff48158a4214ec308860b0a0216e43f648058036352231ec63d0c6e18ec6a78a188fdb14ec7d147df8a4619223b7c6690fbe1fb438e89cb0edd1fb631c85f70f5218bc505476f8c7218dc504876f137a1e5c1bf47df8c7218dc2f08a088fb316346d8476f8c4e18e4335863714120d8c35d466b8a9236ca2bdc53b0cd615ea397cddf0ad118c61c8929c858f0b1c54b451587e2338217fc5f70bfe18c200dc853003641bc26891c480371f7c00d82ff03ba137443742ffa14e41bc28a884b1789048e5ec8aab046a2f32067c3f1191d019e29090c680cb190c2fa406388a60f8202cc5c91cb1006e00d82db003601643f6806304162014104806700ca048c1a7831d0c16033c2cc8aa32191048e00d80590fda2134031820b100a1f6442b82ff0ba2174c3df885080c70164429884d110625e2012c6392379006e191872f1622214c0328063004a006c837812302fa1314596472f90a620ac3b787df0382016483784d10e5e2bbc40a472f80ce019439783128edf2ba40e0885300b220ac40a8b3915de13143b74b3990a60704415884b15df356c3d887210dfe0e1c10482b715dd2cb65e2851509ba429a3b7cfb50a5214fc3b74b1180ca018c0ba90930fbd2b8e5718cb095df019c031916c824f0d440934ae980ce46ba572ccb1193e2b8e2cf8cb895b719bc2fa4acd84722c3216ac34906c6422416a4377a16a0b9c30086071f090d9e3138551097d0bbe1bb926c84b70bbc1b3825a958b10ac3d14ac1808e35da557c4dd11f52a86003818b17812a761a582829527024c84b45a18136001a008d25500221682546c089011e2e0227cc4f908ce45da542cc85172a062c62b4a6b86960cfa530c451085611e472f809c941f448c83c49ff8c2e27be247848d006d279e0948199185a069c62649ab88a6115c2288d4a934b115c23f496d821e31524abcc5524ba1662492c4451e991fee04084690ff523c608c861691b305ac09048d58696094414348cb8a3a24da45dc189068d0e562348394911b061c247811a908302546f1481381163a0a400c349067d16762ce8d888ffb13342648948897b121c25e47ef8a3a26aa3f5c5470a11097e12f80068fd341fc7c747d59b323b723e8c08d051e38f23e7c4591d5e20623dfc2510fc10f4622583d1088d1a8e16f86a28f7b400438642198c8e08622a8c627077215441f541af835e47ea3ddc0f909cd1cc607287308f2f0d3c134479588d210723b7c059102a1f3c42b4437886e3fd23b6c14915411dae14880f1240a08dc562473d870239746e4428584563fa415282848e6b00cc011812483e307c4729459d93861672399cdad24b91cc621584511b0113ae289818d0d861afc6de875b09d51cbe1a7903a8e5714747bf83c88e33146487647158a32294a387c61304011bee79583ea8def27542e989d68deb47144e246eda38a25ea373c539096d1b865758adb03162a5214cc29d0532331236fc5e1243115462a88fb2878f18841e3422185be088236ec08d23e91b6e22b91388dab18d43ca465b8a3a064222cc4590cb50ec621483b08d7b114c78146bb8cd23db235cc1691c051ade0748c748d5f037c8ec46a7859e3b42350c03b23d51a4631388ca8d1b02246ff467f86e2418233ec3ed169919d623391a28caf147488d45df83fa34922eec51d1f1516ee2908f968b5b148c4ab45a5869a45ea2bac3491b8115be287896c8a9b16a401445378692423a29ac0f51e9914c60298dda89c713f46c844d7855e16f47b44115822a27fc1fb83f307de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec6994c13880a04ba606cf8d20b6217a605d09d181a0fc46094b4787f60fd467c4ab195622ada5a0cc1b24d6302a553caa704662aa256cc1b11c952b466228c3b15a12b2e2c5859890eb2404483887512112b1e5618ac6959335548e787e08eeb2d04581421f95921dd410f8aca8297335c0a58c2e92672b6449940dfa5ba211c06f8b92961702d459c8efe960b2c1458583fd19c12c161ff83f916092b1e6918ac716552d0666883f519a92c3e5a08b0f168d170e2e085c3012e2012651c21d174d2bfe165838b04ae2002566cacd212a2bfc11b8caa959b332c5668ca299772bfc66183f5197d2afe55f823507f632ea672cbe3046e2fd2671ccff1a092c365868ce307f633aa4d4c9a919011b2e2cb84ca81c303843654cdd99ba2c2c1f98b0699bb0fdc1ff8ce48a2b145466e41e3818a03540f14d5f9f9a247268cc27121e933765858b0507da2c1a28ac51507f60fd466e45158a2a339261ecb1707da2c624dec0e703a11dd61fd83f11879132e26589bd0eea2ca2561cac316520fcc5924ac387ee2b0a591c6130795287e4878405124124ce4998d18902b148440a49bda1360fb459149a987f631ea499cb2b07e2348a18cd1730631207631584dd027a12f240bd229143d1b9e30e861b1acd13263149136829f1d7c0a7899f238a13344c4414f8992053c26e875f102e1b9c6a74817829e13243af881d10de24cc31b8816903b13241a58223029e1d7c264881d0c6e205c2e48981104713348e24817902e396441189bc903b0d2c31b881d137a205c2e48223131d1b9e3738d9e93230acc3304817a1da39642fe91fd13451326264875f1abd13263af84c9133642c48e244c98ebe42c43af84c90256264431987b10e421ebc3bb8427102e206c0e58dd50ff2260c2b48387052606a422a84771ce61a5c6ed4991825625ea264c75f1ac218dc3af8991099217243af8e590c3a26a24c8c75f0c6e40642e4898f025626426edc6330f4e1b047d08041032513264c784c9132136be28e8dae8af714842bd4dd9879e18f25e1c4dd16d92d9e014848723ed25f61a5897d16cb0254048828892fb0d2c31386911ad644ec3b0920701b524be104920e90df137433786e710dd23ce2c285d3225523b679b85390051238e2e489c49157011479e828a8ddb0d2c37648a78c6e2d92376c2e1049e0d1492980128d6707048a0414f829e1d7c35988a9099a229a359c75f029e13645b3414f8d662b5445588f3029e25f22d6c3d70b591ace56a86b3238a22a2359c8ed15aa1bb4471814f8c661ec439087af0d661e9c6f281c7119a053c17548e38c661e9c31b88e30b962f0a476c6ed15aa23b4497820b1f411bb637686330f621c843d786b315aa376c31f90f111de071c6ec88cc9bb72b5431b90190a1643246af4bc3978623ba6eccfa1029f08e40a746ed95aa1bb26c8cd910051370626f8c009b7734ac8e785f49b1b08dc6c64db98cd23dda499c5cb0b9224ca5b2c5cb242926961b68b6481e303c44d2418388aa060a5bdc1f523012cee0778b3a8263039c098484d86962132557c541155d2a360458a8c968b0cec6dc47539b7e1d4a342c6370d09090e12185c0907b039474643838a320e0a155c0e9055504be2e9812e8207147c08142498a1a092218bc295062d19fe06a867e81db03b495c400f833a003a0c1c19d0305117e22f883c935f147c4d74b43a48e2d0a59dc4531e0912a63fe84a88d1b2dec34649bba4622d12458d08916751ff68af87fd09a6256a457c8b109a2133445748b1916213644dd42ffa0320bfc86b48d1899a13644684daf8a32293a6d2c1191f1d367e28e8513133105fe01b80db03aa05fa515c5130a3e28aa6ccc645050502ae13e80aa943f144c50f49718a3a25c2217c51d085d364e16c878a82ff05fc084817c9b1b0a447bc4d858aa63b82616c1851859360e0c28d830a0a18548d04d83830a141a62bc34d18ae1a9a6bdc76104e2494a6bac0290a0935ae1b9926c94f318dc8a384c914f1359e52c84c914e926a64d484c913392236171888c9ac3146428f89909453147428f8a2889eb147427a4d5f8a3a14644cd4d5b80a600da6a7c51d0a3e263a658c51d1961353628e85191229352e0e58e649a9304e4626478b8a3a1e2a6a1c0f5050d252e6a189450b92252a6a1c5cb0b9a27e269fc777215d34767a98188852f347414b4d3d8dfa1c246d74d258dfe268a68ec5ff0921345e1a58d0d98ae0a0a673c2d923f933061b788ba997b03dc14d49119fd2244265cc0371042448a1f2c13d07c9317e2458c5e86eb0dd42f490509963147c4854c938c2643ba63acc751ec9244611582a5050523ae48888ea991f161c8654c8b837a1552642c9c50b9a24f2099cfe9026531d66ab8f7498c7254c264895098bf18ac8db4c5b839642ba62bc9c7050d31362c4859c987f031c06b81e692771724202893a986709040604c2d93de14225f0c2db17c12fc6290864897c348448774bd1890e152c8ac4bcd8186031c2aa415982e2056418c4bc186d60db406d4b9b838e2ee25cac1cb233d2e466e2858092bf186c286852b12bd2e360fb8f9497030b6c1ae90fd1b8d2de60ed801484df1734137413785be04da5bbc6351bdd2dd6084831896e70d2c8e14b71a21a28048a24b6f8a3a147c4f944bd8a7212f25b6c66f16d714942c04b698836) (ReplayFast.packedGroup 6 0x48843cc8af91c3217cc8c685f1232615541bc885f0fc239ac656843f1a6e19245888335093a2a14326852b186a336c178899a8f33137c36b8f3b02d232cc5e68ba903021e620b7cb591b8a05bc57c47998f3217445fb47999aba273c69b879919f119964b58d4b09222bc4303901312d1186649191cd11f223bc58d8e308b87161c30c85e110be10fc36c832f04d1144e0a784f50b0e488433785250b86144c26284b716da199429485f50ba21ff461c88d08a27053c27a8587016a0f641eb9221162237d433791a70a4a2b24191851311ee32dc66b8665046633da47bc90b1b8a23dc1f1490b95f2137482f4513829e02d41e685c3136618b43d3874f1bca144a47bc4a116791ff60ea81db0435170e42b814e8a27144c24b8dcb11dd13d60a78587016a34cc5648323079a488427a84c5236236b42e19063136621d447b87fd2162082c90748f780ce1484332890d00962be243accb10c5e1e9c6f2874f121643b443a84cd1239199633791931721170e27a814f016a170c4d9866513c22c24340c7fd137e42c4876920f06a21a02332c4f5029e02d42e18cfd190636b439990230b0e34cc5648323244219bc2ac91851dfe2a243328cb121da23da544c14f016a320c33791851dfe161c2ac85c3136636b439990231a662b2419183cd244218bc3d38de50e9e242c332caf920be3cec07c8665148b0cf45d4490b8c7e435447345c38bc219a42ac44f5829e02d41e691b11b5a2a244d9862d0f4e1ec43a7872109ea170c475890b16120a5c7e68d4a92170c8c05a922100ce1484486804b121523ae65882971abd170e27a814f016a0c8c8d88a89136618b43d887210f4a35743d3874f1b5a2b241e688eb145e2bb42e1804b15f217cc5224aed829e02d41e68a89136618b43d3874f145e23ac3d887210f4a35742f78a45a38a352c6428b71126a17344c74a2f8c7e125c47348eb89ea053c05a8323236236b491080670a42243402588eb1217019c5648af90be22912475c14f016a13d454489b30c5a1e9c3608a2f11d5239e47385cd121528be0a78067145e29163f08335234928be29085d115da14a48d290b30302070431f818c921b0c1459c89ef066a141a27ac14f016a0c8c54489b30c5a1e9c3a7902315920f3427a8b090a4e28bc4868c8315f2012c5224c838be617c42ac4a45829e02d46d687332362408c564832316722c2c42f85f10bde2be43248f3b01f20cd45d444f5829e02d41918a891b5a408c2c38d331592488433785590bc617c48298c831c1a2be482f866505ae13d45228a2e9c1b32c45174c83829e161c05a866f0ab2178c8298eff0be20c8c3998a89136618b43d3874f1bca36b48118d3315920f349108c830cca0cf44868af91e7603e45d4490d921a17348e288e6990718fc1e6905f15f224342e690d511cd19963378665155e137432391ff043524364858af112192a262f086692432156244ccc8316562262517d0cd1f9a18e45448a2f013625a20bccf3b01f205e267eccfd099a18f2340c2630d01301628f8c049c0314a42788e009c0f17bc2f9885f1f120a2a700cc390ba2217a6ffcf8910bd37ee3da8ad70ded37de5b190689beb2b241da4de39fd2442a6edcf3d235a3cea6a5c9db12c6352c5294d3ba31a17d2684c0ad22b63122468c8d1140e13444604d01929613344a8455990be17d48c69052839b15640e64b2b965632dc11a823919ae33dc2f89216944719cc5f848f791ee23ac80a44f59b9243b43d28a231962353c27a8709229d32b68d98cac93ff20844ff4cefa0be191c76d844c9937234c20288c49633243c04d88e8960f0f7c5838233163130f661e89ec8823104406d4c979476376c08c4c91939a27b420289de98ef094c06d40ab809e02aa635c5e11811144e289851d122531265a785f4987b072c53b4b479a022d1c61e4bcb890e44625dbc51d14b52eae15b90c096af147c51c4af592c2026c5134ab79756001a4c8d087156d08c611883a5132129d623a872e8fcb1f945db4817902e187451148179eca18b4217c42f0a3a205c3d34359807a0d620b2cc9b19de2d5c6248d0902ca34ea4f5cc97192231ac63b927f15e9237612f8bca8bd710748f185ea839b3f347b2861d0efe23744f58a17039a29d26efc53f09ba3f2a5b4c21b0b810c1601b841b0609170e2e18095100a2da401b47158a3a1c52012c5cd004937768ad8ada9a7318d431c8a708da719e414b8cfc80cb019422340cf868a34e4009406f80de1b4c1fd80ce9bb7035412b8d389b3f28644fd84051415359e2c382071615358619f83791a730cfc0da83449a6f44844e84d339f1a3bac2df4a8f838e27c245ac8b5151d348e07f80da9a0b03648804cff94b6295c2e98a5e8797183430583ca96471854591466589ba3cdc33291a1222533f631a8639149533e64cd835113a533ae1a889be99c728143d08a0699c3487c1414ccb8392071c4f248d791ae072c4594b359a722cd41fa8d36987730ec59a49a993522baa332c1891f1d17ae2f5866494f318d453c48c78a3a231a661d233141d105620a85c4997f106479f4b1d9e5612fa097c623043a04ba58dc9150a56244a586c0f508912c165828b0c962f2c7458b83fd07fe33f258bcb1b07f22c5a58ecce3163932ae2508616988b150429e8a089827189410e8c12943f287c4954c3b9a72)) (q (ReplayFast.packedGroup 6 0x21b2126d02507c108a636887c08403024c04b8504826f182c09b882083ff04fc10041cd81ca29820b7c5d1073902ce0b784c501660d2c02c81cd03fe1b64293835b09a907fe0e680b302de0d9402c86e70c5e1ec439084d5027a0d9c1a784c5069626fc62683810b32070439988ab02ed073602c9149236202cc1a5891102de131402c862b06ca07341958da9069e22bc46887c50d661cf20e6c0b30696019c0e6816f098a0d9402c813d06ce31341a78599079a1ccc4558177038243242858297045207fc3d38f4a84530e0439e871d0f5218bc30e877f0b9229fa0ffd0d911c6275a0b7c36502de07fc19581211b8107fe0b7836501660d2c195805900ce1194059834b00ce46c40b781cd12220d9419582970c7e08a41a580670cde016431582db247243246fb834f15ae0adc1458ddd0bea305c4928bc10ba211b457c84cb0f6a24220e6c4f5016505be059805906ce0dbc0e68b0902de07fc1b2816f01660734584822900b246c41b3834f049a0bfa1b3c34b17c10bfe31d86330f621c845848bc51baa294c5268a21149e24ec521424d8696244402c813d06960b6c91c91af17c240c41a7836d0b12313456b926302d60adc425828b0506208404f833b1546151c91642298dea17245e289d6839b01641c480590c56137409e84bd02de0a5c31f83650c661ec439087a70e9e016431584dd027a12f4337816f01660d2c486859911560f346d6873302ee19240e081d50a6a15b48f8828b14622e6415b906909060e1c1a784911bf61f4a0b7c059191e02d492e80b30b0e48841a583651c0e46c40998d33115619240b785270dbe121c5e88f7b0a8e380492487610b8a0a2c1268a97238a24744ed8a53039608a20b7c13d07ca13742b6817681670bfc059816f06ca016426a8b0909be1b4c87681cd0cd222620e6c1e5116a073217fc16f11da016417f8d0122920a5a17fc3670c6610bc17f43678c7e1562059c16f093a1b4c58491b1016601641ba82570cd218a4177813d113213141ad8c4d0b32432c1b386151981226617f88758a923be2369cb0918c6156224ec0b300b20e2631491031bbd0a5e51982970c3628a41c442978c5e10bc72c40b382de02cc58482970dce318c369429786ca2c2414b8875203217dc24e4875961215665e28950816702cc0b7836500b219bc09e890d09ba16643998ddb0ab205dc1f28f1f0a7a484a369ca791cb107fe0ff86d2893b18b43d38f65093a37648a346d39eca2f148a340b3816601648d885990c2643bc7f48ebd23ae17d4322833e8167016431580b300960b6c79140b3816629bc39983cd02de0d9402c86d3098a0a5e31987a70f621d3c3908297239a2542369c13d02ee2d6461f822b1dd243bc30a91f2816719bc0b7836500b2156426e83e523e613ec05945599dd23bac69d40b389ba47cc30a80b321dd05be1b2855902de079405a905f0656135426f889882df01644b4836f12d2156405a83cd06ca01641a7858705b618ac8188617090605bc3738875137e28dc254416f961218cc3d387b10f521d3c39086d3092228bc64290bb2076072c0b746bb8c521aea14bcb091f9a23ac14b8d4a8ab302bc4c4855900b20dac1b6836f069e02d4537858724420d94195813320be19bc4e7889315f2036c56d80ff0ba207043da88d1207623fa2acc05905b602d4537873306ca15624e7c5f119061f8419780668ab319bc2c39221027a40c450784dd0ab2012c3fe817693130d9402c8969016a29bc2c3832b026640aa4b4c58700b20b6c05a8a6f026643ba1efc3df160e2bea387c6110e1d17f67ca8dc71fd217f24b2d15512ad0e6e18f839a8bfb43ec189436586ca0b3c1b285fd00b23e548d8906c8bd715f424c858086cb0d942fe85eb00b10d9e1b391289207240c09589048bd718ac1a485eb05163e541278221069248ec1ae82db122236a46fb831d13fe027c3f388708bd718ac6e38f9506920d7416d8acf17d60c7c18e90fb090e203412b81e31d690d961b280590b32184c2f5490d827a137462645eb8ce60d241ae8a2307460d246f185ea86cb17f402c83651bba3d342d285910bfa0164486862b14de0b6c30b8349192d24361a480668ebf19c40ec875e8bfb221c2fe852700b2242e2c387ed85b640c23afc21b0be917f62c391b1026601641a48a230bd70b6c1ae8dc7063743ec18d416f92ca256a02cc5fd21a61d7c6a7898f02de267c31b805882df17f43af898f11de353c869816f016a089c8118983126a1734105809b21da2a1c4d190210bd6266a3afc5fd21a6202a2fec75f1a9e17f43f684cd0c7a0e244c085c913111fb63af8d4f178917f63af80b5079a1ccc11390230bfa13344c085a1126117f63f687a70c5a17f43c547ed8e9e47322f5c5870ce2178463585bf059e21a43f683630bd523de8988dca8f3303ec14546818806217a332c5e10fc118661b182688b8738cc804455584162e12289c1df043512763c98fcd0c6e28fa0b7c14f0b0e02d40b7849d04860d2c05a8e070fbd090e1a58251048513d611380b4893b053c05a816f044f2d54028822682df053c91084f51056053c05a84f50a2625ac2e189b302de1a044f0416f8a26053c05a84f50b862b2419183cd229a1e9c3d287b11bca1d3c6ae87210c3219948e6816f196e335c59582331e7a33da0b7cac902de02d41ec83d70b0e) (ReplayFast.packedGroup 6 0x36f43a886c9139e4352567c9fb03820f3429a8fad0516253255bc01d005621940928b40937713f46d848dd8c22184c08d425f84be23721fbc3ff07ee34d238bcd2f165e0fd4693400d89be0032326c121180116360ec8a9288c70a842318e910c9a1c5a0bdc67105b6371c1ae83490b0e05ec2df85f1074e06ac81890cb031105ee7ca85bd241619c41a486491b8e13dc2c6825505b649041ae817b036e19c41a486491b8e13dc90588691f2a16f412a82db24820d740bd80d7083a10fc05a8c0d0bea371c27b90fb06ba3f8c34f915882f7161c16d817b14fe04624a7c86d113d090e3208d571cb101e62c38251016a090c03c82269263311c09647f399762bf41ff83f315f50ea62e48dd0826703e479d4103826602cc4fd863d08061d7c1e683a9020625323afc0b50b32162493143a98776089c9314205842626ea099c593041218f459087f3120e27ec1d48205126221a49318133023214844438537959e2702102c2db0c7a14dc4a68acf018208144e043a98fe62c8450a8907143a082404b898b19e20b6410e911101761c0c37e8e550f021c2411d88f3229e0adc50c89c10ce2221c1a483a709ee0ea48c581d30ebd24c6337859704220d2c5428bf117f241ac05d47f39642049c3d38de5212114de8348f6f17aa00a2093c62f1b92187450b4119817621a46d8841d01ae3e3409390fb02323dc2093cc250fe502ee5908f8d012e300c29b82090b2e164c0938c2d1be61f34211841d01b2031c06b844f08d2139c5b482411cea014c612834105ae2adc05d84cb1262447c4a740bb88d23e3426580bb056e3024892866f186902ee05d8901130227dc82589fc956f0c9c191814518123f6455b8ba715120cb459380eb1992167c5d94c2d98ae0c8c6238c2c98af049c29b812d029e315c4e38c0a98bf17c413887e098af049c096814f1642031406180c7083a00cc3b5c34b04a224fa093c5370b2e2c847c68127018e1074210886905a2311c09682590ed6305c605476b8996262c50e89c11eba0d443b54c47864e0c8c0ec8870824f14dc2c9859704122c846018f8d012e139c4e381271be6108c20e80d901ae11a45b482411cea014c612834105ae315c1918c09056e3f645a28c4698af34e45014c47929a27ec05dc09b0175280e2658a031299049e29b84e70b2e2c847c68c2d0646132c4c58a1d120e27040938a14985b382424e82cf0b7a302229bd183016a089c29b4a95864e241c58c8a948a6f460c05a9053018e3d3423480d70776478c6018f8d0a6e007c02a8c25068218543078f0f185a4494604866f064630d661f8ba8985b17cc32491070a4d309606380d90c8a0d246ca4537818e036457785371ab1300e5fc9183016a414c06b8dad03112fe62c98bf9180600cc0c480c3138e302c742802898170d2c3df82510be20a1a601c36708452fe66f98f531b6e10725f3c213042200da5e8cb2d02852f36588834690a3148427e885121652ebe30b81fb022e21aa590c26916412e9665a8b2919aa3484697823522d12e8e5cd85991e7a17d25cdcd790be92c8688b8549224d1dae5908d0b1a2233cc3b58ccc972f21c41a68a36972703d44e34b91942a28742e98a18970b04241de853096f717bc3244b7594d2269c10e892096e321fc309808090971444359441586961ea42c387bf04a2300c20a88b116220ad443f9253109604646124b6d96be44fc203416f8f4e1e943ae8d5d02dd038e07187d096bf114421487c296ab03cc224431187da0c42599c03f00ea48140738c688edb2e8c5cb876d15492cc659883f316652d4e8d490688f333b6c3cc8084968b2c9c54483f506592a565c78a9507ea2e4a595c9c1173622fa58dcba5023a0b745ba4b0f8c863fb2576c5bd0bd92b5e5ff8bf907da2fea567c94d04df0af41374ab1814a1132550c73302f12a265508bae950f2adc5dd83ef06592a167f4822b23ae03146864a7f9fd245cc19f4a6f94de351253cc3d707b2164416e8a0e83ff18ac16e81ff006d29be58783f507f63502530cb5319da326468387ab188d28fe2c582110b3128de6a18d0c945f3e0c6eb870c91db18ac4764a2985b6283a511cb7b0455280e06089fa939f10c40c940ad815a22922d0c3cd041202d2056c8c5024202b42d04989940616c24b4c5850d09242e7c0885e8fb734e4485910883eb161c3ed413383ea04ca49dc34b202117f61ae85fc91ff146428e895a84bf001c12f826117cd23b616f90b691d7302c55848e3a08a108a45ac2db1edd22be31488ae88230b6c1b78f6e82f72da410d8253082216fa0bcc17902f5035606a80d70bd922be1b78da891330d746d4485181fa2a4a426d0fb02f5212e1288d60905717842c6825a8fa71c8c751416f903e05bc81447a9882e0204426861110a1144e0eb85128eff00cc0c4473da01a409c0968e7d0bc6077c00a471d8cd23faa1dac2e107691bd626e91ba8d770dbc35d46e7869e2dca369c2d90c6a37322c7d22110550ed62c783b48da300cc62f458d8ce22d7a20ac58d08291ace31b893a8ab30cd45a245058186345a25ec0ef2265099631f8264893b0b3c62b4491819230b2232c9191bed10be35385a506c6092c4388da7152e179c81342d586c648bc1a4866d0c4e1a4412d8d6b05aa28241cec327071307641d3436781021fec20e42ff863e0d7409642979bca))) (q (q (ReplayFast.packedGroup 6 0x9ae0e587210d920e1c5d590e6844706fc52b802513d2222c12887a914d214ac23d89b105b60e0c43f87650791041651c81bf004a27a444585c9020a29f42e882512446373c18289b105b60aa2069c0d3037f06fc28e8a56837f25cc01289e914ae06fc1118fd503261b0c3638f7f1b7a1c7c1758263070d088e4b98a57037e088c53e85cb04d6232a111c02513d2071c46d81cb14e607044b98a57037e088c2e68bc31471088e1bb85a1119506fe01289e90c6a18e431d85ff0c0218dc5408a691efe0b9c53e87050eaa124c26281bf0382072c2bd8a72837f26bc1988a3881a700944f4866f01a60d3c1a58a57037e2a0431a8351136222d48358a7d0302088c51c851b0b921edc3ad8ff717e229a20dfd01701a7034c52b851d069606fc33782b50bc2197477c8a7d136218dc85285c909b10ad652b8025037e17444458a81056a14a423781bd1c5619548b8876105b61f2446a887f0d8202640c0865a856b0d2c01281bf056a295c33789e91aca2fc45348035098a118415b837f0e361d3c38644618cde0d2c5f88a69090a28e454086350a3a009450a91150b9229f491182510a0a1daa0dfca57142a0d2c28e866f17e2088c5348a39090a0f3c47b888913621d3445a906b0eb6447453e40d38cde00941a58a5701a6031c2fa82b7044619245f88a390a1629a424281bf15021f64881854314fa18a4014840513620c8c47b8d2917fa0f3414d8a9a837f18e4082802513d21ee43b18d7116e629f46b1818120d611844d840d38696295c337802513d2222c56d82b70ec2088c3248bf11472142c53481050c72121432087b90e421d8c46688db03aa35c45b98a7d1ac635b40c08529037d009601280d3204d04162e487bf14f9034e234810513620d8c5408623069e1744069865089b3359451c4469804a04140968327004a21c40e0812d059e19c41a6888b03ba074c0ec815702e229cc2fa88391502192450a84690a46295c53484c7145d11a6445821b1072009424e8687003645aa087c24b050d00964b9810f14fa172c31b802514e604144d885192149043e08289b114ae0094539851912e6161c2348a39015e173404d800712ae043408791190da62a02234c02514e6146408289b1111620ac50a8a810c46163c53484690a563d6c3e58403121511a624282d91b7a1d4436a82e9144a2222012cf07020a26c46e58dbd08d229a44b98025147111a64b98105136211a48d28877030228e45ab878488d325cc53e85cb0c6e19cc08289b1069235945ab846889a3173433c44698cf236f48048928879306042b7426b841624a2082c62b04423e54120817b14fa371c1ae83490ce224a47f48899063e04141e48871074e25cc15b85cb0dde09aa1e4cdc70302070417587050d8e0f2452b41058ce20824105897310e2169432480f50209118631a8df087ef2d044dc43098e361d3c44443018c4a18844db418d87ee2cc20bfc599022a162482d4127824e252c72b40358cde15dc28584b70af206340598b93006a0c040bf80070612303c6118431178a27ca184c035096e06340598209061217844418126861305fc18485f1060200d42bc84b70cde15dc0c680b3172614848b78b4113e6134445b81dd1f96053a0bfc3090af212dc0c680b30f76048439a8c550f36054402981dd11f6076c018802b02fe005410d82b30626053a184c5f1060200d42bc84b70cde15dc0c680b31726148406c846d08d2178c7ed830908c22d043cd842c88c318f4059820913e627d44fc89f709a212142c288b71dce0f944c043098af212dc05987bb0612303c6118ab9183a2f8c5fa8237004d0c262bc84b7016625b46a84301896e06342cb80b2806b12dc0c680b30b2e12dc33785790aee063405987bb06022e4c10485210c8e045482d84c1006a008c2d7846103b6077c29a848909b2483c46188a9085a0c2493744618af212dc33785770c8e063405987bb0602045429084c120b600d401185af08da2e4c10484610f0610b47e084d9241e230c7e5898e8b5f045423680b3099a16bc2308fc10f0717c410a8a370d0e1ff4289832a8b5f076c0ef853586563f02180c01d005e0f6c82d8114831b06341e68301041219bc2bb85210a1612dc2bc81c10a6a281451382eb0e0a1b1c0c980990f76045482d84c10e6a2d0229ac4b70cde15dc290818d058e0c04104850b0af207042d789fb142a14d43c7878302420bac38286c7032602642188c1b17fe39ec0814783896e27ec42a857911f6076c3fe88391432287420283a88b5f12dc33785770a42063416383010af217441e78865147214d43ab87830e1a133c1f788c511f6076c3fe8839147a29042c286210b450b1e5248a2d079e282a0c6c3010cde15dc290850b0af207040c68a49141621f429a8757092e1254267848311a628c40ee88fb03b6269c4ef88390e0229c20c6c66f060215dc25b85790412148428586470cde070429a87571112281451382eb0e0a1b1c0c681930302026457a8dab0f76246c2f88597150a302c58b916f160a08dc163453584122bda180c4b70cde46c475e85770a42142c32385790ba217c418085af0a6a1ccc7758133051608ce1198b19000d08ce3f98acd160e33741f9823317e516be2cc858920b643fa180c1c1120e27ec5028a0b090a2b3c05a85990ebe28642c185c9080a16bc18087890f1e) (ReplayFast.packedGroup 6 0x5c64f886b1696038c0d181a7189e044461741838112018466a8331097a060c58180fb198e0a4c1478ccd198a0cec23041fb884e10c41ca83bb199d060e0ce8cd508aa0cc406e80c702861d1c3b48479084e10ac2188cd3199e14cc829414380d607041988cd51c76390c3578145075e2f6c08486bd1d62333a09accdb026a331c07e8c6500c20cc466a81430f821d1c3a181fb0ece175c0c141fb866238ec948414398ca022466a8331097904d6044806119aa115419880dd018e030c15b829501e212f43a387450e86319472186970ef2006440980f904f2069c6668c4f16061304617803b0d5e334c08883c9028a109c2188143199e0c3c8fc81fb10d5003e05b8cd119b2003c66983b301e62c0c66a8cd906620d6c09a8cce86b700fc5af84290e8e1c9c1e9413599a603dc0798cd5026a0d662cb827996062be41ac8c9e826b0ecc66a845506624262007c0f518ca067407b8cc700c2335422a833101ba003c34486931c86387c3a587d1026a11e40788cc5075a109c1ca8cda801f335422a833101ba003c23f41358662335422a83e0801f03d4632806119aa115419887470e8638ec09a8ca9001d04d607b8cc7018e0a4c14a828f199a336c66285bd026a107c6f3904504f21964151413581ee331c1478cc5052a336c0798b03026a335205bccd519b211541ad84af19a60f0405b8b8701e603dc5818cc7052a0a3c05e8cdb198a1d1c1ca8e43026b028c22084d7199e2be409a40b799b2335422a80b70d361d2c05e40b799b20d6c2578cd3078202fc05b8b0301f6331c14a828f19b633141ca85bd084e36840208523193e2f6c8f681f71ab502de2578cd319aa11542048cc701fa02da204c3c106620a5414780bd19b633143a383951c86109c35082b90f4502de2578cd3016e335422a833101ba102434486930ece1d2c755440998ca00ec0358331081112be66a8455066212bc3a387451c861cec28d8cc701ee03f407d8b8718ca2c0c01d84098d5e0c34204451b99aa0a4c14a828f199a336c662854d080e139428d44af8662335406e847908562e1c07b9295198d0d6e66a8cd908aa01dc5c380f301ea02f45818c6519aa0cc406e835b029a10261d784a719ad0d6e02d87470e86390c007800300e902f61988cd501ba11fa03bccd519b2115419880dd011201dc617805d034e02f203bc08919aa336422a833101ba031c06280bf06b6319407c84091606331c02d803b0982334c1e0857b102600646278ccd095e171c03b44af960600ec663833119aa037405f8af9095e1abc34586930d2e1d2c2b783c8895f04440a291890c5612bc2988bda8af70cc466a80dd0e8611e42b7c0f10862336c2a6ceeb199d1306581803b00b6331c0448cd508aa0cc406e842b039a11e412e8743198a204c00c8c4f067633321adccd9033a022466a84550662037426080bd8ef202f43a184e108f2109c215835a898307041988849094e15e2198ccd5018e0cc466b83f907e6333c7748cd088fb2f6c1c1c48d19a50d6e2608cd286630e0c66a80c706623bac66784a7093e0d6c7c68c2f19b203ec07980f919a62a6c3eb805d198e2e1c632851d0d2a1c8c3b3800f0762060c14785a90c961a1c66243318706031c66d833108fa336466a845701ba0fec58180fb01e603e46638b8718ca10c428e855f228511f624f838399aa03743ba8cd101f603cc07c806108a60fb46638b8718ca333c044854d0d2a1a5c0ae8cdb052a39cc007838282bb03ec663806119aa114c07c8c6501e62e1c044854d0d2a03b4666869b0e961c8c372869701ba15bc23e8cd902ba334c22c84e11b0e32320aec0fb198e03e463280f3170e02240768ccd01ba0eec2d08cc5051e15ec7398c9f0332391c0ae8c2e88fb03ec66380f3170e335407c8c650a9a1a54372856f0d361d2c22980dd0abe11f22d0c5bd20ad15ee372808919aa031c1478f9f0316003c2d48c4f19b213f4212456f99aa031c213842b19a60eec1ca841f198a16a42cb8f9f193d1536025851d0a6b109c2158f8719a514760208c9f17b605a4723451b8676313a282ceeb19a113662598cd0891b062c627810b153d11a626b8cc488c3062c62743c9813a097419d8cc48707066466c84a3185d0d6e5818cd50eea0fec198cee9199d0c161d78edf17b50ad62f880b3029e317c42f918d22f90a5e3a18c1883df13141ad81ee837f0dd406d41058422084c4ff40738a16041403986d90e2901ce0df896b161201cc6e487a51aba14a42c78daf132e25c20dfc96b0a1606fc6d7854d0afd06fe4b58b090a16041420b8f7d0c2212342e2876f0896111c12a8051168504160828971052e1e9c0df4297852e35320dfc97900e504161a588fe804b00944f481bf14ae14740698a73039604147bf872b21ce060404c82b51362433c85282b70c6e235453e42b585b641ac49d887f069e442427f4223820a009452b851d037e222c4d88415214a18dc53e410581a629cc0df82b504a201e433282090422084c540822302090ad601289e901a629cc0e581bf14ae14741a58a7d0b9228e449482b50412084c17587051bca1b1c38d90e71ebe0e1c1c0809903020adc1a7828720d62bbc7f483230e6a413c5ed87bb046e2ab215ac02513d2034c53981cb037e295c28e834b142a131c13587570ef61c3424990a114d2120c29485232401)) (q (ReplayFast.packedGroup 6 0x18c40c8cb31c560eb466983371912065a004c0050c26183c30a833119aa031c06280bf199a000c5c3800918ca03e45558b03198e0a4c00b81a1034a313c61784b319a200f435786891c3e018c40c83ad19a626ec5d7842704f100f60a282db2311005e581803b01120cc406e8135108d0026666833101ba07040cd8009160603ec0258cc707420a4c00b8cd7093e128c6688c2f0022051482f401780122c0c07d8cc706fa0a4c0cd8003170e0224002833119aa030c05f8563002e05140a48bdb185e12cc76f8cd105ba01841d6824c802f022441480e08013066c0018b87011200141988cd501ba016c01d800f19ae0c3434487790532062c19e8c4e80070cc466a80dd01e603dc07a8b03198e31941be819b001e335c00480030171003e24f811119a100262b1814d0d9a0c32002ccd5001e038c5c380b7199e001422b845308a2336c6688cd3095612c42209038800b038c5c3801719ae010458180f518ca053466a85631e2a02dc66780e3170e03d463280411606003c66a80bf007a2f6c64f800519b600246688131185e12d42568b84801302dc2a64005800a0024001801719ae010458180e3170e03d4632814d19aa158c07b8cc7001e0cc414a80f10f8e1d1c6178e3b09660f8466840b980b603b414b40b7802e335c0208b0301c62e1c07a8c65029a33542b180f7198e003c19880b716661a3c34986cf0e9603c466d80bd017226f41bd837d199a19746138cb281c70104581801719ae003c66a80e3199e07b40a5804309b107b60718ccf048a02fc063800f018a07b46328aab198e0104581801719ae0cc466a86af1fea1a24349825904c20974391874b193e33147228f6919b616a42de83b119a5038e12280bf018e003c06281ed18ca2aac663804116060cc412380e31fe90ae62288cd2848f091405f80c7001e03140f68c6515560104581801719aa052c5ed8109096a12cc25683bd0a6209e46684245817e031c00780c503da31945558cc700822c0c044805b0a520cc466a80dd084e10ac21984350862334c66783bb23aa478c4dd85a9189e091c66d8457052a091435786890e721de42ed85d90342194a122c0411606005c05f814502962f6c02a824502122012123c427001e33542158cd30862333c8ea85a9017e031c06281ed18ca2aac663804103f63314147825d048e1b9409a883c848b030c05f805502122f420f6c041160600ec00b8cd7001e0cc466a8563061a1a4c3a5818b189e091466782b9084e10ac0f642b98662335406e80c308f22f6c2288382848b0104581801719ae00ec198830d0d261d2c66a8563001e030c5af847c8083005c66b800f0662335406e80c301e603e45c38c650ac60104667843103162f6c627848d0026334c27084510fa6101a020c04119a2031c774404181e62e1c07c8c65002e335c0078cd50082333c12284270856334c1dd89bb08c1091666a80f918ca005c66b800f16761d140e6c73b01e62e1c07c8c6517b6030c0e6818b09c2060e0098c4e808303e463280f3170e335421890671675005e007801719a2060c5c382450082333c66a843101f6331c19882b919b61b6c3a286970a390ae60308cd508a610c41ac8ccd0662037415c8c8d0aae0c3c23c435981f2319407d8cc701120cc466a80dd0526066c34e42b999aa10c419884e10572313c27e87cf19a50ae607c818b18c901061228183170e33540258535048a03ec6638183170e335400b8cd108a60cc406e82b9193e496402042b9801e128424c85950c2d09160c18b8719aa005c668800f018e031405f824518ca2aac15c82790622165c667431199aa0374188830f8e8e38ec35e4279998e327c13c8e6700810ae605f80c7001e031400b8cd1030609146328aab170e33542188ccf0572390c1ac42b9884e003c0c18b8719aa10ac6698431199e0eec4dd8c4f23aa13e405f80c7018a005c668824518ca2aac663845300c212842518617185e16e40cf8ea719b50916581811119a907b68f28cd2839b030c22c847c83073354007801719a203cc58180f518ca04462518131185d02de0798b0319a20cc406e803f00ea1a2466a8e1f0d79005e24f800f99aa031c66c800f0ab6335c00b8cd100af129437d4017818603140638cd519b2157c6328a97170e03e4581803b01fa331c198805719a602dc2188017199e336c14a81111ef204d62cb8af8822333542188ccf198e038e1308597193d02de02b8cd3018603140638cd50abe319454b8b87011203e4581805b01fa331c22a8331016e0964130825d193e331426b8f6919b616a414a83171a2614bc7778748816f030c06280c719aa157c6328a97170e03e458184550662037492c87a280af33542af8c6501fa331c06180c5018e2a5c5c380f91606115419883b300ae48fc562405799aa10ac19880dd018a0964130825d193e33147b485a924bd003e66a8cd908aa0cc405b8cd1001e2e1c0c18c6501f203f45818cc70076015c669842b0982073415c8f6680af03e4581803b01fa331c09a8cd508aa0cc406e801708f23d9c3a28af90d2e1e8c12c825d08d1005e07e8cc701f22c0c044806119aa115419880dd018e030c05f8427086207ec81b8ccf198a0eec829828f083e16a400b86e91c6e1bac7218e7320921abc13c81a3185e051402b8c4f02222f4200bc25d051e01841228f9f03da) (q (ReplayFast.packedGroup 6 0x12cc0848c55096e02ca001ccd500062c0c002810b189e018c66780091dfa4812001c0050006003c0318e0302c2319466a80ef199e0044023810b189e155c020404780c6333c03a8cd707f23352002c063199e01d466b8003000a0ff40234005825201346278055000a499c581400598ca01d4035817d000901560268c4f0012000c76e86ad0d1e010c7078b0280870024021404d80c6333c02a8cd900ba04840b08b0319aa1154026405d80aa01d42bc800e80ab024c02e803b19a2018c667800308d606dc742801301b6334c270828d011e048402a8c650332335422880ef225901560318ccf001e155c0b08cd516da2c0a01dc077170e00ec02a8c2e807701d409483dd00c6333c0078009097614e42a08013189e00ec66a407799aa01d466b8063199e0fbc007855708a60044072906708f1018e92e800900060404084810b185e313c0cf8077170e3904358874b00c63cec581406399aa000c14d807519ae003c2ab80eb07fe018a03bc109185e042c627819f020201d466b80091c821ab4347818b18ca01fc58186af07fe335203ac00f09ba0482026c00f0aae00240264063884e110415c847880ab04247a1404da40a1a4c3a580110f8501060048edd0d621d2c240403b8faa1af2008c003084e10c414d8b86801f00ec0208ccf09be35fc0b48c651606003c01d8041199e004466a400f807e039c00480750d261d2c66a800f0f82336201ec2d91a7a372a01dccd71522013401d84a900060edc6fc8c9f04ce2e1a01dc041199e335c01d8b0307fa13540048259007a26fc02a85991a923d0c21b8b8680ab335c26a820905d61bf43848c5512da04344768d49223242c437989e0807b01046678cd700762c0c1fe803f09aa00241678e7d198e05440748c2f189a01d401e86891df6313a026c4d500e6373485282d71bda42c2023cac116050106020925c80871abc7a18b868083010466880090212042c6d68c2f189e109c76e86b10d5a1d2c0218cd7008e2c0c03f8c6516763352023c0091e823352021c109185e010466884df1afe05a46328b0302623352020c041189e49740808109185e067c1dc80091f1a270c6698cd91dba1394392404180aa410201ec10b12ad00ee0018ac0802f42944ca401180060fec35c8b028013496c5ed4005823a01340c58b86800702fc06180050c1e00440048b8701e6000c0a2830517b6013458d400380122e1c0798b0301ee331c0018cd90022319466a83310076005c662403b80b6023414784bc802f00245c380f31606016c07b8cc7000633640088c65033a33542af8455000a184c307861501ba486c19b8c4f199a022c1be91dc80132f6c0088c650012030c0c5818280232f6c06180c5018e2a5c5c380f9160600ec004800319b2001430786150662335405f810d053e313c0d18011002e07e429883ad042a165c12c8ccf08623a7439483d2802f030c06280c7152e2e1c04480f9160600ec07e8cc719aa000c66c84550662037457c8c9f0d42037c130868b052a0a3c34b8cdb198a2b1404e81fb19a5004607e8cc7018603140638a97170e03e4581833119aa014c02a8af9193e333c35082611cce3a72004c003000a185466a8009189e140c323852300222e1c0c58c6517b603e407e8cc7002e014c02a8af9193e0a2c66782610862239200bc00517b604340924011800a2f6c0868f42801333540018cd908aa00140618339199a0cf416d81a9198a00245c380f301ee03d45818cc718ca1b742af837d0d9e26f40a283048013001419c8ccd067a0a64662800319b206a466a845501ba002466380fd01f63194581855f00b601dc95b814319a10026002833d198a023419c8ccd0532000c66c81a919aa037415b825d00222c0c07c8c650abe00241be81d117b605140238da2802333540018cd908aa0014309860f0c2a0cc406e806b00b600ec96e87311b022be46698431175e333a004c00319b2335419882288007001466a8009199e000c0088b03240a1a243498e1f0d521c8c3a586bd19a2127c2598cd7185e3b74627811717b6005c632829f09c213f42038cd2802f158c5af8e8519a500460018009199e0cc466a80fb01e603e40088cc7170e31946688089086212cc617805d03320c5c5ed8cdb008e005c34c86ab1dba41046274017800a183c66a8e9d0316096412e8c4f0ab23312001c00301f231940088cd1093e12cc66b8149185d00460048ccf01e62e1c66a84310d7a07343964003828a0024667800519aa2c0c0088cd108a6005c08984a31e22335c1858043199a000c5c340178012333c66a8b030022334406380c3018a0ebc54b8b8708620c42008c49f0966052a004ccd50012115c229850519b500260028cd50012005c66b849f09463344617804100222c0c7a086ad007900460208cd10662037407d80f9198e31940cc8011052a057466d4041828a00145ed810d1d61005e0048005098a01045818017029a052c632830b1c222f6a020c4c5000a183c30a80bf0096010425f83b916210106002860f0c2a0c2c08984b30972054c5ed4017898a00240028b03002e0104617830b0226497476a404199aa131400b8c6500821ac43a58c18808300f40024017800a0cc406380c3018a2a5c5c386af0d12387c3548017185e00f676e8339189d005e002861306623354063830b022612cc7888cd103b2) (ReplayFast.packedGroup 6 0xfcc33d407d8186183430a84891b4a2cf409d83aa8097161c910866f02f60b6c3158617224640c41b380af00fa47e42e2885f04aa3fa42f88cc323360cbc5e090c700da03fc02580490b3101f68c6889280db15cc2b68034809b165c33784dd00ae17d419284d70996000c2168b60808f03a402686450b1e01b4023802105b628ec075852300fa111a023c0e900fa148c03680a107a20134337807d00da008c010867101d2191401484e31476184c02340a181421132023c0470b3101b603e804d00da013433786690ce21914074814280fb045c291857f026203a4026866f0a46045c1e8867700a203d436b86450bde17cc03e83dd0cd219c429485ad11622d0c243825503fa07dc10184a1096a18ac0a780f302922b340b2810d13d505268588ceb13c103ce0a780f3095242c44f089bf031a422c48340f3959a2cd4079413181d201343378523022e0f4433b80510cd2465c3388cb30b5a16445964117809a19bc07486690ce2191420b83d9028501f61ec807d065200a4291857f00fb045c02685f301d219bc2918669232e19c432281311b060f440638ec9030e16b401b807d0a4619140988d8307a2031c7648187090e01cc8cb8b11006e3ba40a488b117d607dc10183df0c56053c01288fd125a23a44958ca111e9052629183d11966162c8184117809a03a433785230cd2465c33886450dae112c20b81170051050e01481318a46465c08b411d9782466a08bc4870a96105c20984e316222c547ef4043808623f2026c1170a46013407488870b1e164c3f68047829e33c40238323004a02dc08e411781d201342c78df3022e46942718028822f165c792406b97823f5a026c58f0a46221c0748117009a21040a78223064613f40358047023a08746dd8002823b053c4bf89b5127226b415e81cb114e400a023c14f11ea24ac02388e880d7148c29d80f0809b148c4438117029e03a46ba8323044604c403586110c16162408e88431386000c0a588f5009a23a2035c06b0a46221c0a78d7504460c8c2cc83cd07ae0f644e181430292052c0018d55045e0ac40658bcc829708d45714149879a04d20a1c06b239e17c40018ca7026b23d4483891b1586364a098c1170a46221c0a78d7504460c8c0748131200e16b44e18dbb026a16641ec813307ce2c4403b8e2b179a19dc207928f2382185a09ac887023a164403b8045089904c608b8523110e0c8c0988c59089a376c37041318a46221c0a780e90dae31642d98ec71f1a11042cc84cb023a2e44597411d9c562eb208bc11705b6164481841178b5a148c803864901d23d442cc8acb089a103c01484e30c16269408b80c501da095c91a41179782036c5d68e9b1fad044e02e81cb127904461b0880081e3112c1e880ed81ee46b2075c4fd005103a6291834b0c92148c1a580e91b0619a433791970cee0294075818701da03c43b082830b5a2f9a086c0250216174c495410b93e2072c53d40f3920e1f1448440f18a4603a479f40ed81d2148c334866f232e19dc1a58d830146092c79f80da81d70d2c7a7861508e627ba074c34b0a46192420780e9012e03ac2a5876081d703ac20980e909fa025c291834b01da36ac01b886b156103b61a5828b1b320294127803681d703a4209840f09fa025c291834b0062007c1718b4323420d14551876101460a2c22687df0ce219a43f48595165903a629182010f522d9a073c58f134d03960e78561233d038e19380b681c3161c04082110426488c20d803681bf12140b740bd83020d3c83540b986de0b6c45d40b7843a000a04ecbd717ca08d455d407fa31a38645744077a3922cba031c2f5020e1c2a02eca5100c6266c02e895b241e082403c807714a2018c4cd861f0c5e1eb43c08a53149e2934479891480ef018c4cd8a51125e018c528805d12b601e4217814e80eb21c4096832703b2096a031ca5100ba256c0398075149e18dc1a5806314a618a41b79011201e060412080771cb240643dc85f90bf618743b186850ba207bc3338ffd148501de02e895b0696403c127836f0c520b6c52785c9144236e482885231d7a37da031c06305b601744ad834b00ea293c5288dc90f5a1e0452685d3078e1ed410b834f0c562f84195831480eb294402e895b082222d4529834f0f6a17443df406394a2371c0c082db1f2a0d7402e895b10e207040318a530c523fa4232406380e61b8c6e4405d80ea294c02e89d300e6294403190ed0b9605ec527407580ba274c30c805d13a609642ba807513363ffc31489a5044215240c4407580ba274c17682d480bb0174031c99b14a2187c2e1891480bb01745278a510d76294c6e480630f621c843d68e5514a20b6c3da834f122a0af48b188cd042e43bc464406380c6017452785cd1442294417680730ba2217c0fa840314861aec529861b1b921e9c3d8875d0e4244bc1bf846309d2181c729406394a20174527807321da1aec529405d8c6e172c0398a511cb2187452640558a4a02ca026c5871256011e2e5863705b247f448d4043925618dc27f892680832f3c5f78239155900ee5a0825f12a9004630e8300801310b4487821d13290016237865d22e1000e5ed8005000630bc0848063199e01d466b8c1516060ff40214005800630bc0318ccf00ea335c007855700121a3c3ac8c1516060ff426d8075000630bc007803b19a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1063378f77002e19bc02585f51d7e1eec2cb80150082179c76c8df3232a3a8482d80690656020421689fb115e053a034c5e90bce07040ed81d500aa2a4c41c863d0fe2252c4168807102a217430240418cde012c2fa80170f76165c1048015008237cc82d80550c7a00e202ac11502e2132a01cc0390151012e00b866f0c9209ec025857709ba3cc2025c04b0ae2005c33780151a32192413d8f1f01fa192413d918d1c3246742f88f531be606241f5806b056a01b2025cf37002e19bc00a864904f646348ca403996de049a00bc04b03ba07540ed814503820054337855700d2025c06585f5056e03342bb84b70c8e142c2908055236228cc8c180d3002e2d944888761089e11c41ee80e907d2043409e8139006e43ec0ab83010072000c5ba8f8f05ae045c5978d2f1e2a34c208bccff0b36121430486fd05cd04368c18b991b1216641e68f4d0e6636b40bc828903120c8c120906914620d3c241807f021a33fc08b89ed14da0c241c041178ba60c844f8871b070904360868621150629c42028c20821b03d4541901f13d903d62c285c91312168a03fca3d148227342e98621203d005e2fa807f002d03a65d181551b11005e6e282a5231a3c7c16191831bd640b4519801721f60d0a00bcaa1062610b400b40cd89ba012a065c0970096137401a409780d2012c0ea81db002a15c406680cb08de001400d836901b60acc07480f5021a0b0c29c809703122eb42cc80f312ae3ba40998232821b032c1b4801b153903d602581d500d203340ed801b002a032c1b48a9d002a21ba074c01501662a7443740cd809619bc2fa80cd016600540ea853d01d1033633785f50096075400a853d01d203344e18ee9078a1662074d01b0ec221ba066c66f0bea012c0ea81db0a7a2ba429c856d0ae20774324834b1e3e01b40c480979a920282036c5f5169e46741a3806b0c260c8c5d18ac701e501a629f804b002a19bc20580b30c4e198c32f8f2116f200740178091012e0f6c55b40678b12166202cc5d30b0a18842e4884b1bde1a141a78e0504823f5a025c04b1ce201640258f310696012c33780670c6203f402c81e103623b0c0d680850c9215cc02a81210c9a06cc5fb8c37119d019e2f8804a80b301642c8804b01fa2c7c1cb82cf0cde19246b2857300aa249439980f318022ffc1ff8aac80b3012c1c8839700ce0b3c07e80150cde16648eb860b0b1217c40348d651ae6199c2118c4900b204845a08bf71481012e33785f5009601b444340cb819603342f6404b8cde17d400a8041009645240a7404b808217a402580f501f20cac0748599159635f481b822b085a2be448740e9808219bc025806d0c9203d42f3801501d2011c10c40e99dd6012c03680f901ea19bc2c8832b0c92047c027c34b15c203ca025c0410cde06bc0f04041802a377406a81e0802b19bc02580e90bea1494086804f022e0f9c22585bd0b2e161c1eb83d92442144c3fe91a711263cbc2d4801501ba0cac0908be900822fbc6fe8bce802b488400a8a931799045e027804b0a4a19bc32485870b323a846be410d8cde012c2928f7681d30434027804b0a4a0e7c2c3866f234e3712027c04f0b0e19bc02585250c9203a413f8e1301ee16641ec80a6821b012c292866f0c92161c13985f10b8103a60258d7d00960f5c1ec85870a4a488458880e8809f012c1f1866f16d6161c8d385250c924884449804f09ba15046778d22809f012c292866f0c92161c02785990882171419980e8809f012c33783e316d6149432485971afa0a04027916081ff15ac08a80f2815302a448340f393f6253404d80a110a503ae28f84d0815318f429b89fa8103165c029c32b0995013613a8e74809701348c78587009a464c0258521234a32fc428404b809a012c2c3866f00a61fec6dd80af023246346018391071602844ab8ba880a7161c20e905310d2317c2cc404d8b0e19bc449804d00a6020420e802310d202a460540818b0e488403391a5030a0cd45b4405380a619bc0268f8d0b0e224c0258857018a030c56d8dbb0ba216f403e80bb083a414c601834f1966301c01988690b321cf416b8c55181608241938c1709ba05dc08a81290102034c4c583011c5102064d987b505ee263203ec5210a7215f2029c66f009a3e342c3889323f2012c42b805303be03d40ed80f91b7632cc19188d501d61b2c08140538cde3e342c38893244217d42f285bd002a2a4c0f48ebb15ba0d1a026c85f2442014c10d85410cde161c04080af009617146aa889310ae2abc01a8327010a0484262807d21660134059859915f234cc54a404d961e3554522804c80fb048419380af0b0e17146aa82410382075c07582090b2e37cc545842d07d6280c26589b307ee251448082bd1cd9014e2c38081015e19bc02585c51aaa090442f8f371126215c910807d0c8e0d24199832301d21ff407587bb0412165c73a8df3085a014c1f58a8b0996280c4f988b713ea26cc72840eb815e161c05985991a6604cc57c8a9481d319bc85985eb1956160203ec0c30b0e0204057885f0096431c036807d064602844ab91f11751028600f80331ea60e3a03ed2210b0e215c025866f11263cdc2e2825510be431c0368081015e03fc03e80dd0186155c84083ab06760cdc927832702ce056c0b9807b023600d401b84b1075a0cb45448bbb08a6) (ReplayFast.packedGroup 6 0x1ac5368a5b079e121478b86f5024223dc57089b506ba0caa035c0d3003a00d400b85850b9201fc2028e39058e17442d885790f1213143a8806a80ff17240698585007600d489e8039002a16d43c6874100fe0fb41f8843b01321a4421087f680ff00ec01a913d0072005c00a843907ea1a4437a842102422ad2035d1cd1491012e5418a5f14e228742c285c9079e10142da87890f1a1d443a08af107e610e201dc03b0242012a034c6210ba603d2029ca1913f6367c6148a1c8097005c00e806b00fe15e4337803b094e129402984c50afa142c01a80971f1a00e400a8069003e00cc6d6921d07d6031c0259027014202043098e69064d012e19588ed009501a601d801700d601fc0298039006a01a4055921d169e02cc028902706563efc5954069802e0074035807f0af219bc01d84a7094a014c262857d0a1600e401a8097002a01a481382d301020c9c1c5907c8103424c05680b3009e165c7df40699f1a0cac5d4809323e2030c06b80691dd2012a03fcadb00a73e3401c801d006a005c00a866f0aae17c4775808120b615f42bc84a5094e008c1e284890c8e137430b91e7010602145878aad00a601fc60f4053a126014c16d814e810b0c9c17c8e7880ff024435b8b9f012a02146338cdf028e01fa04ac7e500fe33ea042c1a71e6a0212048cc951a062d246748c4103322644042c2370fba2b4a041c0831886307c22a8c951a062d246748d2903d61eaa041c45108b629840f58d2c81033afc8d88ebc80d7005c035801d237101fe90283fb1e2501ae00e80170af200e401a8017098a01ac03f862b064e31f45928c31028e231c69080812136047c5fd4081809e22fa03fc06b003a130c56f8035002a00e447180170cde15f4323812100fe02cc6088ab3177a2e740a3805280ff04845fd848b0912238c193832b00fe2f9c5c68c9680d7048487d8bfb064e371c195405982422efa029cc9b11bd013e5e288b88097053c00480d2807300e401dc01d002e46e2004c009000500e601a80150cde3b6c58980850106391c82f902f22de031401080b3104a095c01d402f8b2e2c8c5f3402d85b637da00ec01d005a31144438017002a19bc32383a7000a17d2016c06b0a8214f429f801d005a005433780351a1200bc8c8804b0072005c027858100a6165c2c98df307d603fa029c647002a00d48d8906d01020a9c8a586d1127d013e24f84dd0656048438b8b2a8073005c33780fb16262e8c5748038805f19bc00a853f0a7a150400b85f51bba1a1c01784e71e7602142cc803989ba352430985bb0b0100be00e802d006a00bc059803921ba02a201cc035016619bc2fa853f0a7a00542f682b31a1200e477585910e6608cc01a856b09ba2dec195804e807305fc24f84dd00a500be29f853d006a005400e802d0cde34245198541002e08247a98df318aa00e40c483eb168900b629f853d0a8200543b08ddd0a7a15043b0834b006a19bc06d8dc31a1900760358035002a449c294866f005a0074015802f012202fc29f8d7700b20d2c324856b07b62adc82e8c39022a216202cc015006a449c29f807f10ba0074519802d01260854059888b112e219402c889080ff02fc04a849d01220074016821506ca21f4432889110061554408406b80d6174433785f50a7e00740168035002a01b40598e61029e48e48ce406d9116225c2e9889080d71744035804b00da14f42a0876100fe034c01a8015224e005c2ab80cb014e127c25989c31dd2313485540a78ba2000c2cf8d2118fa347c4d580a71921032e01a8096814f023c0778b4f171e10ac51e88610baa070c59b407f8ba201b4191832b09ba01fa04bc2a5144501fe00b866f0da204f44868957174605da036cc4500d5012e02585410a7a1d82025c035016635e4055806d0b2e37cc4e18e39002a053c01a80b3224e005c02583b706561374906406d806a02cc6f989c300da0b4c1658d79002a449c00b859700fe142c2b583b7022a252c04b81bb0eda05dc87688c0812f14f406d407f806a02cc2cb8d79015600541c9804a80db150c2a28a0880d7174456d406985b6047201ac0170a4a46fc01a4041933a245c804895c806b14943378649002a005c1f1866f0a4a0d2c078803501da119c053802300fa109201ac0170cde0f8c00a807d0819005e33780170b2e00d42928d7d1d42192201ac0170f76005433780410c8e14842b9856d006a17d468c806900d6197c761860f0c5218c41918345019e2132035c069002e19bc02085730ada00d42fa80151a321484323859300d60c8c19581d500da0be418188f1068901b60348041002e165c2b9866f0ada00d42fa806b06560c8c6a991d70d3e28c2035c069002e165c33780410ae615b401a85f523ae005468c82b7172614843dd806b03aa01b4069807f0103191c19f834305c647c203fc34f00fe00a4216406d802a005c2cb87bb008214842b98b930cde15b401a85f523ae01a403580fd1a32191c0a7806d1f5e295416d884d1b3901b600a8069029e005c2cb87bb008214842b98b930cde15b401a85f523ae42fc035c0fd16a207840908631084206b421681b30626053c46240698cde01042b9856d006a17d400b8b930f76165c2c9801503ba409c1c8839902423b0c32680691f7e03ca034c50b11a222f44504041910e0102025c42d0996252c5ad90ed13f9)) (q (ReplayFast.packedGroup 6 0x1664222843f234e16fc77f8163151902262c386712066022c044808d015e05944348119025213dc5be411982ca02bc33890330b7a35547c68169067613dc08c4169811602245bf868d1705059605785870b7e3bfc54685e502c7178c19d8671069217c41d190810b1a0c9a0a5c2d5019a19c40b08163029602cc68c89931ed1052e338903305aa05840b18beb0d82022c047808902ca2e242a78167043a052a0b3c08b0112196c40d4165888a382c165899282c7023c044808d171603b46fc8bec82c321a401a415d86ba371c7ca82db02f603340438671002a03d45f581570166011c18d415786ba3e541a48d191ed20e8c18f814881eb00546e3817b06ba19c47ca82db06920b3c125887105fe06ac6cd8a971812169475f859701ea0a8a0a9d12b0ffd05360a9804710660534418415382a6005441a4153905e147c066883b10610536045808f02a503360a6883f002a22047b186bf0eb603340ab887a819b053441f801511023d8c3648519008e218c066888f0c6e172432040cd90c61b1439f86f1011e0224046803b0b0e203c2e6826d21e603320abc08b011e3d6443941559a1e31fc1be8cf482a3022c0a8414d811e022c0a6887b10e6054e7ac87650d920546044865a829b19ac44a8635011602240a681510bba21ca0a8c80f0b961734447858f10c5053633588950c6a21cc04580890bba011c43185c90076223a0a5c65b0fe9006e1678c09003612720a4c35f03c642020a3c9cd039628d20a1c8b10efe0d0a09dc803016e209a004c32300120092098c2cf172d04be1df87b913ca270469f89cc825317043ca85c481f7132c849804e807323f40e58926806304fc16f80310c5600e4442404b9996235a015c02b11b21b42015c031005600cc245801f03fd005e3348875002e19a4025834b0173149c324404b802e012c2cb80fb05de0dd42c890cb2362095c05c40fb8d221b7c82991c680971aec025801706de2c8409384c90a9248dc1ba80fb05de164c865818917ce382c7eb41278b12454207dc37501ee02d42cc86130c520dbc82880fb063a43ec5d640f784563f6c56540f59c1618a44128a3f04260b6c1b78ef919720c7425186d080971a4431483eb05b63caa00bd23706ea0bbc07a86910cd2012c07b8a970bea18a416d836f002e466c2ef8ebc80971aec34886690c520b6c77c804721d208642249011201e164402541238ec2209208fc635016104761b083408237339455c4117976a08d45524111a0b6409a070c2db15fe0382087c83901b6198415385f4821b048c5538239046e2f22083c6a5165103fe57c84cb012503f62e486370a22213c6b440fb8c5624648cd40f58d220bbc0df404f917e005403984d5009d03ce00a889f113604ac44e40f18f7a372a077c4c70a32316c1e7909e8077488401d4035806a498a074d241022103860bd90ea81a7182c38740cfa4662da2066c5cd1809032e0bd8e16815b143c44440ab842e2afa054c4891639029e17d8de2812f146413082631fe5025628c8f908127024c00a89048127155c481890681232874509812b140d020e10590e4810300544c2898b0256260a038cd8b1359018e0408071004a26b43128927043a0b641a7806280e302044d68025124e0874038832700fa2844167887102e2058c0b68082810b165c49285a481072f8c5548bd907fa08e45ee859717910206040861d00fe202c4c24081941a01fe039879100b901f66788d550d4d01c609682b1000501661a582c9021d012e27d921a8077038403c403986560c6201ac0471b21005e3369082802b005400b866f00f9007616d9239141d005600a8035007202cc104803b003a28ac9158a5d0f22286a00ec0150cde005c00e804b007100ee01a80390166164c00a80590c6e01c431b80b3041231d42e4803b05b62f144a8885b0422084c50740718c7e205a02cc01d002e01fa025cef9029e420c1b190b88077195c37f898e8073005401a80d3009600e401d8059143226d452d83cf14da121489e88f680b3172402c8a491236304c4d040598b9244f402c82c7079e1014483812f131501660388b75134e0f1c083877c807700e40258035227a034c00a803b1236241c490892b079e01c201dc0150076012c01c8035003a01ac02c4071880a22247dd83a880d718ac16d83491b8e0d745c08de316c5016689e83dd00b2286452d89ed079e0f9446f84cf00e2020a02cc5c9227a034c35982c706ee292201cc035144e28b424280d30096005451e85d30b0a243c31090710072265410e82d90f3d00e601a803b13f6034c0258015147a174c48783dd0072007400b866f07ca04844628071155a2af419585f106ba4202025c03b07ba00e400e8035002e19bc02589fb14821bd40908ae11df20c9a025c01500960204541404b80960904035808114be29c41e7840500b1020e0e386b480b3297c5388485007600d489e83dd003a005c00a88f7136e0f940148f9511c22a3c02c408180d619bc00e803b0072005c2bc8ef907ba1374090832715c101ae069801520e2007400b866f141628645028a1d0b0a01fc242870d0e9a10f44e5404b806a44f4069803b003a005c00a8557009601ac5058a19140a367c2c285c9090a16d43c4878d0ea21d8c2778f1d0346020422f870c81032bc403fc4c50af101ae01a913d00760f7401c8017002a) (ReplayFast.packedGroup 6 0xd3c02f806d06960894324833b0ebe2f043f5852680f7182c309831519260caa031c0b3016a44240128015000a17ec3108a41150602244f085c903e5017e884855d00be018c4f8810b150617247604063a03e19444f692290f91017e520901f1399006e47e8a1f02a9001600d8005204d01560a58920805f134c2638a48800b19c41a68649000a165c2d280750ce20214222822701d9001633882cf00ea00bc0318005069a005402a8045089202e202ac07d064e01ec33882cf00ea00bc03182af1fd20054002805508da09442f64055859e0dec12c8515022a2d1c02a805f02be2bcc1488871043e0cec64689e714de351c0b3407d80f619c41678075005e018c1a6812d1cfa0cec443833716e20a8c8ad846d010a132c3dd80450b4901ee2e8802f1fd201d4049808100f604b4001834f043a00943da8a1680f70c9c33882cf00ea00bc03182af000a403400a807b191a01f4343915b08da221c1278085024e149c22480a504ee00dc2cc813909162c0203ec251005d01ee193900d10e224c456c81d302e2068a031c2af224a2bb2017c015000a19c41a680b90d4e01d41a682cf050e084c0028671059a192460484431dfe03540178b4d028500be0028075059e0d341438c090ce219242218eff01aa018c0c486a7201a00bc6ce4063859e0d341438c09002a01d400286710c92110c77f80d51c961744353859700fa011403180330202044403d834f22e20b8c2278d9d030243ec86d84bb09be051406e84cb012103761a7838d0122087c5a3851500de0a440bb409199c6020404887a10f3a282a03dc12d10e246ac19340058ce20d3432487df00ea0b3c00291ef093a00ec076401ba01a03d2002d027090e01d400d833b0ce20d343ef82cf000a142489285bd22e1001601d8004803719c41a687df0262006c1579026803719c41a687df026221c403a82cf1812006c06a854b035616f4916401b859e0054338834d0fbe04b44388c0902623fa46c7864900ea0dec12c81a50a8e13cc00d8687152e037449881d901f2161c2d2859705da1354090903105fa01ec5828c3b162e2b4414e82c50df21aac6cb8bb080f7048403d41a5859e0054338834d0fbe04b44388c091b1e01d480681a30076456a0d1c7e722d6036a03ad00d06c601d2082c5cd0161022608287a7031a1c6c16d8119002a01740398089023637541a78a6b0482289c0128a5b19fe17244b44105820a084c05981a2820b04140d1c2db0112289c9148a5a820b04142c980b2820b0b6c0449239020a02cc1088a0e820b04143148a2714b6451c2e487ef0f2504161a582db2472185c5138a5b0c6e068c524848f13de04141278ce083471724713411b823625ec47c89d513b20c8c0a78ac9016d046e08c88f913b6005402e81a513a2276408d81a30b0e24f44ea89790f4e05bc6f28607202506964ec811b127a276c31a801500ba011c4e283c31cb5068e08d893d13b2276c31a801500e6250c4eb411b93b200544ed805d13aa046c29589d112f21e9c023803b138a48a44eb411b93b2276c61c87c50ba21b9c37b407b8236024a021c0fb002a19a43138017090e3fec5ae92191ff2053c1a785e9036a0ce406d8bcb101a061c2c483a513fe0fac2c985f1205a0c8c8b3804300f62be20d0c14f0011067e07180fba38e21a491085e10cca161c33480150c4e09a400b86911b0a37a432f82ad0c32270c38e8323066e0cbc6e292bb223219244b284ad087e35bc07d419d9c8e417c2cc419b831a1e9c3c990ed0c7204a20ccc4d300b9065e317861d0c66372450b84cd14b1063600a80170c6637244f04183848617dc3008e3e82ff060c00a805d13b2072c0c68a5b0f2e0e0438d8de5002e05fa0c6c18313b2005402e81cb114e1c6c4f141838c320964071417f9342402448d40e38cda189c1a48db30aea0d8c335867f0aa6062464e80e2810f021c1554019810e00620bbc0870f8d05b60438f9882d3021c75c4167810e38b20b2d09302ea02aa03ac0f500e9058e4d689b70492269a0aec7bd05d1054e532900513bd026e04d90e682a3256409581f0829b298c0958a46829704ac489412994e2292c095801514cd038e0c4801f028502ae07188df015622942e5801500e618dc3208707129d02ae0a58015119e04a4459834d0156082417587050eaa19c432484d50a461c3446940f3879a02b2055c12911660d340a58121002a19c432486a70b4a013c26f84d50f3211140798fe9160a02ac55c414b81c6237c46285c9002a01cc4678377118a233c1e788be81c704a4459817b025222cc33888ad004a36ec07180f2825300541bd804b865604840f2804b1771033631a826e811714640e2852f0acd021e06680870f4e022a044c03b0551021e3608087019a022400a88451ec601fa08cc015002d021e043808b0199023e17d910e811725e42a74087810e0532044c6c102a1021e3d3815d0112022c16a8047007603340598671010e03b44e340878ce240cc023803b011a021c546408d89e200a2043c2cf06920a1c02c80cd008e02cc3389033010e0cec27b833d030a061c1028931020a036c04283e90795022e3d380890ce240cc00a8de50d82149c0b389c90ce240cc3d687810f4e1e1c047808d00f216942a78445204e16642e885830b6e054a044c67120663794360814b0b0e02240b391110412))) (q (q (ReplayFast.packedGroup 6 0x244a68093041601444e08009129a18f40238f95186627ea028c009129a0464049820b143a033402389fa8077011c8384017805a005a01ac2e5241e1c1c8588836802f00ec00b8034808b06343d380730f2618ec0c1403f899a066201dd14910ae00d600e814e8063039c4da402d801203ea00ec005033d006e30f861d21a6208c4c3400d8126005447a800d1242246c8b280f0801b0054493891b01de011c48740098012164c013800f0cd236e4006808d16ba2f2c19c8ff8801b003c00a8db9001a149a007c0090b260844109801d001a00242cb821106962a140138005002a0c8c0a780030056003c02284e70f7606846408cb318f63e3408183ed18f9003e0048027000a053c006859704220d2c54283230006005401580712212003c109801b00b200b41bc81bd0052124200dc25904fa2e4c6398aeb18f600fc00d402d864606847c684cb0205006e6c6823707f60ff402b8fc911f9003e00680090b2e08441a58a85004e0014109800f018a030c063842100360de40a182770341006e00780bf0012164c10882131451003e00680090b2e08441a58a85004e164c1098005138e003c06480d7084228a40d0400f801a00244e3805909ce165c108834b150a009c0028213002a079c0078323029e0de40018143017600ac1388aeb18e608dc00d4027801a0024002803b0f7e302c91187d90bca271c061876a801b0034007c0090b260844109801c801b001400692210829003600682d7008e002467880050646000c1048015029e00945ba800f016e42c40ae89a0801f45940ae891a801b011c1a5800919e2001419180030b2e084c00a87b3082a053c015804b028a003400780271f1e43ec820802d05a2456c032402d89ce079c0b2402786961ecc06180d7032a035427380531af6321c5758c7b18fe31cc22e803f010d003e1a587b31ad6112413e80a310720192006c047006a00a482286270ce90026004897d0696003451f891100f2001400a800f029e0c8c012802722ca02dc8584027802a0014004800f00f2053c1a5800d147e244419180030056009400880510b32184c02985890c161844023802720d243ec6158c7905e226d44db85d302c500ae0368038804f34141f58c8b098643ec0dc8f8e801f005400280090696014400685990c26014c03c8589006a182c3088a3f12222d94023802d0892026402280a51042003c0188073069e0d2c8ae86a3098a060419d8283056e018c0128027005614a408586211ba6017c3e440638c661e9c02fc6c10321009e03980270056042c0c8809d0d8e37848ab402b831e1b0c36387510e3e0e0408d870d13bd009e49689270072246c5178920801f00342cc834b16ca002403c8589006a28fc4888449014a2084090813702d61b42006c009069601445b28079008e001400a859107ae0f644558b11004e014c00686ed12ae41040848a7f00560d04090814f06463e3c6828025001e05f406a8ee900e22dd457184c500ee08d44968039145e246a006c005002a017c195800c80bf00540028009069601445b283d907ae2c4402988ab0b22011c02f90fb02ea0c8c53c824f014e081a02fc015000a00241a5805116ca0f641eb8b1100a622ac6ce8341049e092c53c8323174205d2029c34b16b230fc54981e716a60db41a0405185a2481a013c66900120d2c31386911ad6009c5b280a3021d009e1a58b650d2219a441281230be23612004c34b001246c44888015002e0014059804b00a6166430990ef069e01443248527027a31348e5816b0c5605642628063008a162430884f500e62d943ed80250ebe2234410809f1782151c7b5850907ba416c19d85f5056e009c034810b0c42017c2e98c3c80d304bc02b8069147a16ac08b8bd280d3172453b89ed14ea286202bc90f0b9224aa013c05718c22b9c6378c7118ba31b411a802680af051c08580691879014e0048015069601442c8864905b601ea028c6450bde17cc14580511bfe02d2028c015000a002432186690bde17cc322828b1b3209047f4804500ae02cc025813d028a0bb401280510b3218443098c4d23963dac8778d8f069e0cec1b6875f0a0e3b24029844f168e145410f806f05222bcc0b64051801217cc322828b2362490c2c880511451015e02280b3004a3e3442f80570b32014477b405787ba02cc025813d0c2631348e5805702d63cfc3a9810d121e01a4495407ba062149a004c00506460022036c02500e208740e5897e801301ec004806d1e7a0114412407b9fd2473c6958d990be901b600a80b30012000c038807b079a01b43348551026901ee0018025043a262c4ca8475020d01b605980150aba01c4002809311ea23f428b8039125a0d4439784c7123500260598025000a096451f8599045a162419180030012011403d806d1f1a2b8c2658077041e2e92036ca3f045a16642c48005064600240228015016601ec00180710c220094036807d0bea32f4042821d1f7e262a042cfbf012501f632186690be6140457c852911ea23f423d892c80db28fc11685990b1200141918009008a02cc03d8003016a00945ba806d0cd217cc6cc8af9048224ac487892d0ba603f203dc5f120b603fa036c015001217d413f80b8801328fc05a85990b1208b40598005006a0022031c015147e02d441285f305a20adc2cc8611050a02cc002806300f6) (ReplayFast.packedGroup 6 0x2ce0009164801b000400640b1800205fa055c001015500e60008038814f00040a340a5800204ea038c00100e1009600080248147000458c40a180021f6a04fc001176d027600091088133000481640978002265204ac0011399024e0008a34812300044f6408d8002296a045c001136902260008a76810f00044bf408580022682041c00112590206000896080ff00044b7407d8002250203dc00112e901e6000897680ef00044084075800226b2039c00113e101be0008a4080db000453d406b800226da034c00114bd018e000893880c30004487405f800223a202dc00111f9011600088f4807f000448d40278002296c00b9109119500660028001004e006201dc0011255009e0008975004e3e546e3835d04822fac01d831f062643ec4958001002e442410580c1008e28f201dc001004e371c0c089750156025449580830d85009e0008a5b136a0b6400b9109004e40b48fe40278002296c4da8047005e423407840178002005c4f680e30002005c03a89ec802f046400080170033005453b4017800226d46e587050d8e2edc0e5800912ea26bc02b803b1479003e16d86168003000401380168003006400780010416018a00cc019002e05ec0074019802a00fc00b802d032e1ec439087af0eee109c00b85a9000201cc25491c512ba24f4404805d12c6044c30e87f91baa42f4876856906a60afc00c85ce807f02cc1048017005a220c0cb403581b200d200bc00f031a1e9c6f2800110da005c00a803f002e0014027818d0f4e1b0400a8dc7008e06042fe831f00fe04ac04a88a2807f19c400281570165005e02280150012005c01f812b12a500fe0a7818d0f4e1d3c023804f005e133438640178012053c0c687b10e421ebc3bb8017002a000402d8047009e00bc01f811b00ba072c7328f8312c5016e0048951008b053c00a805b01660824022405b802e053c00580470335002e00a8072800301a4004805f00d6000409588e68003013c6e487af0eee1e946ae87ad0e6e1e9c3a7842700be146426982f30116003c02382ed005e14ac4af90c3103e1fe423b82a106ae1c44389872702d21c3402d8001001601841ea840080d71c6402f4069802e017c095891c80cb0ca4017405f802a017a031c883031901661e7804e80af015c7ea8ff280af18fc13290e70d861b1c6de871f05d6025c1c340559a3634542728c5280832374410403584a603a200dc523005d003e0078009009e005401f8017136618b403f91c50f4e2b544cf88a71269003e0048035016a08240278015007e006c31687a71bca01fc007812b00b1003e00780351b6a00bc0278015007e006c316858701be010401a80b51be630340078db5005e013c00a803f003618b43d787770f4a35743d3875d00ba207c4af8f830ba20fb41fd87e110be39d473b840300922a640c584ec808300d405a8df3181a003c6da802f0412013c00a803f003618b43d787770f4a35743d3875d0e9e3794039805715e2174402e80410fc2217c2b28e750806012402a814500b2257c276852b0bae11dc7f08a6f022a128c10f4059802e01a201ac04f002a00fc00b801b0c5a1e9c3a78de5079a01640178af100c60194105803500d344444d14035809e005401f8587003618b41e680590f4e1d3c0178af100ba018c032820b02de181c01a406595aa24d2031c02f15e22b5447740598b1e003a02bc017005e2bc402e881f00ae248c105896280af005c578805d103e3492007c0b30b2e02cc00b800f1be630341db804f00ae39d402488ea80af02cc2c38017001e37cc6068015009e015c0ce84df0229015e77f804f002e02cc2c3800f1be630343e680a1076e016408a87bb00ae056c25d8e85150d01660598017001e37cc60683b7009e23ac59f80578166005c0078df3181a0edc56b804e80ab013c19384df126500be00a802e80a7071c1df80bd248900be02c802f13ba014c4ef402f805e017c532402f80aa36fc02b802d0b0e04a43b889a70c560b6c30b8483009e29240e58879005e03bc24987570e9e1c8436487070ee624841c0838721ce0bac2b380e5041a399415d83550a5a360202bc0551b7e01648388a6d0012259c2e5917502a50156031807300aa00b409486350b0e04ac02b80092242312c27f405780b2066c02b8c4a80ab00b409485a9084e013c26983071f9a1ebc3d887770e42072c0958dd50ff215a4433835308ee00642e78e6500a9018e004814d00b2053c0c687a70256229c4ac405f80fe013a02cc06b00b200546df8a65000a259c4d38a49003a04a4311804f005e269c16c89211b961e2c10587030e0a39543c08755092600945ba8603047a0fc42d34059800a013c00a803f00b20b6490781510416015448f4059a38a266202bc34b116a09441b3836d06d63d82029c12b0235014663b80ce809f013c028818d0f4e3794029886d012501460288053809e005400489490256251a028c04f0102187c2e18092809f014c02b8dc703020d740288a0b0bfa0c7c02780151422072427585290a56132450e4057802a00244a689c11422072c731809280a7262c0288a0b002a2844004894d05b2014c07d8a1d0c4614ac04990130dfa35743ad864f140a174434090e280a725340288a0b002a2844286863d1432172c058809280a300244a6863d00a2262c16c804713f617348fe8a0480a3)) (q (ReplayFast.packedGroup 6 0x4c04b8e870036121485890f7003d004e001806b0c6a018c2688dbd003d003e005800d001e01d40438063000601ac31a8030801f0034001800b1b961c146f286c70e3600740108013002e01cc036800f0062026c7af8035013a01bc0c080890119005e00180211b96379438d801d0dfa35746de800b0c6a188c85284d10b96006400b802301e2003c4df402180d218d4016401d80f201f4068807e8027372c6de8003002601cc31a80eb012a006c4df80f08027372c38286c71b7a000c005800f0036006404d802709a1003e001800b0c7200c40368701005600f2006c62b05b6003c1a4817b1b8e3e54065835d011e0c7409f814123be00d400682030039003e16d862b0016000c00a80a1009604f4014801305d61c0c38287810d8e1d543bb802d001e009401780170b96161403c807d00fe12a45ca86210ba6008483b867d0b4500be05a80f30001003e00a8003014200b4005801305d61c143aa87031caa164c0078483092a124c25489bf013e08fc059402d8016020408d803100b9004e003800b0c560b6c00180a1002a012c09e8029005a0f341de802f236a120c01a84950eae1b2401984a9002500ce0058032805f0f34003800b0c560b6c00180a1002a012c09e8029098a125c3ab86c9005e003c01a80130067082c13380390325004e03c807f002628ba017c0d30b0e05ac00b80990b960f6403b807d00fe1f8c020402d8412009409e80150006166456580b501a6313400b817102d605cc2e5807900be01fc2e98013178e3af408b40298f72373449b87550c0e08240038493092a13141e680a90b3a166200fc01f05d5009e31a806c8047019404485291215007e031820b00890076338839b1f2a05ec016814904ad004687c85ff20e9003602182c0800f0204105803e800300d40128587002a000c00780090022007c0118c0d0002221c00d8957015e00340518006801b161c00f89571592007405a82090092002c0068027012e0874554804f17bd009e02c8069010a020431a8104801b003410e8bdc803b0f342cb801d04160204254878b05b2018a00ec00d043a2f22006c00b216241dc04240019592009400685a900060c8c01d80b700c6000401940118b0e00d40078ac92442000c0048025003a030c01780111f1a022402b8027001a32cc0148047006e0ed41048323016e018c019c09700d6033404340299f1e0d1c0268323072a00ec57240278692221c02a8ef1071d004601a800910be3bfc0198b7b003600446d68f530169004691080030b0e00d4007800910be3bfc0198b7b003602bc12a85f10bde174400e8ac9001600940088015006e00a473a8735016a01441a7833b004e017c03080830b9a2dda013c02702660e3457c40279946025c03a8027151101461ce83a2805300d42c3800f004a00a400640338c8e0cd404640298b0e00d40078eff04aa002401483b9042a02d2014cac90012049c2cb8735005100be00e8587006a003c56492210012009400a860f05c20b8c588821500ae019c39a8b0b10be493c6999167066617bc2f88389001a00a6191803b179d00769108587006a002400e860f05c20b8c588821500ae2c2c42f921b0116086a00ec033244200bc00e802900b6036a019c5e300f6217a017c587006a003c5649221001200cc052802f00b60142017c0351cea0d14067864700a600ba052c035244202d41da8d671672094c06d805b0117014c04540339aee161c01a800f001a2b240048025006630347a9832300762be47858ae4801f18ac007404f87e2013a04fc3fd009d024e263804e81231384293402f8a0600ba046c507005d022e284802e8113105c017407b883200ba02dc185005d015e20d802e80ab13dc01740538a9600ba023c187005d010e290802e806b121c017402d82f60382014c3490239008628c90e6803b031401a4005800a026200cc0930016025405380570c6a000c0374013839601f2001c003008e0074004802d02c2189c24d8042800704640098371003a002433480030cba006401681610112382c07b8017009e014c6528df31736270c26540198026000c32e8025003a046433480890b2e0ac42a8805315c9000e009801d0232000c04485910b2e0ac4313896500a62f3a001c6691dc204642f080290006004c1b9802f003a00248e7808900a632bc68e80548007178400986590bce00544b5802502320dcc1a7802f0c7200740048669239e0224052804f00b6000c08783cf0056008404c801880432c345aa89a8802719a4628808904d2189c00981190cd200bc010861505ae01ec00a8009003a0464029804f00b6000c03884c702b900863348661175a44ec00483470c2e3da412b8499095a122c0108125003a005456581790095004e00e81190cd213ec0db818900260b8c044862700f6185c0298593179d022600e8119064501ee341823080b702c4040405380120094191803b001b003402d403b841602dc031402788ea013a00cc0a7077e025200bc08d005e005c00480470131005e00b809d013e190438380191b96022a00cc03b00f6005c04e8019013e0244046802f004e014c40e80aa804f00ec03d8017013a006404f864101220d2c013820904d6022201dc027041600ea046c00900f600640488015011202342878017013a00c60e5805680030004018402b800200aa025c0010095) (q (ReplayFast.packedGroup 2 0x4c00b8ce70c6a01e404189e10416004200bc08100d2047c01f4007801e0d24743801b001a004c3388003002e01a402e86230a56001c01f802505d6087438186fd1caa357411d8a010c9d005e00783491d0e006c00680131b961c0c3828e550eaa02b438684a9012602cc04f820b00e208f2009c00b010a) (ReplayFast.packedGroup 0 0x48015000e003c0018005110e024400040038016000c006800f0692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h84 h90 h93 h104 h106 h107 h114 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4182 u84 84) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5667 u100 100) u106 106) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),(R (R Z7133 u10 10) u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u57 Z2944 57)⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4667 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1119,(R (R Z5868 u115 115) u124 124),Z1119,Z1119⟩,⟨(R Z2056 u56 56),(R (R Z7448 u28 28) u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3333⟩,⟨⟨Z387,(R (R Z5127 u84 84) u100 100),Z387,Z387⟩,⟨Z1373,Z6807,Z1373,Z1373⟩,⟨(R Z2342 u125 125),(R Z7713 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩,⟨⟨Z599,(R Z5443 u100 100),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6926,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2506 u104 104),Z3789⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4351 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z5710 u106 106),Z935,Z935⟩,⟨Z1921,(R Z7162 u10 10),Z1921,Z1921⟩,(R u57 Z3029 57)⟩,⟨⟨Z286,(R Z4772 u100 100),Z286,Z286⟩,⟨(R u7 Z1149 7),(R Z6731 u10 10),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2221 107),Z7494,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3385⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z5170 u84 84) u124 124),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6839 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R (R Z7749 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3619⟩,⟨⟨(R u7 Z719 7),(R (R Z5471 u106 106) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,(R (R Z7048 u10 10) u104 104),Z1653,Z1653⟩,Z2633,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4469 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5752 u124 124),Z1023,Z1023⟩,⟨Z1957,(R Z7278 u104 104),Z1957,Z1957⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4848 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,Z6750,Z1203,Z1203⟩,⟨(R u107 Z2240 107),(R Z7552 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3452⟩,⟨⟨(R u107 Z538 107),(R Z5245 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6860,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u107 Z2434 107),Z7800,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3677⟩,⟨⟨Z758,(R (R Z5596 u100 100) u124 124),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z7077 u10 10) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u118 118) u125 125),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4545 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5818 u115 115),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z7411,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z336 7),(R Z4903 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6778,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,(R Z7607 u104 104),Z2295,Z2295⟩,Z3506⟩,⟨⟨Z583,(R (R Z5275 u106 106) u124 124),Z583,Z583⟩,⟨(R u93 Z1582 93),(R Z6887 u10 10),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2469,Z3738⟩,⟨⟨(R Z805 u78 78),Z5631,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1787 u43 43),(R (R Z7102 u10 10) u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 Z2853 120),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4213 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5683 u100 100),Z864,Z864⟩,⟨Z1894,(R Z7145 u10 10),Z1894,Z1894⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4703 u115 115) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),(R Z6063 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7454,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3351⟩,⟨⟨(R u65 Z415 65),(R (R Z5137 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z6812,Z1377,Z1377⟩,⟨(R Z2347 u125 125),Z7729,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R Z647 u78 78),(R Z5450 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1633,Z6965,Z1633,Z1633⟩,(R u121 (R u114 Z2541 114) 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4421 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5716 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,(R Z7167 u10 10),Z1925,Z1925⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z295 u78 78),(R Z4803 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R Z6735 u10 10),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2225 107),Z7515,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3422⟩,⟨⟨Z493,(R (R (R Z5185 u84 84) u115 115) u124 124),Z493,Z493⟩,⟨(R (R Z1445 u84 84) u124 124),(R (R Z6843 u28 28) u104 104),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨Z2401,(R (R Z7754 u28 28) u104 104),Z2401,Z2401⟩,Z3641⟩,⟨⟨(R u7 Z725 7),(R Z5489 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,(R (R Z7058 u10 10) u28 28),Z1657,Z1657⟩,Z2719,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4485 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),(R (R Z5766 u106 106) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7289,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z324 71),(R Z4861 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z6756,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2254,Z7581,Z2254,Z2254⟩,Z3458⟩,⟨⟨Z553,(R Z5251 u100 100),Z553,Z553⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6869 u104 104),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u107 Z2439 107),Z7820,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3694⟩,⟨⟨(R u14 Z771 14),(R Z5603 u115 115),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1704 65),(R Z7082 u10 10),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2780 62),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4562 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5830 u115 115) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z7418 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5071 u84 84) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z6782,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2316,(R Z7618 u104 104),Z2316,Z2316⟩,Z3521⟩,⟨⟨Z587,Z5291,Z587,Z587⟩,⟨Z1589,(R (R Z6891 u10 10) u28 28),Z1589,Z1589⟩,(R Z2480 u64 64),Z3753⟩,⟨⟨Z809,(R (R Z5645 u115 115) u124 124),Z809,Z809⟩,⟨(R u107 Z1802 107),(R (R Z7108 u10 10) u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u120 Z2860 120),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4248 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z897 114),(R (R Z5691 u100 100) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1900,(R Z7152 u10 10),Z1900,Z1900⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4716 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6411 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u58 58),Z7470,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3357⟩,⟨⟨(R u65 Z424 65),(R Z5147 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z6817,Z1387,Z1387⟩,⟨(R u62 Z2356 62),(R (R Z7736 u28 28) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3609⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z5457,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨Z1640,(R Z6995 u28 28),Z1640,Z1640⟩,(R u116 (R u114 Z2589 114) 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4431 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u115 115),(R Z5733 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1937,(R Z7250 u28 28),Z1937,Z1937⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z4828 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z6740 u10 10),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),(R Z7524 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3430⟩,⟨⟨(R Z515 u43 43),(R Z5210 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1476 93),Z6849,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2417,(R Z7765 u28 28),Z2417,Z2417⟩,Z3647⟩,⟨⟨(R u71 Z740 71),(R (R Z5501 u115 115) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z7064 u10 10),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2741,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4498 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1058 93),(R (R Z5772 u106 106) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1981 7),Z7337,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4867 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z6760,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2258,(R Z7590 u28 28),Z2258,Z2258⟩,Z3475⟩,⟨⟨Z573,(R Z5258 u106 106),Z573,Z573⟩,⟨Z1560,(R Z6874 u104 104),Z1560,Z1560⟩,⟨(R u107 Z2444 107),Z7827,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3710⟩,⟨⟨Z783,(R Z5609 u106 106),Z783,Z783⟩,⟨Z1734,(R Z7088 u10 10),Z1734,Z1734⟩,Z2825,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z4582 u106 106) u124 124),Z161,Z161⟩,⟨Z1103,(R Z5837 u124 124),Z1103,Z1103⟩,⟨(R Z2024 u104 104),(R Z7429 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z344 7),(R Z5095 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6786,Z1358,Z1358⟩,⟨Z2323,Z7669,Z2323,Z2323⟩,Z3531⟩,⟨⟨Z591,Z5297,Z591,Z591⟩,⟨(R u93 Z1594 93),(R Z6895 u10 10),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2487,Z3758⟩,⟨⟨(R u1 Z817 1),(R Z5652 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z7121 u10 10),Z1822,Z1822⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4144 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4330 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5703 u100 100) u124 124),Z922,Z922⟩,⟨Z1911,(R Z7157 u10 10),Z1911,Z1911⟩,Z3018⟩,⟨⟨Z247,(R Z4755 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),Z6724,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2216 107),(R Z7480 u104 104),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R (R Z5153 u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z6832,Z1391,Z1391⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7744 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R Z5465 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z7042 u10 10),Z1649,Z1649⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3825⟩⟩,⟨⟨⟨Z35,(R Z4451 u115 115),Z35,Z35⟩,⟨Z982,(R (R Z5745 u115 115) u124 124),Z982,Z982⟩,⟨Z1945,(R Z7267 u104 104),Z1945,Z1945⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z4839 u100 100) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1183,(R Z6744 u10 10),Z1183,Z1183⟩,⟨(R u107 Z2236 107),(R Z7530 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3445⟩,⟨⟨(R u107 Z523 107),(R Z5220 u124 124),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1485 93),Z6856,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2428 107),(R Z7787 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3661⟩,⟨⟨(R u71 Z748 71),(R Z5587 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R (R Z7072 u10 10) u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2757,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4512 u100 100),Z88,Z88⟩,⟨Z1076,(R (R Z5782 u106 106) u115 115),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z7379,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3255⟩,⟨⟨(R u71 Z332 71),Z4888,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6766,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2262,(R Z7594 u28 28),Z2262,Z2262⟩,Z3500⟩,⟨⟨Z579,(R Z5269 u106 106),Z579,Z579⟩,⟨(R Z1577 u29 29),Z6882,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2455,Z3729⟩,⟨⟨Z801,(R (R Z5615 u106 106) u124 124),Z801,Z801⟩,⟨(R u114 Z1757 114),(R Z7096 u10 10),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R Z2848 u56 56),Z3947⟩⟩,⟨⟨⟨Z166,(R Z4641 u124 124),Z166,Z166⟩,⟨Z1110,Z5849,Z1110,Z1110⟩,⟨Z2052,(R Z7444 u28 28),Z2052,Z2052⟩,Z3321⟩,⟨⟨(R u71 Z365 71),(R (R Z5117 u84 84) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1368,(R Z6796 u28 28),Z1368,Z1368⟩,⟨Z2332,Z7705,Z2332,Z2332⟩,Z3547⟩,⟨⟨Z595,Z5432,Z595,Z595⟩,⟨Z1604,(R Z6900 u10 10),Z1604,Z1604⟩,(R Z2502 u104 104),Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5659 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R (R Z7129 u10 10) u28 28),Z1829,Z1829⟩,(R u57 Z2939 57),(R (R Z4170 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4184 u84 84) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5668 u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z7134 u10 10) u28 28),Z1871,Z1871⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4694 u115 115),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1124 u118 118),(R Z5871 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,(R Z7449 u28 28),Z2083,Z2083⟩,Z3337⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R Z6808 u28 28),Z1374,Z1374⟩,⟨(R Z2344 u125 125),(R Z7718 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568⟩,⟨⟨(R Z625 u29 29),(R (R Z5444 u100 100) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6931,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2507,Z3792⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4352 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R (R Z5712 u106 106) u115 115),Z938,Z938⟩,⟨Z1922,(R (R Z7163 u10 10) u104 104),Z1922,Z1922⟩,(R u57 Z3031 57)⟩,⟨⟨Z289,(R Z4774 u106 106),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z6732 u10 10),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),Z7497,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3386⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5171 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6840 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2382 126),(R Z7750 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5472 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,(R Z7049 u10 10),Z1654,Z1654⟩,(R Z2634 u52 52),Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4474 u100 100) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R Z5761 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1959,Z7280,Z1959,Z1959⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z320 71),(R Z4849 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),Z6751,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2241 107),(R Z7557 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3454⟩,⟨⟨Z540,Z5246,Z540,Z540⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6864 u104 104),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2435,(R Z7808 u104 104),Z2435,Z2435⟩,Z3689⟩,⟨⟨(R u14 Z761 14),(R Z5597 u100 100),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1700 65),(R Z7078 u10 10),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2769 u118 118) u125 125),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4547 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,Z5819,Z1089,Z1089⟩,⟨(R u7 Z1997 7),Z7412,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z337 7),(R Z5058 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6779,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2304,Z7608,Z2304,Z2304⟩,Z3512⟩,⟨⟨Z584,(R Z5276 u106 106),Z584,Z584⟩,⟨(R u93 Z1583 93),(R Z6888 u10 10),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2472,Z3739⟩,⟨⟨(R Z806 u78 78),Z5634,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1788,(R Z7103 u10 10),Z1788,Z1788⟩,(R u120 Z2854 120),(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4234 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z875 26),(R (R Z5685 u100 100) u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1897,(R Z7146 u10 10),Z1897,Z1897⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4704 u115 115) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z6131 u10 10) u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7461,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3352⟩,⟨⟨(R u65 Z418 65),(R (R Z5138 u84 84) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z6813 u104 104),Z1379,Z1379⟩,⟨Z2348,(R Z7733 u28 28),Z2348,Z2348⟩,Z3574⟩,⟨⟨(R u14 Z654 14),(R (R Z5452 u100 100) u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1637,Z6976,Z1637,Z1637⟩,(R u121 (R u114 Z2542 114) 121),Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4422 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z5728,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1928,(R Z7192 u28 28),Z1928,Z1928⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z296,Z4809,Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z6737 u10 10),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z7518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3425⟩,⟨⟨Z496,(R (R Z5188 u84 84) u124 124),Z496,Z496⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z6844 u28 28),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨Z2404,(R (R Z7759 u28 28) u104 104),Z2404,Z2404⟩,Z3642⟩,⟨⟨(R u71 Z733 71),Z5490,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,(R Z7060 u10 10),Z1658,Z1658⟩,Z2729,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4486 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),(R Z5767 u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7300,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3211⟩,⟨⟨(R u71 Z325 71),(R (R Z4863 u106 106) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),Z6757,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2255,Z7584,Z2255,Z2255⟩,Z3469⟩,⟨⟨Z555,(R Z5254 u100 100),Z555,Z555⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6870,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u107 Z2440 107),Z7822,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3696⟩,⟨⟨(R u14 Z774 14),Z5604,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1706,(R Z7083 u10 10),Z1706,Z1706⟩,(R u62 Z2781 62),Z3883⟩⟩,⟨⟨⟨Z141,(R (R Z4570 u106 106) u115 115),Z141,Z141⟩,⟨(R Z1098 u30 30),(R Z5831 u115 115),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z7419,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z341 7),(R Z5072 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z6783 u28 28),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2318,(R Z7623 u104 104),Z2318,Z2318⟩,Z3524⟩,⟨⟨Z588,(R Z5293 u115 115),Z588,Z588⟩,⟨(R u93 Z1590 93),(R Z6892 u10 10),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2481,Z3754⟩,⟨⟨(R Z810 u78 78),(R Z5646 u115 115),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7111 u10 10),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z2865,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z909 114),(R Z5692 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1902,(R (R Z7153 u10 10) u104 104),Z1902,Z1902⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4730 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z6713 u10 10),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u10 10) u58 58),Z7471,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,Z3359⟩,⟨⟨(R u65 Z427 65),(R (R Z5149 u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z6826,Z1388,Z1388⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7741 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3610⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R Z5459 u115 115),(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨Z1643,(R (R Z6996 u28 28) u104 104),Z1643,Z1643⟩,(R u116 (R u114 Z2590 114) 116),Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4439,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5734,Z971,Z971⟩,⟨Z1939,(R (R Z7252 u28 28) u104 104),Z1939,Z1939⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4836 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z6741 u10 10),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),(R Z7525 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3437⟩,⟨⟨(R Z518 u43 43),Z5211,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1478 93),(R Z6851 u104 104),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2423 u43 43),Z7772,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩,⟨⟨(R u71 Z742 71),(R Z5502 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z7067 u10 10),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2743,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4506 u100 100) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1064 93),(R Z5773 u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),(R Z7354 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4881 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1228 120),Z6761,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2259,(R Z7591 u28 28),Z2259,Z2259⟩,Z3489⟩,⟨⟨Z574,Z5261,Z574,Z574⟩,⟨Z1562,(R Z6875 u104 104),Z1562,Z1562⟩,⟨(R u107 Z2446 107),(R Z7834 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3712⟩,⟨⟨Z790,(R Z5610 u106 106),Z790,Z790⟩,⟨(R Z1735 u50 50),(R Z7089 u10 10),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2836,Z3931⟩⟩,⟨⟨⟨Z162,(R (R Z4583 u106 106) u124 124),Z162,Z162⟩,⟨Z1104,(R (R Z5845 u115 115) u124 124),Z1104,Z1104⟩,⟨Z2035,(R Z7434 u28 28),Z2035,Z2035⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z361 71),(R Z5098 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1359,(R Z6788 u104 104),Z1359,Z1359⟩,⟨Z2325,(R Z7688 u28 28),Z2325,Z2325⟩,Z3534⟩,⟨⟨Z592,(R (R Z5305 u115 115) u124 124),Z592,Z592⟩,⟨(R u93 Z1595 93),(R (R Z6896 u10 10) u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2493,Z3759⟩,⟨⟨(R u1 Z823 1),(R (R Z5653 u100 100) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R (R Z7123 u10 10) u104 104),Z1823,Z1823⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4331 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5704 u100 100),Z924,Z924⟩,⟨Z1914,(R (R Z7158 u10 10) u104 104),Z1914,Z1914⟩,(R u57 Z3019 57)⟩,⟨⟨(R u14 Z267 14),(R (R Z4758 u84 84) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1145 7),Z6725,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2217 107),Z7485,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3380⟩,⟨⟨Z436,(R (R (R Z5155 u84 84) u106 106) u124 124),Z436,Z436⟩,⟨Z1392,(R Z6834 u104 104),Z1392,Z1392⟩,⟨(R u62 Z2365 62),(R Z7745 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3615⟩,⟨⟨(R u7 Z713 7),(R Z5466 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,(R (R Z7043 u10 10) u28 28),Z1650,Z1650⟩,Z2626,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5746 u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1948,Z7268,Z1948,Z1948⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z316 7),(R Z4842 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R Z6745 u10 10),Z1187,Z1187⟩,⟨(R u107 Z2237 107),Z7542,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3446⟩,⟨⟨(R u107 Z526 107),Z5221,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u93 Z1487 93),Z6857,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2430,Z7793,Z2430,Z2430⟩,Z3663⟩,⟨⟨(R u71 Z749 71),(R (R Z5588 u100 100) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z7074 u10 10),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2758,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4516 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5784 u106 106) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z7398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3256⟩,⟨⟨(R u71 Z333 71),(R (R Z4896 u115 115) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6769 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2267 u43 43),(R Z7596 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3501⟩,⟨⟨Z580,(R Z5270 u106 106),Z580,Z580⟩,⟨(R Z1579 u29 29),(R Z6884 u10 10),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2459,Z3733⟩,⟨⟨Z802,(R Z5616 u106 106),Z802,Z802⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z7097 u10 10) u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R Z2849 u56 56),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z178,(R Z4643 u124 124),Z178,Z178⟩,⟨Z1113,(R Z5852 u124 124),Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R Z7445 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3322⟩,⟨⟨(R u71 Z366 71),(R Z5120 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z6799,Z1369,Z1369⟩,⟨Z2334,Z7706,Z2334,Z2334⟩,Z3550⟩,⟨⟨Z596,(R Z5433 u106 106),Z596,Z596⟩,⟨Z1606,Z6919,Z1606,Z1606⟩,Z2503,Z3764⟩,⟨⟨(R u65 Z847 65),(R (R Z5661 u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R (R Z7130 u10 10) u28 28),Z1831,Z1831⟩,(R u57 Z2940 57),(R (R Z4171 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4206 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R Z7136 u10 10) u28 28),Z1879,Z1879⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4695 u115 115),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1125 u118 118),(R Z6031 u10 10),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),(R Z7450 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339⟩,⟨⟨(R u1 Z401 1),(R (R Z5131 u84 84) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1375,Z6810,Z1375,Z1375⟩,⟨(R Z2345 u125 125),(R Z7723 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3569⟩,⟨⟨(R u93 Z641 93),(R Z5447 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6953,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2518 57),Z3801⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4362 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z5713 u106 106),Z940,Z940⟩,⟨Z1923,(R (R Z7164 u10 10) u104 104),Z1923,Z1923⟩,(R u57 Z3033 57)⟩,⟨⟨Z292,(R Z4782 u124 124),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z6733 u10 10),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2223 107),(R Z7502 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3388⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5173 u84 84) u115 115),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z6841 u28 28),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R u126 Z2388 126),(R Z7751 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R Z5483 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1655,(R Z7050 u10 10),Z1655,Z1655⟩,(R Z2635 u52 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4475 u100 100) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5763 u106 106) u115 115),Z1046,Z1046⟩,⟨Z1968,(R Z7283 u104 104),Z1968,Z1968⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z321 71),(R Z4857 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),Z6753,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,(R Z7568 u28 28),Z2242,Z2242⟩,Z3455⟩,⟨⟨Z546,(R Z5247 u100 100),Z546,Z546⟩,⟨(R (R u93 Z1498 93) u125 125),Z6865,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2437,(R Z7809 u104 104),Z2437,Z2437⟩,Z3690⟩,⟨⟨(R u14 Z762 14),(R Z5598 u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1701 65),(R Z7079 u10 10),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2770 u118 118) u125 125),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,(R Z5821 u124 124),Z1092,Z1092⟩,⟨(R u71 Z2016 71),(R Z7413 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z5062 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6780,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z7613 u104 104),Z2310,Z2310⟩,Z3517⟩,⟨⟨Z585,Z5285,Z585,Z585⟩,⟨Z1586,(R Z6889 u10 10),Z1586,Z1586⟩,(R Z2475 u64 64),Z3741⟩,⟨⟨(R Z807 u78 78),(R Z5636 u124 124),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1790 u43 43),(R Z7104 u10 10),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 Z2855 120),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4235 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z878 26),(R (R Z5688 u100 100) u115 115),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1898,(R (R Z7147 u10 10) u104 104),Z1898,Z1898⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4707 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z6151 u10 10) u104 104),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z7463 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R u65 Z421 65),(R Z5140 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z6814,Z1384,Z1384⟩,⟨(R u62 Z2351 62),(R Z7734 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3579⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R Z5453 u100 100),(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨Z1638,(R Z6993 u28 28),Z1638,Z1638⟩,(R u121 Z2550 121),Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4424 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5730 u124 124),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1931,Z7199,Z1931,Z1931⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z297 u78 78),(R Z4811 u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z6738 u10 10) u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),(R Z7522 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3427⟩,⟨⟨Z499,(R (R Z5192 u84 84) u124 124),Z499,Z499⟩,⟨(R u93 Z1474 93),(R Z6845 u28 28),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2409,(R (R Z7760 u28 28) u104 104),Z2409,Z2409⟩,Z3644⟩,⟨⟨(R u71 Z736 71),(R Z5492 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z7061 u10 10),Z1659,Z1659⟩,Z2735,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4494 u100 100) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R (R Z5769 u106 106) u115 115),Z1053,Z1053⟩,⟨(R (R Z1976 u104 104) u118 118),Z7304,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3231⟩,⟨⟨(R u71 Z326 71),(R Z4864 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z6758,Z1222,Z1222⟩,⟨Z2256,(R Z7588 u28 28),Z2256,Z2256⟩,Z3471⟩,⟨⟨Z564,(R (R Z5256 u100 100) u124 124),Z564,Z564⟩,⟨(R u126 Z1541 126),Z6871,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,(R Z7823 u104 104),Z2441,Z2441⟩,Z3707⟩,⟨⟨Z777,(R Z5606 u124 124),Z777,Z777⟩,⟨Z1712,(R Z7084 u10 10),Z1712,Z1712⟩,(R u62 Z2792 62),Z3884⟩⟩,⟨⟨⟨Z153,(R (R Z4571 u106 106) u115 115),Z153,Z153⟩,⟨(R Z1101 u30 30),(R Z5833 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z7426,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z342 7),(R Z5089 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6784,Z1341,Z1341⟩,⟨Z2319,(R Z7624 u104 104),Z2319,Z2319⟩,Z3525⟩,⟨⟨Z589,Z5294,Z589,Z589⟩,⟨(R u93 Z1591 93),(R Z6893 u10 10),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2484,Z3756⟩,⟨⟨Z811,(R Z5648 u124 124),Z811,Z811⟩,⟨Z1819,(R Z7112 u10 10),Z1819,Z1819⟩,(R Z2877 u115 115),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4322 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,(R Z7154 u10 10),Z1903,Z1903⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4731 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6721 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u10 10) u58 58),(R Z7474 u104 104),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,Z3372⟩,⟨⟨(R u65 Z428 65),(R (R Z5150 u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z6829 u28 28),Z1389,Z1389⟩,⟨(R u62 Z2360 62),(R Z7742 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3611⟩,⟨⟨Z705,(R Z5462 u124 124),Z705,Z705⟩,⟨Z1644,(R Z6998 u28 28),Z1644,Z1644⟩,(R u114 Z2596 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5736 u124 124),Z973,Z973⟩,⟨Z1940,(R Z7256 u28 28),Z1940,Z1940⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z312 7),Z4837,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1175 71),(R Z6742 u10 10),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2234 107),(R (R Z7526 u28 28) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3439⟩,⟨⟨(R Z519 u43 43),(R Z5212 u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1481 93),Z6852,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2426 u43 43),(R Z7777 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R Z5504 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z7069 u10 10),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2744,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4508 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),(R (R Z5779 u106 106) u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),(R Z7355 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4884 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z6763,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2260,(R (R Z7592 u28 28) u104 104),Z2260,Z2260⟩,Z3495⟩,⟨⟨Z577,(R Z5266 u124 124),Z577,Z577⟩,⟨Z1563,Z6878,Z1563,Z1563⟩,Z2451,Z3713⟩,⟨⟨Z791,(R (R Z5612 u106 106) u115 115),Z791,Z791⟩,⟨(R Z1737 u50 50),(R (R Z7090 u10 10) u104 104),(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2838,(R Z3935 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4586 u106 106),Z163,Z163⟩,⟨Z1107,(R Z5846 u115 115),Z1107,Z1107⟩,⟨Z2041,(R Z7439 u104 104),Z2041,Z2041⟩,Z3318⟩,⟨⟨(R u71 Z362 71),(R (R Z5100 u84 84) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z6789,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2326,(R Z7691 u28 28),Z2326,Z2326⟩,Z3545⟩,⟨⟨Z593,(R Z5308 u124 124),Z593,Z593⟩,⟨Z1597,(R Z6897 u10 10),Z1597,Z1597⟩,Z2499,Z3760⟩,⟨⟨(R u65 Z840 65),(R Z5655 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z7124 u10 10),Z1825,Z1825⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z4151 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4332 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5707 u100 100) u124 124),Z926,Z926⟩,⟨Z1919,(R Z7159 u10 10),Z1919,Z1919⟩,(R u57 Z3020 57)⟩,⟨⟨Z270,(R Z4761 u84 84),Z270,Z270⟩,⟨(R u7 Z1146 7),(R Z6726 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2219 107),Z7487,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3382⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5156 u84 84) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,Z6835,Z1393,Z1393⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7747 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3616⟩,⟨⟨(R u7 Z714 7),(R (R Z5468 u106 106) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,(R Z7046 u10 10),Z1651,Z1651⟩,Z2629,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4462 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5748 u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1949,(R Z7273 u104 104),Z1949,Z1949⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z317 7),(R Z4845 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z6747 u10 10),Z1193,Z1193⟩,⟨(R u107 Z2238 107),(R Z7547 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3449⟩,⟨⟨(R u107 Z529 107),(R Z5237 u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u93 Z1490 93),(R Z6858 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2432 107),(R Z7798 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3670⟩,⟨⟨(R u71 Z751 71),(R Z5590 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z7075 u10 10),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5785 u106 106),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z7399,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257⟩,⟨⟨Z334,(R Z4897 u115 115),Z334,Z334⟩,⟨(R u121 Z1276 121),Z6775,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2275 107),Z7605,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3503⟩,⟨⟨Z581,(R (R Z5272 u106 106) u115 115),Z581,Z581⟩,⟨(R u93 Z1580 93),(R Z6885 u10 10),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2461,Z3735⟩,⟨⟨Z803,Z5625,Z803,Z803⟩,⟨Z1765,(R Z7099 u10 10),Z1765,Z1765⟩,(R Z2850 u56 56),(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4644 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,(R (R Z5864 u115 115) u124 124),Z1114,Z1114⟩,⟨(R Z2054 u56 56),(R Z7446 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R (R Z5125 u84 84) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R Z6801 u104 104),Z1370,Z1370⟩,⟨Z2336,(R Z7707 u104 104),Z2336,Z2336⟩,Z3563⟩,⟨⟨Z597,Z5439,Z597,Z597⟩,⟨Z1614,Z6920,Z1614,Z1614⟩,(R Z2504 u104 104),Z3786⟩,⟨⟨(R u65 Z849 65),(R Z5662 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R (R Z7131 u10 10) u28 28),Z1833,Z1833⟩,(R u57 Z2941 57),(R (R Z4172 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4208 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5671 u100 100) u106 106),Z859,Z859⟩,⟨Z1893,(R Z7138 u10 10),Z1893,Z1893⟩,(R u57 Z2947 57)⟩,⟨⟨Z194,(R (R Z4702 u115 115) u124 124),Z194,Z194⟩,⟨(R Z1126 u118 118),Z6047,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7452 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3341⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,Z6811,Z1376,Z1376⟩,⟨(R Z2346 u125 125),(R Z7724 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨(R u93 Z644 93),(R (R Z5449 u100 100) u115 115),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6961 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 (R u114 Z2538 114) 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4364 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5715 u106 106) u124 124),Z943,Z943⟩,⟨Z1924,(R (R Z7166 u10 10) u104 104),Z1924,Z1924⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z294 u78 78),(R Z4801 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R Z6734 u10 10),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2224 107),(R Z7512 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3390⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z5176 u84 84) u124 124),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z6842 u28 28),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7753 u28 28),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3635⟩,⟨⟨(R u7 Z723 7),(R Z5486 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,(R Z7055 u10 10),Z1656,Z1656⟩,(R Z2637 u52 52),Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4482 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u29 29),(R Z5764 u106 106),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7284 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z322 71),(R Z4860 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z6754 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,(R Z7578 u28 28),Z2253,Z2253⟩,Z3456⟩,⟨⟨Z551,(R (R Z5248 u100 100) u106 106),Z551,Z551⟩,⟨(R (R u93 Z1499 93) u125 125),Z6866,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2438 107),(R Z7818 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3691⟩,⟨⟨(R u14 Z770 14),Z5601,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1703 65),(R Z7081 u10 10),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2771 u125 125),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4557 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,Z5822,Z1095,Z1095⟩,⟨(R u71 Z2018 71),Z7417,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z339 7),(R (R Z5063 u84 84) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z6781,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2313,Z7614,Z2313,Z2313⟩,Z3519⟩,⟨⟨Z586,(R Z5290 u124 124),Z586,Z586⟩,⟨Z1588,(R Z6890 u10 10),Z1588,Z1588⟩,(R Z2477 u64 64),Z3750⟩,⟨⟨(R Z808 u78 78),Z5637,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1791 u43 43),(R Z7107 u10 10),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u120 Z2859 120),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4247 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u50 50),(R Z5689 u100 100),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1899,(R Z7148 u10 10),Z1899,Z1899⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z6335,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z7469 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨(R u65 Z422 65),(R (R Z5146 u84 84) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z6815,Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R Z7735 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3606⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5454 u106 106),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1639,(R Z6994 u28 28),Z1639,Z1639⟩,(R u121 Z2551 121),Z3809⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4427,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z5731,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1936,(R Z7217 u28 28),Z1936,Z1936⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z4826 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),(R Z6739 u10 10),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),(R Z7523 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3428⟩,⟨⟨Z514,Z5209,Z514,Z514⟩,⟨(R u93 Z1475 93),(R Z6847 u28 28),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2411,(R (R Z7762 u28 28) u104 104),Z2411,Z2411⟩,Z3645⟩,⟨⟨(R u71 Z739 71),Z5493,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R (R Z7063 u10 10) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2740,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4495 u100 100) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R Z5770 u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1977,(R Z7322 u28 28),Z1977,Z1977⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R Z4866 u106 106) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),(R Z6759 u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2257,(R Z7589 u28 28),Z2257,Z2257⟩,Z3472⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z5257 u100 100),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1553,Z6873,Z1553,Z1553⟩,⟨Z2443,(R Z7824 u104 104),Z2443,Z2443⟩,Z3708⟩,⟨⟨Z778,Z5607,Z778,Z778⟩,⟨Z1723,(R (R Z7085 u10 10) u28 28),Z1723,Z1723⟩,(R (R Z2795 u50 50) u56 56),Z3886⟩⟩,⟨⟨⟨Z156,(R Z4574 u106 106),Z156,Z156⟩,⟨(R Z1102 u30 30),Z5834,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),Z7428,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z5092 u84 84) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1352,Z6785,Z1352,Z1352⟩,⟨Z2320,Z7629,Z2320,Z2320⟩,Z3530⟩,⟨⟨Z590,(R Z5296 u124 124),Z590,Z590⟩,⟨(R u93 Z1592 93),(R Z6894 u10 10),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2486,Z3757⟩,⟨⟨(R u1 Z814 1),Z5649,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R (R Z7118 u10 10) u28 28),Z1820,Z1820⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4143 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4329 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5701 u100 100) u115 115),Z917,Z917⟩,⟨Z1905,(R Z7155 u10 10),Z1905,Z1905⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4732 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z6723,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u10 10) u58 58),(R Z7479 u104 104),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,Z3373⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5152 u84 84) u106 106) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z6831,Z1390,Z1390⟩,⟨(R u62 Z2362 62),(R (R Z7743 u28 28) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3612⟩,⟨⟨(R u7 Z707 7),Z5463,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,(R Z7038 u10 10),Z1646,Z1646⟩,(R u116 (R u114 Z2602 114) 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4450 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,Z5737,Z976,Z976⟩,⟨Z1943,Z7265,Z1943,Z1943⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z314 7),(R Z4838 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z6743 u10 10) u104 104),Z1182,Z1182⟩,⟨(R u107 Z2235 107),(R Z7527 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3443⟩,⟨⟨Z522,(R Z5217 u115 115),Z522,Z522⟩,⟨(R u93 Z1484 93),Z6853,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2427 u43 43),Z7778,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3656⟩,⟨⟨(R u71 Z746 71),(R Z5508 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z7071 u10 10),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2745,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4510 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R (R (R Z5781 u106 106) u115 115) u124 124),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R Z7359 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3254⟩,⟨⟨(R u71 Z331 71),(R Z4887 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z6764,Z1235,Z1235⟩,⟨Z2261,(R Z7593 u28 28),Z2261,Z2261⟩,Z3498⟩,⟨⟨Z578,Z5267,Z578,Z578⟩,⟨(R Z1574 u29 29),Z6880,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2454,Z3715⟩,⟨⟨Z794,(R Z5613 u106 106),Z794,Z794⟩,⟨(R u114 Z1744 114),(R Z7092 u10 10),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2843,Z3943⟩⟩,⟨⟨⟨Z164,(R Z4631 u115 115),Z164,Z164⟩,⟨Z1108,(R Z5848 u124 124),Z1108,Z1108⟩,⟨Z2048,Z7440,Z2048,Z2048⟩,Z3319⟩,⟨⟨(R u71 Z363 71),(R Z5101 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z6792,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R Z7693 u28 28),Z2330,Z2330⟩,Z3546⟩,⟨⟨Z594,(R Z5312 u124 124),Z594,Z594⟩,⟨Z1598,(R Z6898 u10 10),Z1598,Z1598⟩,(R Z2501 u104 104),Z3762⟩,⟨⟨(R u65 Z843 65),(R (R Z5658 u100 100) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R (R Z7128 u10 10) u28 28),Z1827,Z1827⟩,(R u57 Z2938 57),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5709 u106 106),Z932,Z932⟩,⟨Z1920,(R Z7160 u10 10),Z1920,Z1920⟩,(R u57 Z3022 57)⟩,⟨⟨Z285,(R (R Z4766 u84 84) u124 124),Z285,Z285⟩,⟨(R u7 Z1148 7),Z6730,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2220 107),(R Z7491 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3384⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5165 u84 84),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1426,Z6838,Z1426,Z1426⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7748 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3618⟩,⟨⟨(R u7 Z716 7),(R Z5469 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,(R Z7047 u10 10),Z1652,Z1652⟩,Z2632,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4463 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5749,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1955,Z7274,Z1955,Z1955⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z4847 u100 100) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,Z6749,Z1199,Z1199⟩,⟨(R u107 Z2239 107),Z7548,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3451⟩,⟨⟨(R u107 Z535 107),Z5240,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6859,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u107 Z2433 107),Z7799,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3675⟩,⟨⟨Z754,(R Z5591 u100 100),Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z7076 u10 10),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2766 u118 118) u125 125),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4535 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5788 u106 106) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z7400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z335 7),(R Z4899 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6776,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z7606,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,Z3505⟩,⟨⟨Z582,(R Z5273 u106 106),Z582,Z582⟩,⟨(R u93 Z1581 93),(R Z6886 u10 10),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2463,Z3737⟩,⟨⟨Z804,(R Z5630 u124 124),Z804,Z804⟩,⟨Z1771,(R Z7100 u10 10),Z1771,Z1771⟩,Z2851,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4655 u115 115),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1116,(R Z5865 u115 115),Z1116,Z1116⟩,⟨(R Z2055 u56 56),(R Z7447 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3328⟩,⟨⟨(R Z386 u104 104),(R Z5126 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1372,Z6802,Z1372,Z1372⟩,⟨Z2339,Z7708,Z2339,Z2339⟩,Z3564⟩,⟨⟨Z598,(R Z5441 u124 124),Z598,Z598⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6925,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2505 u104 104),Z3787⟩,⟨⟨(R u65 Z851 65),(R (R Z5665 u100 100) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R (R (R Z7132 u10 10) u28 28) u104 104),Z1836,Z1836⟩,(R u57 Z2943 57),(R Z4175 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
