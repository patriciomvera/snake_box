import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39380 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564040146951) (lf 90117) (lf 90117)) (node (lf 12148088965) (lf 963862686348263464) (lf 12148088965) (lf 12148088965)) (node (lf 990904631520952460) (lf 9150593979034708475980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 1071975467697504264) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 954848888546885656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686315) (lf 1080958476085968940) (lf 11879686315) (lf 11879686315)) (node (lf 52232641372183) (lf 1080987063388291168) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 720657311219318804) (lf 17249018097) (lf 17249018097))) (node (node (lf 83417800140907063963435012) (lf 116554273030168) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405189058061565992) (lf 8486340043499488362550) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6510338079) (lf 138000118136854) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 7305631313796454940698) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736230924) (lf 125354795368476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289283) (lf 116561923440716) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857387704486) (lf 1130514569895690302) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375461) (lf 7969903263730184568880) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 837769590141796359) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 810742498040643628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 1026937269984641108) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 792710503452557324) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 810742494416699416) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 12080463924) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 16845283408) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 972858890352525332) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 136347495645208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998013082) (lf 7896161326730020814902) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 1130512368456482842) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 130852219322394) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 8486457122796149047324) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512300269574) (lf 136353669906516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 58830516477995) (lf 138002265931850) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 1071978769856315454) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 131952938975276) (lf 2751782921) (lf 2751782921)) (node (lf 14295916739) (lf 9150666041026793046100) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 792710505600253964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473613) (lf 1026919677798285336) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 138004682309640) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 87967909806102) (lf 3293455) (lf 3293455))) (node (node (lf 2214797333) (lf 7822176177757792567324) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 8855464076158700388406) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214430691488) (lf 1130525562998865952) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3211601) (lf 7453376406470775062560) (lf 3211601) (lf 3211601))) (node (node (lf 53328528793625) (lf 1080949679992946716) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564237449) (lf 15033253984) (lf 14564237449) (lf 14564237449)) (node (lf 7315497005) (lf 7231754255613330292744) (lf 7315497005) (lf 7315497005)) (node (lf 3506553) (lf 1071975472126689354) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9739988966106397196292) (lf 117656804737110) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 8265105209906579554348) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530389) (lf 1026943867054456922) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 720657306387398676) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 102260621656088) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 137998641578004) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 999903577189629974) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 100066027552796) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 918836584605384762) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170628) (lf 1130512369530224682) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440987) (lf 8191210143922015158310) (lf 3440987) (lf 3440987))) (node (node (lf 3422904355) (lf 116559507521576) (lf 3422904355) (lf 3422904355)) (node (lf 113263389532354) (lf 8412670172889455689804) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454063665) (lf 8191075019440519381000) (lf 62129454063665) (lf 62129454063665)) (lf 94560952975371)))) (node (node (node (node (lf 155659) (lf 1026915279751708683) (lf 155659) (lf 155659)) (node (lf 15369412781) (lf 9150593959243499175976) (lf 15369412781) (lf 15369412781)) (node (lf 1062970472097415308) (lf 9150611993433217990732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13651122103079349665842) (lf 6124985642184786214924) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552868493) (lf 1035913683047514136) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218155) (lf 7896026217641687826484) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748167) (lf 9150621013826612281444) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 7969849205141493235732) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 116555346771992) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064422427) (lf 116560447045686) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025162959) (lf 138002265882646) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309875) (lf 1071944682579427354) (lf 3309875) (lf 3309875))) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369609413) (lf 125358016593996) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 1130525565012131902) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506533) (lf 1071975470381858864) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 12482723847) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8855256905078282829868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 8412724220483030745172) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 972854491231731724) (lf 991351) (lf 991351))) (node (node (lf 647215) (lf 954857684640038936) (lf 647215) (lf 647215)) (node (lf 11216124826914795126824) (lf 8265060178308352278580) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287332377) (lf 1130488177992351752) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 720660604922314774) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 954863183674900534) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517664) (lf 137999044902938) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178821) (lf 765699904562872352) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 9150548916650155622428) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 126458199326806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355929156955920744490) (lf 138004682850378) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457393) (lf 130855037894724) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 16107233392) (lf 13221666949) (lf 13221666949)) (node (lf 7046832169) (lf 8265060173910305767468) (lf 7046832169) (lf 7046832169)) (node (lf 963886882651390098) (lf 1117010363385856086) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712106200) (lf 7969849200743446724620) (lf 16712106200) (lf 16712106200))) (node (node (lf 5435957257) (lf 12214255640) (lf 5435957257) (lf 5435957257)) (node (lf 4094074931) (lf 963869283418030132) (lf 4094074931) (lf 4094074931)) (node (lf 52232909905995) (lf 1130488178260787212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211543) (lf 999890383049900054) (lf 3211543) (lf 3211543))) (node (node (lf 2214797321) (lf 6641602571436743295004) (lf 2214797321) (lf 2214797321)) (node (lf 11732412989545260630046) (lf 1080963973644107830) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 1130500274633703462) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 1071965573703319584) (lf 3375445) (lf 3375445))) (node (node (lf 87046200935750735069642768) (lf 9150359772062875484200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118760544960648) (lf 15301689444) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676941) (lf 666607513118081032) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 130856379940944) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11342520453) (lf 136348502523994) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431523) (lf 94565114265644) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834406084) (lf 1080989262411497562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 81370839957524) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 14227767320) (lf 5570256915) (lf 5570256915)) (node (lf 1499302) (lf 1035926877456089140) (lf 1499302) (lf 1499302)) (node (lf 6241820701) (lf 1130494775867523092) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 107757508788246) (lf 3244321) (lf 3244321))) (node (node (lf 102265051635858) (lf 8486322014807327686684) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 9150539925943575281722) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 1130525563669954602) (lf 15906676933) (lf 15906676933)) (node (lf 3211615) (lf 855777394668585002) (lf 3211615) (lf 3211615))) (node (node (lf 11476983971) (lf 125355600674856) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 747672311913824264) (lf 132507192107185) (lf 132507192107185)) (lf 196619)))) (node (node (node (node (lf 548883) (lf 12080021511) (lf 548883) (lf 548883)) (node (lf 1026919682631073954) (lf 8855473075661373751336) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 6376005711) (lf 1080976068272013388) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419))) (node (node (lf 774704907479523460) (lf 819747494782369816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 8486340042399976734772) (lf 15906218125) (lf 15906218125)) (node (lf 122060287959250) (lf 1117019159479009382) (lf 122060287959250) (lf 122060287959250)) (node (lf 3252619) (lf 7969885233938512265236) (lf 3252619) (lf 3252619))) (node (node (lf 810733704834072708) (lf 1008923970718318616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11584834534455804051498) (lf 125356540198966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123160269340830) (lf 16845176854) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211577) (lf 1071961175254089754) (lf 3211577) (lf 3211577))) (node (node (lf 8117288054694580748428) (lf 8265060165114212745244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 136353133035596) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243881) (lf 1130512371275055172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457383) (lf 7969885257028256448574) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 13690830859) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716473473078771728) (lf 9150593983432754987092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974951) (lf 693631313797922828) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 1080958476085461016) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 9150503893848021368884) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900407449987498008) (lf 1130500272620437512) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3244301) (lf 972862187813158934) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 126450951569432) (lf 48929945346069) (lf 48929945346069)) (node (lf 11658617006051033448476) (lf 8486466144289054965814) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123710025179297) (lf 1130500274231050272) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260743) (lf 1071953479075233824) (lf 3260743) (lf 3260743))) (node (node (lf 10805829787) (lf 1080949679992815644) (lf 10805829787) (lf 10805829787)) (node (lf 15503843527) (lf 15033172058) (lf 15503843527) (lf 15503843527)) (node (lf 7315742821) (lf 1130525566756962392) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 108858631127110) (lf 3424627) (lf 3424627)))) (node (node (node (lf 319495) (lf 112156226453511) (lf 319495) (lf 319495)) (node (lf 11342766217) (lf 9150503889449974857772) (lf 11342766217) (lf 11342766217)) (node (lf 48933972254741) (lf 8855446079352376918102) (lf 48933972254741) (lf 48933972254741)) (node (lf 892989) (lf 1071965572361142284) (lf 892989) (lf 892989))) (node (node (lf 9731940489) (lf 1026920777309929496) (lf 9731940489) (lf 9731940489)) (node (lf 12685058197) (lf 1035926877187555380) (lf 12685058197) (lf 12685058197)) (node (lf 12765570287955624935450) (lf 1130496974353940492) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326231) (lf 909823886718533654) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 12819316894) (lf 117660227125306) (lf 12819316894) (lf 12819316894)) (node (lf 15369789635) (lf 137999850012710) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 130852621778976) (lf 3490133) (lf 3490133))) (node (node (lf 88521290514576) (lf 6863008542915004121128) (lf 88521290514576) (lf 88521290514576)) (node (lf 58829040083011) (lf 131956831289446) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192058063) (lf 720650709317632008) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506557) (lf 130856782725214) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 1080989262411497483) (lf 221195) (lf 221195)) (node (lf 102266125508770) (lf 1008900881645305900) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002018649834291348) (lf 131948912394330) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1810621) (lf 7969687075554907602964) (lf 1810621) (lf 1810621))) (node (node (lf 115459056894099) (lf 15301640216) (lf 115459056894099) (lf 115459056894099)) (node (lf 8120623157) (lf 1116991671688314932) (lf 8120623157) (lf 8120623157)) (node (lf 15101304989) (lf 1130512368053829652) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 118753162035222) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 837755298638151708) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1008908577555562554) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130512369932877872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 999892582073499690) (lf 3318163) (lf 3318163))) (node (node (lf 12148088995) (lf 136350717116456) (lf 12148088995) (lf 12148088995)) (node (lf 42336231399437) (lf 1008918473160212556) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 7969849198544423469064) (lf 132507124990128) (lf 132507124990128)) (lf 136348502523928)))) (node (node (node (node (lf 1204357) (lf 98965106933812) (lf 1204357) (lf 1204357)) (node (lf 1026919682631073924) (lf 7527082324569524437036) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 13893198023) (lf 963886875604074580) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349))) (node (node (lf 918828892453707908) (lf 92365016858648) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228259887) (lf 12080332852) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 137999045009434) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 7969903248337021779988) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957683957892) (lf 1080981565829988376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004373065261226) (lf 136351656640566) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1843297) (lf 1130496975293464602) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 1071967772323954714) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615890572) (lf 9150503880653881835548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 125358553464916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738601) (lf 138001997496390) (lf 66527500738601) (lf 66527500738601)) (node (lf 3441003) (lf 130854635044926) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 737287) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 6107603027) (lf 1035944469642133588) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 720652911562194956) (lf 7986667575) (lf 7986667575))) (node (node (lf 113260302041222) (lf 954862082686615576) (lf 113260302041222) (lf 113260302041222)) (node (lf 131953275011240) (lf 8412670159695316156468) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272279) (lf 137997836746760) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 855771894291628054) (lf 3162383) (lf 3162383))) (node (node (lf 1677910025) (lf 136347495776280) (lf 1677910025) (lf 1677910025)) (node (lf 12685058221) (lf 100062672404534) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764448) (lf 1130514567882424352) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342667) (lf 7969849211738563002400) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 16107044954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 130856782831710) (lf 7584194637) (lf 7584194637)) (node (lf 3408249) (lf 130855172112454) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 116555346771979) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 954857686116761644) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 9150621006130030886998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056429) (lf 130851279601676) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 1116992771199516696) (lf 11879456905) (lf 11879456905)) (node (lf 3691405335) (lf 8412724202890844700724) (lf 3691405335) (lf 3691405335)) (node (lf 6510321755) (lf 1130514566540247052) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 130853695258646) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 8412526031313100505116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 130852621975584) (lf 3490135) (lf 3490135))) (node (node (lf 123156108132496) (lf 819747498272145448) (lf 123156108132496) (lf 123156108132496)) (node (lf 99739700883462732043010058) (lf 136355548954736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16108085454) (lf 74773770190856) (lf 16108085454) (lf 16108085454)) (lf 3408255))) (node (node (node (lf 24740152582149) (lf 774704900767711256) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131661) (lf 8855464070661142249516) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 8855464099248444571744) (lf 52232775720983) (lf 52232775720983)) (node (lf 25636552766) (lf 7453205263087864905748) (lf 25636552766) (lf 25636552766))) (node (node (lf 46731190542357) (lf 16643981336) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557105689) (lf 7896044233139708969014) (lf 3557105689) (lf 3557105689)) (node (lf 1826911) (lf 138004682407956) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 130856379940886) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025421) (lf 116558702215196) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940561512599404548) (lf 8855464078357723643962) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526567) (lf 138000521297968) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 855780693203468336) (lf 3440993) (lf 3440993))) (node (node (lf 15369412771) (lf 7896161319033439420456) (lf 15369412771) (lf 15369412771)) (node (lf 121509793849541) (lf 1117004865827717196) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 882780299124572168) (lf 974965) (lf 974965)) (lf 918828887084204043))))) (node (node (node (node (node (lf 155653) (lf 94564040146955) (lf 155653) (lf 155653)) (node (lf 15369412777) (lf 8855401018067335692328) (lf 15369412777) (lf 15369412777)) (node (lf 1062962225558880396) (lf 8486529206778466173004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 666609712141336588) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 963856087935844376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1116987273641803820) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 1117015860944126048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 1071944682176774164) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516339626131) (lf 1008922871206674456) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405189058061467672) (lf 837769593363054646) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6376087639) (lf 138000520839190) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 720660608143589402) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 126454307012636) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 117661435084876) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008761233574) (lf 138001460625470) (lf 127008761233574) (lf 127008761233574)) (node (lf 3391845) (lf 972874282441506864) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 12214255623) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 1035944469373599828) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 882782497342144524) (lf 2007269) (lf 2007269))) (node (node (lf 647179) (lf 819749693805658136) (lf 647179) (lf 647179)) (node (lf 62125695688745) (lf 131953475846196) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287348761) (lf 1130480481410842632) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 1071975468502810644) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 1026943867054456856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 954863182601158710) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 1130514567479771162) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 6494001599448057430048) (lf 3309887) (lf 3309887))) (node (node (lf 6375612447) (lf 954848890023739420) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 14362034262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630362445917470794) (lf 1130522267282505802) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3375473) (lf 130854635241534) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155205) (lf 15301640203) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 136350985551916) (lf 7046766631) (lf 7046766631)) (node (lf 14295916691) (lf 1026938369496268886) (lf 14295916691) (lf 14295916691)) (node (lf 140754200461528) (lf 7969786150348663422988) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5435957261) (lf 1035926877187244056) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 963869282344288308) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 1103463281961631756) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 130852621385750) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 756690505345335324) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228341807) (lf 9150611981338590085174) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 137999447556128) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 891800692518862880) (lf 3244369) (lf 3244369))) (node (node (lf 53328528777241) (lf 1116978477548781596) (lf 53328528777241) (lf 53328528777241)) (node (lf 14497136836) (lf 131956428636256) (lf 14497136836) (lf 14497136836)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 1071978770661621834) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 117654858416139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8412679162496524402732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 1035951066443415642) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 792714901499068436) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 1008908577555300376) (lf 1812111379) (lf 1812111379)) (node (lf 12752183462) (lf 1026919678201331764) (lf 12752183462) (lf 12752183462)) (node (lf 6510321741) (lf 1130488178797658132) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 104460584468502) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759250) (lf 7527091322972686172188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13624713411) (lf 954865381624414266) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 1130514568553513002) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473755) (lf 855775195645329446) (lf 3473755) (lf 3473755))) (node (node (lf 1368227) (lf 117659019165736) (lf 1368227) (lf 1368227)) (node (lf 13826097355) (lf 8486457149184428113996) (lf 13826097355) (lf 13826097355)) (node (lf 1657386792527921232) (lf 720650714149552136) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 100064618266648)))) (node (node (node (node (lf 286731) (lf 94565113888779) (lf 286731) (lf 286731)) (node (lf 15369347205) (lf 8486529186987256873000) (lf 15369347205) (lf 15369347205)) (node (lf 1695823) (lf 1035940071595622476) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 6272559594774731063308) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 85769020735512) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685025453) (lf 8855256909476329340980) (lf 12685025453) (lf 12685025453)) (node (lf 122610110881991) (lf 1080989262411546724) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 1071961174851436564) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 1080980466318344216) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115755) (lf 117659958689846) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025162911) (lf 16844980246) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424565) (lf 7969786158045244817434) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 7822338307344378200092) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 126457528238156) (lf 13758931077) (lf 13758931077)) (node (lf 66527500755045) (lf 138001460822078) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 1071978768916791344) (lf 3359079) (lf 3359079)))) (node (node (node (lf 873787397950718084) (lf 12482723851) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 102266124582956) (lf 100616656707747) (lf 100616656707747)) (node (lf 12396644407632502292496) (lf 8486511196778003169364) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 76972793446412) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 963864884028997656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 8412634130898297126964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865689) (lf 1130491476527284232) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 792718200033984534) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 125351439925272) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074925) (lf 9150539923744552026166) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600452128) (lf 138004682457114) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162439) (lf 7010555469509138186272) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 1008892084881145884) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 14362165334) (lf 13893165251) (lf 13893165251)) (node (lf 1630361895557480490) (lf 138003608223824) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 7969903275824812474438) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 16107044875) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 8412634126500250615852) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (node (lf 140754200461528) (lf 1071961174314565644) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3288604689) (lf 954863182198259736) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 9150548929844295155764) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 720652914045222924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 91266444738582) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233353) (lf 94568469331996) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911309471) (lf 9150666024534118629430) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181459523) (lf 1130507971215212582) (lf 7181459523) (lf 7181459523)) (node (lf 3391829) (lf 909815091028377632) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884619280) (lf 98967321215016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14497136776) (lf 131956697071716) (lf 14497136776) (lf 14497136776)) (node (lf 15906676909) (lf 5903624711100845686792) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 999917871512141912) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342585993) (lf 1026943867054456843) (lf 11342585993) (lf 11342585993)) (node (lf 102266125508770) (lf 1080958476085837868) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002018649834406036) (lf 1117018059967332442) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007229) (lf 130851815997460) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 14362001432) (lf 10403094675) (lf 10403094675)) (node (lf 12752183462) (lf 8855473082258443518004) (lf 12752183462) (lf 12752183462)) (node (lf 6241755165) (lf 1130496974890811412) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 108858631045142) (lf 3277089) (lf 3277089))) (node (node (lf 102265185853586) (lf 102265050841116) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161600707) (lf 963872580879171642) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 138000118644778) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244383) (lf 1071961176327831594) (lf 3244383) (lf 3244383))) (node (node (lf 15235080355) (lf 126455112319016) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 963882476483821644) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 7969786148149640167432) (lf 141303419363505) (lf 141303419363505)) (lf 117656804573208)))) (node (node (node (node (lf 548899) (lf 12080701492) (lf 548899) (lf 548899)) (node (lf 1026915284316078212) (lf 9150620980841263448104) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5302214727) (lf 1117004865827848268) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 7305577262904345001996) (lf 2056403) (lf 2056403))) (node (node (lf 918820095555379332) (lf 11274616856) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8707709976289488486540) (lf 112162266251316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118761685926086) (lf 9150666050922397696102) (lf 118761685926086) (lf 118761685926086)) (node (lf 3260675) (lf 891794097059708948) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 1026938369496236056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834534455804051482) (lf 126456051843126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123160269275294) (lf 16846274582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277113) (lf 891797395594592282) (lf 3277113) (lf 3277113))) (node (node (lf 8117414157133615939732) (lf 8412634117704157593628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377247941) (lf 117661971955796) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500754985) (lf 1130525565414785092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178857) (lf 1071965575716585534) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 819747502366670982) (lf 116559775957036) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12396716473473078755344) (lf 1026937270387376212) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974935) (lf 7969687071156861091852) (lf 974935) (lf 974935))) (node (node (lf 1302663) (lf 1116987273641295896) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 7896161325630509187124) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 1130507969201946632) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 84669374873622) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 1080990361923141656) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107381) (lf 9150548930943806783542) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961569) (lf 855771897982861344) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293511) (lf 7231979448788838760480) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 1116978477548650524) (lf 12819112095) (lf 12819112095)) (node (lf 15503909063) (lf 15301640282) (lf 15503909063) (lf 15503909063)) (node (lf 7315742797) (lf 138003205652568) (lf 7315742797) (lf 7315742797)) (node (lf 3473779) (lf 130855171915846) (lf 3473779) (lf 3473779)))) (node (node (node (lf 581639) (lf 112157300195339) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 8265096202707324796972) (lf 97318121824393) (lf 97318121824393)) (node (lf 102762974726248130400632900) (lf 9150593984532266614870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 761917) (lf 1071967771384430604) (lf 761917) (lf 761917))) (node (node (lf 10805715085) (lf 1035927976698888216) (lf 10805715085) (lf 10805715085)) (node (lf 134153036538004) (lf 98963160776756) (lf 134153036538004) (lf 134153036538004)) (node (lf 12765561280206010400794) (lf 1130500272888872972) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162395) (lf 96762392346646) (lf 3162395) (lf 3162395))) (node (node (lf 50029725442067) (lf 7822230220953321111580) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819284126) (lf 12482986042) (lf 12819284126) (lf 12819284126)) (node (lf 15369789603) (lf 1130522264866586662) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 972865487422292000) (lf 3539285) (lf 3539285))) (node (node (lf 1008894837821505680) (lf 100066832859176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 136354877866086) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 855758700152012808) (lf 131957436235982) (lf 131957436235982)) (lf 3539325))) (node (node (node (lf 352267) (lf 131948912394251) (lf 352267) (lf 352267)) (node (lf 12483649698) (lf 8855446056262632734764) (lf 12483649698) (lf 12483649698)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 9445858999802391134396) (lf 1071941383641841684) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1220629) (lf 15435874328) (lf 1220629) (lf 1220629)) (node (lf 3691323417) (lf 9150666023434607001652) (lf 3691323417) (lf 3691323417)) (node (lf 14832804045) (lf 1130514567077117972) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 6979977238) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477275) (lf 8264979100320919928860) (lf 33537319477275) (lf 33537319477275)) (node (lf 8338874188302428700867) (lf 102261695660090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335814) (lf 1130514568956166192) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3342687) (lf 93465468338218) (lf 3342687) (lf 3342687))) (node (node (lf 15369314467) (lf 7822338313941447966760) (lf 15369314467) (lf 15369314467)) (node (lf 44535388872717) (lf 1026932871938129996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 855758702970912776) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 11275395112)))) (node (node (node (node (lf 1335429) (lf 1008905281637974068) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8855401042256591503444) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 385041) (lf 1008898681950502936) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 138000521404464) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 972858889278717972) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248516) (lf 1117010363385823256) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1126004373065261210) (lf 7822338321638029361206) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332690051161) (lf 1130500273828397082) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522875) (lf 972862187813601306) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 954848888949997596) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 126458065109076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 1130525565549002822) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457387) (lf 8191327250706466537534) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 1106010) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 125355869110316) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7969714092754625363980) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 963869282075574296) (lf 1187857) (lf 1187857)) (node (lf 131953275011216) (lf 8486457135990288580660) (lf 131953275011216) (lf 131953275011216)) (node (lf 136904298930391) (lf 1130522262853320712) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 87966299193366) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 1117024657037197336) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 1008906379203444790) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191840) (lf 137999447359520) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457357) (lf 8191210140623480274976) (lf 3457357) (lf 3457357))) (node (node (lf 14966841503) (lf 1026906484061798428) (lf 14966841503) (lf 14966841503)) (node (lf 14564253893) (lf 16643981402) (lf 14564253893) (lf 14564253893)) (node (lf 7584194605) (lf 138004683014238) (lf 7584194605) (lf 7584194605)) (node (lf 3424633) (lf 111057654382666) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 117656804606038) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 8855392013067104190508) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400518164) (lf 1080981565830152278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056413) (lf 8191327223218675843084) (lf 2056413) (lf 2056413))) (node (node (lf 11879587985) (lf 12482723864) (lf 11879587985) (lf 11879587985)) (node (lf 4228309031) (lf 8486511179185817124916) (lf 4228309031) (lf 4228309031)) (node (lf 6241869909) (lf 137998105182220) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 891817184522125334) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 8486313007608072929308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 12483117114) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 855777395541000234) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 792724799251415078) (lf 3342681) (lf 3342681))) (node (node (lf 123156108116112) (lf 102265856147496) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233317385788735498) (lf 7896161338824648720460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 7969687068957837836296) (lf 131957436235982) (lf 131957436235982)) (lf 3441023))) (node (node (node (lf 42334217707533) (lf 819740897712504856) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898317) (lf 9150611975841031946284) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106488855) (lf 9150612004428334268512) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640521278) (lf 720657309608706068) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801155093) (lf 1080976068271767576) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120606761) (lf 837769592289312822) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 137999044263958) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 122052770775062) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 117658213859356) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 9150611983537613340730) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 138004682637360) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 7969885249331675054128) (lf 3490145) (lf 3490145))) (node (node (lf 12148121769) (lf 8265096200508301541416) (lf 12148121769) (lf 12148121769)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 909801896888844296) (lf 958547) (lf 958547)) (lf 954857688062918700))))) (node (node (node (node (node (lf 286725) (lf 1008900883591462956) (lf 286725) (lf 286725)) (node (lf 15369314437) (lf 1080956277062582312) (lf 15369314437) (lf 15369314437)) (node (lf 1062970472097464460) (lf 1026932872340865100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 1008892084880637976) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992683) (lf 9150666019036560490540) (lf 12684992683) (lf 12684992683)) (node (lf 103367511432038939215151126) (lf 9150666047623862812768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952545) (lf 7969741118750436147220) (lf 17248952545) (lf 17248952545))) (node (node (lf 117108525670547) (lf 1026937269984591896) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 138001460477974) (lf 6376087631) (lf 6376087631)) (node (lf 3178801) (lf 7969714100451206758426) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 10469851164) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 13690945612) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857387475110) (lf 1130522266477199422) (lf 130857387475110) (lf 130857387475110)) (node (lf 3424613) (lf 96764003221552) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 12214919222) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8412535047308448284716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998051014) (lf 116555346821204) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007253) (lf 909804095509020684) (lf 2007253) (lf 2007253))) (node (node (lf 385055) (lf 837764092583575576) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 136351522422836) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882073) (lf 1130484879457419272) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 999880488116797460) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 1035951066443415576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 8265096208204882935862) (lf 4094124085) (lf 4094124085)) (node (lf 53332287299617) (lf 137999044706330) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 7453250305681208459296) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630362445917470762) (lf 1130525565817438282) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3408241) (lf 1071965576119238724) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221601413) (lf 1106026) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7822338316140471222316) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134467) (lf 1035945568885227606) (lf 14430134467) (lf 14430134467)) (node (lf 17181909236) (lf 7231979437793722482700) (lf 17181909236) (lf 17181909236))) (node (node (lf 2214731785) (lf 98963160465432) (lf 2214731785) (lf 2214731785)) (node (lf 92484965266054652776169490) (lf 8265105214304626065460) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1117015867454570708) (lf 1130484879725854732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 855775192826560534) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 8264898035527627112476) (lf 1677893641) (lf 1677893641)) (node (lf 4228341791) (lf 8855473083357955145782) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 138004682506272) (lf 6913040483) (lf 6913040483)) (node (lf 3293521) (lf 7969885240535582031904) (lf 3293521) (lf 3293521))) (node (node (lf 53328528744465) (lf 6715389554328785485864) (lf 53328528744465) (lf 53328528744465)) (node (lf 118760544960648) (lf 136354475212896) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177933) (lf 630578719991365640) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 999917870841004112) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098951421958) (lf 7114276875) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884532267570048622602) (lf 9150548925446248644652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510599237781) (lf 123152416637018) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105533) (lf 855765297221779476) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 1116994970222805016) (lf 1812127763) (lf 1812127763)) (node (lf 12752183462) (lf 8855464075059188760628) (lf 12752183462) (lf 12752183462)) (node (lf 6510321693) (lf 720657312091734036) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 130854634897430) (lf 3178785) (lf 3178785))) (node (node (lf 86871888846994) (lf 7822239228152575868956) (lf 86871888846994) (lf 86871888846994)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418583777348) (lf 138000118448170) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3490139) (lf 7969849217236121141290) (lf 3490139) (lf 3490139))) (node (node (lf 1400995) (lf 11275026472) (lf 1400995) (lf 1400995)) (node (lf 13691871426) (lf 954875278302806092) (lf 13691871426) (lf 13691871426)) (node (lf 1657386792527921200) (lf 6494001586253917896712) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 196615)))) (node (node (node (node (lf 548875) (lf 1080958476085461003) (lf 548875) (lf 548875)) (node (lf 15369412741) (lf 8855464068462118993960) (lf 15369412741) (lf 15369412741)) (node (lf 5436465227) (lf 8855473095452583051340) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 1080949679992307736) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686285) (lf 102266661453876) (lf 11879686285) (lf 11879686285)) (node (lf 122609976631495) (lf 1117018059967381604) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 7969876226739257507860) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 1117009263874179096) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 12214550582) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340878) (lf 138003205521430) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 7231979445490303877146) (lf 3473717) (lf 3473717))) (node (node (lf 103914654638221) (lf 7896125283639350624284) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369674949) (lf 13691076684) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498665) (lf 130854635348030) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408231) (lf 7969876249829001691198) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 1008908577555300359) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 7527109346167288709164) (lf 127004935774371) (lf 127004935774371)) (node (lf 12396716465226540220432) (lf 1008922871877861460) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 7010456379322219577356) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 94564040146968) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 8486421107193269551156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 1130494775062216712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 855768595756695574) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 1080989262411497496) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 963870381855916086) (lf 4094074909) (lf 4094074909)) (node (lf 12986944727638820388896) (lf 1130494776672829472) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211591) (lf 7305703374689027883040) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 1026906483659063324) (lf 6375596055) (lf 6375596055)) (node (lf 14430036163) (lf 131955757547606) (lf 14430036163) (lf 14430036163)) (node (lf 1941613) (lf 16845176912) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 909835983359918150) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 7046766601) (lf 918828889097732140) (lf 7046766601) (lf 7046766601)) (node (lf 48933972369477) (lf 8486511197877514797142) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056379) (lf 7453376395475658784780) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 963870381587218456) (lf 5436088337) (lf 5436088337)) (node (lf 4094074901) (lf 1008905279020679220) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287955625001034) (lf 1130491476795719692) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 93465468026902) (lf 3277079) (lf 3277079))) (node (node (lf 5972959257) (lf 7822194192156302082076) (lf 5972959257) (lf 5972959257)) (node (lf 105015844192414) (lf 112162668904506) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181459491) (lf 1130512369261789222) (lf 7181459491) (lf 7181459491)) (node (lf 3424597) (lf 1071967772726607904) (lf 3424597) (lf 3424597))) (node (node (lf 123705863954589) (lf 810740297943646248) (lf 123705863954589) (lf 123705863954589)) (node (lf 14497120392) (lf 136354743648356) (lf 14497120392) (lf 14497120392)) (node (lf 15906480301) (lf 7010429355525432049672) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 1071978771601145944) (lf 3441021) (lf 3441021)))) (node (node (node (lf 756683911430455428) (lf 123152416636939) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11544125602) (lf 1116987273641672748) (lf 11544125602) (lf 11544125602)) (node (lf 9002984002601856041108) (lf 126450951569498) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941725) (lf 7010456383720266088468) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 737304) (lf 14161191059) (lf 14161191059)) (node (lf 3691421737) (lf 9150620987438333214772) (lf 3691421737) (lf 3691421737)) (node (lf 15101305045) (lf 1130500273425743892) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 111056043720726) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 7527109337371195686940) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 8265105217603160948794) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 138004682588202) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 909820588586516522) (lf 3277151) (lf 3277151))) (node (node (lf 15235113123) (lf 11275157544) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140427) (lf 8265105227498765598796) (lf 51132727140427) (lf 51132727140427)) (node (lf 140753663541484) (lf 792708308187611144) (lf 140753663541484) (lf 140753663541484)) (lf 123154362794008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682362589316) (lf 9150666016837537234984) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401540) (lf 954855485616750616) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (node (lf 122060287959238) (lf 1117024657037197418) (lf 122060287959238) (lf 122060287959238)) (node (lf 3318163) (lf 1071965572898013204) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519248530) (lf 1035945568885194776) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105016045559979) (lf 12214681654) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926440472734) (lf 1130491477735243802) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309881) (lf 1071965573300666394) (lf 3309881) (lf 3309881))) (node (node (lf 8117414157133615939724) (lf 8486421093999130017820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 14227816532) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 138004682801220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 7969903271426765963326) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 1409392645) (lf 1409392645)) (node (lf 1035920284480454790) (lf 117659287601196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728595) (lf 8855464092651374805076) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 7010483400919983849484) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 837768490630152216) (lf 1695879) (lf 1695879)) (node (lf 132503030800529) (lf 954862083089530932) (lf 132503030800529) (lf 132503030800529)) (node (lf 14564384981) (lf 1130512367248523272) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 130852218683414) (lf 3293453) (lf 3293453))) (node (node (lf 2214797335) (lf 1117019159478976536) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 1008906378532306998) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441441) (lf 1130507970812559392) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342663) (lf 7305766425083811184672) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 15435874394) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315742765) (lf 138004682965080) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 972886378143219782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 1080976068271767563) (lf 1122439) (lf 1122439)) (node (lf 11879653513) (lf 8412670155297269645356) (lf 11879653513) (lf 11879653513)) (node (lf 102762974726248130400632852) (lf 9150611998930776129622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711431637323710524) (lf 972854491232206860) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11879456909) (lf 100062672109592) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1080962874132348980) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 1130507969470382092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 999895880608120854) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 810733700873879580) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192414) (lf 123157785346106) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007363) (lf 1130525563401519142) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 1071975469308117024) (lf 3359063) (lf 3359063))) (node (node (lf 123156108132508) (lf 7527091329569755938856) (lf 123156108132508) (lf 123156108132508)) (node (lf 58829979639883) (lf 16107044970) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085478) (lf 972852292208476168) (lf 16108085478) (lf 16108085478)) (lf 3359103))) (node (node (node (lf 614411) (lf 136347495776263) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 52232775721043) (lf 8486529217773582450784) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986733119) (lf 7010483405318030360596) (lf 7986733119) (lf 7986733119))) (node (node (lf 46732801122323) (lf 868376) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120623145) (lf 102266795671606) (lf 8120623145) (lf 8120623145)) (node (lf 14832803997) (lf 137998642053140) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 15972565014) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 837755299711893532) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1080966172667232314) (lf 1613893) (lf 1613893)) (node (lf 13208400238713586335782) (lf 138000521101360) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3375457) (lf 1071978768514138154) (lf 3375457) (lf 3375457))) (node (node (lf 12148121763) (lf 918826689000734760) (lf 12148121763) (lf 12148121763)) (node (lf 100344827939109294114947084) (lf 1035940071327088716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663541424) (lf 1071961174046130184) (lf 140753663541424) (lf 140753663541424)) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 98965107064884) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 7896017206044386557996) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714443) (lf 9150548947436481200212) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 666609717644263436) (lf 958549) (lf 958549))) (node (node (lf 647185) (lf 92366090600472) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 138001460928574) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 81370840432660) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 123151745499160) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150619963546) (lf 918834385582129206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690051153) (lf 1130507970409906202) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195197) (lf 84669375315994) (lf 3195197) (lf 3195197))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 14227947604) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 138001997692998) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506539) (lf 972881980096708670) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122437) (lf 737291) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 126455380754476) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 1080980466318524500) (lf 6107586579) (lf 6107586579)) (node (lf 8121147497) (lf 7453250294686092181516) (lf 8121147497) (lf 8121147497))) (node (node (lf 1140957193) (lf 98962086723608) (lf 1140957193) (lf 1140957193)) (node (lf 131953274978448) (lf 954862084163272756) (lf 131953274978448) (lf 131953274978448)) (node (lf 16711885015) (lf 1130525561388253192) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 972865486348091414) (lf 3244303) (lf 3244303))) (node (node (lf 5972893719) (lf 92369446043676) (lf 5972893719) (lf 5972893719)) (node (lf 12684992669) (lf 9150593966940080570422) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564941984) (lf 1130522264463933472) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490125) (lf 855771897110446112) (lf 3490125) (lf 3490125))) (node (node (lf 999903581619609754) (lf 8855464061865049227292) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13356277897) (lf 125359358771296) (lf 13356277897) (lf 13356277897)) (node (lf 7315693645) (lf 16846274664) (lf 7315693645) (lf 7315693645)) (node (lf 3449251) (lf 8191327257303536304202) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 1008923973335646294) (lf 22541666230281) (lf 22541666230281)) (node (lf 58827026571307) (lf 9150539918246993887276) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237843) (lf 1117010363385987158) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056381) (lf 972854492306014220) (lf 2056381) (lf 2056381))) (node (node (lf 792721505079361672) (lf 954865381221548056) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228309015) (lf 1008905279691817012) (lf 4228309015) (lf 4228309015)) (node (lf 6241869901) (lf 1130525561656688652) (lf 6241869901) (lf 6241869901)) (node (lf 3326235) (lf 104458973855766) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 810733701947621404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 131953878499386) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1130507971483648042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 792724800862027814) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 837761895707918376) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 954875277229064268) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040902862) (lf 7010483398720960593928) (lf 16040902862) (lf 16040902862)) (lf 3473791))) (node (node (node (lf 42334217805837) (lf 837755296490422296) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 1035922479409578028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232641470535) (lf 1035951066711900256) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636356158) (lf 7969714097152671875092) (lf 25636356158) (lf 25636356158))) (node (node (lf 46732801187861) (lf 1117004865827602456) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120606745) (lf 8264979114614571089974) (lf 8120606745) (lf 8120606745)) (node (lf 6510338139) (lf 137999446966294) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 15972761622) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280084) (lf 10469720092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295802051) (lf 9150620990736868098106) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 8191246178216592326704) (lf 3514795) (lf 3514795))) (node (node (lf 11611218053) (lf 8855392010868080934952) (lf 11611218053) (lf 11611218053)) (node (lf 130305886871693) (lf 1008918473831350348) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 972852292208951304) (lf 974947) (lf 974947)) (lf 954857684640038923))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 548869) (lf 548869)) (node (lf 12148121733) (lf 1116985074618417192) (lf 12148121733) (lf 12148121733)) (node (lf 8707854107422429315212) (lf 8855464088253328293964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 1026906483658555416) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234445) (lf 100067638165556) (lf 11611234445) (lf 11611234445)) (node (lf 122610110882003) (lf 8855473108646722584676) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303889133792) (lf 7969786154746709934100) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 117110136283283) (lf 1035944469373550616) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399019) (lf 112162400469046) (lf 34638710399019) (lf 34638710399019)) (node (lf 105784551419033653416149022) (lf 138001997414422) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 8191075029336124031002) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 123158993305676) (lf 14295867589) (lf 14295867589)) (node (lf 1071983720075411622) (lf 999903578733396030) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457381) (lf 8191327243009885143088) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 12214255627) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 819749697295401004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192783) (lf 1117009263874228308) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 76971182833676) (lf 2007221) (lf 2007221))) (node (node (lf 647199) (lf 11543085080) (lf 647199) (lf 647199)) (node (lf 11215841098488869093392) (lf 918833286070501428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 137997836271624) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 1071978767037743124) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 1080987063388209176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 1130525562596212762) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 765699902952259616) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504854511622) (lf 125358687682646) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630362445917274154) (lf 138002266128458) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3441009) (lf 1071967775142527044) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1220741) (lf 868363) (lf 1220741) (lf 1220741)) (node (lf 3288670217) (lf 918828888023990316) (lf 3288670217) (lf 3288670217)) (node (lf 14430134419) (lf 117654858448982) (lf 14430134419) (lf 14430134419)) (node (lf 140754200461528) (lf 7453340366678639755276) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3288473609) (lf 1080962874132037656) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 8412679166894570913844) (lf 1482805) (lf 1482805)) (node (lf 52233044189259) (lf 137998104707084) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162391) (lf 972868784883023894) (lf 3162391) (lf 3162391))) (node (node (lf 5972893717) (lf 8855193845887406506012) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 9150620988537844842550) (lf 4228309039) (lf 4228309039)) (node (lf 7181475939) (lf 1130496976098770982) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 891800694129475616) (lf 3342673) (lf 3342673))) (node (node (lf 10625473221738958618640) (lf 94569274638376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13289160840) (lf 126459138850916) (lf 13289160840) (lf 13289160840)) (node (lf 16175177901) (lf 7969624018563054534664) (lf 16175177901) (lf 16175177901)) (node (lf 3375485) (lf 118754235842640) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9731907717) (lf 131948912263179) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 1026915279752085548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 1117015860944044122) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 972858889278242836) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 13690830872) (lf 3422773267) (lf 3422773267)) (node (lf 1556663) (lf 9150611980239078457396) (lf 1556663) (lf 1556663)) (node (lf 6241820749) (lf 1130491477332590612) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 909834881834975254) (lf 3211553) (lf 3211553))) (node (node (lf 102265185861787) (lf 8264961085922410414108) (lf 102265185861787) (lf 102265185861787)) (node (lf 15235326147) (lf 8412670162993851039802) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 1130522265135022122) (lf 15369789637) (lf 15369789637)) (node (lf 3539291) (lf 8191210146121038413866) (lf 3539291) (lf 3539291))) (node (node (lf 1859747) (lf 123156577386536) (lf 1859747) (lf 1859747)) (node (lf 13826089154) (lf 8855392030659290234956) (lf 13826089154) (lf 13826089154)) (node (lf 1657386792527724592) (lf 7010510420318724866056) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1105944)))) (node (node (node (node (lf 286739) (lf 1116987273641295883) (lf 286739) (lf 286739)) (node (lf 810742502202294404) (lf 9150611973642008690728) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 1116978477548142616) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992653) (lf 7822257255745224917044) (lf 12684992653) (lf 12684992653)) (node (lf 999917878962176198) (lf 9150666049822886068324) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3219847) (lf 7453376399873705295892) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 117653784674328) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 123157516910646) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926440472734) (lf 138003608223766) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522869) (lf 7969849208440028119066) (lf 3522869) (lf 3522869))) (node (node (lf 6936696433977169445004) (lf 918820091930968092) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 131955086458956) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642343) (lf 138004682752062) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424615) (lf 1071964476204941374) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 13691314252) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 837764094731173932) (lf 127005875314855) (lf 127005875314855)) (node (lf 101553901350691461298487312) (lf 8855446078252865290324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 7305604284502109274124) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1008900880973791256) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795094032) (lf 918833287144243252) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438565912) (lf 1130496974085505032) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195149) (lf 84667764260886) (lf 3195149) (lf 3195149))) (node (node (lf 1677910037) (lf 1117018059967332376) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 8265105215404137693238) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490649) (lf 1130496975696117792) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227975) (lf 792721500716531744) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 85769021243420) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 136353804124246) (lf 15503777987) (lf 15503777987)) (node (lf 7584194667) (lf 16846274640) (lf 7584194667) (lf 7584194667)) (node (lf 3391859) (lf 972886377069412422) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 954875280248963148) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 8855355984270085161004) (lf 11879653543) (lf 11879653543)) (node (lf 46734814781461) (lf 1008923971389489238) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 891789699013197836) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 1008906378532012056) (lf 5436219409) (lf 5436219409)) (node (lf 11363716799950764785684) (lf 1026919677798596660) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765570287955625000986) (lf 1130494775330652172) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293463) (lf 855780690384781334) (lf 3293463) (lf 3293463))) (node (node (lf 5972893705) (lf 774704904928591900) (lf 5972893705) (lf 5972893705)) (node (lf 12819316918) (lf 116560715481146) (lf 12819316918) (lf 12819316918)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 972865486348484640) (lf 3473749) (lf 3473749))) (node (node (lf 123705863938193) (lf 8855247895680004816936) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 15435907174) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 7969660047360073564168) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473789) (lf 130856380072024) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106507) (lf 125351439925259) (lf 106507) (lf 106507)) (node (lf 12483657899) (lf 8412724198492798189612) (lf 12483657899) (lf 12483657899)) (node (lf 9003002017000365523092) (lf 1117019159478976602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941693) (lf 7305604288900155785236) (lf 1941693) (lf 1941693))) (node (node (lf 14161240211) (lf 15033171992) (lf 14161240211) (lf 14161240211)) (node (lf 3691421721) (lf 1080962874132480052) (lf 3691421721) (lf 3691421721)) (node (lf 15101305037) (lf 1130507970007253012) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 111057654333462) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 7822257242551085383708) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 9150548933142830039098) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127239) (lf 1130507971886301232) (lf 65427989127239) (lf 65427989127239)) (node (lf 3293535) (lf 8191264189316566958122) (lf 3293535) (lf 3293535))) (node (node (lf 11611218083) (lf 131952670539816) (lf 11611218083) (lf 11611218083)) (node (lf 44535388921869) (lf 9150548943038434689100) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 1071953477464621064) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7113736203)))) (node (node (node (node (lf 1106053) (lf 918833289090400308) (lf 1106053) (lf 1106053)) (node (lf 1026919682631024772) (lf 98967589650476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 137455329886418) (lf 666609716033650700) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 918828892453732493) (lf 963862685005709336) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (node (lf 122060220809414) (lf 137997837049864) (lf 122060220809414) (lf 122060220809414)) (node (lf 3350935) (lf 909808493958610964) (lf 3350935) (lf 3350935))) (node (node (lf 954862087049461892) (lf 117654858416152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 131953610063926) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 1130494776270176282) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359035) (lf 7969903251635556663322) (lf 3359035) (lf 3359035))) (node (node (lf 8117414155484147122316) (lf 918820093004709916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 123159530176596) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227497) (lf 1130514570432561222) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391851) (lf 972881979022901310) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 14362402902) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 11543461932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 12080021528) (lf 1695903) (lf 1695903)) (node (lf 97318323159184) (lf 8265096207105371308084) (lf 97318323159184) (lf 97318323159184)) (node (lf 136903762043093) (lf 1130514566271811592) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326221) (lf 792721498568917014) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233367) (lf 131948912394264) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107357) (lf 1035927976699183158) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942040) (lf 1130512368859136032) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195211) (lf 855771895499833376) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 868442) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194661) (lf 138003608305758) (lf 7584194661) (lf 7584194661)) (node (lf 3375481) (lf 999907975907491910) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 96768366002312) (lf 8486457131592242069548) (lf 96768366002312) (lf 96768366002312)) (node (lf 102762974708232082422267924) (lf 1035945569153761366) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105595) (lf 76972793921548) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 1080963973643681816) (lf 10805715081) (lf 10805715081)) (node (lf 4228309043) (lf 1116991671688183860) (lf 4228309043) (lf 4228309043)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 96764002959382) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 8264952078723155656732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 125356808634426) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 138004682555430) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 1071978767843049504) (lf 3424599) (lf 3424599))) (node (node (lf 1008894837821505680) (lf 7822239234749645635624) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979607107) (lf 16643981418) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 999873890375352328) (lf 131957436235982) (lf 131957436235982)) (lf 3383707))) (node (node (node (lf 1155085) (lf 136347495776267) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 1026915280154820652) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232775721031) (lf 1026943867457142880) (lf 52232775721031) (lf 52232775721031)) (node (lf 25636552798) (lf 7305631310497920057364) (lf 25636552798) (lf 25636552798))) (node (node (lf 29139004497941) (lf 16107044888) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120623129) (lf 7527109351664846848054) (lf 8120623129) (lf 8120623129)) (node (lf 14832738461) (lf 1130525562193559572) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 118754235842582) (lf 3260715) (lf 3260715))) (node (node (lf 33537051025429) (lf 112160655638556) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 1130525564072607792) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 7969849220534656024624) (lf 3408225) (lf 3408225))) (node (node (lf 15369347235) (lf 8265060171711282511912) (lf 15369347235) (lf 15369347235)) (node (lf 100344827939107644646129676) (lf 112157300310092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753663525040) (lf 7453367386077380771848) (lf 140753663525040) (lf 140753663525040)) (lf 11543085067)))) (node (node (node (node (lf 1204359) (lf 1080962875676033076) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 8486313016404165951532) (lf 56627600613411) (lf 56627600613411)) (node (lf 14966972615) (lf 1008922871206723668) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 1071938084570038284) (lf 958517) (lf 958517))) (node (node (lf 253963) (lf 1080956277062172696) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603545) (lf 138001997799494) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 130851816472596) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 7114276888) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126003273486385306) (lf 8265060179407863906358) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332690018385) (lf 1130511268944838682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 972862188887408666) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 131955623329876) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930564976683) (lf 138004682817606) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539307) (lf 1071975471321382974) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 11543593004) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430150867) (lf 1117009263874359380) (lf 14430150867) (lf 14430150867)) (node (lf 8121032793) (lf 1071950179198124044) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214731789) (lf 1008905279020367896) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 8855392017465150701620) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 137997836943368) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 999887084514967574) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 7527028272577902870556) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 999887086058979360) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178833) (lf 1071961175656742944) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 126458870415456) (lf 14564253833) (lf 14564253833)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 972888577166475338) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79790579942186610048679940) (lf 1008923970718318603) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 963864884297777196) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 9150666042126304673878) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105589) (lf 1071975467965939724) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 963872580610506776) (lf 1204243) (lf 1204243)) (node (lf 3691307031) (lf 8855446060660679245876) (lf 3691307031) (lf 3691307031)) (node (lf 6241869853) (lf 138004682342412) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 972881979022753814) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 8855247889082935050268) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570650179) (lf 136351925076026) (lf 5570650179) (lf 5570650179)) (node (lf 13134604257418583777378) (lf 1130511270018580522) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391835) (lf 7969849215037097885734) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 112161460944936) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 8265096220299510841420) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 7969714090555602108424) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 80999653353768227677749252) (lf 10469212184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865974057410572) (lf 9150620983040286703660) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 65427317907527) (lf 9150621011627589025888) (lf 65427317907527) (lf 65427317907527)) (node (lf 210014640521278) (lf 8191075026037589147668) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801122309) (lf 963886874261880856) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120508441) (lf 8412553067204515938358) (lf 8120508441) (lf 8120508441)) (node (lf 6510338135) (lf 137999849668630) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 7010483408616565243930) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663780156267462668) (lf 123155772080156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369543875) (lf 9150666026733141884986) (lf 15369543875) (lf 15369543875)) (node (lf 130857387704518) (lf 1130512370872401982) (lf 130857387704518) (lf 130857387704518)) (node (lf 3539297) (lf 1071965574777061424) (lf 3539297) (lf 3539297))) (node (node (lf 15369347241) (lf 8265105207707556298792) (lf 15369347241) (lf 15369347241)) (node (lf 1062970472097464516) (lf 8855446073854818779212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 972852293282758664) (lf 974931) (lf 974931)) (lf 963864884028997643))))))
set_option maxRecDepth 524288 in
private def p39380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c3565103808a0252880c0390121434632e865b007200ec0cb46978e6a1a5605586970d851a2e37686f30d161a54350873321a143fe35e80aa8d2302ac35c86bd0d161a44350872f21a3434403150fd81560e8c35e90fb8f6a1cba87cc1dd04e543de0ef8222a1eb0d741d150978c9a425a879c35d09020ea2878c02504e543be85f8d30a1db35cc6068d70a1d704e486450e9981a366a873c04f018e091c09c80ab0d721af434586910d421b2c872c05f00060482156c2ad0155438e0d98350a1c300ec03650dfa1b202aa86ad0d5015543763da86caa1b7032c83e50d98d96435e3da86bca1ab1afc80f8120855b1b0415687078d2a1c1a869c1a50352343a868c0070745433e03880731a3143360c5906ea1971f0c36350c980be431e0559079a0f21a8236cc7a10db1431632686d383d209ca347c1b706a10a9e34786d30c9a0a1c1468d6d1af601cc14a9085033606ec0d98dbb1a263514836804f019602ac35e86910dde0a9c6ab823b21020b541a742a7a10a066c34786d3050e35b4039828d1af60a540dd8dbb20da344c02781b31a8a032c05586bd0d221b2c35c868b0e0a06dc69580e5016609d40f182a7047208cc16a81350241421e84386eca0ef41dc6d750c3834a048285fc185214942b62f08daea1471f0c376508380aa01b2347ccdf0da642f48398d45017e01bc85f8d6d215a421405981bb036e36ec6898d2b02e21a3c099812b21851a3e072804f20da420c85180ab0536355c127823305aa048436386c90d161a3c37286d5039213f40ac50c399f233040239028a15b421466f90731a8a00948508d2b02e242fc6b681e31aae0a6c0288029017e420c03780b703760f9c6dd8d131b5241b407284cb215943063e286d4a17f1b4c14090bd8cba196432690b7052542ee32690b9815e0d4285bc1e504e542d62068daea16717846de50b18f861caa857c40f00a606a405586b90d7a1a2c348873f0e5e10ac27d83a0a15b056405590ab8daa1f1435d46d38da641ce0d9908490030b541aa46d3900208646b68d452106421405781bb036e36ec6898d2b20da04d4838907301ca013c039864d214602ac12d825d02ae2dcc36984fd0d161b940e450a381ca013c85150a9838e02ac853d0790dc942963268166a1471ae435d86bd0d161a3c34886e50daa1b2c0e4815909f6048a850c1b720bd427e34886a500c94276366909b8f421bc284cc12100be424636390878f861a8283ac1c702021b9c3e286c4900342148488801210e08646b68613015e06ec0db81b31b76344c69580e520ea36a46068d9f092e120452f509785d20d3a84ac6cf03be0884849c6950de5424632d86570c2606ec0db81b31b7634ac28184fd099636a460684970a7a2982847cc0d092d42363ec87978f961e5a845c6f301561a5436042198c9a09ba108c21100360862844c019004a084a843c19b210b19341a85083833e344a840c1df044141fe376868b0e0a0a9a83ec2a720f702ac38290798f861ae283bc0cf054e1c1434586b901561034207906aa0eb34ac6a2907120da01c432684cb14d228bc13081590daa1a3c35d80ab20e703346d7507182da05bc0b88cf919be41be0208090a0db105c20a906b9b3e30346d4506980ae419e0f18232a0cb195c30586448f53015c0f182348d371a6c3d44fdf8c5219e434fcfdf0c811a663ea87db0d3e1a643d1878f0bca08ec2ba50639466127451a506181ae01b282fc64d02d5417620f8516a0b719341a750598c9a177405b8350a0af18941c384f308d107ae0f58616a0ab188426086428d3b1a743e0505389ca070c294417d82aa05f2828c6290cf5413e31382d2a08706ec1a8452b8caa14ac82187c8a09b18843408642a097079c01550498a52187421b87790e9a1152822c621087e12dc82250478c6a19ea822c10d08d5410e3e587768f631ec430446df8dbe1d363de874ca0831884322503f8e921d763eb875ca07b036c15b503b89e20652241c4830e921d563eb87548637193418d470b8f7a1c2a81cc025004e156281bc639094640d608f8484a06719543e686990f0a157a818c4f30b920e4c1ff502f83ca4092816d02520570794136428583ca0a14135502980aa036412a806ca0030da48004c0d88320da41f34c03980630342c48595181d303660a858b1819300e6048c070b1e300a325c6830c95409e37687c30e090c7e3268335063d4096326831ea04702bc058851283a702c405b81d2a0431cc480fc7a10d99407605a802aa037186c2b290198caa1e143de87cc83cf079c30b501788360f9a80ac5ed2027108c05c501181da1122807c4ef08094036206842e83b713bc20441d583b602bc0ea500b94860cd45af50098986192a803c6210c95401639590038f861cfa800c41907bd144665b84cb1979143628880b70a193ffe10681f900553ff627b833d0ce53fee27b86729ff313741e985b31fef13347fac6550eba3fce3eb87c69fe316cc1e985a69fdf1ee43c1c7cb0f053fb632a86ff0f561f3a7f5c4ef0ce53fa628286769fcf13741e984d28c1f183c08482d29fcb15f47eb4fe389b2133a7f0c0ed01de064a7efc7b71fbb1f5c3ea4c5181de059260dcc1b185e12746284c1b8942129c60d4fdb865e29027ecc441088600aa7ebc1e9046d3f5626c84fb087613327e9c9e30942279a320c6190c81) (ReplayFast.packedGroup 6 0x2dc026864d239202ac35c87c30d5a45a4663802f043a343467080eb02d205b404083e907c634241f78d0a843b45a4663802f0372343c8e381b71a0a0a7c0d88cfd018a066c02691c901561aec3e2868d0d721f0c35086ad02a245fc057864d00be08e410e83d102d205b403f91cb84ea0ada1e8c1b119fa02dc01380df01d60f9c00a8ce11a120f440bd8080a2d306e468791c7036e341414f81b119fa03140cd804d239202ac35c87c30d42456c6708031027e017c11c9169220d4726039806f1a0246bc66351c7882a105c6848c0d1a0d47060d881b7009a1934170915d1a6a0314099805f0d421a8c3e187c50d721b1c35791c101420a5c14d8d6f1aba08648d7827304ea3354012807f238b05b40b451c1836e06c469a8133018a06e46c4819b009a470467780e1024612046bf8c0d1b0201d48e1c415015547060db81b11a6a03140dc8d89033601348ad8cd500de02ac20a8411082e446c6c051bf9ade0b8468151bd8536077c03986bf0de202ac114856d0bba46ee8368dbaa373437436b46f98ee21be28dbc64d216e35628d9d1b31a5546d60f29172a3670c346b651b18e4a1cd28d7c64d050609ba882d105015546b635d80aaa1570c3405590ab02ad400e05590030855455605584312007400c35c410180620134062816f00c245540805163818a02f46969163199d46ae0708cfea3030dfc7ff4d0d825a46020a5c14b1a1946a602391a783c6083a82dc61120b546961868156a343013405e91a0a34702bc15b51a180fe018489386b0a33f0394090519d861a098a8cdc4d9087613ec267519980e6098a8cbc5d1232b195c32c85eca327197432d864d056e02bc06a816720be03ac0cc51918d8202ac2088415082e446c69c47198f961c628c7c04d018a067c0e38121231b4374374518b8cba19340b3865b20be03ac0cc807722ae33848c0c13f19f945fe67191710c9a450634782e699c7338c68d9141049234a2671d17f19c6450411c918100aa00ec06c806ca303460465451898d9a1e8439883a6a30f1d1c35bc7250d6d46068c08d28a30b1be435ac7710d69460e06a828d056d46061269140a20f03541469106a2ff03cc32e860b23020b4c8bf46958d2a1d1a8c0d14105f223d2462d181118a2af407c895ca303460407b80fb1345460648480fd111545fe8a0860b0cae231417f864515e145f605b85d91a2545ee32a87b90f961f2283cc0ab20f2018269ec019007206640b4414b9a7a33f40a58ca69a7b04ec09b8caa9a1b343469e81331975438605780b321c145e61ae83a08a7712e429d51778766125a34ec69d0ea145a632e865b015e06c48b482b6a2e32c548a082f311e945a61468198a2cb1f643afc7cb0ebd1eee3de87baa2931b0405547598eb21df43ef474b8f961d2a8a0c9ed04b7096c8a0914922d245948b88d8f1a6a341432d86570c2645d421184211b06362429e8d7f092e148c2408c4ea2eb195c32c9134a2e7193413951718c9a06c40b590bf004a09cc32e8659052628fa8b7c2731ab945961739164a2d3452412d916f22e208bc51f860b0cae07fc3228d29179245a45e751719a3a4596326916516b545be3268b5b229234741729164a2bf01443269081044243e468c5141a2be19341a7914122bd459e11782e4a2cb0d0458a515f85ce1b1458a83411a0a0b7c1278d4aa0b716042c18b398842176212dc25b0d8b19345ad425b8c9a416c347825a8a0b18cc27f867a84b709d482d82191a32096c86786c50c9a0d4467d819b037606cc6938d15026a14148a08b388a0b013c2818505024e1b343d086bf0de202ac84080c51a2e0944654505ba2ca1b168b3905b0d8a0b548b782df1a091b1616a916f1a0a013c13a860b0cae19346a5825103c6093c65982710c8a35bc8ae81391aba031c13c805f19aa1a8c8ad87c519de1b14070915f05e22f5a8b7c64d22db06dc1aa505ba2ce347416a905aa2d703ac0b551698b162f5a8b3c341067e45961738b14a2c706c485f516184a2352a8afc64d22b633bc080816d02ce05a405780190121456e326915aa2bb1934017803119aa33bc8adc0eb030e05a28acc2c306820c4a866c0d32199455e099812d19ce42fc66247d58fae1f5482851558d8a1f14351514d854e19348a68350a2a708ec6a751518476345a288c5111951453e32b8659084644d28a6d1490c2602dc0dd85dd212e15f424b89c7146e28d4281914b849236da8a4c64d069e45068a082e8a28f18448a2c5830bb9450e2118512a2830a9c89fc64d069e08bc82c5123882e1054891513d81a2440289dc0eb214141be057906ea27344e489d8cc502de332289dc17b02e2338a89ccce71a2a05d4666513780aa195c32c806d016244d62fb85d8855b17542ee85df08160ab288bd11719f6067467e513381a201b2898cd63181a3582897c7b50ddd44b66808ceb195e44ae0968120a253031c0608ca2a24f1ed43525125996e303465a511580a208f488a51239a9e30346a65121809e02ac86c8128a23f11cc24085171aa9447606780aa8e2f1f5c38b511b981a366288cc0cb018e32aa88bc19f034a345288ac03100bd444e32681b305d20d5283dc7c50d5d0aae83d82aaa2231c141574ff38c1219547f987aca21f442c33d510d8c324144885c6551fe61f52884cfdd0f01441e0218090a1af435c37751058d72)) (q (ReplayFast.packedGroup 6 0x34e428683d507a6146469d80c92005448e69381b51a292bf627c864d0c2613f42818afd15f212e4248508fa0de34b40da8d552226352c175821d1a2e02dc326908f1a8e09cc01483e71a9e132c86fc64d161a0d045a9508fa0de34b40da8d552226352c10e8d170c9a184c1868b530996140c6a7908f16a141be84b906f2246437a837d123037e08740de81330336013468b8d4b01ca467c8ec918f0d96333c0b6816f0f6a33a438f906f050e351c14e91dd861a0d22891c2df2245476610e8d1700e204cc062819b009a19340b881c7239e1bac18687a11a8e1acc1378275005e01fa8e7c0e500e21b9c0ab50c7a18e01928dec21d1a3a039403881bf037a04cc062819b016e013432d865700c21a843e186890d8e0054091835708e60f9c2868d810a820d6c1ae8d7d077635fa8d5c64d03ba077c8b746e78dae1b543da87c50d961b9c09181c9234311cc28c850ca2470b746a550df8266031410e819b21be46d468c829b2132091469450df833645a4099804d233e1b343d086f12246437a8b4c133018a08f414b9098a2470134099819b233e1b343d086f10d8e1f0c35080c5016e448c8b4805f000a458c112917d8ada17728b4c245239d458e8da8d6ca2470134099819b233e1b343d086f70de201c406280b7015e077c14d9099045208e42b682b70bba09d413191bd061a06ec6c750df816e46dc0ef829b045215b42ee8d7a9a1b460c68d485f809a018210ec19b016e19340dc81b1043a34348ec885f1aaa34b48918d47043209cc13a8025005205a41f3816d1a9e01d409991df22c6071c8c786eb23561e8467486b322b601fc667485f9a1a06c40dc80b7218a479442f91dd21bd217e32d86570c2601cc03a8d2f1ac644c46068481092e14f46b2852310bd437e8f290c51a1a06c40dc81b70336013486f8d5d1a5e03148be9169015545f68628d2f016e196c32b864d0c2635b42ee857d0a7a359424b8d610a4612041a18b6ca2d334340d890c51a5e03148ec9168a1bf343409c91ed23b234340db819b009a45f4001915d02420a7486f517da3da47948ec8d0d036e066c05b80b3009a19348be8169004a009c06f83e702421b1c36687c30f421a8435f873100be02ac11c829d046a36046c7856d0afa43cc6bf517d8362016c8f3917d036e479c8f9816d23ca476468681b10336013405586b90d7a47bc3e187b523421b943658279024e47c469851f3853a0a546b751e782da4794686815122fe06c40dc81b7033602dc026865b0cae193430991e723da47bc055829d04c234d46c785dd0afa14f46c184971afe148c2408b6ca3df476468681b10336013435c86bd0f861ed437286cb0242049c07091ef23e313fc0e451ef999a456c67351ed836247ae06291e9819234ea8f3c16d02a245fc0d8819b009a02f48d0827504ba02ac35c87c30d42017c11c9192a3cb43148ec8d0d036206e40db819b009a36246a08d69018a01cc14e91e5015645a635c86bd0f861ed437286cb22d147960dc91e31b4a30346cd840f1b55476668681b9036e476416e8d88a3c702dc2098d9b1b7647862be85dca3b3087432691d9224642dc6a35123843a477c8918d0d036234b409981b71a96458c0cd804d00e60a7483c51df805e00c4667915b19d14776208841720da476e2ee857d1b3147660db8d0d05aa02dc05986570cb2078c119824f226a47228ebc2dd1b01475632b91d38cb217da8e4c2dd1b1d47062b682349a1b06e468791c7036e341410e8cff218a340414e81b119fa03140cd804d00e602ac35c87c30e7e02dc68985d90bbe342c597c523086108760d881b9036e066c05b804d043a2cbc67e8d051a1e031414f91c71a1a472405586bd0f6a1bbc8da8d0103be08a48c8c56d0bba344a686c1b7165e341414f81b119fa031410e821b05d60134681823d104e0f42597c1b100b62cbc686917d818a44646984d0d965e08740d881b9033602dc0268d0d047a34c48db91bd0f421b3437591689a1b08740d881b9033601348e0829f213234340998ce71a82456c666806f21f21bcc3b89190a1f31934840822121f234ba84cc04d21ca1dc43798221001e001484c4b2f843a06c40dc819b009a19348be91c1053e474c5978d41026643943b886f32102088487c8d68a1cb013435486cf21c9474e8be91c1053e08740d8819b009a031405e8ccd22b646bc6738d2f025a038484091d1a13a0482597d17d23820a7c10e819b016e013459787a10d7e1bc41108227001615b405585dd20d92cbe10e91d323a22cba86bd0d7044d2cbe10e81b704360bac0d881b9016e196c30886570a0613f46a285dd0b0614f41d98b2ea3a708740db821b05d62c328e0c21d036e06c40dc819b009a19348ae8d351b120314099805f0d421a943e187b50d8e1ba4090812701be13fc8e051d18dd61b340cd804d0c9a04cc090812701be13ec8e0c16902da07228bec1b1048a47048be91cfa36a35aa8e6c7a10e4147168da8d2ea38303146a1517d843a06c40dc819b016e01348de87a10d9a1bac6a191698336013432681330242071c06f91c4843b06dc10e82e1238209146c550a78156429c0e5421d836206dc026864d19fa3414062829f043a46fc11e83d1068220aa1e8c1b91a1e471c0cd80ab0d721f0c38282af0bbe45f210ec1b91a1e471c0db8d05053e06c467e80c50336) (q (ReplayFast.packedGroup 6 0x34dc0b8910719ad06f610e81bd054e427e0a58347238e02dc02691e1241234dc6838d9d0e8604cc126909ea38f02dc906906d1b36478c8e3520da3c2366c2088d98a41736ec265906aa4130d1c0a580b70bb247842ef8d9b1a6e2cbc6cc5207a262132c6b45205a3f61012833c2e720cd480e1f483e2a3f301140484347868e47e48565201825a01828ffc12d024547f60268133024547ee1b183e6a3f3052c1ce80b30c22078c127857f04694756026801b005a47528fbc21d1a5547d614e8d6ca38308e48e051d580c608e411a51cf881e36ba8c4c133239d0d1e1ce80b700b60d1c209840f1b421a461f38363078d0d1e05b85d90bbe17742b6814b043a4314867819b009a46241a38d6b1b5a0a7405591f10d7a10b43da83e90e5e0f8c1d1835d1b4d0d1e8c480b70bba15b410e814b218a01343488347074e0e8c240835706ba0f9c6844347a19e066c39787310f6a1e8435e86cd01560a7468c8d0101ca12041a381288d23013405b819b0296431410e90cf0bba15b48c491f10bb2177c34881b51ad247546d546918d22013405b819b0296431410e90cf0bba15b48c491f10bb2177c6978d3b23ab0a7421880ab0a321b0c8d891d48d23013405b819b0296431410e90cf0bba15b48c491f10bb2177c34891f5086214648ea872f0e621ed43d086bd0d9a02ac14e8d191ad2143468084730266039409151d5809a0e9c1d1847306ba14348ea51f58d224624856821d029643140cd804d1b563594692830d1a1604cc8e7816d02e2441c66d4691809a02dc0cd814b218a087486785dd0ada46248f885d90bbe2cbc6b2829d049a1a428f8c7430e8e1ed4392872f0d860e8c055835706ba0a748f7c3e71ac547168678d191a4a0a748dec52322a9462605b85dd0ada052c1ce821d218a433c0cd865b0cae1934309918922fe347468c8d291a4a06cc0dd8d150a7a125c67d8d27049a148c240869104c22db28c4c0b70bba15b40cd91bd1b1606cc0dd8d431a2246246db51bd816e17742b6819b009a46f48e291ef1a0a039424083a70e621e843668139024547be0cd804d036633f409c824d01ca12040329091024547168e28d89036635028dec0b70bb2177c2ee856d033601348f781bb1a0a360c09980e5237a0e8c39587310f861e8439f86cd0862468409151bd800e004c8de51ef816e17742b6804d23de052412680650d421f0c39583a306ba47528f7c0b70bba15b40cd91ef231303948c451ef816e17642ef804d1a16148c0a4824d086201948938742a313013409984812312048a856d0ad016e195c32c91351af547b61978ff2a3d30a741868011002605741eb8266a3cf092c348c04d0d21479624084170d2e0e9a8eac0b7009a369460683e71b360d5c1d151c7981a36928c8c481224142b68ea9191016e17648568dbca31f04cc8c751918296431405b91d50bb20a9c10e864d16ba46cc6c751238266467a889cd9f082636a2874c6b90155426e0268064a12b47cc14c8d5ca11f433c68c81df13e9422e20a8da0a0ef0c345b8506f9aae0a7c6c75003a16e35b2354d0e91b49052e0a5864d0d5242dc68049f5a116088a354c14b0d52343c8e38cff13ea087467d8071033602dc026829b1a2617742b6900304461bcc3b886c10156409e0648d0a8d53052c67f86a9200709146884afd881a02aa354c14b19fe27d40dd8d05053e02dc02686a92322088a4fac64d03ba077c1398d008d53052c0da8cfd018a087467d807119fe06ec682829f0336013437987710d8202ac05b86111a2617742c18d0b181a1034684414ba0de423c4fa833f05c20bac12086a92006409c05e814b05c20a7c0cd804d15fa35dc66e8139235e467c84a8d6895fb0394170829f016e01343268afd061a41dc11382210ada07742ee82731ad941de0cd86f30ee21b3c094850321bd409e1708241053e066c09c9098a00741bc84789f505c20cfc1758241053e01340639003204e36ec0a5c2e104821aa486f814b1629409e026829f05c2090406390030d5201c410e819b15fa193483b91b304ea09ba801c0b70bba17642b685df204e089a354c29f043a448c8af86f30ee21b04354821d0336013469280c9082202ac000806295fb193457e8afa93eb423c120821d13ea3474837908f05d6471484d9002a04f409c15749f5a0de4714801908f043a444c68a824113e947160da81bb1a69426e16f909a8f5f1f2c3d78608a13746ac07280710336013484d82210de61dc436086cf025212046bf8c0d1b02105405580c91b05426e05b865b0cb2193414b829b1ade35746c7827304de46bc2ec802919aa0ac41f38d83080a36041f789d493eb0394847906f016e013432d86590c9a444c1a782d5213634e426591c5052e0a6c6988d2f1a8a08648d785d9199a0ac469d840507de27d28e2c04d01ca426c69c841500e2066c87c86f30ee21b048f480aaa137066c05b864d181a0f9c69b8029090209cc0948d2f0d9a0a6c84d9080a00736248898d408d6b01fc35a86f2829701c4170829f033602bc026805b036a400c0a5919f0d9a1e8437886f721f208e411e8d31238a0adc8ecc1df061a09d41315003836a039403890031a6e34ec0da819b015e0134064840f0156448435c86bd08e61f0c3da850d0e7e1bbc28c90f9086208e411e85df057a34c2801c1b500e2066c0268c0d0916) (ReplayFast.packedGroup 6 0x25c30892271b52108c8a25227a2f20a7403881a7009a02ac35e87b50e5e1aec3e286f50daa1ae43e1873f061a025c8f4921f029601348e783a107a611cc133851703be108c6ab521f8296013490f9223884636ba8e7c04d074246842155179812e45e41e79223244e46248e7906aa44f0f3c898840f1ac9488e20d83e7005219341399222a44b01341d052238296106c289851907ce0d5c1f183e9079e44c4911872b0f861cfc2158d64a447052c026921e9aa7052c0268d4d083e33fc28b80e508e6122c091813b1aa5487e28b84730741484632d8657083e145c9088512a42b036c2a05179812e458c0a584230a26146490a90c523c217646b0921f0bbe45e439587c30e7e10c46b2522185c2426290fd21b1b2e48762068d98a437104c2078da0a4330a6414f8d48a42b052c90a914ea42f01343268d4d1ac235c4139823d03ba088a8bcc14b0846145c239804d22f2054a90ac4232427145c289865b0c22195c2ee858300b248462458541241f036c05c51e781ca0b848904097812e479c6dd5209a0e634ea8f3c0972416025c8f39209035201c490780c91b5d483e14e906d009a02ac35c86bd0f861ed439f872f181a367c8368daf009a140c27e83a108560d5c1f483e4a4170a9c6c75209812e458a8f5c02f0105479e26580971b510d1e16d8d4e812f025c1a38c0d083a0f8c1f38d9b07d20d5c6d5840f019217642ee85df0ada10b480291e2a38315c46db4d93818e104c8f34347812e36ac0a5864d068e47046b48d93034e47aa6c9c5dd0ada025c6d2840d019201c40a5804d0c9a47bc6c483551b2643d46cd91e11aaa36dc14d81df23ef09144fa50f5881a013487a51ef8bba15b420680c900e2013414e80ab0d761af43e287b50daa1bd439786ef23d2478c6cd91e11aaa47bc6db51e3809a0e8a8e0c5d90296195c32c864d04de09cc010912381720acc2fb4347812e36946d5814b0c9a0d1c8f54d9385aa013439887a10d9a41cc6a0912321690d1e04b84211b360d74058840d01920d1c038804d034e46d46b4829d01561ae435d86bd0f861f143da873f0dea1cbc1d1856d0baa177c21683e907a60fac1f782651b2633748cfc2752205334e06380bd19a52db613b8ff2843b1cfc21640978296196c32b865916da176404b83e3043a0f9a04bc09723c52db61a380970996196c32b864d0c26108420e8d971b02125c85a848109fa2db4839853c812f052c32d86570cb2025c20e83e307ce176410ec02306c6467c05c4097843a0a7426581a9068e01c402690b51b420394064841101561ae435d86bd0f861f143da86a10e7e1b5437a872f0dde055c04b85d90bba177c2b691c91b2e47846a782e103be08a204bcda10822032405a80b10842365c8e0809704c508762658153043a107401183e6a33f467c20451ef848a43da8e4c4110192013421884fb074d470602681dd002600140ef83a300c647046a7409782da196c32c82752392024404b804507fd47266d0841119b201f427e842a843b132c0a99189043a44c21a3c347029619348e491eb86a236228e3c5df055d0d1e32c8347083a0f8c32d83e706c6102401191c6868f0d1c8f1c4cb029619341a88d80868f132c326830d068e008401180b504e647ba8e4c64d061a42dc6b451c78296195c2ec80b9233f03542fb43478c9a0c341a390b7240d462632690af84e600a484fc41d07cd0d1e186821d8996052c32d86590c9a054c20e83e307ce0fa4014835706c6102410e834704e635921a3c071019242ba10ec64d053202e413980d51ab1054e32690b71ac5052e10e81530192349405b814b02a603241a39027a3b636ba373d0c51ac91b0e6dd84811a250d1e3098347036a0e7424b81b302a603240a590c5204e3594361864d1b0636ac186848116d51b0e1a38153016e06d41ce80c9017a016c6d58cdb099636841f183fb078d0d1e8f581538296087405b834702a634848f091f682a70d1c10e814b218a433c0cd80b7009a054c36181b3036a46948e380ab0d761f1436a909f23c235b468986e71b1d427e6838d611afe1b9e072830d02b91b0e37386c30376054c10e814b218a433c0cd804d213e344c6c780e5061a057436b8d450f6a04cc36591c9233d427e373814b218a35b2373c0b702961b0c8f091e30dcd1b0e1a3814b016e427c36182a723491b0e84f814b068e471c0a9821d218a433c0cd804d01560a9c3615071809a001c03046c38d761f1437a86d5219e066c361815b1ada0c346c746c3833602bc6b68d451b1e41c4186827502ba003c13141bd8d8602aa0a9c34702a606d40de920aa16b343c2658d08837b08740a590c5219e02dc1a38153036646940cd804d036a471c05586b90f861cfc2ec91e10bbe366c6cc84cb085a480c6cb4153868e052c0cd80b7037a06ec0a992090dce47846c7830d1a26351402691888dcf06ec1a3821d02964314867819b009a34dc68390b501ca04cc3735209a18a35848f08d6ca34b469414e8d7f23c2363a8d2d0c51aba35848f091f4a16b341c6b08d7f01ca46920a9c15323c60d1c85a906a82a706f40dd814b218a478c0a990ada3ea363a0a9c1bd23c608740a590c5219e066c02680ab0d721af43e187b50dca1b2c6a2815302da42b40cd8171241204cc8fe84730a1a14640e55209a20e331a8f1c16d068e42b40a580b723c2)))) (q (q (ReplayFast.packedGroup 6 0x177c6b5824d0d4a14640ec46a580e2013421887430e8e1ed439286a50dba018c001834302b9421632d8657037e148c29e9084a45f4314026856d21ea35ac395824d0f861a8403281391a01484e20e84230d6e431404b8071009a1ae435d82670f861f142b686a10e7e1b542ea85df0862484c6c48d691b6e0c34126815d0006018a909c41d0d7a1ed4397804d23ee36041ae84ff074147de27f9236a37734d414e8d2ea1af362414e8d68a10b19345b88c6504c20d0c6ae42678d7a1ed439786bb0f8a1b5487a91e304ce360235bc14b210a1ada845d0d70155335e14d90808d6f1adc6c186b70296335c205908b242636ba845d1bb0816451c606908b1b55335e0d380710d6e335c6d7814b228e176402c91451aa2359414f81df23ed335e35b8daf034e1adc038804d083a10846d08d511b320d7414f80ab0d7a1ed439783a30e8315c46d646b799ae1adc3a0922f241536463e2873699af1adc0a58cd70816103c206921320d5335e0d386b700e2052c0268cd70a2e11cc909906f01561af43da872f0d9636d41abc04d06ad335e35b842320de108c03881a7009a02ac35d87c50daa025c8b1830d02ba039468946b780e21adc66b86a91b2236246a58d7f03520164905814b0bb217748a2856d1aba0a6c91c46a9882210343544d9199ae48f48378d5700e2069c02680ab0d761f1436a86b90f861a840d3809700e201348b1830d02ba000c6c8523d834e025c038814b009a19348a385d90bba01642ef856d228a48f46aa8d47053a0c3405586b907661f0c5b5873f09fe10c291ec1a700e20a7c91cc24123b3013405586b90f861a84031800513e94516326826f1b2b0acc05c4cd78d6e335c6bf84212415335e20586b7012e01c402681a719ae41bc0558d57228a1aec3e287370daa069c20580b1012e01c4835916307b20c341f483eb07de056c6ca8cdf02da011404951458d721f0c350804d000e3646120806299af069c20580710c9a10742108d971a9a0a7c05586b90d761f0c3e286ad0daa1bd439b8d9107b2001c8f48d61235e09bc66b82750105364614f80b100e20fa41f583ef1b22335c8d780451ac2476404a46b7873a1adc8a3920b073a1adc8a3906f081e01c40a5804d034e02ac8a280db24720f9c01180b8a4731af43da872f081e48e48f18d57247715c46de523986ba36a28a2c39d228e41de32b865b0a7a025c3268dbb1a8a458c291907686af0e841ab835d07ce36a235bc6b71b12352c0d4920b081e025c038804d083a36041ae914521ea15c46c551458e5a1cbc3e287b50e6e1af41ec80ab07de0a6c66a91af1ab91ade2078071009a069c35b906f01561b0c35e87b50e5e1aec3e286d5034e103c04b8071009a1cd61d0801102ba0c348b146b7834e103c038804d0d6e1cd4055829f22891cd635b841d081e1aec35e87c50f6a1b543978267226a478a35bc41d034e103c038804d0c9a48dc055829d053e054c6a3835d235e09bc1d08ccf04ea1cd41f786b723d548de02686bb0d7a1f143da86d50e5e099c1d05135a26a15c48a2cd55090233fa89acdb709023442133c1a7012e01c4008835d02ba0c340a94097812e052c8a285130a2e099c89a920b0c26478491ac4b9092544d61339135241548ce05590d9024544d68a280970cae19649179134a463052c842522f8296484a916c35706ba0f9c6d0511782a2445a912c4b90a81473e20785d90bba177c2b691cea43741cc6c151cf874e4014218514584ce025c3a0c42324151b16017835d07de020435886af0f6a1f143978741239d099e04b814b04ce02ec06380c91aea1b148a29179228a366402c8d531b5d451620f8d988d8b099c06480bb02961b148a2917980ae02e28a2c39d228e36ba88dccdb235e3592362c2670192488c04b4267812e052c13383cf0836144c3628da30cae196489a906a8d8b1b1404b814b04ce106c28986570cb2103c6d791351b470f9c1b1802307c6196405c80d503b51b16133809708360f9c0a5851307c60fa41ab851708e645e414e8071034e013405586b90f861cfc35e87b50e5e489428c842b2235099e8bc81a7012e052c133840b0a2e486c3628d9700b2122c6848da3027645148f08da8a28b3424205829d0296353c1709099047a36a46a98d728d8b45e4133830d07aa1b126a9c6110bba48442c14267a28a45e414e8071034e013405586bd0f6a1b2c35c87c30e7e025c0a592270a2e11cc6da922b1aa6099c8f38d08a457052c2898519201936d60a592270a2e11cc0268d9f1a26122c0728123027636d2806d1db1af317642ef843084cf025c0a592270a26146428b847322f20a7403881a7009a02ac35e87b50d961aec3e286f50d721f0c39f830d1aa6077c13383d323ce344c9158d790ba6177c8068d0a9af301342b689f5047a09146bc51e7834e01c48f3522ba44e013405586b90f861cfc0a5922b23ee367c02c9210a3ef01342ee856d23ee36b2915c14b244e144c914c5190855489e20f84231b3d47560218098a28b45e414e8071034e013405586b90f861cfc04b814b228a47546d484230bb2144c2ef8da1243f146421851d580ae45e414e8071034e013405586bd0f6a1cbc35d87c50dea1b5435c87c30e7e1a841868097029647a490f90f5239e0e842b683e907a60fbc23991d504ca145c13a80b10846025466f5145873a) (ReplayFast.packedGroup 6 0x102c02680ab0d7a1ed439786e70d221d048798d0a93bb01740a5864d1a4227746b04d0f80ba052c3268d1713ba351a64fc05d029619346918d6313bb43c40b546e780ba45fc1e9821c8d2f06ac0d78d0e843b01d40268065015615b435c85d50f86177c10e4065809a01d434b90f480bb017403280c9018a482204bd0c10e59017603280c9017a031c04b864d1aea360c88d830d0dce017412789dc80bb019404b864d00ba2382373cd830c9a354417282db15f5019691880970c9a1b9c5b680651b1d1b9e04b806506af482c6b690c501d30b9486f406581d20194155c40b22e903a691882ab01d236ba155c0e9193e01c402682ab00ca0d5c862909501561aec3e286f50daa1b9c6c180e900ca025c038830d02ba056c00780e302da098c13a827919ea336c8ba80470162024264fc1a71b050d5e1ab80e9012e19346c18b6d861a2d4a1abc2ab01d219346a88d651b060a7c13781a704ea2db2155c0e900ca35d2074c0650cae196407485f7081e1034835840b0bb1099e18682e115f503a607482a701d20aac86290ad00e2013403286570cb217cc133920b034e02ac35d87c50dea1b5435c87c30d420d5a155c2ab16eb069c5b9c1a51a090aae074826720de482c074864d055609bc13a8d5716db01c4352c04d047a41f2155c071009a02ac35d87c50dea1b5435c87c30d4203a40a88d6d23660aaa133c0651af603a6918826700ca025c038804d0c9a1a945ba90c522ea4254211841d0842074c64f8d971b3635fc6b080ab061a1aec5b987c50b3e168433a86d50dea1cdc8f4815d07b2003c07480e707da2db41314b7580ca099c352917500ca01c402684230842074c6a68d7f053e08f405586b90d7a1f0c3da87050dde2dd42b691c70ba92dd66a6804d21ee485a352c0651ae210848ba42679ad60a9c6b586a51ad6482c6b58267218a42b4038804d01561aec3e286f50daa1ae43e186a100ca195c32c85f31af60d5e6b6830d16e9099e6b5826700e2013483783570d4a02aa1abc14b0d7a1ed4397835708e6145c3614d6b80ca099c8ba42ab80ca195c32c85f716e9099e13386a500ca0aac8628267054e195c32c85f31af642b4038804d01561ae435d87c30f8a1a8436a86f51ada2dd4186920a96eb025c038804d0c9a05745ba8003001e018c152826284cf108c869814b0c9a0d4413346b79aee12046814267883a0194038804d0cae196435b91f304cd1ade20e82ab218a0194038804d0cae19646ae8d590532099a155c2ab0d4a01941558d6b0d6e09646bd8d5700e2013405586bb0f8a1b5435c87c30d42025c0a8823d00c6000c90591b302b935ae153906e8d6f193480182ab8296193421182ab06a2074a155c64d02960d44211806500e20aac6aa8d771b120a7c11e91c123b10aae32682ab216e1ada133c0ab04ce15b4650c5f70ba90aae20e80b100ca01c402691f301561ae413387c30ada1cfc2ea85df086210b48fb83e91a9636046b783ef07d608f41558cd5233e35f235bc41d00ca01c40268d591aba0a64055923709023402032c14b0d6e015c032840b04c232848ed906d029636ec9088d98994309842058413082e36ac6d08da30a250986205840f081a1aa4835851323c2368c6cb406580ca09840d3921b222d098613080650d6e409c6d784211b31098691880710d6e431403282611b5e01342ee8d650ada360c916829d21f9098613080650d22488c6dd4691884636aa130c0650d6e431404b804d04c201946d7426180e2193420e8da11b0632846b2835d053a0c340558b730d76167c2d086750f8a1b5437a873702ba09840ad40658d6e015c0a580650d22483c88b47358a2e48d42894691a462019435b8071009a1a448d280ab0d721af43e187b50e7e1b2c39a8d6b1b6a36ea6b5d1e12456366a39ac071009a019435b8691234a02ac35c87c30e7e41dc03286b700ae052c8f0900d0a46483c69b469180ca1adc8628071009a35ac34890ad0156482c35e87b50e5e1aec3e286d5012e01c40a5804d1b76145c23987348d230e7435b90c522c61a446c451638296013428b851308e614648e7469180b635a48f786911b4935ae6b59077a416019435b80570296483c27c90769ad7019435b90c500ae025c038814b009a17642ef8d6b21ae483c69a50d789f242148de4d6b8d6e01942ee856d0bb2177c86280570296483c1ce8071009a016c6b591bb01561a441334d6ba3e22cba032c14b0c9a0d4403243dba31a072a032c06507b61a960d3920a87b7019490586b7218a01948568071009a02ac35d87c50dea1b5435c87c30d4202c404b9163061a0574001800f00c6098c11c91ca80cb1adc862809700e201343268423083a10840e980651afe327c6b08d9b1b2e0c3414e8b730156167c2d086750d761f1436a86f50e6e056c0ae91e904c30f64275800f01d2039c8f6826283a7069c0d48d8880cb108c35b90c500e2013490980ab21ae01c402692130156107421186b7218a025c84291bb0d4a0a746c0835d04c217542ef8d8b049a01943e1872b074212046824065809a1a8439f806500c610c40a2802f0a3233bc66a818b03a509861ae829d012e01c4026856d21ea362c395872d049a1f0c3e286a10daa1cdc03183db000609840ae46a58d6e4314038804d242602ac04b8423210a46ec20e80b1029635740a9922f0baa)) (q (ReplayFast.packedGroup 6 0x52c0b580df043a0e748898cd30d6e0864352c2750d4933a603a8da88d6f35cc8df8d030d6e01d48904cd39a1e11f24eec64d04e6277264fc3d521bd1d0626484c71fe51bc66a78d0919e608f4170812d213110960a586130356068434b8cfd0a2e144c2988492843b052c06280c721de334a032ccff19d2447c8ff4031806201848ba403180c2052c026864d016a102c21184210e821a5c032816b004a037c07582730dce08746b88d971a0e33c403a8031025a02ac35c86bd0f861ed435086cb222a017c0908db51a990876030864d029601940b5802504e61b9c07584230d2e02d410e8da30ada1092373d1f3212a3562212cd531b5a35946d08d7500e6364a156c03124010876326814b00c201940b5802504e603ac06f84230d2e1d04205804d2432327c03980ab0d721f0c350821d0e8235446858cf51aea04b488a421d80c2486421186970e8219340a5806502d6009413980df01d6327c03982eb1ad6437a032c05d08461a5c3a08421081602c40268d1b1a463494690829900ea087403283e907d60fbc2b68d1f1992011404a827505590186030920b00c210940a586e708f91aa60268d131ada355c0d582e10d521b343d086f1210209146de4d0f8d2e19340a5816b01d6037c0268d6d1b761aa4039906d0d9a1e8435f80ab018a02f423f46e78cba196c32686e6884b01846d780b500c2052c308864d1a1e489c801847d02d600946d18425181a15fa212c3b10849400e68792270d2e018483780c90816052c026864d08fa05ac01280df01d609cc4ee83cf181a44c46a68d0719e201cc170812d21a92776205804d13ba327e205804d00b6327c6a38d0100ea0b8405590d92259354e064840b009a019464f8d459a1233cc68ac073006204b483c4d0f80c211f45b580b50c9a052c0b580250c220e742bf8da296d719340a5816b004a09cc07580df16d634360d58d1296d747d4064840b009a35b44eec07301561af43da86cb0d53355c0268d1319f21a46170912a88ff351485f8cde88fb0174695426188fe11f47f9406180ba052c32e865b0c9a1d041308d1d214a05ac00f80eb0d5201746828d1d0c9a052c0b580eb19de04b48ae804d0816107421184211b0236246bf835d00c1098602e814b0cba196c32686911aa61a444ee82610bb201740a591e122f2348406d82b50566464a130c26101d127762ec8741073a103c8a3916300ba1a5c86285df0e82052c026917901b60ad415991931a4e471468a469184c21d0402e814b0c9a184c205841d0846108434b89dd1a1a34943488da102d601d4685849701be12045b583431a1d277602e84230d2e108420580b50e82052c026864d13ba3484039829d02d602ac68380df01d61ae435e8cf10f861ed409686a10d96048481382e11a99343602e84230d2e108420e840b04c21d040a5864d0c26343464f8d231b4a01cc14e816b1a12125c06f848116d6343e1a091209a1b343c86284230d2e102c05a8741029601343268d0d02d6009406f80eb1b4615b487a80650e620a743d08d691a0233ac366848123fd368e17382369a1b343c862805d08461a5c20580b10e820a8468c829d043a01941f483eb07de15b468f8cc90baa011404a82b11a19343e02e84230d2e10742058741029619346d18d4f193e348c6d2829f00e6343a6d1c4230d2e102c0a5864d1b4605ac012827320060a7483bc29f1a8d400e1ae80750e82013403280ab0d7a1ed439791350741368e02e84230d2e102c3a08d17053e0194346c5711a5109863a0805d0296197432d864d04c23474852816b003e03ac354805d1a0a3474326814b02d603ac677812d22ba45fc026840b083a108c2108d811b12368c6bf42618e8201740a5865d0cb6193434682611aa73494373d0a502d6007c07586a9a00602e2130c7410d1a01740a5865d0cb61934373826123c23484852816b22f203ac80142618e821a348a38c0d00b21b9c2ec85dd0ada098414e8073029601346a986970d5202ac35c87c30e7e41dc91c8d4ea0ef177c3a0805d22fe0f4c21646e78e821a342ec85df0bba15b4130829d00e6013420791630d2e02ac37386b90d7a1f0c3da873f0e5e472421692031b491d0602e814b018a02f40648d3b19b642fc692468d80ba108c34b8421083a102c05a8261053a01cc0a5804d0c9a02ac35c86bd0f861ed435086cb0d1a409c3a08d250d2205ac68580df01d612048ff8cf4a04f01740a5804d0c9a34840b58d07004a037c0758cf1006204b4806c05f024236d611c82d504651d0602e814b009a19343738d231b4a05ac68480df01d612048ff8cf28d1b0984039829d08461a5c205804d01561aec3e2868d084210746da8d6b1aa21d046d04db580e601748bf814b009a19346908d4d1b2e05ac0ef83d701be03ac00a803119e135ae02e84230d2e1074205814b0c9a1b9c6918da51a9e343e0b58d0901be0b848c8426180ba052c32e865b0c9a35ac68790c51aca346413090a502d603ac6da91792007035406d81989b6b017468c8d010c9a052c0b580eb19d604b4018917f009a10742118421193e35a44ee8da387ae018624080610742363e85886a09a1f35ac0a58d0f228e17742ec8059073a15b48a291311aca351c03a840d053e484434b92389a1f35ac20e84230842343c4ee8c9f0d2e0a7c3a04d6b817a032488d474180ea) (q (ReplayFast.packedGroup 6 0x2ac35f87a10e42069c01891dd05c2329a02ec05d04ce347469591b51a46349420680b70bba15b46948d17006232a40cd83d701861b0c66443d7853e0144121908e84cf099c90591b500ca099c02e80b70bba15b46c58d831a9636040188cb307ae3354361c03920510f5e20691ab00a201c40cd80c3048627d2133c2671b5246d417582670d861a346b6830d0cb2196c6ab8d1305c21cd2133c05d033602dc2ee856d04ce353c028829f1a120b840a981df04521bbc3da871f23b9099e8da82eb00ba02dc2ee856d0d8601c40cd80af0062196c32c806507ae06d43788741061a1b3467f8cad1aa234b402780e50072103406680ab0d761f1436a815702da099c04946cd836a0b6c0ef8051016e17742b6819b0cb6196432686cd16062bec11483ff07aa1bcc3b886c101560ef410e4741836a01c40cd80af016600c46578d651a5e351c6808039081a033402882e1211608e403646f18cba196c32c864d080a06543a0830d0d9a20841708d511a5a1bc466748218c9a33f468586f1198d1d066b28d2f1a8e334468083ef02e20b844b143d785d61b0c1ce80310cb6196486f8511240e0f5c186873584ce1b32378c17107de25b2376c6570cb614f4018864d0a2232f465c8cab0a462dc2366c64d16062bec1e98af68d87017405b91472416017405b91471b52017405b914705d61b0c0da86110b0e197432d864d1aae344c6cf82e11b7a15c45808b37236605548d7819512d11b0e175805d016e451c36183d721bd1b0e30984970d8e2cb43618d9e8d8f132c6dd405da36a017235bc48101864482354d1050105017602e8b751a3a01e60d58cfa80bb433c02e8d2b0d521adc9058da905d601941ce868d01b201e4362c2db0d8d0f5e26590b505c2355203cc30d0c9a208457d8b0307aa132c68983d701ca355c6dd922703be145c23991e702521b3436587a10f6a1a4c37b86d7002a098c0ab802d00f209d40b6809119bd1ade02e920b0d52017469582eb061a1adc36286c785ba33fa362c2e11a251ade30885870c9a2c046ab923b1b3d1aa602e8d6c84cf0ef41ff405d85d600c41338d1d1a4632a468c805501b21a9468b8cfb05c2338c2d0859f19321934309805d1a42125c693848115f22cb4351c675060e0c2c3a042678d461aa402c84210bba099c1d9851684cf11fc13346a985d6184c02e849704ce1aa46c08d4b1afe3624682848109960b7c59646a98c26017424b864d061a437c85a86a91a9e365c6d282e109022be2354c613092e196c32c864d216a132c6aa8d9b05c22c0c57c83d308f62bdc6d883c107fd099e17580310c9a32b46538cb30a22099a351c2eb006232bc6ae8d631a8e340402a80d905c21a8c352c42101711a8e680861300ba358424b8d690902132c59646919b1234d432d86570a7a360c2918c648d1b00c4660447f81b202e223ecda1019a34e2212cd83019a34d210ec0311956033465c414b9ad203a626580e880cb019414e829b1a95019683b8d5c80c3416c2ea405d8846451a018d23100ba052c32680311a3a05ac01380611b020f9c20e920a80c301740188d051a3a19340a5816b01d633bc09680df003e0094030821d22ba01d40328d4b218a1b9c9058357055a06b48a78d88855b013415680aa86af102c20991e11afd0ab602686b90d7a1f0c3da86a10d964032032c07500ba00c46828d1d0c9a052c0b580eb19de04b4852816d00c208748ae8d6f222a1a8c3e286af00ca067c69a8d83217e33541f7808080cb01840188d6f00ba341468e864d029605ac0758cef025a087488a86a10f861b1c35c829700ea037c02680ab0246102c20a84730a2e3622018c0610062303403290c50dce0ab41ab8697083610921abc14b0c9a11f40b5821d004e03ac1f3840b009a35b46898d1519f10ab620e917480cb0184018921900ca052c32682ad02d6009c1f38b6b1b5d0ab690c847d00cb303402e814b009a10748c483e7004e0d8c82f8d1f1a36348468b8d190066031c11e80630d421f0c376868d21ed00c60188d0d00620194835803106ae431423e864d029605ac0758061043a01748bf91f5009a01d468982ad01560f5467c812d11d90ab668986b90f861a8402682ad19f10d5e0188d0d00c200c4032906f08fa19340a5816b01d608741ab86f121d90d5e018906f00c211f402e917f08fe096434883d506ad1a4610c827500ea19340a5816b01d6037c852816d043a013405586b90d7a1f0c3da86ad0d961a4435291df00fe0a1c66746a580ea1a92348c04d1a0633b43488d4888ff19340a5816b01d6037c35440658062018403290c508fa0874686847d0c9a052c0b580eb23ea0e74889804d0d6e11fc6a28d6288ff19340a5816b01be47d41ce804d0c2601d468980ab0d7a1ed4365847f0a2e144c23984930a62462c091447fa3ea013403a80ab0d721f0c3728d130c9a052c0b580eb214a05b491186c522ae071c23f46b788fa19340a5816b01d6037c1ce9113009a1adc03a80ab0d7a1ed43658d130d8647fc67c46b7809a358c6848cf31b4a01cc0968481246501961ce803108fa019434b842516d6488a032c061006241bc23e864d029605ac07580df004a08741ce861313ba1cd4018906f00c211f410e864d029605ac01280df01d627741ce9113009a33a405586bd0f6a1b2c032803100c241bc23e8ce90c9a) (ReplayFast.packedGroup 6 0x32e410e840d01561af43da86ef00f208a40ee81df04e632ba03cc0310ada17742108cbf0ae232d202ec03100ba01e465482510297015c833407980ba00c40a58cb304a2052c02e807905ce00c465980d704c3015c119801b00d9052e02e814b04a209820adc2fd11b5052e0a5830d02b60b9c133864d1a260b7457a42678c9a0b9c86f914f216a099c8eb8af484cf193426583091aee452c4e8426182960c340ad864d0d1a2d4c018914f0a21052e02e90c5006232bc128805d00ae01e40a5801b05ce08ca0a5c031218a32bc06b814a82b701e402e815b04ce1a320adc05d00f20984133815a86130b7485a426784a6015c01e906082b70c3406d803102b614440da842322f1098602e8079218a00c4657803d00624314657825301b6052e02b806c80f3052c6c0805d218a433c03c920b06ae34d40ce8d6f0196431437380e91afe014c05586bf0f421db435d87c50e6e0d746ae8c9d0cae196c3268d8322ea108c29e8d890996148c34883d916e2141c2cf85a107da0c241878260829701e402e90c50296358c1868267229e36a2132c1e30425052e02e80790296094402e8079029643141328d6d061a0d1c29d805700da196c32b80af01621cd229dc6450d990d1e32d86590c9a00ec01c90d1007e44e4203897112ea0f4c4b6426580ba03a403c8657034e431437390cf0cb245d421186cd0a760d1c39086bb0d7a1f143da86d50dea1cbc8f48ca1218a03a429d81a70ada191c1d18d9b1b3234dc6ce84cb019e178486b414ba18a052c8a7868c80f3017403c82650d1911f61d9849284cb195c32c85ed01b2094c15e407980f20174018842301d217642ee85df0ada09946598d811a6a0d5c6c184251afe014c1ae83a30e561f0c39f8431085a14941f58d85078235f2132c05d00f2108c2ee856d0bb2177c07490c5219e069c1328d631b4211f46cb829d00a6103c05586b90d7a1f0c3da873f0e5e10c48d083a684cb069c02e8079084617742b685d90bbe03a486290cf03a6094c06c82b70d861b1c13286ed1a76030c8c18ccc8ddb033405f86ec84cb0c3414e82750c8e069c2ef80ab0d721aec3e187c50e7e1b5437a8265233a003c002815d07a61aa421686ed851a336a363c0e9009e014c68346c38c8e43146978d651ac20334029835d07461cac3e1873f086210b429283eb1ace0f046af4647882648720e9c031195e087465c8cb5053a1034029835d21f901e602e90c5219e074c03c8d811b12132c9058d89082a00c465980d904a634d4862805701d2360c2128d7f210a014c1ae80ab0d761f1439b83d907d635f401f806c80f3017486280791ac60c340188cb701b2094c6d28d3900ae196c32b864d0a7a3684291806d007600e4868913912e501e602e90c500f235b4322c30d0c8d01e60e9805d218a433c326807901b203a429d86c30d8e094c15b82bd04ea177c3788645019a34bc3768d408de319346d58d650ddb132c5b6464581561af43da872f0d761f1437a86d50d721f0c39f860b0cae191432686ed1ad236dc6cd830d23d22d7c1d1859313b51bb626586ed165e34ba376c30d233a003c0ae46c7853a46ec6b48d6509964212361c40b0826483229dc6570cb614f432680531ac2366c6cc8d37061a148c41640e98842478203cc031195e0c34376405d80ba03a46918d1b1a4a345c02880751a3a486429d807907ad14ee35e87b50dde345c68e915105b6457a074c05d01d236043788d4b1ade0a5c02880710a762dcc0da8d83019e10340188cb307ae1ae43e1873f0d8e1b0a29dcd6f1a9608ec6c481d3052e01440388d830a761af43da86ef1a0a0b7c8d582208de303a402e8d811ade34d40ce8d4b052e0144038823b1b0635bc69a80cb0de21ae43e18705055e1b1e2f08d8a8d87035c90f81d88c8f19343638b5281d346d432b805d01d219646bd85f31ada0c346d7864d21662d72074c64d216e03a22e9c0cf20f90d1e32d86571a6235dc265853d0d8635d2074c0e9016e176432b805d23a503a632680e91ac60c34172834715e914ee06784110155099e3268b530cb6195c6d2850309fa2d4429d8b5484c71afc055415b8c9a2d4a0a5c0310c9a32bc2888b6c81d3017490c81a700e2182c32b864d04ce052c6a88d471a921034067830d02b603a421185130a62174c131827505ca191c414907d15ea0bd45af45d39a92351c6a8865d0cb619643268293080a333c1f78279145903a60748d5482b7052c6a3830d0cb6195c3268b5309961d046aa414b80ba099c0ad914f02950f5e206911c84c700e406b865b0c22195c32c809507fe0ef42fb85830ba5052e0289219034e0f5c0a5830d03be03a46d5840d01ae01c46bb80cf01561aec3e286d50dea098c13a9101219a05b467b80e302ad0f5e32e865b0cb21934149840507ae0c344b488211aea36ac13c84cb145d25a60748cdc904319341f78a2d16c209e42658d7687af19346688d691aca132c1f78b6106820b9458e415b80ba099c90c865b0cae0f5c0ad874188461cd628992250a2d056e0688051034e01c4366830d03be1c8435d87c50daa1bd41318275220205b40ad815701ca42d2390c6f11aea34ec6d580cb23851bc620680ab019e033469846cd8cae196c29e8d2f1ad2359426586c38a462ec21ebc2eb0de1099e90c81a700e200c46568cb9195e32c402880cf081a))))) (q (q (q (ReplayFast.packedGroup 6 0x15722afc61b0abd0bae31082ea8e131ef43d847038f7a1e3a37fc7bd0ead1bf63de87848d471f2c35146f58f961bf2379c7c321d11a263e186888de31c9c38d46ef8e4e1c3a376c7270e051b8e39386e28dd71df43bd46e78efa1d92372c77d0ea11b863be873c8dab1df437046cd8f561e6a365c7ab0f211b1e3d5873a8d8b1eac3c3468d8fae1a32361c7d70f291b063eb878a8d7f1c943b946bd8e4a1d6a35dc7250e8d0b163b882c48d731dc438a46b78f421c4a35ac7a10dd50cc63e283308cab1f4c32a46af8fa21952351c7c90ca91a5e3e386548d271f3c32a46918f9a1952304c7b30c111a363d6860886631c7419842c58e120b1200ac69300291a2634480148ceb014466b464b81ca013c861464981a200e4841464580aa4182321c4f52089183e310864a8c17015c7f2423380ae08ca11bc057046d08d602b823488d71894235456b8c4615aa238c62508e111b6312846c88d31894234446f8c4a11ba2d0c33b0c1d167e310864886431934190431d8c9a0c7218cc64d063102ae1e780aa806300c4892453b80ae3f5a288c0311979131e0188cba884b00c465b43d7806232c21eac031195d0f460188caa877300c465343578062328a1a3c03119650d160188cbe861f1a1c33941918f561bfa0c7c1910ce2063a175c4bd0c850b4e2e4838907fd0aae29881d484cf01641dc425b836a145a10ed0dd0e3d074e3b8872282a70b7c84c414b8dde1ed438f40aba12e0172036c4ff14bd0186392873880bb00c403082e700da32dc6b98d0923ae017412889d30492369a02ec05d05ce0184326806d1a12475c6b98d8115ea013c14c815122e2353c8a9814b1a7206c485f8cd9018202ac0a9414b80da01846b991531a9e01741738d0923ae36043268af5104e06ac027829902a245c406580ab1ac6086413a90db055636a2055d08104be41fa036c05d05ce0184018864d00ea01b40d890bf214a05ac0b68183004a007c0558d05196635bc66a8cef009e035c0608035029643146ae8279241601fc07483570d6202e411b8d7f0f6a108c2b6872f21e636220a5c05d00da06c485f80ab19aa42940c18cef006a341402780611ade19340b5802502da01d46a582df047645bc14b80c1210209e435a40ab80ba018403681b1217e42940c1815105ce45c486f83d507a602ac86286e70296096c16e830e8297197432c90c5052601d43268d0319c2331c6808035018209e41a38a2b068a1aa2055c05d02a20b9c8b8806d036242fc32d86590d8a1014187406d80ba0b9c03081d300da08e40558d351ade45840a88d05033e013c03a91710c9a0b7c14b8b0d15ea0f5486d827504be08646ae40ab80da017403081d304a201740a882e722e2018486f83d500da08e40e980750c9a0874362921904ce052c0cd81b905a60bac1e883d7216e02aa1ebc19b1a5a339c87c80e1025e4742055c64d019641f40558af50d7a097c3da8ceb0d9601921e8c05d0cb619648ad840485d7437c3268c9b236e35dc2cf85a10992131c57a8307061619d47f942d399fa340c06583d0829705448b882670a22197432d860b0c22196432690a502d60094075819905a6023c10b83890ad501b602e806103a6144402a814b20be02bc036425b8cb61964202414b81d6052a0e9c2e7006232cc6588ca704b60a6416e81d313a6431411d8cac84b701d411c815104b600c46598cb1194e0f5c14c804f035644640e98219218a09d41758c9f20f90f5e03a81b1214a060c0b690bf006232c465391291946329414c804f035600d4212807f0d5e1f1435d83d719711096018827504f20864657434780a6341c0748d1283a701d40188cb12232329c655804f0356074c65280e102560d1c0dc8cbd082a02ac35c86bd0f861ed437286cb0396048409182d509f6437a1a3c031194e013c03a90a502da071c37486eb0f6a1e8436586bf024602ac239840b082a145c65e41d3806232bc6588c970cba1964326915b01d6328c149905f04f228fc51b81b91456167c2d086a31979052e28880550cba196c0369133015e0d1a032c0e102560482030c05d00620184862814b04a60b9c6598ca7195e019414e82dd036242fc06d84251981052e0a5806080cb018402e8031196e01946604079804e0e6a032c0311956068403a90c500ae193407481d30ada17746d180b7004a05aa030c05d006219341758061036205ac012917300ca01e429d8255196514ee32681b102d600948b980db217e05448b886c5084a191203cc05d00c206c485f82eb0cb6196403c8d051b02352c66a82df1b0610141f78d8b0486275203cc64d036205ac00c801f01b642fc0a8917100da01e2212c64d02d6037c00f815122e2196c32c80b9080a102c21184210d2e0c3c6b18d091b4233646d28d9700e61ada187c30f21bd01e686f80310cb619646568cb7194e0b841e98405160d018602e821d00f234146c08d4b1a6a067c29d823905be109410c82b100c2482a212c0751a9601946ae90810de61dc43608d83084a2bf229dc0310a7632ca323c0d92105191632d8659080a36a4133c26721bd14ee02a80d900da144601d865d0cb6193469e434783324292133c3d304ce0b74583430f87a62c1a03cc079061300f4814426799fe0b6c583421d809e014467f4079806232b465b8cab194e0a7c0d082e1198201d402880310c9a) (ReplayFast.packedGroup 6 0x15aa66cc5b70a8e33642d14f5d80563f64235810503a13cce26c84fd09993c362a485a29dd30cf42e6808f05253b1e1bf8391005501e600c8078808b011404c47cb8f96018a744c7491cdb1d542424e4789d203e46d04e3589c2187416183411acd367e2d98d9e9c4738d471383eb1c4538d61f783f11dd138c677082df1ec138b668f8528897712ec8034ded9fba19e26dbc5c30ce536d627b84048e1b1b143864db181e6065a6d7c4ed096632e26d5c6550dc605fa6d4c5470abd369e2cb855e9b4b12a46d1c43908a9368621b849f08a9367e2a3825f07a616a26cdc6930d36178a6ccc6930d8a15726cbc6cd0b49364e64e85a49af7442c33c4d67864e359a6bbcd771af5362e21c84fd1ff1362674481751c9135de6bb8e7502ea38d26bdcd7b1dfd361627e84ce9b071a7422a4d8182f605bc7184d7f8872329665286909afb33442294b6b8c322daa6bdce6d02f638b26bbc16f02e2383a6bac1751c7535ce0f482349ae342440904d6f83c6093c11a4d6d8b6a35ae3518d698fb2354a6b3c5b504be1a5c38b83109acb07b430b4d638cca197c32b8d618c2e07b48124d5f8eee14a26aec5310a29356679981711e19355e14f81af21fd35561f583f31c8d354e31886789aa3036c6a7c1b30171353606d8d4b836a02e26a4c2811a8f07941354d45804e34547ec81129a8335046f682411eb93506124823b048e37a269ec5b719f534e63ea87b6960713c4259843f160534de2a385629a6b1794698c69b0f7d25a64b483a08277386409d8e029a5f45942674d2d81a6385a694cd291cb134ae1f780809a4b09e46924d29881a394a693c047022d349603f91852331348e2be82369a43069407281569a3f1bac3574d1d81c203947024d1b809e48ca68cc0e102ea06940ab91b90245345e025802a9a2b155430b4d1381621762044c0890525343e19d904e9a1b1694685c33f04b20c62684c6e70fbe1d8c36685a30bfa19da683c25f1ed5341627b808f0331340e3298cf909fe1d24680cfdd0ced33fe329849b209133f616e8ec699f715142af4cf9886e126c22a4cf78aea33ce360878099d710dc6754cf18ca6126c27f850519df14a4676c6eb0fbd33ae24d850508aa1d343ed4ce98b321902673c4ed08d1046e3409040822b046c00c811499c70cfc2824ce1870e11c266fc46919bb18542b54cdb8d9a326266cc55d19af1bf43cc4cd58d0219ca669c5c30bed334637286ae999f13f426c8528999b1d2c3c1855d0c06114a664c08f0811169e2da86970d86169a663c0db0a6e06d480a4cc18d0a19ca65fc6850a8132f63498cbb8d9a16a265cc43f08d532de36186fa996b12fc2344cb3893214da658c33f06351b5636a86ae995f1d2c27f87770a4d32b633786650bd932ae27e84d099532c0421c8ca78ec232963a6845499470e242044ca1821611ba64fc5530aa200aa64ec6c30d2d326e253845306ea102264cc5af0b4d325e19a86729603136c5804b75839e073405c4b738dda09f25b6c4bf0a6d2dae8bd8640965f01d40378b2e96c301d40398b2c96a71eec3cc4b2f88520fd2596c5470b512c0e086846a960310e42694afd862e45b257dc0510e6643ec84990ff0016088a57cc0d301712bde00c820e8c1315d4365860894bf0f8c1f3836303b528be83d872c945b0e8c6c7806293eb107c0d8848d18a2073c287497192e237ba4eec04f09021c8c81081288d5b00d402780bf13ba019486586ac93bb05ec03f49d585320d224bac033018e092c0314973853245240e9834892e30a646fa496d89e206624b4cd8f10bd14fe16e81208a7314fc331853883cf185c0f3802b0aa2085a416c1ab05c20482410c0c3006e0fcc04147d7897214da3e9c47902511f462bb86168f9f036c0e8436b86da0dac30b47cd80e60a7485547cba10e088a3e4c5c50bd91f1e1a8833720491f1627986728f870c340d381568e7b0b1c39e47bd80fe1acc35a81c68f6b06ec80947b3870e0ffa3d8c4b5087e415a3d6c3590741191601e86448f57088c00983a28f43108c2ed479b85be192a3cac52503910a4637384cc851f0a4414786728a43148423c81c9231a048a3c8c48102511e3e08181f100551e2e1b082668f0f15b413347858ae21df61ac83a28ef70e242b5418d831a02423b9d0cb0c951dc620786f28edb00f4841476585aa0d4a3adc36706ca185a3abc05f2122192a3a8c0d70076420a3a3c6af0dd6149a181c3030b1e1c9a3a0c1330c951cf613a820e8e7718fc18146f78dee47341a44739a24e018a156c05705591aa603786a88e6f01444fa473580ea364a345c0530d151cbe039919c8e571044597472785320aba392c29f23cd1c8e20a90f28203038c0804065833e0192390c19f23f91c760cf91688e37103c8f1471580de47aa389c6212011018e026806280bf013402f45618c3615822b1c61b0ac5055e038815684430144110408380de020a0acc07102b10576038815c874b014c1d243a380a60e8a03fc06f00fd0e8602983a08753014c1d443a780a60e9a112c051044908a6028822884470144111422780a2089a094c04f0251048e0278122824b013c0924127809e049a090c04f02410f6603a83d8810301bc04042cf8c3e0b3a22bc61d08ad116e30e845a88b3187422c44558c3a1152229c61d08a51c3e7ed89868acb186c2b2455d8c36)) (q (ReplayFast.packedGroup 6 0x6ac29f483589b232aa395c6850bed1c9e2e285f68e47033439540cb81961c9a09fc0530e45040609f8100901b13b465a480b84a2445a1adc40d06b5201e0dc90d68acb13dc2b248038b6234da3fec5af1e191fe62c48d3c8fef06ec1a947ef89c233e2032c04f00c91c5605e87148e271a0c389479f8c9a05a40138167016e0f9c0db805c8e0312dc84344bb8d0612ea147c1b918a101be3fb88150c3e16b414787010fde1e7c037807300ea0a2471e47ef851e1c0403780750b8e01cc8158e3c8fc30d8c2374701902a1fdc3f7828f0fc20fa403780730e021fe420e8e3e8ff3205490187e08e0309b401483e4851f20543fb88030c3e16b43fc828f0e021e7e3fe880c8e03202c336866101a614f4380828f0b5a01d403780730b8640ac7b78f6d1e4a148c403879f10d5202e41a828f8cda199c3308659051d1fe640a87f70fc20fa43fc80b101a20f841b18369078d1fe63f083e90fde440c04a801d00720f8420c83c68fdf171c42547018fc219b42d6807500de01cc439880b0b860cac437827d0df61c043ae86e107ee0dd41bb8859101221b43f78469087e1fe2404c66d0cc22db2401c7f7102a16b4038807500de01cc27c88091006202c13e86fb0eba134443247ef89821fba401c8150fee13e4404861f0b5a01bc039865516e6200a41ac7e107d2010c04a483188360f8a404c32b1016200e2d6807100ea20c440685c310122d843ce86e709a2200a418c5ad00e201d42e585c710e22d843ce86e709a2219a405c8730b8e202a407c4290a4d1fde40a87f7108d1fe603a88631faa21923f7c87705fa1fba3fbc7f9101e172c3fb480f8fc216b403a806f00e6203c2d4879d0dc21b9c59783f71062210c42083770cda198429b84bf106920c6038807509f2134441e480f8a8e210a3ffc75d09a51fe630f807500e60cac2d347e18fc2172441847e1908616b403780730fc21ffc3fc85c510e620343cfcb6106562dcc3cf47f98ffe16b403780730ff20cac429827d196e2d823ffc5c70b9a21523f0c7ff0fc2173441847ff8c3e16b43fec06f00e60cac7f6827c8fc319842d687f910162d842a387990f3a1bf43a686e70fc2203c2ca855e8fc344ac3fe82eb0ffe1f84896c0fb1b4144ae0388075201a10d42698802a25318cc33b5125896a11a288fc33306314476012801904290636069818c945b28b4112511b826638ba88cc0c70d154246848885ea22f00f48d3511586660c6a889c24f20d10e961ac83a48d1728b43455105884606ec2895101865225ea4c7c4db131d43f61bb8d36a16b42d487e85b90b6e301287ed0b5191616f460850b58b5e16cc2d88c069e0b29642dd8c3c931f13a4273898e9b1336247874d75a16a35d478250f99cc237540978dcea1ef13b42354dc9828e3722879c54f0afd43be8128281205943b661d8377181d4176246905ca1d31494218417d89be05f286fc6170eb6436e2ab802a8d3f18a434f867686b70d6c1f583d8a1b307a413650d78836144a869c2b70b8e0af2854c4f1067a1a1485450d1a1a22e5c24e8bc4a1a3126c2508ba0a19f078c11b4cf78a8a33dc69e50cd8532033c861c5e122a9347e6e781391ccd1fc624f84a3094a30c23f6c5bd0ab91fae3f680590936129c3f587f1092a13e4059452d89b610e422943159a3e14b2142c31505092bf616a8afc8f7b02fc3de50bf8892185a85ac17b02de38ca859c4810245419e27a8cb88e3b15ac30a846e875315c411f829701962bec1d4800d0026419a35fc2e10e391a5628386bf0da110be34a842ea15b0164855c615092d1a7634e8640802f007c00b8339067a0442854c5c70ce5429605a805700aa008c1f38dfb815610926e2cdfb07e237126d1c4db1b45422e39890fb203e43fc00481229ff7151c2d8855e9e0318542494e378c4e3fea717c29f244133260cf8e02906f20dc78081751c6d20de0bd816f1c5d20ce31486768acb173466444578b7e1592059d08b097a1f9c8528139214a02cc05687e703b2422c24c805900aa425c854813f09820f1c4198375106e18e421b8e8908ad42a605a80b30a2a3afa516c013000a28b2852c0b3016a015485285151bad42963f39097023e20da84bd077104942562e1856aa11f10dc229508b80b201541e5508780b2421621f84929ba304f46e85081826a37226e5cdd1025e372a730c149028a04e4730507f845242740944d05867a3412836d06d206d3fee19d8ffaa0f30a0415b507780ae0ba2838c05900ae41be2a78582a0db1d543ba426184a60982835c6a70e6241c41d049d583422752833c2970e6d054e09c81528d171a2c111506184e609b482fc33506351ce639c87429a4b02dc05881d88e5f02c42ee46f986c60f7a0abc1a1215101fe186827900fe055c001800f1a4901fe36d86d90df21acc397800500fd416e19b8ffa82bb132c0ae4d25852a3492824c1a501ca04a2822c4450beb0dc430b45f18be219842fa496d867a06548b5896c92b32dd480149058d261b342d148c18d9a1d8a443c8c1120a221c07d899e920b03dc07e8904918323044ac80f9157140a63158640a04f10fc30b500d8982415a804c5470ab9400e278853c9fcb16bc27e8fe50c0617fc2d1908d0ced3f9627e85af1a123cca7edc6290c81113e301844f0ac533ae2708cea9faf19bc33681950326010404a4f618a9e) (q (ReplayFast.packedGroup 6 0x2ae455f8cbb15812b962d4854719322b9256acacf15ae2b5465dc59519b12af619e84f7079e18843398683157a2a648c985a90a8e2b6465d8ae4a32710e4047833d09ee0f3c8c94cd9a32233628c9c7990f3a1d343738b0102a2065c079845923230dd42b24c779a6e194412c8aa122d62a544b6833d09ee193466a808f079e2a6463b918b99362a6a63bcae718ee2b828c4c22f0b0945ae20e83e706c615928abc4f7067a19343118673011e1a142b28383072e02d605a83e6a2ab15ac85bc37107cd34de6ab8d36872f13dc1c1839707ce00ac05880b702c207640ca4d578712159269bc259079e355c69b4c9b887213dc86887610e9a326a6aec15f01712cbe5978d5c85670acc85b514587ce44ae1b883630ad540fe20e85ec859309cc01483e6856709641e782c9056640fc69e4abd956a44ac55e503fa07e0cb46d5897d0b562dcc4c151358872129c868916b0ec140fe5508a990b562dcc54f49b1a2ba2a92159c2b304b20f3c81f861f136245545ce49b1a07e187c15989b1059209641e79135228a32745b989dd176e10e48ab87b90e9611548b9c0fd1309455e5e7914f8b1e40a28a2c3cf17aa2dcc5dc85ab17a144d630f8259079e2f6464e8bd6937b185424745ab8c6216ac4de86cd067e45124dec5ab0f3a1b9c4de8b00a07f0f3c12c82b3136244cc5508c9d15452dce1c48f609387163c7ef49879faa40fc3f742c993620acc6068259079e270c4c391570c3e453c5b9861f226a32744be82c91301453e30f914f22bb0cb44c451578b5e457464c86cd0fba2a943148679067e26f48ab49879546261c89ac32d2269270e5ea8aa1173a36ac4e18bc91b56187c2db859521fa277625588f49387187c4ee8c73138610e407e86910d2e1d343ae8455099a1264281849518b945be25c848ea2db10742ec42c9993218a42a384390f320b24384516b8e9a0b3422a505fa30a31ca67bd0d10872129c6534cbb9fca2b3a65acfe515ad31de65d90d098d3187c5b0898093630acc6069173016a02c41ee904113620e248b549bd82a2417a4d8c6830cc609a46068259079e26f4204808d005631a48b7861f196a2dcc8b689b1179531a65508b9d1b56187c5ea8c6918ee31942db84390d2e1d7426685031ede313a634cdab0c3e2edc86886e70d5e16dc5e449c18daa06024dec683079e0dd44e0916f0c3e32d45b9916d136226f463480fd231527065508b9d1b56187c1ba89c118ee26dc6329189190127061ba8dab13822edc30f90d108721d84373874d0d5e116407e8cf6938331c44e0918ba1a210e481f8458a2d707fc8b54cb58c3e32d28c4c5b701fa10e46688458a30b3fd4868516b878e00f48b5518389fa43448b2917f8c6219da895cabf1fca2ada4d8c61f0b62151c5b085a9065a1e7489589b0a2e745cc820517b897a123a8b9c66307ce0d8c8b8c287081145be54d8aa31fca2a628b6cfe5193a0cb44be514b8c4230f632686169383270407e8c3c9d3f3a0c75385231d3d21ce14f8152878b420c1e242b38566107443986630bd944ae37390d188723cca792c02b1957111c30b4873883a0f7405a887312db1a142f648738be20a0c20482b10c9a0cd466a8c0d04b20f3c89588731e4a0e244b64ca98872452c580496d8c3e25b48988cab20be32a424c90d1094e12545d74cab867e3dbc6554ca982a232a2792c2b10c9a0cd466a8f2490e70a0c20482b10c9a0cd466a8259071245747b78872a29740fc229512b85061024134912a989b140c6264f6f888e125a655c61f22623dbc1968cab0c3e0cb407e8b612295458607e80fb10fd21ce4398a9a856745841f3836305620acc00e8c0d22d7420c1e35161850e45824b6cd3d195521ce43b896d10e62a72654cca91edd45a62d88bbc9953187c19680fd16c232a45d951638eba1dd28b0c3e706c6458266ac62119a94586204915f8cc617da8aecd3d1a6d456e342853ca2af2a6454e8b011977151c65d8762a2ab32745cf45ab8a9216aa8a9c5950d3d45462618536a29f2d8464e8c8ea29733ac5d351498d9a45163ee8678a2730e241e351358c3e38f2899c6190c3a2b0266dc397081132d68998cb516c21a4c66d8c78a26344c4899c32d12fd44c65de861f16c144ae1c5802aa22f12642cf50fd8d46435e3dc8fdaa0d72d4c8144b7396e634f45b0869319b630d2813ccd70abd3dbe4c48f6d85f624f2792cbd71c7f0bec4f64e3d96c22f2c64ecc990b5e32726d5c32d1309369e3dc86409b4b070c4784d5d951a0ca44a84d578c3a2a845b08a9c9a7b2a5419689789a6f2ae455e8d098c362d82681c2f1162133de67b85b7137533e61788b2891ff128447f4cf78b5e16c44de4cb58b5e16c463c4cab973a2d845cc4b738b5e16c461a4b618b62151c65e4b2f864a0cb44b54aef8c3a0cb407e8daa95970bc458a49dd992a16dc646496d954216c454e4877894e126c5654873954a21cc2cc89ca90e72a945508a9d1fb6151c5a985a890e321c457185af15c921c62db85b115dd21be278896c80ff0a6403f478f84021e3a290c1a30a411f360d387cc90db162467b486b8c6215ca433c0c920d5054e120815290cb01446ab48638c66340a42cc1ad13b921562db8da690a716c487e417d865205f2425c4db1b4905760d4815c908f189481347d3835a1f4a421c5af1a1121060da8d5c8a7f) (ReplayFast.packedGroup 6 0x44c22d5c16d07c60f9401380b7066a475c1b183710b561a1414085f2910f0bec4f445ab879e15ac19684e904b234240b68c69094e44c20c6c01d031905de2778536812713a40b6861d079e16ac049808924462412049c16d079e0f8c1f280b1016e1074013801d06c6024c08c817704b205e665691d682ef13a48cf8d090f3a2a643738b01152605dc0bc83771c2116ae274816d0c3a30341e785ab0112488c55586910d2e1d343ae86c3110e44ac1f3841d207e43cc3428f0d15a2434456d488789d205b4567843921a22b6427786850a6e12644438454955716d450b45ab89d205b430e8c0d079e0f8c1f280b7083a009c1b785ab155a488c8958697159e2aac3ae84391ff243442818ad922de2b1a556c3e5004e00a4011820b153916ae2d991ff14322a9c8798335155a16ac12c91d6a48f1e6437e8cfa84c30f1c06c8260a48b09648cf5211865a13a4908521389d2484a8f5d1eb0f11490e27f8676a4830bc4511523f89c2259a8fac61d0caa1abc37786e523e948f61c48409227a0f3291dc623071210242b586150086079a6bec61d1af948ce30e92330d5d48e6195894aa46f13844bf4cb78a8e16c44018375081217dc03b82a10b4632dc13f52358d022f5a919c6e5225948c615a80b8a45f4364172521180fa4842916c49907852bbe2e0807d15dd484630e8377242117d61b785f4a4571a4c3668f0ca44f18748e382cf0c0e18fc22a521b8b62486a50cc5b50b662862912c6810bd9488e1978a16a43f0cac519521d8dfa214a602cc050b7e16f45264c0594ee1704602521b8b6a16cc525521394420cbc90952198d0240fa90bc65500fa1b8c0c052138c3a28845718aaf0b820ddc03e92118d5e1b841fb520f972e13944bc499da41e48444c584e31339484627284eb17bd483e27384e109d22642904c98f241148364d384eb17d148265c084eb12f141865d090611529481e2c59028a40716cc2d88b88a4030bec4f351ff8b6616c455551fda3a247de1a98318a3eb11548f9c607059d47c62d985b1181147be3f691ed9fde3f6a8f5c6e508b547a615885f0a1af333486b51e786e215628f1c2f1160d478654382f51395477e013820b9d8e15ac1b8820b005539ce7398e8302e2387a2f9c41d0be545ce6848b8d06ee16f48b9861f19a131a65c48bc90c3e16cc65e86af0c061b9422a80fd18d1477615885f699a3334422d51458c9a3452878c4ff1c59328e1e1803f07950fe620e85dc811343c465183f9011202dc8aa4089816a0cd46518663004602242f64ca3a1e2328c05b91448113107404451db981a3dba651c0b5066a40948788165004e0f9c20e8ca3220e17c28ebc165204947468e88318988710e421b8c42a3a7054481251cf86960c62878d0f1066a02d48e791d1836e40928e7c335063143c619a80b5204a43c40b2802707ce107401291cb8be20ac410a51c9836e05928e3c5470b6240ca482c5470b622412044cd95011202e28e2c36f01de40741f34c978c9a325a857c3870ac90b2605882c88507469c85784f3070e0a0a8d3d1ab004613cc19a8269234e023c8e091bb0ac9470e17e88eea3833f64234846b06c646fe082802aa3770d8c233802b02c2065a8dbc7fd16a6453a8d7c5430ad545c6279839322e1469e13491b704d2008c8d58fd909e6189432683350ce6469c8d78686a36f12fc8db51b98c66140c88751b7804646ac7ec84f308d214e41b183e7236b02c405b81d0a36733b429351af84d2008c8d58fd920191f8601581110fc10a0e20482830be136966d28980a35713cc1ca808d0811469e279838708120a0c04682b3004e0f9c20e85f0a34b140c627519d976e3f545d54dab9b562a828bdc4ff188543c600c801d1a4f059405b83e6994313cc1ca8ca0856713cc1c382b290c313fc43042b3822211ba05ac2b309ee0cf404780b522f643c40b58d27032d464e1928b4ea3170c945ae517b816e0b2263bc7df22fd2b5617d89e4957b462c54c40b585662af463b80b515aa45ae17e88e8a0c30bc45844ad5816a2b5455e8259079e34dc8c98c991c7b0bf447b4cd985e22c32596d19f176502d656a864d067a13dc1e780b5173e2e845ca90611fca2e5a05acad504b20f3c59680b51776464c64c8bd8965b2b5455e861f181a09641e7916d19b2464c64c8e3d179619445964cd98c3e2eec5dc8bb30a8e32643cc86fd10aa33644f28589176a15fc2c28615045e45ec5868ba3057e18d421b870895ab2af456a839785fa23d205ac4f7067a1934134808f004641841cb4023804602d256acbb7173a45b4326833d09ee30341e78ad517822f5c830c6210d0619ca56ac43909fa43443b086e70ebe1d343ef877715aa2f5c8bf8bcf09362eac8bd86150afd32ee222802a98ef0acc55e826904b20f3c8ab916b18ee32ec8ce91a5173209642d885470b521e7436686e70fba41844b68b96a0c313f441a905102a20cfc83051a5879e464c8cf91a185fa23c28cec33d09ee193466a8ba10c9a0f3c8c9919d233f16c4596519d867a13dc66a8bcc997732ec69bc2fd11d932ee19e84f70c9a33545dd4c7785662edc5ce916b12da023c1e78ae595ca326c5e04ae5867a13dc3268cd517ad2b562948455037e03cc6824ac195e632d45704abd9aae2af21cbc3970ac92af669b86510c9a09641e78c7715422af456a8ae52326)))) (q (q (ReplayFast.packedGroup 6 0x139c5f940938126171c2e185c502af1b1c1f240b585e22c72049c093016a193440a8178812702d45b08157016a1a043108093079e20542f98c770c3a26dc4d7895d129e26ec868832b0b7e3fd22f9cb2d0be520564a180b5902a02d43428ad8816b055c40a8bb717ae136c55089ab016a0ac471f481582ae298c606881522560f941f3841d227231d618485f0902b0f3c63b8bc9176e2a845e0881515cb16fc51f48158c3a2054541832b20bd298e0ab8c7714c6055c63b8ae518e931de26d84e118c92b961e78157012626140478ae5176d31d61f183e5083a00a400e91ca98d303cc16741578236055a5b0d12b24320f9a596c64d20b5250e3408621192e250c573c4d709ee02224a1c6810be5055e0ab8685031a250a56ccad913552b6e1958a369287250c0ab868515b62b66277915b15b22b8e01183e714be0074069895901212b6e4d581569287055c3428093079e26ac2778537093217b420e8a5f011e022432784db135a26cc2a386290b461e643dd8ce912860ac43954ad9883a25b24d5c6850be740fc1f1415782ae26ac606912b07ce107487985f315ab136c2708bb08be70f3c2f98bbb178a434427e86e70fbe45fc5e945f3879e2b3c30e85f314720cac2da8ad38d261b347868bbe8be718742f98a6f946e0cac2da86930d9a29ba567ca991536434427e85f30dce31dc57649cd8d5e3fcc37282cb08a926ae0ab8093159e298c26d8a67139a26aa531c02314c52b3e01184e114c529be7868bb494c729bc5314ac9887235f2537c9cd0111298e1f2802923bd27360fb915690230ddc66645f38c52434427e844f8dce1f7c33b41d78656471a0abc5f3012618741e78157089e136c4088a43178a0cac0eb48118872136c30e8629102216c42a3881514720cac567887785963fca40ac4db0c3a434489a8ff49023136c30e8bbd1476434489a85b51fe9113e30e8a3717762ec45d9832b0b6a18a42708547159e1a4437e82cb089e3fca0abc9cd1532285c54e8aa5102a204454d862921a213f42538cf70ec61b9c3af86cd0fbe1ddc8cf8fe920a214a4293825d028203340ab47c78f8e0c6a05ac089016a3ba22f9c5f310ee298c5e283cf09c202245e68a6f1775298e5318ac915a3136c5d84ac994c6022405a8ee90562480255ec33f0631298e1e784e1011202d40478ee919360ac456a4877981a0f3c1f183e5083a0d8c43b8bc5179a2eec86887610dfa214c5c8487794ce21dc5d88439177a298c5c348778c3a129c43b913521a21b9c90186ae90ef2ecc2a38b8506ee47bc2cc85f1056227922f9c3cf0be62734044887715ce2b5c5708a6fa1a21d8437e91911005273626d84e1159921de1e78089011e2af22f9cc0d07c60f9420e836f06c6299c4e68ae715622b5c57084390be61264247887694cf136c27384e117e127364e68ad915522b3421c8a63a45a17ca4e6c4a7153a151c4e684390be62a4a4e6caa706ee47bc2cc85f1056227322f9c37708a60fde3a786c510a5024e04983f722560f9c20e9225079e40fc3428aa117ae2f0407e84e919ee2eda2d5c75d21a10fde0b680931b560fdc2d585f324320f9c363c029003a085a0bcd21902f20f8a2f9c4e901fa18741e783971506323463985bf242210e4348905f18261d3464184550d0a13bc65945ab82da36ac274861d079e2b4c5718a21242610e42df86970eba43442668add0a061a1427787d715910fde274816d004602241f28029004e082c0b684e901120f94049837106de0fdc8a58bd687ef0f3c04984e902da02241f18dab07ee0cd41f28027016e475c12c8bc913ba45ca1fbc4e90c3a2b4c5578ae3087216f41bb86910d2e1a4c3a6875d0d8e1164580817507ed169e12c91d2831b44ac81f83e682f313bc0c6915a8233054418e409389d205b40bc808901260cb430e8c0d079e04642d3912b07ce107490c903f21e61a1452185b50d2e1d743618f0d18fe434463745a7823213a40b681790112024c19680fd0c3a19341e785a70d0a13bc29b915b09320634482861d14f631ac2da8d7e831b13bc90c8cd507ce063452f45a7865a03f4274861d079e16ac482861d079e169c2f985b50d221a5c3a686c30b46180c22a8499209917ce5338a6f130e0bac53145ab865a13a430e86650d02169c2d88b610d2e09643ae902502a22c045dd45a78c3a31ec53d8c6b03af16d48c2411989d205b40bc808901260cb407e83cf159e046420e83e7003a0dbc89581d709de297c8ad80d30121075e013832d01fa13a40b6861d1a0616ac2da85a70d221a5c12c874d0d862ab478685a30cd6180c8a28455094e31d208cc4e9012603f4196817902da022456785f322560f9c05880b7207e198c3328685023216d48fa8499247904660b681d701fa303408c826d23ae409407591db1d2a3a9c7358e9f0902298208cc16d0036009408c809102ca39ca567c61d0b621a44385874d244d2b1e17e88a68be70f3c2f985ec955b40948e78164955716d451d45f3865a03f4274861d0cca1a142d585b50d2e1d742f98259204a05445808bb28be713a430e832d0d2e1b0c07e816d226233dc59645ab94ce33dc537417987c60f9401480270b5609b420e80b702da05e22d5c3e5004e00a41f1841d016e024c0b68023066a475c12c85ab0bda0f3c342868104160cb42748d0902da18746048c6b1b16) (q (ReplayFast.packedGroup 6 0x455434886970eba2eec5e28ae31b1545565dd84d9178944e61958a42a263447426c8e6b18fd44767358c6e9aff31ac63d8a7b1afe3222482c33709e617141c9902b08de10240c390248b0f02242e282b3079e161c2d88905066a469c8ae8d3d0c3e1a5c3ae8bbb178a13f479988350bfe05448b7910e920b34f430f83cf102a24125f9c027003a04422c3c0890b8a161c8d38abd066a13cc4ab846f155a17148d58bf307ce009c0884d638a0613f46294957872644723e3c5c522e202222c3c089056606345e6451d9552137456642b385660f941b1836f00520f8c05b80890c4a19343e3851d05660224312858707ca0dbc1e78a9912ae16c44dd84fd1535161e2c3851d05660f941b18371153a171c2b545878a3a0acc1f2836f003a009c01483e30046022431283cf012609b454e858709ea470424c8a6312af451454f4587816e44c2159c0890566009401483e7016e161c19a8269215e475a2c3c2b3011214742e2895722aa0e1c2d88625165a0cdc01483e7083a02dc2798c0d081244e46b186150b0e2a7a6b1c46f030e358a8aaca9d004a13cc2e280230c9a48ea2c3c58707f643648fb5139866e0f3c5318e6b09320cfc238818706350fee30a91728567022427985c500460fec8d582b3011e44e420442b38112008c2e283fb23563f6427983350a3a469c8aa855b223a11bc5568bf307ce009c1595155953a1714279802323563f6419a8393225711bc5568bf322a92ab655680eb20490fee04485c50046255c1ca8fd907f50e56279839487f713cc0118ca122560fec89c512b866e13cc2e2840908de061c753439581160e54204505b89e6328401583630812061c2374ea784da4092739c33709e617141c9912b205610241f390250116058480e4957811214744438619079e06344a18957120a2a724abce7312ae137c5664e7389b213944aa4bf185e20bf4464451d8a3a0f941b1836f00520f8c05b80890c4a19345f887c789da1a148ad8e7308de060c19b86730b8e09b43e34bf18a3a0f941b7801d00520f8c20e8bf1004602241e791910b62416c27a91c120be3a9c1958ac705f60bf48f48892a0b716c4312905b228a260a8c8c51d07ca024c8d0505f9a4e2e1c26e8bb09a4f136464dc4e317092b8e3038f328a3b147404488870b62151c1e78d2715c616c42a38c9a9edb3fbc3204c9b8f622e8c27f8c9a9a4f151c2d88bb10f622e942818c9a997b155c80e4ae389fa326a55ec4431a4e472418f4a6f8c0e362a28ec0890a3a221e27985c50c4a1a145968ae28a3b02242e28bf10a3a3db453791a720be3ba4158888694df0cdc30c83cf14de2ecc5de8a3b155613f41958697221a1d7419f88351e6605443018cbd063929be19b8619079e32cc8158a6f05fa464427e88a7065616d455e910ca32328e45df832b157a35b27b6c089130206340ff8f6c8a3b022428e897f20be46165d984d9177925fe4be84d912fd417e1c985648a3b193c2e283cf20be0cdc8c284d9176644ac65983e7176a10744dd84ff0a3a146c5d184b51f91461632783cf177a32cc8158bbf157a39aa8b9c2310b0d44e619b91bb2381417e0c689ad09b226d25f8c619079e05b4196905f0b62151c8b983e307ca02dc5f8802722720cd48eb8cbd84b232f289cd13922e705b404486250b8a13cc8b9868515c7325c5715173a0be0cb430c83cf20d624128b7c33f0639349e22084431a4e0c828abc3c7227a102282fc16d0046022482f83e307ca455c8b78e73816e13b4739516f82da02dc013833523ae09645f88029065a18641e7820b177a2ecc5c4920309fa32f43018ff88417171c1054bf1816e05b426b84df09d613947398bf0a2af417c89cc16d07ca00a41f1826d06de007401380b700460224898d1d70ce21f8282fd05f2262468289ac5031895447619a85c506c60fec1f38293016e0ac488e91d6a26307fc846c2fb05fa224a835c4df09ca2ec282fc08902da2b8c82f83cf031a2aac19686190d5e1b9c3d88bb3177a3f545d34ae389e61714342915b15c602dc739505f811205b426f8bb3031b13cc2e2818d072644ac332840907ce02c405b902b012200648eb4d8b8e161bf41678d8b0ac5416e2c592471e1940fe9158bd29a7b34f45e24ff58b863d82555c5b115553a9e30c86910f761264903862919d20bc417e88c911e6224c74fc22f05d13a5617b8a869ce702c40e8915a9b170dd4079846e9a7b13944c44cb19962266427189b8996313ac2728c0095b32b6427184e513252fee5b08b8709d625fa5b0c4e309ca25da56ccbfb09d626d24a9d05102f3054465840938b8644aa044c093173a2b646c585c516c202244a98d8b0b8a2b643108681165a024c69e85c50c421a04596864d02f2483c1e7861f120a2e62573c5c52449254e6c585c515b21a043108ae7192d02260498ad91b1617143108681165a2ad44a984df0112286c1978ab90c360f3c4824c23984613745f14e6b9e1a42346a94d8b95b20f941b78371229535fe2da8cf696472c8c26c8b2499ef13f44dd4cb38b8630342a790f30ad610741c183e695b3024c56c916b1741326e2d1908d10652fce05b91f695b3024c54a4a638b623c342c5906a93773c34846917e935716fc351495d8872253e21b8c48831b170c0c64943a446254240ac32d24711b1e274923685b30b6424245f389b6) (ReplayFast.packedGroup 6 0x1c725fac3d309ba3274349869704b21b347ee8319067e2a025f5c5af0b6a29ca25bc43f096e11a2569c58f0bc52af65d8807b157a2f0451c8ad307a62e1a5b9cbc505e22c3a59bc38d1fe92b4e1c685b50656187c7fa905f15a52af6163883f0b8613d419b86230c9a0e4c203808b0ad61854816816103cd01ee19b807b0836201c2898a7d83760c6a03dc2c700f529de2e48b728f3b188c2e48b2c85670cfc6bf40b5866e188c32685c909ee0c3a03dc0b514fa01ec0498a37079e06367f28a40816b29f4606833700f6187c04983cf065616d455e80b514ee06341f1841d21e60dbc15984e30d261a5c3668fdd1e1a2cdc622863524850ace5f582b317e90dbe26c879c816b024c03d8a7d157a16d419584f50c3e0f3c05a86930caa1b34377818d0b460f94302836f06c631a4237479d8d2e1d7434986cd09fa20d479981510c0617fc2d4910f04b245ba05ac4e309b2063405a879c831b0cdc0c68c478b9230961c9856a982313fc250869e957b16d4195861f079e35fc19f916d157a1a4c34b86cd1fba2a0255ec4d9181a43cc2da83cf1cd62ed253ec07b012629f2530ca610876140c556c8430999063630a818c94fb28e419b861f079e0cac2da8a7d0d261a5c3668fdd0eba2f0c5d88c991502168c12c833f0c060c740a884d294fb16d460683370c9a0f3c53e8a771762417c5d285c90726140c7b089bb177d2a062d185fd0cf129f627a86230d0e19cc2e4905e8323187c34886930e160644167827d00ee36c243ac36f07cd01ee64b83cf012601ec43a858717822e74270861f0d2e16ac5db487590ea0d8c1c483e4910f2f542dd8a3e90eb024c03d8bc1110e0f8c0ab841d10e9255e195910a90eb30341e790f310e9221e5e085c9110e255c7824a4d992a16ec54149579ec20f3c5ea85bb14d2460c53e4887879e3d8443acc970f9a187c34b8fdd0eba0fd48688bb687eb30941fa8c388f9b138426c8c24887b193486f439589fe414a0abc43d18221704540407b81260e5c03d8157070e13cc049839700f62f041ca846f0f9a403463947e1838638b23e6c0f30b0e0f3c80684d90c3e2a0c19586910d2e1c2c3ae8aac872b024c2c383cf176e10d430f84d9192e1f82148c7610dfe40da03dc07b072609a61b183e480f730341e78291110e0f8c1f2840b083a00a41b782690c3e01ec6388c7314d210f48798395065631b462386e18d2e18c427f8d0080f709b430f8957087a325c03d443d8b7216ec526407b8d2e3f743ae8fd500f643cc1ca8c5707eb13f48bf407b8d5e1b8434b875d150621d4609842909fa3ccc41a83f51ee217fc21e807b00fa1f3488749578c3e30445408c95065617041ca87e10876316a443c291110e1724606861f12ae31c46398a691ec216ec1958c6d0d2e18c47ee867709fe311c53bc43f0729255e44384f312ae11bc23480f314ee313c2dd832b1579313e2608a82957b187c34b875d0d221c2c1e78aada3e63cca53bc4c1192926be37f876092af172466e48878b92221c4d74291981a187c1e78c65190229c464185bb0656255c1f28bfd06de13741ca8c4f08761abc281829092af320453885bb18ca30342e48957136e137c7b08c7d0d461f6466e917f072a46924abc5c9110f0cdc66e818d0ad5161e2c385bb0b6e29da3f0c6af0dce3cca2c3cc8b0b7e2a02141c1f31fb10636279839308de1724011855306e23a9c1f380eb016e416c0b2409381121894011809309da1a144438aed22b60f940148027003a0dbc1b187e108de0cdc0c18ea68127024c1058aa0812706341f1841d0416024c2e38283244a2f5a049c18d07ca00740148093042d0a0e105839684d3138c26c8bf6831b082c550820b0112161c5eb8089031a17148d58abd04d2082c19a84f30506255c2378aad15952af60c690af011106360c6820b0112325c55e49af89ca13644d74c97865628fa55ec3cf157a2f0467187b1192d338e5728bc8992f187c34b875d23392af65e084d9176d1f1e7ee8ce2831b171404484f30726063419a91ab0aca09a43e3912a84d3008c55e82691fb106361c985c5031a39cc2a9856a95db171c64b4ae3862e0b92482c64d108d1ffe1958a388b4f13f48bd458780461a0431285c509e62cb490c83e70052009c00e836f0fc1082e044820b09ab1a0482a4395896e123a159c4ff1375082e04486250c9a008c10584ed0d0a456c44383e50052009c00e836f06c61f842378337030619cc2e38ea684170e541f2837107c610741598c0d079e082c56b8ab115c216cc27e89bb0afe2bb2105c2b3072a0f941b1801d004e00a41f1841d0162008c60683cf09aa082c8f88bbb0b0e169a3cec79d09ba1364600479d98ce138c5fc45a7978a33dc5e944d5872a0acc04483e506de024c8f883cf22aa13522c3c3c70be21614129908289ab18948a2861f227240fa1cac2b3154a02242c390af07290fee0a8833f0cf6459441a43958b0e0cdc044861f0b8a0acc01183cf2272241421a8441087e0f9c05b83951fb22b8c1fd835306360c640a88259233e1e743738bbb1ac613521fdc5b108820f9c20e8435066e30341e783fb1afe0cfc89887ff0b4e34226bfc337196748bc18c4ae38112110c1598ae319662f32571c089056613cc2e280230c9a0f3c91d8d7e8fff1a5c3ff911c920b44e430f84f3079e24145e685b10a8e))) (q (ReplayFast.packedGroup 6 0x2f5c30f852b0d5e1b9c21c8b911fce03fe0a88aae81eb01ec5d0401581120fec56d8bb10d12336403d8a45148e187c19b864d0d2e1b0c5db8015086a2b7c037ca3714ae2ed200aca47094e2edc30f86af0dca35f422a80f501fe0dd430f8a470d2e0b542ad83050c520b2c34685430a9615342b585c300de0de4349869b0d2e3f7441c8bb9002a10a48e683150cf227542f3437990a20de2344c07b17290fee0448a5b07f50de6344872906f1296e52d807b148a0cdc27e902d106605443ec875f15b9313e557815115b92abe19b902c94cf0ecc2bf4a5b8ffe01ec522861f14921abc3738bc108720cdc5c380b51fcd295e6b685491a191fee1d9858287f72abc533807b1442313c67c83d30c3e0cdc31484fd06de3f944dd832b14b6295c3fd8ff507220dfc638902b205e0fec18c4c4f955e299c03d8a21148a0cdc62783d30c3e0cdc90f836e989f187c52c8c3d865618a427e910f17fb0cfc6594aeb845a31c2557c07b1701299e03d8a210c3e29145298bdf06561abc34b86e71fba1b0c03d8c2d066e0c72522ca6715d5288651085c10b662962510cbe50b6a291250cca19155e28825fbc4391fc5064e0c9819701a60252579c4391fcd2bae57584e309b22f72575cbdf09ba307a56fc6230a9e185a523cbf70b6616d45234add88723612524cadd0b6616d45244add97fa17045384ad78aa615446384407a0e2101a544d1391549022e27b85c90116336a40bc16102be154c2a8901d102e31c2044ca890f3a1a1c1c480889587138426d8c6695830bec17889d2880f07cc6384089866e40b427b85c900f6022440383fe8113058427b85c90c4619340448407011615ac30a90ad03cd2a261c48a889553136c6544a8b89b2309a544c79d09ee172403d850d0d0e29ce04483fe80f70e3403d481b903631c2535c5490b49210e317862d1511207e2ec857e903b0434827407b80f613d4260905508d2198466e481989fe13f4561407b89ea0c3c03d48178a2642b2141c3d306dd01ee40c810b020a01ec14185530aa2153c539901d04ce01541e342838c4630f203dc33700f602d60a8902c80f7206421a807b102e043405a8843103e0a0c25684a111750a0e03d80b51032043440b84351086207c64d87b91fb60a0c838881d2352272c174859b05ea2a2a421cacd158a2aa456e8adf14d60f4c281884294d72b345548fe715b9206627a847108de110c22080b5102e01ec4e7815110323ffc02a8059078d206640c84350932326c3dc8fdb050641c4551859b139620760f982051fb10a0e40e8283229e2a7a4e7c33714d60c6c0d98192903f2bcc5788ad715620f4c65a4283939e08144e7881f050520762cd859315d520665788ad715620f4c56040b5816a205e286807b09ea170c7fa8c4f0ad618542a9855108de0f94082810b021a00ac80e8819102e207440d85dd09fa0f4c7e14aaf8b822aba64dc75f15422a4c7f38a98954f138c26c8aa6989f13d419b8c4f012607e4106810d205a47142374c71866e00ac62dc1611d4d0bb617682ef05f2274a176c8c905da224a607c62f0c5a2c2a269c6970eba466c2698b8307a62eaa5f6c4a1095a23aa535c193032e034c0ec4a6997e22c6417788f894c32c3c17788ee8e0310fc27a91248b5b0f4c7f2430f887e44920abc1570b6616d42d78a4e80f70e3403d418d8a9234346a9407b94c201ec187818d0e0229342d68a6918e216d45354a698b5e16ec53445ad89ea16b438e810b09fa2fb2526ca4d0b6a16bc542470189ea0cdc3268c81189e14ae29585b30b6a2942295ca830b82304a0c6c18d15b606341878a610c3e14ac38084ff0c6619dc3ec8c9b0d451c0627a8bbb096e2e8a295c07b0a5613d42e4879d080e022c380868717db02cc5f6470180f6172427a8407011613fc2b58a7310d21c0442d4bed94e615aa295c4f5066e19346408bba831b0c3c530807b17da14ac1958c9720620632295cbed09fa136430f83370d261a5c3668fdd0eba40c429586770cfa17f408cc5ff067e16947f18259023114ae26c861f0d5e1bac34b8fdd0d221bfc27e8c0f22fe316c214852b0a4e12640a6859f1271316e6098c9d1815303e27e84f5192a12dc62d843b0a0a0cfc6bf8b49206e24da5f6c4fd09b2187c27a83370c4619342e18ff51902313c33991390d2e3f7491a836f22fe0f4c607430f94c201ec27a83370c46193431d8ce317da16b41874e738b6a16bc5144bed80f629846718bed1ce634da782c4ff094246cc4194e739ce60cac782818d94620f4c0c64f05992e39ce27e84d90c3e1a5c735cfdd106538fe117854f0b012fb603d8a6117da338e6278ce31b6334042d985b514612fde53485c117ed340651f85c11719338e6278ff5066e338c6808d369a1313fc5d14d0189fa34041958a31147a0f4c4dd4d0189fa136430f836f0d2e0f4c7ee8cf7a2fe2e2a627c5c3189d338e2e18e3f108a15ac1028a72993b3d84641c661208132062e18cd498cb054418d4bed8c7602d2530ca6117612af6260859e94e713d430a85530aa246fc2374a61871a2f048e18abd00f613d46328bed0ca60cac5398a75149212dc1e98a6097db2fac30f84f5066e417c34986970d9a3f743ae831d180212dc5f6850322510c761e98ff11502168c12c833f0c060c740a88fe698cb1724627c4f5080e0cdc81681870b92) (q (ReplayFast.packedGroup 6 0x7040e28427100646b46c8835a80db13f4036490f89fa13fc4874cd589fa342265ad149193932a62e28cd4993b151c2d24c9b865628ea64cc64d1ac23a9a640d0192011301627084d918412fae19b881c97bf1a4c575c5471b2d0a461488b9495b726bc2424ad780b21a92568c4391fc61d843a6880508722b42556d21d0d212aa61e983770a5a2aa43a781510d9a49148124a818c36075a524d21b18090a4658488e9172610ec1484a478c9a3a9c8128025148d0a4627d82912335216e21c84e1066e1934079810308aa216c0a88a4894cf17dc18483c694b70dac1334a499d4e4094523c02908923592434c61b238d217621b8ba290b71d243ae919b170521462488493083e144a427c4371d11206e31c8484902f02c428a406f80de2f52402c4a9093623aa3fac5af0b6a29023d1c2ff11dd1e762228ffe8bcf0bd4511431d93be0bfc473408b85ea2322037c4291719008e836852680430cfc12c911e802b01bc31d8015004213dc1c485c90046022c010407b879e0ffa010c021176200845e0802100f62e5c0108a4900f62914037863b002a0cdc21c831d183e153625588ee863b1d843cc87db063a2e1a010c06f0c76005401084f707121724011802101171e74037863b0d0d0086037863b002a01ec0108bb7066e313c5ce402180f60cdc037863b002a022c64d902d00420544136911f067e20ec27e8c4f20a2213c3ec83d30ebe20d2045c07b148a01bc31d801502ae022c5dc8b95094e08345c286230c9a10a42a68f05174620ec5da88ed07662b5c17f86170b0627942228aea81eb04ac294408b80f601bc31d808b002902ce3728ad081170cdc6278c9c80df022c5e0808b176e02cc0378aa0816701ec5ce8adb095223d2045c0b3176202cc03780f50712022c2e487f5002a21a464040f581662eec0378a9901ea1a0464d82eb10b503d65dc80f508522e1207aca37066e08341018a470c9a03d42f387a50f46296c3cb8fdd09fe2e8c0c682eb10762ed43308ad714cd03d615289e4816701bc07a80b3011617241c4856b0aa61544540881a816703d45e2806f1536292403d8a450c460cdc326820d040602cc42b8a5317be27ec56b8c9b07a630bc42882a50bca16446158617086a2ab42818c17102e0baa059c8050d02326c17580b30a062172402cbc3170e10e419b8a4900f629141e98851155a140c51c8203041a292432688050bca20fc4f38ba50b222b5c1758bbf102f198453340f580de03d427b83890f3a022c2e487f5002a1a1c011c3ff0046326a3fac337205a15ac0b0815f0aa2205c56b87f5103202ca07ac0f5002a2fac5ec884d19352fae07a8fe507a62e4207ac4fd00de01ec0598c99152a03d424d837915461a041758a9681eb13f426c80f517d60dd43ec917f06f22a7c7fa8aa29933326464d8c9d970216b45cf4c9995b612a464c8c9b866e083456b902d212a05848c04c9991ee3f941e988e694cf188c30b844714cd2b6e26c8aaf02a22b743b0874d08722b6a641c4450c2d320619b85c9205a05841068ad70ad60e0c7ff4c4f89fa10e427084a7183e1d843ed8add20a2054419f9114983f1d345684bff879e0dd41ff4beb8ebe313a56dc33715a31dec22a4a81a0560cdc88f9025036e05843fac1f90fea3ffa4c3c75d099d1fd683b826d06a6447a3bdc0f3209d01be163806e87eb1d843a6852c86df18cc92140ff89fe45fa044c32b243e325c51b8a3107a60bac51a88a701f6261a037c089002a01ec03786510656487c64b8a3709fa03fc51883d321a23f944dd8761148228f43a6904d1fea12641ba852c81ff1fd42e4808b15ae1dea037ca8107ea03fc0448ad10c3e055c03d8a450d2e1b0c35187d9066e01bc1b784fd07a633da568c33715a22abc0af902b23ed2b4604585c9071215ac83b8ad687eb046c00a40ff8112005403d8beb07ea29dc0ab861f0f9a1abc37380ff15b52a0600a90710a9e01ec19b914b205a0584540486186d6160a1facbeb00f61f3430f833710c2055c81686a30d5e05443ec86e715a20fd2430c3370b92022c81683890ad6205c56b886101652fae03d83370c9a320427b87cd0c3e3404357902d0dce054456dc7cd173a2b4656e8bb6959f0d4c18d485b816613fc42d4a5789ce2ffa044c089155d201615289e68113054430f807b066e1ffc0448a49148a1a8c35786970fb21b9c3618bc114ae2012540cc831ec2299c1bf844894cf153c7b08ec70766078c2c14a578ffe2ec430f86af0dce10e47f38b86900b307c18e8bde8ddb12f42cf44078d020baa044c01514ce02242e4808b0c9a0cdc27b8cd517822f0c3ff861f17d61a5c36186af0dce1954376815117622c041e7880514ae2efc7b08a8107060a9420389e6900b201456b856b06ea445c5644a818b761724202807704fd299e568808894b71e943d187971fba19dc33e85fd1a1921463d287a30f2e3f7464c8d0b15011ca631a86768d1b1a8c344c7d90ced16ae20d83e0811301ec5cb4015802a022454c454d95a634c48a7454b8f7e1b2c2ba4089802a022455243fb8a9e299a044c01500f62a6c5508a95094e022207ac52d15261d241e985aa81130cdc03d8089002a2a5452280f515460de62d68a9281eb40b40a88add0ec21d342968a9306ea0f4c7fa8ace802b022400a8bbb227203d218ac3b3079503d607a807b148a) (ReplayFast.packedGroup 6 0x3f744a984ce838b09643cb8c9c8113046404484ad0c8622da044c643154202240e2843f0c4a064408c8643066e13f40ee8c9902a20b145fe9050858b1f643af883507a61ec454941dd9d2a22da0e2c1910232190c27e91530c52136419b8a9515462aa454984f70d12039e54a84390e961d7c3b184528113064408c864301120b542a3861b066e20643148a9717fa10ec26c833702da0c140e2850502a21f643ed8ea70f5e1bfc0ee80e7090a0b1436d8d208113151c0c881190c86186c19b884310322a1c26c8a9708760b64282833f0636054416e808883af18fc0eb45d38532174a16cc7d90fb61ebc37f82d894df34dc54c4191832234dc08c42839cda1eda0c8c643153104663848191087e2ab426c862500422a0c32183370c3629bc64c828322721abc373811921b22b8a141caf115120a0c3d88ab094df00843218a6594d22a920c8caad09b21c2427a80211506190c30d8337154a44e434886970eba13f408c8259032205447f184350c0629ba0c8c61b0d461f6419b831b067e46e433d8a650c020642321cbeb0e1229cc3214d098b6216a242dc5b110b532e625a8cb89a032ebc5fe81c499ef07c4100802a94e70cdc6278bb7094e18a42d885a914e6162c2cc8cf699f32b743c7904e99ef0cdc62789e5209e20ec3c78bb515bb08bc2aa83af0b0529ce19b8c4f096f12dc5864957a05a060c8274643973a1c242038643095a23a2321c6430c5216a42c5859910732e6c74f89e08ec70dd42e28a7307fe13e41e784cc8e1300540108bcd00421d8c5e242bf857e18d4384476380422f5c010895715061d8c544861b09c21a5c3ae883902a22b745dd4cef87660f0a41cc02112ae1d8c54185470c36138454486970d860cdc41c90248ec700843b18bc499c717142044cdb86ee47ac4294aeb8b2e09da3b1c95700421d8c5eb4aaf888a34523b1c4e100422a0c5dd8aaf222a447c0a8825915ba2bac3b14aaf80422eec27e84e1067e2abc0a88add0dce1f7c33e4a838b7e16c45414cd9962232de17b88f0995300845e64c5ba30e10aa5c1c2f711dd2cb69208a1695b7165413b4ad199b22a62556c0211775296658a8a4785ee23d22c3c2f311f109de2df861b238e09dc2c387a4939f0bdc474495780422e8242dc5990b5120f61ff83cf196d20e612c85a4900b0cac8f18acb0fff186c55647c7856a17c2321c5bf0b6229622d6c4ab093a24422d4c6410f72161e3c18da889a700845e244b785ee23b2227c5c51659101e47482f716110de637f848481132b6c2674021804200540448bbc8567150c2b14089811200845e040898dda0222148c2f313cd0716319843b0a0634bc33d4089957a02220bcc337004a316a044c0890b62186c0108bb1174a2a6c5cb86330a061ffc05ac4db0d19022619b881d016a0cdc0108089172d02d619b881d09ee00845d88ba5172e23bc26d84390c66140c33b87d90e961d7c6d084cf01e605444e74089974a022424f88ee81132ec45548b8680df33bc33d406d8b2e19dc8848da880430054010806d02362f2a036c02100da00545e48b890b5a2eca010c01500da01bc01080b50112186c524833702f2071414182b282f301b400a806f004202d404481790656101c5204179880e2a8a044ca490c360cdc0bc8291148228fc50b868105064154044429189fa136430d833705220a0c3518bab0fb244a2148c32b15422a5c2a383d31faa1d8c37386cd0fbe16a4685850482f313f426c861b14622e0c0bc8a92804301bc0368337016a008432182910567101c5ea4291838a0a4455484990952413447b4291880e2e7a0e2c407171d0086037802102362f520e0c04704c9008605a806d09fa01bc00a8a49066e151c0e083d313760a4401081c5209e011c0868b9b05d208bc13241c5962e1354584402189fa00540368a49066e0b5431a81c509ea04344e78151106a1d8c37386cd0fbe16a4010867a8523201455441c58c420a440a88a468383188419b88e71706128c827810d10b62e0205ac06f02362ee2037c01500da02d4037411989fa136418c9025067e054488785ff1fc501be52483371a4e071415981c109fa177c30d833702322a84037832b0d461ddc88b85268567186c5248b85176e2a6451b832b0d261b14401885305d60dd45ca8663096d0716693861b19aa07140e0861b02322a845d58179865618cc21d84d302f2443a0e2c2b3146d046608c832b06f102d600a806d0dda02d20e0ca310b5a28fa05acd27149233540e080b50bbe2eac47a806f038a128c29381510eea1f1c88a40b5866e3f941e98b83016a07120e0c1c1146d046626c861b0d461a5c3ec875d0d8613f42a3867d023219da13bc5470bca09dc8138c9c80db0054326833709ee32a41ad86ed00d90d6e2c385af0b6a16c453c406d80da005455781510b4e2e9c0e28bb285670d6c4ab8a9880db2abc0a882b300da28d40e28a3685672abc0a882b309c2136455e8b948567335430d82b30d461a5c3ec875d06b6109e7f185ff0ced0d6e8948ba28567193419b84f719520acc66a832b03820d6c0e28a96856733545d68bb911ee10ec8cd87610dce1bfc3ef90370a0a0acc58b435b99aa0cdc0e081c515a2413c0868b92838b18cc227919a8383335441c8ba3176e23b441e86330946151c33b87d90fbe1e0c3cb86eb193a168c294852704ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201627885410a6e062c80b840083cf2fc40ee4193810e189400a81e7107a13c419b81930f1f36bc21f88051931064e0438625002a079c342844f066e20f43d9855710922994539878f0325155e00a868509e215020f3c83d0f66021c31280150c9a05e42ab8daf087e042c84381e68aaf1ecc4248a8906b6186c19b8a630aae021c53188490f662a241ad883d0c360054278885b08e20dd440186c50d262eec26e8b9090b70cdc4248a6310b6021c41e8015021629cc554878f82a21e3a554c4f1066e0c6c0ca834b012a210c29c4a73866e060c8164a63810e20f400a84f119c2298c00a84f1010e216c41e8ab1030e29cc554905695630cdc4e64aa988c61022539c4f10cc21502531c01509e2021c42d883d19c20cdc0c189cda04a43641744861839a060c567485b8f66212453248578c1e0052424c0150d0620f48034845992e2a8241fc63118b120f604384bf002920ee05783528aaf31cc62e8c1309ba155a41ac5d50bb2451465e482f802a0cdc5678a7d039a400a402c183197d064e00a84f1066e3a9c00d81928f83060c2a045a38a8e168a3d9cbeb010d1e3e5c88bbb09ba340237dc2f7121112de281883e858b136c2738b1c810f0b143d98087173a1bec19b861b154228fc4248bb7065616fc26d84b68df700543428627089e05e44228b8d0c520ddc5db852d0dca1f049038ce9179e291c4f68b1515ba33da25bc6a317fa16a2043c2c50f661bec25b808701cf2b1c50b40878f660b1437d878f096e0cdc00a80871552039c54982fd11cd039e26d85b1002a186c278833719660cfc2d486a30656039a2d4c6291069021e2d88a9910760cac31485a90b162ed40438b8509ce1ffa3c7c4b7165a12dc2d88015066e2b4426d878f15522014549478f8872136c2d8868509e20774195883c896f00543428627089e193419b85b102f212dc3c784db08722aa4417862910b6307c4ef87990fb606345c5886119ed1e3e2a3883b170a18a41bb885b23de27942c58cf9176912de3428627089e0cdc3c784b690730ecc25c83c88df70b143d98839041745ac54a40878b621a1419b85c5041617b403b80870ba2357437d4839802a1a14313844f170218a442d8b9507a6298c41c840690932b2c550478f95522c1c17b88e6858b1ecc19b835b058a212430d8aa3173e1e3c5ea8a410656136c21c86290a8e2732424c7b3058a0cdc2ca835b0c361e3c42b84db1562212242bc35b15b521265508c9721f90b161ad87b3066e0b1442b8849066e1e3c5398bd515522e3a539c59515622e341bb90d690af0b1430d833710ae194c5c08b95173e2fd45ce485790ae2e72162c33715b60b14424c4db0f1f2edc5dc81c58b2a3f7c7ed833f0f72071418c42c58c4e0cdc32682c517aa2ee442486290872216c60f89ef0f321f6c0c688f717a20bdc8278b170f1e2186117855510c10b1600a83370b2a2ac45db8fdb08721ee4162875f199a140c1ba8bab097229cc8164af1897233ba571cb1705ee23da42ec43910b92b6e56d8b9c95c334d47ed4adb973e2ac62ca8aad8c5216a242bca3315b62e7a41fc43b20691ece41f88570f662f5a40fc4b9197d1ece41f881f10ae2ab419b87b28b9f173c33947b38f662eea556c83f10ae2e8240fc83f10ae207c5eb4a738872136c2788151099e2c0427c83cf0a720614200481f903e00542e286850c9a38dc105801509e20cdc25c8cbf030a40b240fc81f1741261e1ba83c2903f290c00a8bbb17b2136c26184b9076612547808509103d254e1d98add194608b463848578976005241fc83f10ad057e19b815f14f9248e4c3869683af18cc0eb867690af215c5eb491389b6155a37dc31b204a0cfc12c827d1bda1bea41ec5c50c3635f434983750d8a20f242bca83066e2e845dd84db175e18cc42b48c18c6618d4599420b8b8a403c105841b14bd215e28188570cee05443ec81c52049215e3198503087634bc33b40218d060082421c0b10a2d20fe3898014906b1f6433c481d903a136c26e8be8903b309c2738bf88fd71fe45e947b395522e42269c43908763072261cbd717a609de2c482768043130c2a04015804200542698bbc8aaf140c2ab47a392461294625476391823f9a269c4d3004200545e446e789421d8a269c021002a1e8c2698021002a1b9c3acd1a115391b9e5f584d30042005419b87590dce2aac30c8a3b153a30f45d947a389b22eca3b1c4ad12251d6619b8b990e13313c5d946e79a062a72269c015004232a2268c4db166902262d188c109a1008626980210112470a269c08909a51b6e30b86898aaa436a321c5c50f65155e21d86af23721b9c19f8c65099d08b62ab822d0b0500860108089153500865f58089178202240108a9a85b3136c56d402185b216c4010808902f20cdc32686890f46190c36d8da90f023f74361818d0a9a1c2236dc6890932189c2c5870909561fac36d89248e13189c42b8c2b0db72abc67b46898b5a305c25289028c8727ec255889a85b300842d8862901120cdc82785a910b6162c41f8bbf13ce2e0c3c78add161d064628182c480430224010819115c1075e3ac848483230cdc40e87088233186c0eb40898112064408c802105b213f426c8337147e325c2df864285b302240c88119004216c426c84fd066e0b64321d10d17fa29a216cc32b158d0b163dc87b70ebe) (ReplayFast.packedGroup 6 0xb92151cd530d961f7210fcd5322121fe20f0c5490c52186417a86990a9619e441981af054617943d287a70f2e1c0c3fe85a50ae615d414e8477043e078412f834906161c7a0f0c29d035e07843d784c906be1a8c18386f686bf11dc20a851b0a0e1dac185d0fb18cd0a8e31485490d3219e441981af0a960bd430c82a5054608ec2ba878d0e061e5c3d387fd0b4a2b4c20a851f03c2182423a835f0992141c3b4876f03a636441a483d9060e0fb435141e18616078437bc6f72331152e2a4862915c2190411d854a9953033c208907c993b151c362855e992f012c4a74bdf8c362f7a63ac297223131ce128906898e3103c23d87ac98cf104c1ae83a08f2306b43c848258fce0bbc4124c65818e018a62ec6a710bd203e271880e98b305548cd4c4b85820c941894c4985ba0b6c7644c3d99f63fbc8144c199b061902609c5b10f0633ea600c74b211d2ff61c68f6097eb15f411a4bf1842a084c5dbc339209d21b6318886c8b4716c42d149438b623272321c4f30c851b1e363920e902b20544a14b8f8b6240225c1c333209d25ce0148d4492d3013c86a4867834225ca201c04f21151006201866d08011c860998867203e1c84008800312d126ae30d89aa9703149c676867a96e718b42528640966b15ac0f98ec6965b0ce433946df89be10e407c84550dbe05f258ec5dd0bd90b2e348874d08aa35f41658375235e3fca580cb01192a16e46094b018b5e16cc60a4af79a723f6a575c4fd208d2b7605b85d8954f094417443b7876e29a62e8857e8a3b034404a4385954e14721abc551070a15aa060c357170a139c5ca407f818201fa532cb73153507765328a6903b92b2626d8ac895b741cc02e4acb86a20b92563c24f05c520fe314883e958306c40b541178092045a404cd631012319a18dc02b02c20c6a1b9c44506e5155e43785568e8f13fc3a3408b81162ac64e98aad85ee224a045c2ff01152aa688a81b3159d0fd61fa90d086af136c26e8b8084330f5c10c835694e7193419b868294db17042da8b8c94c713e433e4a5f94be30c42718be894bf13842738c0093bb1cbc2f849cd9466138451c49cba1720ada4e4c72f056d086610c914d04f20f524d7cd1f028a04bc6ea4957836e05aa4a9c02515ed244e85281950332244c075913b009201744a7c3630055247609180090de5245e0708122922700a4012816b214202dc488c3e700b91e7631186170c4632ac3ce460f8cf6411c3074843815e210a487c61f226520fe319883e9213140c5d7485b8676216a460c44901da413a437d08d116e0bfc4e544d389a6253c613485b90b63ffa424c84913a5216e081904e90af040c01548558bba17c2424c34113b520f682c805c906b17fc229482f96be0d0458c480989fe31220e2c11903891e3e27a8fd900560414235468389e2330233bc67d1aa631bc27e8c7e8c73023c6da460f8c622d1a2c3c90f123a140c4884557954a27c417c88f889872c642c389f0880f2d3c1a08b0887bb2eec27e8bc48633350412682490486379216cc0ed0c2d0afe31488c0839b33545aa408596ea02e4042886e8317142c24b41859532140c54b4179958247820afc33712ad04660af849d02be12ac4754021810e126400a84f1066e008408c86850b8a150429b8407030a273208cc087093200540c580870232155c00a8087023212643078bd6823300841ad8087023218e416c8337173e16543148da90f0232cc7ee833f0cf104662a3802102320d6c043849902f2186c00a833707ba073415f831915122a1453684db0d261a5c36286cd1fba21540c689c914fe0ecc11785831946161430a860d10690afe3078a5c839b0afc04380210232126400a8319039a2f6215fc087093200543078ba082330d6c043861b066e0f7408c884509860afc3414119810e0d6c1ee878f20c619dc24e880909b6046454b4809893a2e8a33bc67717291ece20f83ca8cef151c5cf8b930c521654281855f221219da3c7c0870986071215fc2bf093a12ac48b4683987e31cc4898c5c8987021c24c885687bb126400a84f1066e413c8168183030e150429c866107ba403a0e6cbbb109a136c57584c312a627c2010c08709320054278833700421a142e285410a6e07345678185080f10141eeca5f07ba405a010c021080e2fac0f34407880e00840438639946612ac4534407810e0084203855793ba2e72203c40705b312ac47b82d911d90afe60c84a51211057e5c984a511d100861ad808702be008424c801503162f5c2a38a890c362e845528bbb0872136c34882bf16310c6624c860e8043021c24c87b3002a12ec0af835b0c360c640108845002a1a0c278835b22a213e44178151176e10e426d892286332e74010c0150d060cdc278802122a2073441781850a2e106c1a9840106320dd412c88030f021b0c64e415f810e126400a86390a72057c2ab4639802a07342abc353096f40ac88f41c597422ebc24f88f8832718e421d83d309ba140c25b89af0999021e41e80870326071400a86250d0a155c0e6864d09e20cdc33988090a2e107c2118c7507950716312801509e20cdc3c741939092064c1ad8aad038a0e5c0c94849832607142ca8e3c900b140c7fc47b3802a062e278838720ae11c422088050cc210241ff818b109107163d98aa106b6064c3d98337038a2a8a424d0170a71)) (q (ReplayFast.packedGroup 6 0x1e420efce171c3e382470e80d700aa0e7c7098421044e382c14d81df017206d40d981b11c06386c7078e0508f20b848be9034855300f406b8251210509ae2108e1e844f108406b80551a9e383c05c829f033606d40d88e031c360b8468e87d30d9e074c383909303ca416c706823b044e0d242b683050bb609ac2ef82750551416e12a828120791f4e3e99059877e3862823c0cf1c2d40fe28b8e1aa06f06ac02782e1206e43fc890912f001e08a281bc009001641fa81ac229213a4122818ce13205f15f470f46a58266380a305ccc51986185c06f8025036e11cc02b8579046a08dc11c82d50c16049480f86a70d4a3dbc809c72f0f691a960db84210172404c05d8f048c17380c09a81391c0e36fc7f780d70d4a125a29dd0b1219614ec16a8e030272049a29dc60b0a76384c2b683a6a0570b548248e02913738742f082a1037e037403583bf1c3214940a682491135409e20891bca02f054c704501381b2383444f82491c39227e06b8e071c2e0364706806b077e387470c85e1026e149444dc89f1136247634285f70cda32fa39fc7430e7e437448e447f80aa11fa77dc2d51df6380a6c7c24d0746363c84d500980e60a7487f4ffd849a387268bc75b1a2d3fe602b8cc51986017c7f8c02d03c600cc015875b1c213fbe02a80d7036a404c70f4fe787463dc62b88e1c9e67078c12882349aa30324031439f81ae015420780531ee200341ae8e151c3e3ccc20e8fe7073e02e4701819b036a06cc70d8e0f0a3e43347068d510da218fc09e86bd09613f9e2078f6d074d3dc67b88e1e9f87078c5f84f71881e3ccc1d08f6d88f6380a799c0d700aa103c39890fb203e1d0c7b68d511c1a3ccc2184d5181ae01546868d510172386c70781b11c06347416e87909edb43ec3a1840f0846386c28f843106123832218c0cf0bc210c2799c51f1a96386a786c41d07c521d620d88749df704d432547cb881e385a35fce170ada0a5c3e5805b0542476420784111c26387c70d80591df6381c06e87b51c1e1afc70147cb8002002c3e54f05a13636fa77dc577198a330c0da905d0c2d3b26701813b24413ab612882649d4b090c70e4e9791022214253888e9d2b01a41e64e7da09e39de02381129cdf239c54982fd172119de33c86290ced2d867378b61142d37465de84a717312d86737832715192bbe588834116ad122624486169437288c1a08a2a891b12340f5494d914e239c45b88ef10fe23a45b08aee929325246ef81391d7925260a78dd09153101c2538b0f06822d5228dcba1131203f455245078a0e146a450c8a11152253407d8948915303dc07c8a1a914322a443c80fd114139be195832514551ce627b83fe87e31ce474b83f11c2d1ce61f983eb1c2910b60648739085939b609981269c6310847184e618c46189c0f182149c632fd42be802904cd32268768c889bdb067c23d81269bcb103c8744dcb80960e6a216c3eb0859312668d840300220e824adcc491c61222644489a101f6256a6dacdb51125329e21c8ca7099936d64f381c312791ebe73087af1b952f8e27484eb17c5360e6c182569b530e246ae42cb886e0b2a6bac43901f21152506cd751419366625f8cbe99bb0e3466e880c9b2f0e341874d91a1060f326c2c375061d360e0fd82ba9aff17347fe4a0b906e282a6b2c6652081358e2f890d30bd907260b881c8989743ec1d1413f8e2e312a04bc13f012e05726b0c6650cde47726aec5c90ad535167b68b8e9a83269c27089b89a731394270899e92ff41ac4bf4d37883a0f7a333c32f09ca1a8a0e5c5230346072a32fc65f0cce17da499c58b126534d607081249a6316dc2a28d98990316c46404d2f816e197c33390148faf14243eb4c2b985612b44834925894e12ac4924cc7894e12ac49346698cd2197c3338cc69a4f34342f64cc78e56331c65f40898b660f4c26e80889a430b640154d1f8082026268ac4f3072611a2686c4231a99340e2e185ec94fb06e453e4d01947a2f3c12f8b5895d312fc1cd4a91834a06a477d4a1f834a06740d48ebe8a3b287c548825f15d111d627a8474807300e428e4cf992220d8c02e4cef9b5e13b4259804908d1120e8478437090533a621185d899c3187430f88b8999b13d42374cc18c4e413c32e8616997b15c40094c93845a1a640154c8796b20d045894a158c7e053447c40bd817a018a213c4fd1fba1d742134a1389e611c2508c61d09d21a8a507c5951901282e5058e12941b386473881711cf9282e73b81711cdd16465058591141e28542c48a129417321c5088a0d0b1e282a508c58b0b2a2842643c5930b32166c64345919926323c2c88c88992716342cb8c929967092c84d4afb826a05240a68dd495a70b640884a759d4a120474941a183423ab2529c35d08260e8a3fec4bf21ed1ebe0a087ae81971c1c06547af837e398484047a7833e0f6c090420f807a085410785cb0ad51e5606687948edf07a4119473788320da4133401395f60e8c00680130e6d1dae27f876991d6070c4bd471f960e0bc4549442d881a10b2381c4e51c591bde276868516d91a662aa83b50b0518262ca85b70ba7186c5b585fd2065152e0868d0e8a0f141c45784a71151146e52e8a75095222ca283c4ad0956294a264c50702b243043b444759fb211a220ac411035e174a1f6c67108d50d7e19f830b8436) (q (ReplayFast.packedGroup 6 0x67c0d28e1b1c0e381411280ef1b7e099c70180df08e6122c09d812484cf099c3e88e1e8d73380c06f812120da08941df86b91c0d1ad6701809b01be007c00780b908fe02ec06d8dbf1c0e04cc0cf812112d2407c0008c5c84a7387c2be82528a4315f429045d792ea3872290c23704ce0b542399048853b1ed470f415d81be0094211841d1c36385414e815c848b003c11f82451c1a11fc6df44b1a13e3852257c7cb1c2510ce2088e16885715ec30b4403846e08a470f43db8192385a14ec30504e5089e0078791024204a470d847308f6145470c853120c5026e04d8e1e83670a74094409b8366037c012809b0842108c20e8e131c363854113823705aa380c2408791053b4084633422781361084709841d1c2a0d742118e1b036602a406f8cc5198615b41d1872d2182089c182815d045203bc7024227813615b420e8e150846386c2108e1301be009400782731c160a74707835505aa2164701409b836602a404d801f004a003c6628cc30172089c1398e0b052a383423f80db1b7e381c129856d0af215f470e8e1322260b5430b8fef029209340778e03000e1d5c70242538bae0ad411a42278366331466182270bba08a62bc8616844f009c18281b301be003c07784471c060f9c7028e150bba15b42be8e13012e40fa0d9c01f004a003c70482970536387c7068e0b036609b46ca85d88367382414f8e0f001e0d4470f841d1c2a1084709835d0846386c14d8e0b053e383c05480df060a0c5c702815d0dae43ec7f340118356013c06481330366089c35091272162432c736812108e6004470f8e311c26103c38d90090ada35cc70542278192217a0d9c1ab000e000c09086d11ade46c42b6871b206105ce11e8c64824f46c470880c90246384c2078de506b21eb42ef83a308ee387c2b687a11c35048e29280c91c3a178435a8432818f032470a83f1081a10aa062c421001e11fa050c4030741003e70b80c9018a382400784111c3602846df8321018d02860938e1320b203147048e17001e104470d81bb1c1e380c17081b51c0e06e468e80c90a4a04dc3d3400f9c2e03240cd81b31c0e003c70781b70376380c7028d1d1c36148c09a80a11c3211e4290812302e61b4435d86bd0e4610ac25884af0b7228442d440a184a636fc0938226801f0f6c1298dbf0366381c70180c51c12014470b80c90142066c14f90ff225e049c70982e10452003c1df89690d7304dc70c40a19c2e03240938e13018a382403880a11c0a06dc0dc8e031c1e386c81b847920b1094e0d98e071c2e03240628e0904a601c400080091c0a06dc7018e0f0266424441642539c2e03241ed80c51c12066c70e824523b20a7c70781b704a6380c70281dfa1361a84865879a8367385c06480c51c12066c0ef81b31b7e380c4398e0e819303240668d2287b715b405b83da8d6b0fa480043db8bba387a093c1271c050c861228e1c824f385c20780c51c1201440cd81271c320c8470380cd07b6120470d81bb0372383c7028d1d053e0b8403890ff12d243ec0998dbf0d4b0f0470e87851c210f6e3528e170642381c1ed8e0f0376386c291840f019a02dc70f83a721f61d0c6bc46a5818a3dc470443db9c2e0c84703840f019a0314704829f1ee240da190ce17081e031470481df036206d40d98dbf1c0a386c70780c909021c92093ce17081e0314704847b024e381c0ef81b1036636fc7028e0f01921c92093ce1703360334292813707b604dc0628e091bda41c409342538366072e3528e06818f0314704819b037606d470180c71c1d049e1708e0e818f446c70340c5818a031c70382250e0e36fa063c0c5026a380a062c1270d72432c1908e0d04a638746df80c50e82031c7078e1b0d4e1ad46c781cb1c0d363e1cf906a8643411c1904d239c0e08946df40c58d72432c06290711a450c8606283211a47384c0f18d231c3d0c861908dbf018e449c02686b9219603140cd90711c1e0a648678e1d0ada1d0470d841721fe00346c75071833606dc0dd8e031a3a42cc70d46b9824e1a8406382511b7d031e70e8127018e093c70640c7818e32ca062c127064236fc1278e0d1c3a031c06286a1196503161908e1d1b7e0b5486586b9018a41ae0d88e030c96381235cc1b3036e381c35c8e0286430944093ce1f1c060c84093906b20db04e46df506b9c060894831c1351c0d0c86057801b2106380c6df832120d6380a190c1390642049c70f43219c0e06cc70781b11c0a418c0f48e0b06420c344ed506b9b7e04cc70f81e3024d418e11c905b015e1db282fc6d123620e9a82dce1d049a36fa093c2351c3a2fd4709823305aa15b40cd80af0eda1d0470d84171c06120409341cb8396385a3a0c1bb036a031670180c51c0d049e09386d123620c0a383c1391c050c0e24083a6818b36fc1268e0f05ba387c6df80c50606384c82f909b1c361a840dc90cb0d731d047024303a0b60b546df80c503c6383c0cd857d17ea35bc11c8e0d21ca23cc38386b90605417e0628481082e1c8470b505b9c1e0b7446450358842099a7f7ce030272363a516c2450ae228b20e5c0c90292072a6a7ce1b1c3a148c21847d386ba0e8a1cfc2dd1c05089615481df83be38641128227877e384a112ce031c12191411c8e1d0ae2077c70c83c11c220d647f78e1b082e0e8c39990930e62407c16f8225001e) (ReplayFast.packedGroup 6 0xa5c20780139992004a005c0c51c2638747998e090ae2387c1128e0700aa003c005813b1c1a089c70b80b91c2a103c211835d1c360e8c8028722827738240628e1d00aa003c11f80b9037a385a005c0c51c2638747998e090ae2002c2ef81231c1a08fc4f5412380160af2062ce1f018a38340918e17044a226c70341239c3e108402a800f0171002e00582551c19002e0058e16819704ec0b140a3a3620e92005c00b04a23822005c00b1c05014614b840f0ae210c43a190fb225e1eaa005c297208e08e470e82251c0e067c0058e13081e32f2005c2630472416400582251c0e067c14b80511c3a17848238055204e386c44f80a3081a387c70a87b50246383c065874481470a5c02890c280170894703819f052e01448238e1d00ea028c0058e1506d210641df8e19026e10c43a1873f225e11cc3c3822284c70894703819f1c3a003c28c85230a4a386c70c826300ea028c70a841b0a1e11cc24583a91c25098e1128e070a4a38640cf829700a238742f0904704720efc1578e130ee21c12050c40f033e04dc23d80a1001a3122050c1370141089e20e847e8143067c23d80a08443103c3be421d844a381c20784231a9d06f67098e09052e03242058e1f0846386c0ae8f71002505760d68e02823b35bc0ae8e19083e015c00780b9023a38720aec3bb0916384439b80331c2a38746b78e0d04961784216413b860a275208ece0d0496047435386b7029e433c16a873a823b02ec6b78e0d029e32ca063c23d208e449c09d909a813b08f482386be8137380c0d58ec8803f007c709823506b215b470e8e170192103c7f7401f97ea387a002c0051c261f2c70b8e1f04420f6c08e8e030136037c00f8e07033e087200fc0051c260274704801f1c3e031c70d8d0d1c1a05741128dbf1ee231d20aece1f013a38240638e1b003e057470382251a1a36fc11e8e0c82bb387c11083db023a027470480051c26380c027809b01be067c3908d1b21fe36fc09b90fb02b904761ed80051c26380c23d8e1908e6031c70d811d033e099c703411d9c06027470482df000a384c701847b1c3211cc0638e1b0136037c70f822104a6418c4b4409d818e386c04e8e0501de380c04d80df003e00940078cc519860f6c08e8e1f04520884211823701720b5489081ab1c1e182c42141538272426a08ece1f1c06054c08e811f018e386c1ed80051c26013c04d80df0442108c131901f044d054e1ed809d1c0a03bc701809b01be00946628cc302a636fc1128e07033e387c1148221046e0b544b44153800a384c70184731c2e031c70d83db0136037c01281bd02a6067c7038473000a384c701847b1c32099e70f8253884621020dec0c71c36009c00780750002385442f841b07be1aac28783e90d7648a20a9c04f12d206f415682d52362001c11b856d0e35031e04e8e0501de00946628cc3018e38240a982d50805054e0638e0902a6380c0d680051c26120404e8e050136037c1ed912100e6382c18b86d282a70f6c70780051c26037c701839f035a120404d91210442387a063ce1f018e383470181ad000a384c240809d1c0a026c06f800f07b60884890815305aa0b847038e0f01b60d340b081d08443009c03a84b082a70f6c70181ad000a384c240809b01be0872063ce03035a001470984810136037c82380c71b7e08947038153043b04d468d415d8d4a38620a9c02500e6382c139809d1c0a00147098e0301be0c1418b8e0f05c21e4410e89d4818f411c701809b035a054a04ec0051c26380c027809b00e2069404e8e0d018e411c2b6815d23ca386a0aec09d1c1a007c007904702ba02e40a880f1088e210a04ec09d1c12380c0d2809b001e0f6c0ae847f02a636fa0aece1f1c06069403880051c26013c04d840b083a108c0de8e151c3646c41ae84810741031e701809d1c120b7c0028e130f9638340638e0f208e387c70181a500e20014709809b01be007c89084812026386a063d0471c3e02747048e03034a01c40028e13009e026c00f800f04a646b43928221218211cc2408e0b1c36057442180b8813b0f6c70f80711c06069404d804f013a094c131901f000a384c06f8025046e0b540634253800a12ba04ec151000a384c00f8025001e0f6c1298e0d013a08cc16a80f1088e099c20584170172210c70d42679c060694038809b01be25a487381351a45027670b822f013a0f6c2b68e03034a01c40028e13009e026c20781bd23620c0c3fb8e1a84a7444c0388e03034a026c1ed804f000a384c70b840f04c6407c06f800f05aa40ac77d879108f6381c70d8e1901b614c40ec4221800a384c7018071034a037c04d912108f638642408e1b009e46b486087c3061a05b443382ab1c0d027670780051c261f2c0028151013a0f6c70181a500e2384c027809b01be098c80f839f018f1e4470d8423044d02762bf861501e100160028e03013a40bc0634127862e382a063c00505aa380c0128237013b0b7c704400584d6099c80f86a7018e36fc0028e09013a3834093813b0776175c7084127a08e32cc70e409d804a003c1299178800b031c6df8267203e1a9c3679093013605cc0028e0d013a1ad2063c2670da21aec11283bd077e381c70b8e111c32149406381271c1a031470f400581360c84002806282e708f40b98005800a0882133ce03004e331466186b9035a)))) (q (q (ReplayFast.packedGroup 6 0x4e46f040a5829204d46eb409f9996270204ec0570025026e35080bc81032bec4a4407386ea3512031c627165901862d78a6a80bf0e1c509405988760642019c25f05860d041938310805b127400fc43706ee139c22940119a8213a42728c30801f2b0c5458c30801b198c33083fe8017173431c4009935e04f40a78dc8800b23241a088da8007104406183ef0996056436e86d900c21acc1ec80070101000600082d5003e3824889800b00120042000ce03001636fc0048e070266000400680bb000a003c0018e0d052a0a647058e0f1c3a32cc01686a10ee63812001c01f1c120034056800b1b7e00146628cc303c6093c001401f80020014007829f0536383c705801f1c0a00b618b816a803f380c006801f001636fc0048e07026602ec0ef401f8016416a004c001001a036c70682971c120024000800d01b6383414a8e0b1c3e0a5c70480a9014a380c0058dbf003e384c01686a10a7611cc7b684811c32094c70d402d801a002c6df8e030176054a00fc001052a382c70f82971c1202a40528e03001a02ec058800b1b7e00146628cc30afa296c09c84731ff214ec350401181ba0032000c001014e380c00680bb001636fc70b90170f96384c0058dbf0822386c70f857d0239002600681e3047202b40058dbf000a3314661800280030034056800b1b7e00146628cc300b23824000823903c6000e009801f1c210006701800b1b7e04e47018001013a000406386a12162380c0d68e1b00b238240018e13001a34b470180ad000a331466180131c220d6463883a11c3211cc1334003801a34b470181ad1c360694702800b1b7e3314661811d13ea10aa000c01100b2382400080631c1a380c00680bb001636fc02690c9005a000c01989691c220b5406540019c06003405d800b1b7e003c0398071013e00040048e0b1c0a017c18b86a1219620040904059801636fc70181391d4a0044701800f013601640d281ad1c0a386c06386a121461fdc16a83510cea049a063c00d0176002c78240599d4a0164006409b9c06003405d800b1b7e01cc038809f1c16381457e909880c7380c00680db1c0e067c02cc0bb001636fc02690c68023380c00680bb001636fc70781ab00b2383406d8e070266004470483211c5d004602c8e0d0022444a02cc011001636fc02c823d00c6078c7044059801a02ec0058dbf009a380c70781ab013643fc89786f30d42016470482e102e501660088e031c1e06ac0058dbf009a003405d809b0de61a8402c8e11018e00b4065c1e3001a02b40058dbf000a08dc2b6802b129e0d8470a8e130e6a3872063ce031c1e06ac0058dbf009a003405d809b21d501660058dbf0066016204dc0111c1e380c00680ad001636fc002807300ea00040048e0b1c2a079464b8e1100c6016435090cb027214fa031c00b1b7e08e411e82331c11016600680bb001636fc09d805f1a5a072a008ce0f0616382400880591c2200140398e0b03d201d470a800d015a325a02cc0110012000416a8e030356003405d800b1b7e016470680db1c0e04cc6b8885e80b300440388e0500120b5470181ab001a002c6df8005001e01646968e07026604848c786cf02da074c065405985aa380c0058dbf00b2432c09c812080b3002c6df86a1048e04ea008ce171c0606ac0058dbf05aa00448738e0c802300340058dbf1c060b5406d8d6f1c0e08bc008400d8246384c0068059083e057470d40598246384c00780590171003604d81231c26016400680631c120a5c0058dbf208e013400780c721fe01d470a84190171031e0058dbf001a018c704823d1c2e449c09d8e110246384c1dd80c6827700cc6a8409d833e381a04dc4331c3600340318e09052e411c0058dbf047a027404d8e0f0246384c02c829c813b04ec0918e130916385c0058dbf014e048c709800d00c638242068e15013a1cda09dc4331c35048e70b800d00c6382414b800b1b7e08f4823840f1ee21a2a064c265176e0852031ce1700ae00340058dbf001e387412580b900c609ac7098e1f03c6108c20e82371c36385416a815d1c0612040d98c6700060322031ce1d00c60ec470940638ada102c0058dbf001a17840078e1f0846107470d8e1521ea43ec3a184310e4614640ec8e06801b383470e800d0ada018c006800f0ae2387c56b8e12801b003402b82e9001a015c0058dbf1c12380c09c82df0fc500360068e1e819346c43558d50818b07ac11a400d801e003405c40639ade3822006ce17001636fc20e8e150842384c87a91b10d561ccc84990fb00ea108c70d840b0192003470480c51ffa018a062c00b1b7e00146628cc31fe1004e0f18d16801b002c6df800f10ca28b43b28e0e8017003c02a8e1f001600340098e0d0246174405c40139c2e0034005856d018a384c70f8055001e103c05c841d043a38543a1835d1895003670e80d91c1a092470180131c12387406c8e0d1c2e0314709840f001615b402a8005001a10c43a190fb074608841ae8e111c2a00fc0f1894e801b002c70f8e1701b2383405d856d018a384c70e82251c0e14642918e1b001a0a648828e0e801b067c2078053027642c4379800d074504ee2f09110802703147098e1d1c2e103c06c8e0d017602c4005856d044a381c12282970025002e0628e131c3a08947038f331c1215c400580b1017603641228e0d1c2e) (q (ReplayFast.packedGroup 6 0x47612288e881ef199433785f680e30cd419e833912d62a3407b88da809b142c2484017802e01346d78453067a0ce4335865d0479005e0388339067a12ec00b811d1312137c5dd411d85fa182c04dc4df11d9005e00b804d0ce20ce419e8daf1b2e08da00bc04d002e126435d854300e20cf425d83751b5e09d42a7811d002e1264843843f0135047630f8323023a2f645ea8bcb0c7e320208ec34d0c3e03cc19185b70d261b142ae8595201626245dd88f9029a06f2038c3230cba19ac19c833d002e126402684bb0d760dd454c8951154a137c30c807102ce153c08e8aa110e22a745078aa282cf0c8c32e866b06720cf4026801709321aec19a84bb15322a340388aa50c7e18644a8815509be204c1ba8daf08a62a7c0b38aa31a622a7464f80eb0baa3c8211eccab0221059e00b8499087e199433784910a161424891411d86721974335833d002e12640268813087e01c404dc4911e02142c28485770bbd01c66d7845315a5013600b84990d4a005c19e8339066a199413a84f9009a23b45ca84ab009f0bac5dd404d809a2a5447484bb05fa2e82026c4990cca1acc3328323009a236c25582eb2015013621c84db02aa133c3b087670e161b8c25d804d095622dc16080fd059d013628d88f9029a05f2017c96b0682258200bc33d06720cd4338866504ea12e404d84531b5e044400b8bf3004a03ac0268eb1009e1aec22985370a823c6c28585091eba2be41a88d4d0176035c7198f0f1e16376c14c81ab005e1ae40b38f16809b0cf413a83390972026c6d78017023a19943388453022214dc284850b15f20cd41a8802517e63d7406b8d4d0d7610fc28c866f053a01340388fc102cf1ec437c407182ce124a026c0bb1a260f3c11e8071009a39547148e5d1c863924694804f2199013602680a912e2092c1f78c5b0e29092e7cb82991f05013611e804d081a3f2211ec1a7034a3b7a0b3c66b0cba1f442ed404d80e201346fe8dd51bd637fc1f7804f0bc210ba026c071009a00bc35c8f831f8e092c83e411d8ce219942a040db823a240407e88bc81370cd419e86b70a1612e43388665013642e4069c1d10a81026e19a833d0d6e142c0b385090672045435a84b908e619c433282750a8206fc0e880bb01ae034c06d8d890a4239c47338e871b9e0004246802f1d0a0b8411e90492196026a290c5210aa603dc2eb4553953222dc36f8a948a431af42a988b4891b19ac32e8e711cce3a1c74d8dcf0002069c0278299005e1ae474c86bf0d521c54751840f0d623a4486e848d06d2148235fc3e907e61be474646b987de1ae235ec0f701f22a3a35dc43f19cd1ae620686a88d6f12e435246b589720cf419c86650d67401c30546ab8e96368a09fc33f027d0abe30586ab17762e8428d900b11f21a9c15746ab8c160bf447688e911b6136c21c80fd08aa1a9e3a986ef052d1a9633886650a6d1a860788688810702fc04146959fa209247c545df8cca19bc2ef468b9fba354a31ccf510bc23cc2307c61d0c3e2a52305c95110fe0bf44c445eb8bd216dc28745e993de2a8c17c88f68bbf36542f745d781fa23a22d6d1691781154e2a9896f01f621f22a9c0fd01ee23722a4cbcb0b622f5229fc53f125a16c449b408d811a044229fc5b70b5e24aa1edc3db178114ee33282ea8a1f2a7447882f913d1105e3ac8bcc869b46845e641c9833a0722181c5bd06990abe26d8d74847f18c41574051847e0142066c4170605028606680a0896304dc6f644af89b6329a20cc64d083100862ad8020810f156c043407f834e01fa245c40f0f5911fe01e8eac843342f410c4453887e33ba018c423228e303402e80ab073a00c40dd847e86370cdc18d4433a0a2183a216c5b1196901b62d8806c883f16f43ff441b8c3243f220cc65d122510462738cda88171a5448b4403808e412a0e4c0bf03910f7e2e883b121e50b4e27782d282ef1a140bb43db91ea070c4c243d9879e1ce21d4c4ff17010d5e2e4839306ae425430a8553199a32848df43a58c4636da1d0c62b0b1616fc5b5439f879a1e2c1e5435d8a9e33a42bf43598c3a3292141c2830c810d4e26f815512450d362738810824f18740934321876610fc24743118b5e2b82186c55f0e1a0a5a185c5b115c90abe2a4857484ff0cbc03e84eb1fda09fa156c671209d0aae1c49094853b349c2fb429b89e611a214bc2c1064a0b3a135c4e50fc1031606282e8836f06dc1a9426785fe166417a88d084c708c417442538bd617a4339424782861e52122c0f701f625e211bcbf30ab240e400d8110844f252c193896a844b106c8fd42238c3a3342110cdf907de37da10ece231dcd07ae00d8025022507a608481030d11079644481e501f203f446141e5920e03dc55d41df87ce10020e9c25f00c1072e0768cba837b0ca436a817c82cb03ac0b241b98a52458c2664191805209c20b9c5c50d0a3faa0b5c5b117bd058e59a8205193d05761bb87ec82b30ecc8c441538bfe13a4652413b8aaa0ed42bf4133a40a1022093c4e901f23292091c12301f203ec4af4123934a03dc55f411d823a266c07b8ab4823b03e407d8954818f1fc406384ab095a305a06ec9251855032e20d8d4a818f1fc462987f109523072061cc4509fe318a053c0a71252243424d891a817b06e40b540a7814e16b448140a7894e23fa052c0a51d7e) (ReplayFast.packedGroup 6 0x2edc06540c98192032e23f83bd06123ccc06590f2819331cc16a827504a2032418486491da61ab472040c998e60a8406480cb83c6094411a8579007a398402a91370c2e03bc00940c985aa09d41288ef50d5a192472c407597962f642cc89ee80a7032c0298ef2806b05bc07180bf006a41d439e87bc80a7072406480cd03c6094411a85790ada0c2406883bd0392032c775840f007a398402a838900a643142058e691dde3b5c75987d3019e1cb483d80751c560a1c01c4075806a05d46954053819a078c128830901a20ef40658eeb007a398402a8ec7046a15e42b6840f00a634447778ed71d9a32ac20580750fa6033c14a8eb321f643fc0cd8a910846145a068c1c900e2033612881e30a3608d2038c07107120322065cc7303920f041de8251007a078c16a80cb1d3a3f1c7d8813108f634d45f886d1071246c46338fbb00e243cc11a40cb84a2078c11a80d1078201542b68299081e11e436891b10a4a03341d3847b1ea63f2c06b80ca88f30b5406881c907820aa47408f5301c204c423d81248533146c2bc80d103920f041de8251007a39840f180551e8e3ed474980d705322fc2205cec701de185a14cc38906fe04c46ce8d371d8e185c7d682e701de10343da8f1315223edc23c84cb0a3e102a068c1c907820ef4128803d1cc2067c14c906905aa03448628d730ada146c2bc84b100ca1b4486e91b10dd215dc7da824702da05ec7278287227915de2b6840f0a4a03341d3847b0c2e21d47e544b19d423a4c20784b10a7711ec82f40d186123ccc12883bd07820a64834851b0ada0b540cf81bf039200f473081e300aa034423f880b071200e489b82291a2e03bc06f8071209e03dc674853b0da243748d886e90a4a3ed47498837048d14ee0cf806514ea04a2068c2510782072401e80c90ad2082406890828a4b103c2ed40d181a20a4c33290070aad146e0e483c1077a094401e90f30a3615fc132866d0b9a18542aa846b07350a6612881e3046609440e48e9d05aa0c243248e570d5a09d486c829883930f041de853b0aee175c09a81c91f8e3ec423d80eb1e3a36b4076825103c600f43248e571e6605c42498adf1106040c10a41c98bae03ac06f853b0aee067c63982d507820ef4128812121ba1ba42ef8fb51e2614940e486491c9d177e06f819f05aa048436891b101da094401e8e6103c6103c11a856d074e11ec6d982291f9d175e2bb8c7305aa14ec1e083bd04a2078c02a8c970bae19346d98dad1b3a01744ab8137081e08d42b685db0e62407c258864b1e3d176e1d387d308f63efa2ebc251007a39840f180551a2d15de128803d1cc2078c02a8d11046a15dc07682291df915de6888d168aa70cfc173453b84a21d446a1803d1cc2078c02a8f331a2e03b41148f588a37146c064c25103c600f4064452188f606ca28dd0f30a9e0ef42b5450ba1e6153c1b5830c836b15040da8536899f118c80841ab91ee0bf455141a79836321462f849b188106860d081a5033e06ac77f41a1834206740d38eb88343068475444bb891a3b0c0ce8eb4891b06940cf8f08891704e40978dcc885f39940a28dd2884f122c5178820880b140c56243dd8c4a1f121a6d14f16a6018219ac2df1dc50c3602a803b1a4100fe01f839a85f7483427484e713310bae53d8a85043e29fa170c123111a03f446342af855e0b8446c849d11990b8624f84ab16650abe4658b21094a2caa14ccf731cae09e47c242978c2e413c0768d1681ab1a1427785f7080a03540be423d8882110c67b415d89ce0ddc8f5815c82fb10148fc83fe82b7056c60485c114f5056e2df85bd14a102365418a7b0b6a3232038c41d0df1013e221808c802f01c400b8665009e0bac5e2404f82b61994038804e82b701c429d8297174219c46cb80710a762f3414b8ba102b616f40be415b8a7601c414c8bd9052e2e84338815b17a632e4079823d0b1a0aba11ec15b00e22f4c2a2827520160c3411e42af9ac227c214cc071052e14ec5d0815b17a619c419e801712fe08f430f832305322f342c48d851a610a663388071052e14ec6cb8ba0852f199414b8499200e12a403888f8852f08f4038833d067209d433282eb0896402c28d86a71b45092e0e1824a847b14ec11e424b89521b7a122c61b190108f619c8071154904ce338866f0265056e03883390a76056c55241678e321d7c18986071fc5056e00b8071067a14ec0ad833904ea402c5dd8bc502aa059c28d8ba107ba2fdc3b0870b052d059e038853b04ea402c0ad8bbb02aa005c5e2833d1a7a19bc11e816717ad08f630f8323084e1a5a0bec7b11721059e2d885b3179a2e442a78c2482b7199419e80712082262209fc6ab0f7101c60388017067a056c0b3863b06720c8c0be81dd0f620bf44bf863b0c32182c8d088ed1cde05542de82e7027e1a5a0bec17d02ce0bf44748167067a18ec19c833504ea129c157407182ce0bec03881ff13c901c633881671b2e05f40ad807105fa23a4353823c82fb059c00b91c282b70cd40ad816782ce0ce400b8071066a09145468a9b153212b40e1817d0dc61dfc6674245867222da11ec4a71b45059e19c833d12a101c600b833d0672059c11e824500e22542122c147117e129c45c407180e2050419c8167116d01c611e833902ce154c0384167867a45840b3823d8ce203cc65c4167867a))) (q (ReplayFast.packedGroup 6 0x42a404341c78b9a018a0d2c1a5183106ce21b849d183d06c61818da6835b16dc64e407187a601c20d3c3231af906960798b828347015467b4199958206620d0c1b1030607420cfc3810535067602a810910ad066e1108dc0831f37640a48ec082f704e409a8de2826f10dc1ac4129886e1212056c10d1999015e274812880ab05ec0c78137015a015c02a8d82831f41dc412881282f704dc056805700aa1fcc15e8318826f04dc84b417585ba0b6c765416f89da2db209bc13705ee1f9a0a1c3351ec504de08d884c8253127484741218a8a16242ae40df866605ca054c4ed1b31028e2728b6a812f17241c984f30e3901fe1c684c1200e19843318cde80e32e3c029ccd70b4500de40c8405159900d65dc8bc309f62eb2009c59713e1000e12880130006078c1e18bf500a5004e1288035000600f473081e300aa0efc18490831e6601fc09b8265002617c408d85c70e5615e411480d108c21312009c013006a078c1288003007a420c7998c73012e1c4c0388e610ea20efc184807f026e099432480070a3209d405882d500aa17642b6857f0976155434483e101be028c0548f151f4a3d2401b8e508153104c529873121f6407c3a18121026a3d4479884311eb1028e25d8fa71e9a394c78c8037826a00dc0b887bc812f00f412881e31cc2000c01a875118e6420c79980a9077e0c2403f801305ce04dc13282d10ada02c416a90e10c9201540a182930da605bc18283170bb215fc2aa868903d2037c04b81df07c1025e246809708e604a40d986d101463e9a04bc51502ea3c247a680971ead05d66da81750d2905be2ec857f1efe3d247dc81e902dd05d609a858682df09246da4143807a09440f18e61000600d463990831e660efc184807f05ce04dc132866105124104038831f217104de2858ff51a2504c62498f010c26034201ac251006a1ea2095c5031775049630d861d186d038e2e3872a80eb18ec2ca807481c312fc276847081af3f6423740d199063c92053c0c7014d033e5858baf05ea278a01ac00304a2078c01e80350151033626f8b9481972c445e682f513d102ee49e896105ea2622009cc73007a09448418f330162192418482a90006078c0098713015200d408d82e70b3e1bb482080f305a20cfc1df84c1217219843318f61081209941498d13062e15fc0ca90b71dfa01947618db50492032471081711d5502a601e82150a9e083a041c6150d410196711821d00ca3892009c01300e331cc01e82511e66015417380710a9e1a240758fc280e300f4128908321763ccc05882a9000639840f18055041e185c01a80ef1fb20c340e58113075e06241e1857f108613148ad85d8802700f41288f330c920c2415480031cc2078c02a80130afa44dc2bc83c3041e08a47ec803505a20b640e5811320761312009c0131df901961f98eec8027004c029cc73007a094479980031cc2078c2bd83af041e0b9c153830d006b3f0c827866f1ec1004e1288f33061243cc77a85f100ca3b62003c5cd03b5000e128803d1cc2078c02a83bd07820c24799807f0026001c00182d90a9e15e47808215020e167c0e28ef88007001c639803d04a2420c79980531cc201540f183bd061201fc00980df0c920aa41e080350b3e3f0c173856721e6032c65580711086000c14280ba80070f0429c838d007a420c05786490612000c07b902506a1000e0c780831b6a092476a81a30005020e75b80cd1d79000e7108ed51da23aac0018e6280cb178403a4007807a09447998053077a0c2403f83c1000e01942a78fc280cb00f412890831e660ef41e0805300aa31cc184807f000e00d4730801301be0b5432482a90afe185c6558071088603bc42180a900ca020a054c19f143e06b47834083878200f484188430a72167c324818f0ada0c241de80830152033c7bd8f8110b23e1a067c0c71d2d020e5068083141502a61e085e10b3e19240c78309015203dc05dd04f0aad02a612489468107034405d407f8c2244dc2bf400798e600f412890831e6615b416a864906120aa473081e300aa004c3ad80df05b2153c2bc8f0104ca08542f882750206041c2cf80790b9a001c054808301ae01fc03a4083881e07147e4400787d2033c003847b074e1cc480f813d0249001e7aa819f026a048436486d120f646c41d180070106397a067c0b107ce033a06bc1c51f5d033e80788431f66033c6da80d71012148c2cc859b18f1035e1248f7c817702ec23d8137036639e2068c13101750196206840f1d1e39347d58f4102f6091c8c68064819f3cb47a280cd8bc2069a065c40b0cb610643cf40c9931626346758990817714ec09040a1893a129c4ff400382de000a03fc6390bc23e242f08ed901423dfa01ac0c900a60f041de8251007a0aa41848c732106192416a80bb019600d406781a1019a06840708f031e9e3d0c7978e391e6e05d4098847b00fe34640d98f27060a0b247a540cf877a0f0402980c9019600f412882a90c9200d40709083017631cc16a8e6100aa42ec00980f10c2a15fc03880cf1e063d3c7a18f4b034a1482067c19f019b019409590dd0dd236040e3403583c63abc7788e271d7606740a1803481970aa474d8e7b0b3e2852064c251019233d401e8e6103c601545f8856708150326128803d1cc2078c02a80c9019608542b38ec701de0aa469d86168197) (q (ReplayFast.packedGroup 6 0x159c5d94403880613d465c810d0eb1100e3d88b89096a10fc47884ad03aa260417e81c3153a07ec51d807d0805092e1358bbd049609ac5cc91a1153a0ccc384424b84d637441358bbd04d60d2c30c88f116ae2e6417e84e1153a07ec51d83270496343c0798bb30872329422ecaab1791092e5ab8b9911e226041258bb284d7162c033826b177d0a561be829484d7162c1a580670c3223cc256826b173611745d484ff05fa2a7c0fd854b147a260c2df81c3065e1c0a22ec0670b1623cc2568513069509ae033858b11e609ac17e8a9f0666313c5da426b8b16019c5df826b08b9145e2df866684d7162c1a580670c3223cc2568517175213fc17e8a9f03f6152c51e8983044e16fc135451791e612b4289c4b50f6210fc5c582fd153e07ec2a58a3d03aa260c03e81c3080738ec201809888bb162c03380dd0b160d2c033861911e62d645cd84e108ba260c17e8a9f03f6343c51e80f30b7e0c9c6528439176911762c5806704962ed21a5c06706962f1c2c989e8844f089c194832f1455084e014801d04250d2e2c5859913d50a262758be084c725b433684b90a6e06d42848688833744d463041998b0e0bf401b4083815e205a033c64b00ce3a7c03a81990106043c08383e90512098c0cd83b3096a0f0a144c263076612d442383b719f20f0a041c19900ce3a7c03a808304c610fc25a864684c71434054825b0ba219aa0ccc0751d3e019c32582e70332066c087810707d2098c84183c7181a0a22131c0670c960664087810707d20b9c85c864d04c610aa144c62521060f341e384610c2e46540748dfa8337043c08383e90c4a0df41c384630a7609a430b8289046242e48418dfa833315e4033864b00ea0b9c37b8e9f0a26066c199834b033240b400a8c50833742e40cd85171b21066e289845d0336197e4e5860d81ee413a2bcc08300ce192c1c7860d0af2191e31286170cb611aa306c45f1981020e033864b0c2a144c173864b00ce0e3c5c1868f010517de60683c68af3098c1074517871e00f41e64513855a11ba243c9450b3226d2224c66d22bd100e1c78403079910ae312820f0c2d00ee1c783cd007611c2201c03b08d90d4600183c6863730043ec4303875e112421541c193f212844fd40679d3e01d403381c1016217448cb83b1063632b42f8857f0c2a155443782e72086413c87780eb080507060e083030a1a019a181c3b305d208c403381c11d3e01d4181857f10de189c8828513015e0d448d1820701a2420c67c83c686a30ecc2bf823122ea197c068848719450c0e17480671d3e01d430a86110c1a15542bc8cad0be2192c17381bb209e091c844840280cf070431d8303098a01d474f864b05d208c41a8851700ea3a7c8ca8cad0be215fc1d780670c4e081c01585a185b2413a033c2b700ce084a28bce3100060f2a033c6270036006403383a307990d462bd85790796328c32385f0825b3f347008ef91d4604b42c3430380ea3a7c18183b31ede145c118864b0c4e1a842bc84970c2603442d082e71cfa0d4433786650672468c2fb46a98c920f1a350c3b3215615fa32fd1750cbe08a2181c64d07663dbc437862706662abc28b823100560c0c11485a11cf9145e1d990ab0b050c0e1d985df0afd070603a8e9f0606070432586a10a2e1a9e82182e68a2f17441998a7d0a2d1a962df81268d43192c313807503821744342840505d215e4352915b0cb619c435046a580ea070432582e90d4a438c17346a58af21a142e884050c4e193419986a1a09e0b6473e4251803a094234ac53d21c60b8a0e0c0751d3e25b465685c70c960ba40e0904e86070ecc25c83cb07860c0c6518479007e01e484184450276036489b83a68d131a1405c92150be114ee087853a8cd71a140588d628cd3136c2708b708c973a7c43745df8c2a15ec24b45db8d0a1f222ebc19d1a1d11e634285c502ee0a7423c457d8562038a292c4f1044232fa03ac5250b1616545e885251d3e01d22bbc3b31e0214822b3c5031cd515762e0827e8a77041c0154127886e049a29cc4e909b626b2292cbcb0b3627a474f8bcb0b1e2f1a290c22f0ff5147e04e83c68a3734e427489b48a17068c27dc445074d132e10084bba05a2e0c258c0eb02251236107819e82cf0ca41a08aeb09fa05540b387d888ff12cc35d447b865e26aa23cc68509de150223ac327135510b612f842c8833055426f8418887b097c4a144318d0e38da20cc6970e2e45620e3c4ef038d027e03e809e8827055421d87631b3d0fce3c086c312850fae21f83a6833711bc0ccc4430882081c0fa802a80cb019409c819b1b8a0fac1f98dc2832f06640cb440d9bfe04e477b40d7845600aa02ac05501ad04c602a81308107015404140d180aa0342201c055080508f602a823c852f015414b429d80aa0a721abc05506ad102e02a9230839701540e5440580aa25621f4c0550d110e9e02a86da83d301540f443a380aa345a1c0c055193d0cd602a8f2486370154697431780aa11d2186c05519250c0e02a866885930154686416380aa058a154c05506350a8602a894e8537015442d429980aa1e7214ac0550f1d021602a80848513015421e428780aa437a142c0551d8d094602a8972848f01546ca422180aa2dd210ec0552029085602a8ffe8173015405c402b80aa00aa107c0551fb1037e31380de8393) (ReplayFast.packedGroup 6 0x163c479420589ce2e2a0efc0a100ae019c1178e3f167241ba0d3c0571c7906660cc8c2f09c62f9a0ccc4e114ad04b66638c2f095a242a07bc54f0a41036610281f30055028603380a101b20e3425f80db879a000c17440d980ae036407b819881b321bc02b806701b219643378adf01b6077c2b48351075e230206cc2b70b36278402b806710de08340fc84af01b60adc2cd812d0a9e15ac1bf82ab14ee082406c829b131e0f940ab8adb06ea07e42a7862315be0a5c21a81a6856f019c02b886f01b6153c2b5837f14ee0dd4104856d0ab60adc30c824905fe0a6c45888fb0aba223215bc629140a27f42ce812d140610e426d852d0f26140c3a490b109061d7452984cc84470e2416981e5981a0f0a0efc54f20de16041d885d8825b04b44fc84a5112904b624e84ab0259036603383750142015c0ef86570cb6036426341df80ce153c02b862303be0b6417387af067e225444c812d0a5a140c3ea874883bf153c31183b301a208c483740d981b214f20e0c9f309d625020ddc4e7127d028602b80a101ee06ea02ad04f0ce201520ddc057014206664f7858f13d503de2cd859317a1028602b80670a9e03dc03380570142153c1c683c7076206642ec858083330284033854f17fa1964118842b041a21ba096c9190b36225a050c05700ce06641c880a121060ef405885d921e5028617480670c4606641c8854f06fe015c06d80a10c76131426383cb046238c401582d90a1a04b2050cc1b0b3602840e0419980ce015c06d854f0c7613141e680f7807a420c0018d130b01036e1d9906f04620d44142835d1edd03661dd835c8133153c1cc842a80af019c04c820900ae02642be886e8133019c06c820300ce015c2e180d902c63a7c31f85c319ba082c31d80f7004e006439582b512da1a143118b1d083a108c169883d012a39bc06d900314e61a0c871832301320dd40cc84e710ba35f20ccc63b1cde28642d983968133026417240db8c7639bc30c8815022a182c27580db00020fc41ab807d0fb228dc4198503143a0bf445540f78d0a170c25c84470922142458e40d980ce170c06c805712da272439540d980ce170c02b872b0d0a0adc06c903d10de188c7b0854f06fe085407888430a7a196c33885a081e312e418a405780ce015c1c685c30696058c00c81f3041e2cdc01382e701260ba404cc24f000617c481a83c6812712d40dd849080af019c1a581ff0696019c2e181f302c6009c02b85d70126019c2e1834b02c6009c31d80f70a1a0f942b384c5014e00640cc8e6f1f7a3f141f78e5b00721492049c05700ce0d2c31d80f7002a170c0b182e905ce006422390e3228242e4821849701d202546568d030cc6065202bc34b00ce07fc31f80670696080c31d809300ce170c1a5816301ee006404c8815022a18ec26281d5133a182c7378a0d02a2077c1ba80f1152a015c2e08a1680af1864348874d0446015c07c88ba81e30bf44a6409380ce0d2c10180670b860d2c0b18019004e045431d80f70ace111c07891410126205404c899d0c32182c73782e7067e036c1f883570fb219da06dc1e5118a1aac06d45679d3e0d2a292c09501620e7a1a5c34b07a912be14283810ad50d5e3a586a308b628820ddc1bb10a10d2e03385c31ec20dfc437829b0c76019c07b85c31ec221bc1bf821504120aac1ef8b37008a0d2c26280a703aa153c31184c715be0b6407790f9141a21fa1a5c3b3069643cc7b7910519f10aae1de800320dd03de1c484af01ee077e55383cc81ef0e242e18a77095e08140ff82ab0aa2077c292873906ae058c30a8623098a30347b7880701ed077e2e1840103be102420e86631a051496048910713b912be15586110c2a29dc31180c4812716ac049440b85fe24f207bc2e705d2410c12780f719310f563d482e88697153c3118cab01ab02741744075a0720b62033c0d500ce159c03a406781aa019c03a854b0b16092e47982fd153d01d606a824b0696019c03a84ed0d0a02a425f81b5236a06ce205885481ab01d4125834b00ce15f41ea80d50a4a12bc31d8619178e2e6451d81c517122e9c27385c1086e1d64687833b01e606cc5e48ca50f321f6c0c68646895f019c03a824b01aa0f5434285db0e4e1d642e284f10d0a189c71b844f1ade1a5206ac3d500ea092c1a5857d0d5a035431d8b99130228ec0e288f117122e9c19785c1024d035623c85c501aa12641e78b99130223c45d38bb301f2140c25746ad87aa01d4125834b0afa12e423c86ac8593207c16485368d5b18645cc8981147623c45c484ab09d203e419785c1194a10e45d943d587aa01d4033824b0d5a14942c58b9b17162ea41bb802d0e9e1b144018bce8d2b00c434a43d580ea092c2e286850e4e019c1a586ad0b1615f447982fd153e189c71b844f04aa352468083d48a4b13c434284b90a6e142429246b189ce2652356c58b00ea092c1a5857d00ce2e6c4c18a3d0b7e0cbc3568ba9093a049c47946ad80ce162c03a824b069615f451e832f0b7e13a425c847911e62e2c25580f906ee088a355c5b307a648aa350c5db0b8a0fe406a466b80060f22333ca3b0c8f0c9c5ab4579947a0c9c5ac45138e6e455a07ec32d01fa0d62201c4ad09422452135d0391955092e1358bbd049609ac1a588f108062e9c2898567a342152c54e451389fe12b44c090530eea))))) (q (q (q (ReplayFast.packedGroup 6 0x166c55645e796920054514825f160916661bd8486805b00b402b8b1705ee00b447b458b8b160bdc499892c864312d4190403f81e212e41d98599007d159e2b384a7095a232a2c5c0571682162c5a2417982f22f8c35845b38b66268c27389968b6713a42758be48b572a7c19689828b3b1ec427983870c86102439b86a884cf14ec827402d805a120c2ce82668b43169c0cd42678412099a2cec02d03f6120a2ccc3650925163e1e583cd075e0e6a2c0d0cf04ad0f4e1e98a368adb080c0f345698be62f8426e8c20851330145de41c183820a222aec62b0ab9159e46784ab1649030e06184fd1899144e0868cb886ab03742c58dd0816f171471b8b1d0bda02dc20e835500b90fc62e2837b0bee1ce21f0c58b190d0f7e5cd84ab11e50a26144899e82f32f8c4d0402d82f200b41018482805b00b41c1439987e226021c1c0570706162c66c438380ae14b4589435d8e5e1f1a117c5c50f6213cc1c385130c8505e6016805702f2164c24e822e84c70e6449e426193060cbc51e417993d60bd458940bb95de19e2016c0bb005a152c24140cb864e2d52018c3b3096a4212016c0bb00ae00b431185c314ee0f7c7fa837f07c200c43958309222637ec0bc8682806300b453b80ca805b120c02b81b700ae02ec018848304c2015c05d802d09ae098c607868506ba101427c8383000a19ec3ec8719006700cc464438385ee0b161628b0884c71a1440f82630443174411040318062032e522802c806300c405d8629002a00b402b84b716220e0c06544af875e0f0a243c1f10bad0e0e33c87d90f061e5c1c140cb9676138459440318176015c00a802d096e2c3c2708406805b02ec06584f10d0a015c01686230b860f7c669896d080a444c018867302f30cec0f3402d80ae02ec065848304ce09840bc8685036e0d7420284f9005a0d5c17b844f91b60c9c453402d94921864348874d221a2bbc00282f716162c1c0168b0886bb17441d8846282f312e40bc42618c4e1a142e285db0e4e38dc22785d1069e101467c891100620ebc130426780ae099c5584179876608b42eb816b888a124a065c63f019605ac0bc8ff506ea080c31d805720c236c4532871f15a20d741fa83d3108905e605d801500ae05e425b835682f302ec30c816b1492005434986c50d2e3f7431e80570cf22bbc05d801500ae101c25b8b0710a62c52065c0bb002a05e419d80cb1fea0dfc14d40cb8b66032a231c5f1222616120b5c0bb14ee05aa1c1c38306ea200a1c1c5c50e720f3c2d1416b802a015c25b816b06af2bd41938a2282d7005402b816a84ff0dec1d783c682d72c4457a8b151446033e12f816a8197032c17a85ab13c227b44f38e35138d032e02b86190ace15b42d085690d5a359c19386910c0e18fc60f40bb8906189c06784d7017609fc06586850dee12fc054858f036a0a740e891b50d12196403583cd0796118c3e840cb819e135c13f80cb17f50cd62ce84e509d62c7a13fc0cf00ae08ce11982f710fe13a4474423392c213a458441bb86ae2c9427289648177033c26b848301762cdc06581bb015240f432341bb95b216640dd84e509c624fa0ddcad90b32121c27589f6819717142c040bb819e015c05d8a77037502ee06780570c7602ec06584e90b3227820e0c4e909ce264a0ddc1c105ea06ea067c4830d66080c02b863b0176033c1cc832f0bcd033e3598ff50722120c2e181f9095e015c11980cf06662b3c0758b82819f18643598b3714ee3fd41ba863f0906080c02b863b066a033c30687d90176303c33c8383049209fa119c6b30466120a306c74b0d46423c510427f8c32212450d82f514da09fc58342338406015c19a85c303f22cdc8d182330e56183431d90e1098a075418c808111251a5617b8960892b1a54519428f876608b47538493051e1252359c48300ae06dc11380570c320c2c34b87170d861acc1858af516222c54511854704be169235ac2f700091ace17b803391ea229c01988da8d5b1ab451285b1144d1ab62da85bf167d12de17b88e911de23d44538e3511b506de19981b7096d1a565a78033173911765a6803317190c2e185845c8c8f189c25f80a909da163c395803b0ea2041c32c83cd08c60a1a2d9c0570b6621222ecd04f211239da2d9c59915dd16ae17a89da8b43015c4e8859915fd16764b184e312cd163e34280a90dee13b40da87fd1b5e096c82e861514d116061c38643081244f42fb41c183822c6c2758964838313a427389628377070427481ba8a3734e428d8c288adb015c5128599138907961c381e50c8515a602b8b270b32275a2b3c057167e16644ec455d8c5a18bc598452d85ee23ca292c5d10be113362e683dc87d718941f5449d85ee274a241c05703cd10ae51d8bc904be2d5a1f8c32f14750ef6520832716b903f627480fc866b07e47fa854f0c460edc19a834f19f2185c22383a2866b19347fa804b0a9e188c19a43bb8666447c0dbc1b720590e6619789c68707212433c435d95922b421abc4e9247d0cd63ad833486971a14393431589b62eca0bcc05702f10ade1c18d5c85570b64089429789320f22117c8930b2623ca0efc0dd0b1e04b206cc38d01b1069e107846881b3203422080a188860362033c4e322160dba02bc0670142080c0d380570b1e077c54f405780ce028410180571546069e17e81a703be) (ReplayFast.packedGroup 6 0x1a145818b09007e2c4c3158b11005a06c405b8b0686af079c0fd80a3010e080c588431183ce080c05180ad002a0d5c18881e7007e288c5878b0916262c4427083a08623079c27a828e85c316bc1888fdf106610542f140a38146291a0d4cda3035101d603a811282470b84091890a889728cc5cf8b9b03a62d3a051c56d01450d3612f834c814732dc2ae80ad014600b422545678d0a0d7425c881f03a306d40e8444b8b62112c17b82330a82106a2aeccb7015a18bc04382f7114e236c002842c8aa328c41938b4c815b07ec0f340a3939e079c0fd862f051e00b418582f7196e02b42a88541014601cc23f40a3814623ba056c07301590a3e147855d005a19043dc856703ce080c58a87831ff62c422b3c28f0aba00b432087b903ce0bdc47a845d040632da056c23d0159154634a887e8a1736945de44cf8c1a20520f0c5af03c104862db812089930d9426742b78aa20ada092c6190249113e30d8690837313640dc41538bf2054a0d4c1a9099107862c981e0883f139c20f428f807e079a116c3db0b6236942d6416192c2070c58740b38d0a2bb201fc03f0c7606940fd8161016612641168227051e141c10e8327094e2d52147c10d20cd08b624c803f0646191c31d828e816705840fd803f0ca60c8c016822d002a10142a580b2845b07ec2b3416183f6069401f81610a162c0c116821d0956113a116ce9f0459142e0fd81a5007e0c8c358822682c307ec0d2803f0ca60c8c0168161044e101458180b3843a080c3338ffb1a121e242ff80b2843b28cc1938b4e82c307ec0d2803f0646189c326821d040240b40b0850a843b00fc0fd81a506461ac20d2c03f005a07ec0d2821c892b12542528540834b06940fd80150acf00fc74f84b705ee150643f832f114d12de4b0832f1445125651a832f12f511b65e08b9d0fde2eaa0d2c03f005a07ec0d2821d880a3a7c10e846d0406199a202ca3f064e2d6a0d2c1a5023212645c181f10402083c29d837d19cd069601f8e9f03f6194c0168405096e080c24a8021181e2e645d38437034912de2a58495840607ec01f802d058a0e6474f846c880b00fc74f81fb005a12542028087096e303c32087b90ebe080c1918b89173240b40a88af3176512de1018bc8880b00fc74f802d096e101460781b114660cbc4bc449597d607ec01f8495096f080c1cc4495807e07ec162802d08db303c684445d8f063fea202c977065e28c2162ca3f065e261210ec63b043a152c0e2421d843a0ca488084a510fd087646d84a516a107965ad83291309072647784e111d101263ad8049073500fe0fd82031d3e00fa06fcaef0b7e286a05dc46d101900fe05d862703ca150410e864d01be00fc524845d0c9a04642b481c9241100fe0f280bb0a8200fa10ec54101760794342802d007e08742ed81190ba212dc34f84f9080a08ca10eca4908ba303c01681190c821ee438c821d0589117601681190ce5087624a84e708b900fe34283b309720f0c1e5803f00d617142778177036a08722a0c1e5017600c4268445d88ba28c2268c54b015112de0168540815313b434284bf015214dc8da825a83cb07942b384b7002a08ca25bc56703ca12dc26845678c7607942b383330d120a3e00a8499051e029a2b3c6890c76374428385bf0acd07960f2854b12fd1506185867283cb06dc2a080bb005a1864344851303ca1a4c35486c51ff62c522a0c5410d130c2c016841a83cb12640f28a488a83126432340bb9d3e02ec571443d985a13944d14225981a089424b433589b213944d6430d9302137c5d940bb9d3e02ea080cf1f1d423d4c0808dfe855f12642a080a681771a2419a863b017608b418682af0777021c588430d8232021c65b422d86760ecc100902d0776058486c830c81770cd4016863b045a02ec157843d14363f7a21ec02d162a303c31d82af0c821ee43cb8af5087a2c4205dca47181e00b408c86410f6e3f7435980ba845b0cd435686b7066a1ab435d84b9069e00b411686b51f3908b61d9822d04e200b435e86fb0956136c48f46bd869e273c25584db000a2384456825f1ed11aee1d9822d04e20d3c01684d10cd23da44548aef06821acc5ad46ad866a0d6c2b386a90d5a2c5235cc365078d1ade58484db161919a64e686b718ee097c33446b78d6e097c5b184d916c9134659184e109a11ade3e68c2c8a9b153447446b38c5e3422344c3350d12132e19984ca8d6312e41474689866a08cc344833506b600b431d86a9162a1ab460782af16d51ab6016861915e20dd46408b108d53186434b871705ee00ca344c33506b61b1c2b3c6190d461ee401684b70ace3f6a339cc0f16d50cd62a58335095e08f440644af83e211b61c7837d0a76083c3fe43359d3e00b419a835b0062303c4bf8b6a866b3a7c1ad81f109320cd41ba84af08da080410744af895e14ea238c4d708d218fc23846478766421219ac4990c8e0cd40188512866b18643398335141e2cec25688d48ce7186417b8bfb141e23d2323d05700be18fe220853a8c7b0c945ac460d802a2d82303cc9b1539120e2418b568bef462c55145f399d2125a2cdc0150779127600a866689070ca44c0402d8906015c016859b0be617dc24e88908bef080c02b802d0b2a17cc58845138dce1e8a27ac4f50a2517ce01685f30b2a32da2a6c4a70a9917ce2418203005a)) (q (ReplayFast.packedGroup 6 0x126426283b309ea000c2c18615005a45dc008882f09f20ec433e8a83221506ee0fd81b70375164e34a843383862f120ddc0ab03f6080c0dd81df805a004435f41bb83f6089c1a782030156049410081f103aa13d412a8003037610cc2c5868902c2141c0ef836d002235ac3174161831e058479c458b905e101c255859288670d3c0ea8499098a0efc2c98689209e072c219850b19b217846474433844e162c00882eb13561f6421984f9092d162e2ca858a8b27089c0178a1b15de20bc1f084070b7e13a407c83568377000c0fd8227069e080c0558593088e029c0c781bb162e2c643048b108b27000c0fd8227040602ac09284c5077e160c30a9177005a293427c8011105e1a5c7ee867c8b031aa42c044f583aa0d3c367814888cb186c2858d3288c3238c46f8ceb11b90e565858127072a2c92224cbad024e2e7a1d8c50b0b2509fe1d983c6815707c410080ab0177083c05d40ab840207ec0f883b104fe02ac12a904f0a76083c1be844908d10f8657783e1105d0f262a286b28157413c313853b041e067c1be867323aa02ac1e4427f83f606dc82781fb096a13041d8820308ce119413f913d19c60d3c0ea850d005a1b0c41788090d6909fe25a846708c20ec40fd81f10a7613d413f822e89eb07ec31386d4876307ec0db820103e2083c0fd82030762413c0f886d920ae0d3c0ea853b06fa11a42868663200e00b4361882f101213d479d8f9b09461da236cc3b1209e1b5e08381a306fa0eb41e143b183f606dc25a84c103f60d3c113850d005a293441788091a7a361c1d846d5a3aa02ac1e344f58a1a314c40484f51dc11b4e46b88d3043e2342368cc3f1ace2da2367c02d105d053e0a78edf027237c20a7c13d029e374a364c34f03aa00140b38d7711022214445887d1c6a21ea1f1c34f03aa142c1f18aef0bc23cf2361c02d19621afe47288d9058600b400288b311ca24bc49c861b1acd1af65c88d551ab2391235dcf35026a3b6a35bcedd026a3cda35acee1026a3cea0a4c6b5029204d46e946b59d7204e46ee46b38c3640ca358c92f196e2342356c8ed09fa23ba354c0af05751a5634a89888d3714342c38f9a8bc33cac2f08f368d133b8c09a8f3c882724e4447891b1242239449788fd082622ca061c95d06b100d60618034854f0a9c02e43b1857e443a05cc0b907620f2a2dcc36d024a003c33b87d90f061d2c35185b9064e2dfa153c5d5054d19ce25a837d075a0f22335c7830ff116e62dc866b0ff224ba335c5b90ff231ac63d884b186d191e1d7875b0cd6160a2f9c1cb0be604ea317c935187612a463f460d86ee31022fcc6630cc244f41e084088bbf177c27d45b998de368c61d45a786f60f1a0cdc19b0b7616e42db8a4a8337066c53c85c1180d066e2de85bf149d030e0cd80c30b12169a0cdc0c30b12066a2edc035014a24644858ceb124d0db62dd85bf191d02ae1d7873706da02ac30b45d18e6e0d8c1e145ad950a32545bf8c85169638d46204167914621e445288af02ce22b22d1c36b092510960fa85d687c729e463c8b41186a322c71a8b788433196c32c805d19f20f8a055c05d084a086488980aa887b189c21e82aa8b2726fc6358b7b0dbe30da27dccab09f600aa0c9cb4318aa064c635440d881a053c09e8dd88af70d8c133456d9236140c49040bf817e429a0c7c18f05be0b6c76f418f99fa3d7a0bdc17b031d0f8e20483e2803b009c00e811280a7014c7fd455d983a047c595454d96ce097c52a44f59252047c59e44d184be2972227c4e909b626ca223c3b30926413c2238e76887b15ec174441589fe075a1ddc5890a8a05721d2c685197e06d43e743a197b6140c5ee41a5834a2e1426f8976819b03344bc43818f061e5c5c78bff0b450c5618a8b9886af054c5b5434d970e0ddc5cb43118a9a12b42558b9685eb10f427084e9136d0bc667d8bce85431eec22740cb89d2032a0f3cda31765069627584dd12f905de10e84a70065032e26d897c816f097c5a840a3856e0852019c0cb147100b652c8033119200cc05184ab1612028c25684a5006600b458580b7161d00b605184ad094a00cc0168b0b161e2c4423f87b106ea2c1c0388b0c815b13e40bb403380660bdc0d28311114e23a443f85410b6a13a405681e705421aa2056c03305ee21fc0d288e909d20c442a0802d10d223c2019c2f7034a0c44051802d114e16d40f380ad067600fc1ef820311e23fec3c08fdd0e2e1b0c0c68032834b06940f382030159069617b8311005a23c4185834d034a11fc1ba8b8f0f020bd41788fdd0e2e1b0c44988b7006600fc199818d11e506961a6831105ee229c0f380ad0a96069443f88f30136079c13b84d115c50d3618882f7114e028c01688ef094223ac3d888e709c62a0445b854b0a8221a2188c1e703f602b2170c83100b9028e17088c905c2028c17f89d285c3028c05642a1866607e45c18ea7041a12c208ed16102390416085810507010a3e2b282a1001502b617a8aac8147028c58a856d015902de2768d96815b028c05680b703ce00fc5118b1112c212dc58983a109be2c3205bc1e70406028c05b828f03ce00fc1dd8a23162e2c4c1a68af4851f02dc0518239005a09d47ed87bf0f6e1a6c7ee8823104e0b8458b40b7862213c40f3833b051e00b434280b7074a12e46d940b781460a3c0f3831106ae) (q (ReplayFast.packedGroup 6 0x152c1a78039005209c40ae816707e209542f84167869e0cbc13c81d114be3e3c7b590ed019218c40ec415d8a9604ec05384c51f3d00e6055804b006600b42a5882f080e080c573904d0dda037c24c8341209e03cc20c8499148a04da01acb7d14fe324463f8e35168d00ce019837b009600cc05581fb0072059c15b834f24163e8c0ae80350a1a3e820aec2b7005a0d3c1d686ed02ba10c20b3c0ab0a96101c0258033005a20bc01c81fb056e1bb41a08437050e321c31b8aef0c3615141ad819102ce0e740cb85450ae633cc2af41678a96101c016882f056e1bb41a08437190e18dc577861b0a8a06440b381978b12166c1ad80350a1a3dd42f3866905ae3fca0b3c6ed06823f3c7dc80051dfa04d42408f591fa23494420415d9f2606447b58f8f0a960744239815d06e6413c78080f309320baa0aec3fd001e19dc7cc8e4b0fb2109c13d89aa819330fc2688b688073012c1d78166806707ec1a7803306c2080c01c83ad0156012c1d5815d0a9600b40cc80c9032e167a0ecc3770aa235ea0cbc3bf0b0214540cb4199869e3e8a0aec0ab0a96012c2038341050e07ec643854b15de07642c4819902b907662038aef03b20572143c49f00090766270834d1f5105763bd815c80730ebc019c039069e00cc02e86270eb5032652f90b50b5a07442c48579061500e6055854b0096080c0b380c90b3e02ac0fd804b02ce0f1c013854b04060324376803882cf15542bf40c9805a20bc0928a5f069e3e3c0fd8c890b5a087c0b3403380960dc4019857f0dda17440fd836300960dc4019857f078e080c01386ed0156152c01cc499007100ce055854b079e012c10180c903f600ca064c3710afd00ce016882f024a297c58085ad02ce0c2c01984051fca2eea01cc50d148a0d3c01c80c901e605747d18197806a3e820aec19b15de101c64383410a8a04dc0ae85890779057609b815d0aa103261568196809702ac24380ab009603241a7805d0c4e0daa064c369090d012e055804b019207642e285990e7107465bd8b4314f630dc0e88c7a84f3193c541838283b302ac24380ab009603240ec90410cc20dec39c41d9869e032401685d51a262b7441781d90156166402541d98156152c0ec84870aaa0dcc26280a71dbe1a6c09a8f38819345b408d80ab090e0d8c2a5841d078e0f0c26285dd00061a62025c0c90236080c1a78f0d00ba02ac2a5827900960e6c03c83650baa189c1434279a09e0804081827906a2160c2ea427987d21752064c1fb015603242a58f0d088e01a401c844903e2080c12a839b06ca00b4138882f04f2124c0534279869e0fbc7bb8e4904f23d92224c44701560324786854b000611240538f0106e6121a224c2030a96121c1a78449005a20bc7c88f8d1f3a3d7c2b88c88889315542c1444781920f2a1f7c34f14363e547cb8e4907de28c2064c1fb093202ac2a58203024a413c016852b01e620bc52f84191af617fc30083590191106624e83e7843a10142088550865f186c19742eb8b720baa1a0cb0b06822d421f1c37b07850e0e016882f02cd0d561c1802e819b113c61384df134d032e06580cc861700b430d882f0d2e3f746a9830a865f18746ad854d18650c2e0168bd28587202415f867a82cf2dec5a18c8d0586059a0e8ce351919059e5bd8d6714f503263688a5c815702ac0648b8303f6080419740c981921c4c0fd816680c714d4299806282cf080c0b382270156049401688e5116624bc46c888f0b7e10644904167840602ac06481670d0a0d3c1aa802d105e0c2c0a7806b04aa1cac48e866d03a10c2e0168227061612644c48ba1024e2eba1aac0ab0192059c1a784b9088e00b42b3882f0cda053c12a872a82cf0324055820302ce0d54119c3e304662434274888e87c7089c47c81c511ee18243584355800a12e42238355127624d410f892e86ab1b4c57186b1043e14b20b3c0ab02ce00b434a84e91741059e055820302ce0d540928227005a29341d043b1857e19e21d0c2bf1af50e567ce8f771ebe3e5c0288f9086ab089c0178a1b15de20bc2df81c506aa0e0e274840686ab182422441678156080c1a780c90972111c0b381cd8baa3e7c09e8ee482cf04941138a1b15de20bc64383e10b7e33ec36282330d25058649c88e51a0e22ca064c0ab03f6080425d904f019200140fd81610dda07c405580f308c209c4002834f03aa14342c381671e763d9c12f83da82a7075423240c982c21bb410081fb0156167c820811b209e12c481681fb044e0d3c101835b0cae126410081d50c4e03cc00e82ab0a861b1c0e68149227a09542fc83e30d6e0f9430d86a30d221f6437e85631aaa19e433e80c902a60e820e6c6c7044e0d6c0178a1b15de11ec3bb8355072a0d040e64355805e1b1c23d87770fb21ca41ca4161840207ec05584bb02c10cbe258902c83770cbc4c44161840602ac0fd816103bd063e47c838315ed05860c781fb044e0d3c10180ab024a07542c5814900061a240dd81610a0e0d54008862f1ada354c64689ab0fb106ee1a781bb03aa02ac0fd8203031e162c100814904aa44f41e085f10d6e413c089801d01d600b427a83e7076113d620e83b188021af434a418f840607ec05581df03f6089c1a7820303aa02ac1d884470102029c0018161031e2c244b08a2316161a9457743b183f6089c10180ab024a) (ReplayFast.packedGroup 6 0x2f5c13b8a42816715941ba812080d71ee438783990cd60982022c08f06f6001a01ac38b1d2900c61be853a805f0db454285b714f500b60cb8a42805302e40148339067619c4332866f0062080c0168727056a05f41fc8cac805b02e40148339067600d402280b3066602f403c802d0e2641340ea83c10f5e05a4364402d806a02f403c80b9006200a4199834f06720cec33886650cde0c8c313802f005a01ac39583a5097207c4100813c805b02f4014833b00620ccc19c8323005902f601880b909aa00a433880b3197219bc19d8139017a0754199834f047a11ac24c815d0b0e063a05ec167005100d601880b9005219943378cad14ce108458e402f805e101c4178005095603e406f402d805a049413c8034806302cc05c8031005219bc395866520820ccc016882f069e095405e403180520cec0ea8665208200c4199834f0672080c059802d03be20bc0ae40318052199482080b906660d3c19c833b0ce219bc1918b37006200b4417813902a603c413c838719621a8c3ec82c282731cac25f83a481e300a433880b3009502e605c802906660d3c19d86710cca0584389806b01e200b42ea814481e300a43328671067602e40b0806b0e260ce4199816b005a0b4410180f1027101ae03583c101a505ae25780b882c300a4332904100520ccc1a7833906760c8c0b0816b005a1754526882f1b1a00d20b5c16100520cec0ea80b906660d3c19c8323070e0e340cd816b005a175436185931e7d05ae1f0882f000a2fec57782a105ee3f6c2568b0e82c3080c0b08029067600b400883330672293405c837502ce19741918627024a074435786910d461b9437e87d907420ecc0b6816b03460acc655416d805a004424c8ba1106a19e20b3c3330d9d058605c802906660d3c19c833b06460e1c1c68031033600b44178cb102a60e8205cc0290cca410405c415d82ba050409a8e6482bb39d40978eb8817300a4337820306660d3c19c833b0ce20c8c05c815d005a17541ad882f1b1a058489e81db02ce0bec185838282cf00b4417834f097e0c3c0e6841282c305742ea802906660d3c0168145905e0ce46fa82d11a8e3a2c0a2816081a706d4069415d817200a4337820306660ce419d86710cba0c8c313802d06b620bc059804b024a07c4100815d227a076c17d86a30fb20ec425c83b302ce13ea0aec029040619c419983390166012c01680b9067620e409cc82f069e04e411940b98052080c199834f06720cec338832302ba00b42ea835b105e363401a830f066600b4417834f06720cec0ea8ee51e7e04d415f8190806b00b4417801101721a8c6b4803481bf00bc20380df06aa0f841ab882e82cf298c4de415d80520cec33880b306660ce4025866f040600b400885ad024a20bc1ad83230742077c0ea83b30d261b140e8834f0cba189c0f8820109f609fc0b38543227a1acc2b184090bc22e442198377134d02ce16880288157043c0d340958bea00aa025c23d08dd00ce2ac84888053189c055803309e200a402580b3036d012e0198627005200b4342834f009605cc08d882f068e0954393404ba09e00a410081fb009602540198713040602ac2a58627005a20bc0f8834f01e6040c09e82550e561964243810d0eb60f0c24c82bf024a20bc40e80b912ba2eec22a87491fba242433f413d868e04341e3875b15d20f2a086c36b203a296a025c04b209d02f609c88f8809702ac08180290a9600cc04a8201040607ec1a7868509e2189c02580bd0a6e163c12d82550a4902f60558627006600a41a781fb012a040c02584f1005a1c4c41782010406043412a834704a602f4231836115d1043611085f0817b02ac1e383af090d012e278804b22b60b843414095806600a425c8479006600a405584f10d0a12e429b8509103e073c10081fb069e025410c84870c4e11142d140b9987e087461d8d6d14b9012e278915b108602f47eb40298156189c014864d1706121c0fd85f50eb640b40c38401015600a45c181fb0172080c0198713005a23e42ea810d17d621840258c03038a021c0c98c8c821b00a40558033090e193431384450972168a072c3ad09720f8a025c04b1eb100a60558487005203940fd8271005a00cc389882f069e02e42ea8e8b02c204bc77240e5815600cc2a58029017205740fd802d0e2620bc1a785d51dca03cc28c816d04e205840e6810d027a157409a83bf1e7e0afc33c8f991f26060c29887d9081e3c447d0874b01ca12040d4415d805a00cc389882f069e02e42ea8029097207ec13881cd02c104e6245842e821b3b9409c8df481932fbc09b8be8817302e40fd81b6817302ac24383af00661c4c055802d105e07ec6a3904f021a03241a7815d017216140b08003029d02e60b38d1315ba066400180b8833320bc1a781c50a320e520aec1fb0156059c0198713040600b44178d470aaa0d3c313815d0006160a0cbc32716bd064649c88e5125e10b4459415d89e20d1c12b815d02c2052429a85a70b9d059e12785851a260aea0aec6b904510326055904f03e2080424383b50be500ce055803303f60052025c1351df900e60f38b98806702ac24381fb0066080c08d80ab069e012c019802904e200e40ae802d0a961f1c197827902ce0d841bd910314be0d3c7d18f6b1c963e4c06480350ade35ec13d8a4282cf02ac0258033005a)))) (q (q (ReplayFast.packedGroup 6 0x49401c806914be1abc3728073090e0eb44c3806480e712645d0813d179901a625c806506ea036a01cc0190a96080c00d88f903f6343c0798039018e01a201cc01b00520064101854b1a1e13c403980390d0a14dc0da807900062b2a03cc7b3073d01ce00c801b03f6080c2a58d0f01e61264034c02d149220740618ba080cb00b4524881d00d1006600c805583f605ba01cc0f3007100d63d788f880330064376801b005207ec00c820302b60154079803505f6089c0298201049e01cc08980ed01d1015601a801b05f600640fd82270c4e413c33786650cba07c4101820102b62f3413580dd074603441d68543017a1acc533809e80a70ba40144035803210fc25a86d701c900663138053006a080c02a90410cae199403a80191cf9015655e8035805207ec11380350406049400d82fb0a56014c10080f300aa347c00e841307ca20fc032800305c60cfc6bd4065879a019424c80c880ab01e40894035803607ec29580531a3e03cc087803480a7413c332904103f6080c524904f044e006c0298055024a0bec0c1880901721a8c0b28c88817b2924113806880ab413c029801b03f6080c524820103e2089c02a8375030602e66588069979a186c0344053803607ec101805280e7049434986c5179a01cc64487f9017100d60f880bb006902e63068c14813f322460185890c1901ce35786930dca1b142b186030a8a116461d4069a032158c4018545192100e601c8bd8806b075465881390069014e0d2803e808316245e9403f97b22f3405c8bd2806b00d45214039979a07145e98b9107762e8201ac9891722037c04f401b83f6006a00fc409008202441ff80b1216d006e101803f003e006c5c1833303e2014c078833303e202f40af80150d0a400c28481b2803f006c19981f11706007c2a580f0803f00a400d8333170640b4079805300ae18ec00f815f002a062434282af0071007e265801b80a6007c096807300a6007c313801b1a1e040c0d180338b8a0dec1d6873914ce195c822401b80e6014c00f802900ae1714313835d0036057431381668037006c1c58069006a0f1c1a2803282bb05f4048840906f603740f581cb04490376313904f0cba09ac0d1407380a6007c09680728153043c246853a80e70464029801f0b8a01cc342896d0d422c7471b841d107901ce00f80530b8a00a402b863b098a00d4314835d01520754039822d1ea502a6687810303460dec1e187370e7101ce11380910836135c17a851b00e6338a00fc029003e152c054843f00a62924113815d01ba1264072810704de015c0bb816d09ae0c3c1be81a282db186434986c502d905de0ea850b08563ca20b6c05710d233ec49884ad18f90576276856681bb152c02b81d5096a3d4c28583db0c52106c6a284d71b0902a6029801f0a9602a4014801f01ba12642a582271492015c289815d0a8a07c410086b308e2083c01880e481bb00a400f854b044e015c52481a50835007e313802903e2080400f80dd1a1e03cc0b6849900a605dc278848703961a1440f83ad09220a741e186590eb505de02b817682db292402b816d030e0f9c333416d80ae29240b640dd8052007c1008a4900ae014c313822701ba159c0b3c65b0ce201d482740dd82ce267406e4167830e16cc0e0816702f1007e0148057023218a4524818f003e199a0c7c62914922dac2b4801f8c821ee43a587831a1233ec62b8c0b003e30e20c1c6850cde19c40c14177949229140c7817701b9063e5248419030f061c5b54033875a00ca06ec0dd079237420c3c5fd0c561acc5e3418392da2c748da842322b5054e0f58075003a00642ac90be825b152c11740e985ce410c24b80e90be101ae12785ee80a700fc029812d00d6126421f80e505a207c408386270a76054c2bd82a70745054e21f84990c4e11a432d8186825b08040f8806b00a6126410780e50062014c10081f1041e01ac24c802901ca14ec0cf819b0a96125402b8ce708e2144c359854502b903961f6904e8157041c087862700561d6c0554053807e01ac24c86270232014c326826b03461d6c0c34053805201ac08c81531a1e04240f88053025a03946e8412d805201ac08c81531a1e07c40848053030603940964183805201ac0a981191a1e07c4084805301820374072c0e5090d030610f835f10d9014e02b80c10ca60ef43338579080a1544029827707a5030624c805706b603042b481cb030613e424840c18182063a0a9c02900ae01ac1ad8153044e032c0c7c6b30a8a0f7a0c3c36b0785060e0cd86190d460f7c0b2c7d922fd01ae01f806b0a9605940b7c333170607c40784165805201ac2a5805706b6059418686290305034e25f816f1086034a0b5d1ed0abd01ae01f802900d6343c079816b00ae00e60438fdb0f721d2c01c41838c8234243dc878305e105ae1ad802900ae05ac18a86290c8234243dc878319f631b426d8c3882db05b461e856882db0814611416b80ae05960b287b9205219045e385790bfa1aca0b2c78302ca0ef433387f90af101ae01f835b0052015c065806b0c56098420d406b8c8201ac5b5407b80f646da0b4c5450ae9059e3158d0882cb1864351416188962e720aec403177d054e5cc84ab11e105168bf8c130fb104f66d1845b06ee2fe209cc1bb148503c675380bd02c9037e47c8433131102f613691d08173) (q (ReplayFast.packedGroup 6 0x29ba026c00701ce03c403480bd01920cac02640bd94de033402b80a8815716fc19585d2815313f434f406981e2033431d84e30f6239ba026c0570e020dd41228074807f2b540824017800e015c0658d09058a174a003c017000e015c034804d007e07d45db8047001a189c09e83d505d2000c1a281c701a210f42ef852f1e0100fe003804d00d2005c19c81f5176e011c313805701d202a401f80e302e60c241a240a99cfa03b4023862700ae0ba400183450c2e10f42a183c707960dd424c91ed0ac100fe003800d018e18a403480570232342401f869d173a2804723889c809b001c006831d002e07d45db80470152072c25c8491009a1424055824701c502ae003862900d2005c0068057027e04a401f83df018227ba054c007001a0c74314806900ae18ec0994069802e001c0fa8bb7008e02ea00bc007001a005c2e6831d0cda196419c81f5176e011c31380a90a96099c10780c700d212640554017800e07d45db80170a96040c05e80a8805f0d14139802e817b011c14740a9800e003402b812c802f001c314800d00ae02f405480d3002e0f52069c1d50c76029c2628d0907b63d4a054c1d50c760ce40fa8bb7001a189c02b82670152126468483db1a860944266859d0d0d02f6003800d00ae0c740968007001a031c19c81f5176e011c3138267041e01a401880d280d313ac2de862900ae3f6c68485d30f7207943c1914505e1001e31d8557000e01a405e80d7897215da05ec0690c76155c2be810c80d318ec2ab8e9f019a015c12580690416129c81487bf0d9618ac02b8fdf01670d7c0b440698496001c25a843f00ae124427c814500e9001e325862901e218ec2ab80570afa06ac2db800704160464059860b09d201a2003c0f10c76155c2be81ab0b6e092c2a28057017a001c0b540bd81e212fc31d80d70aad001e078863b0aae15f40d585b70a8a015c30580071cde13ac67d8783017a037435940f180ae051c0788074828f2fb4066413f89720ecc0fa8627040e04c209ec0450bad04ce0e28128825b18a418e8311025334240d88b9c806312d421f804704ce00c424883ad20460f12074c103051d034e7e982ff01a623ba00bc01703ea081c5db81cb0766015c73e8f6f05ce11f427c833f01d1049e0978128824b1a9c7b741178ab616dc2a4410d801a06ac060824a816718ec314820b0356092c08c81b10c8239bc3dc8783016502f63c687d90179042e08e832d06ad035e0fe81ef00bd023e11582e880bf0a5418b404f901a038422184410216035c1744007897e00341c3905700be013c003408b811e0cf427b8d0501160652082cb9509b22e5a05fc67907021f62045c0eb022d01ce32a86f10dc61a8c3ec8155011601cc1898fe902fe06bc1a180be81e318a468440e989322bda072ccfb0d161e0206fc9e905fe23c206eca97065a25ea06dc13f1fb5034e25088ea819b470c54d40c9916e12b454d40c7881621fa062c37708b1030e0a68147030102f68bf847710d502e622b86b306ea181463480e0813f12ac20d40958882067a049c3b30605024621f8092811b127c093408b86520d4a03cc633075101d61cb8aa080d713c43e0902480d319043dc87b70f2e3f7420d83230ca236ac597818d0b55015630a81051999014e30a86110189012e55980ff156d01261c8837f055100fe17f88f511e6078447b4019803227c201cc62d050500ce02b888e805f19241848292805b00343138229046900a604584c2803300645ec402187e63fea00cc2a51485004e0098bd88023043c1f5400d801a3a7c014400d8022167c00884bd0022189c00680291a1e042408181f105d2000c8208657021a147a006c0290042003400882030c4e410432b8152801b004400c8627020e043c174822b2082167c32b846700190086008801b9aca413a008c011040607ec00c801b00420154008402180422f32008c0190c4e004401681f1005e00cc2eb402f803600bc0fd803e805b00bc00c8011003600a40fd8d0f040603cc046804b0072029c0168049174100e601c82e880972f645218bcd17a62d7c5eb87f904be0fca01fc20317422eec26d803e8093003c061402f8a96004600c8627005e0124008820303e208040258029209e080400c85c50c4e01d4029865705ce44fc035404b8cba02e2008c049005e07ec113801b0032012c0798203024a02343508011014e1a4434b874d0eba01e404f80c30129012e00c802f03f6413c10086710cca17142f6872f012205f420e8132809307ec05e802e8073093c1a5402f83f6006c01c8069005d00e61018048805f00bc101801b03f60122017c02f05a207c400c8203021e13cc00d85d503f6012c33080d30071012e00d80bb0d0e14344048dbb07b90126066803e805f012c00d81fb040600bc1138048809700641c3804a817309ac05c40bd845e006205cc6710cde034401591e706ce0ffa04fc9a713521fbc4dc4095983a309c62c8c3080f32da45b787ef16ed003604a800c809713cc025407389be06f2034c7b1003101260928bcd019a2f6480c87ea807334f401f40198c4e006401c864d17062fac2438203005201241b5835105d100e601c859f0c4e006401482031a1e152c084810303e200e425e82e90006410432b8049021a0f1a032c68f21c6065201cc02903f6006468780f3040629242a5801b005a) (ReplayFast.packedGroup 6 0x2ae0ea82e9000605ea054c597178501b655e80170ab6046c02085eb00da2a5430d859f0dda126454b84370c6613fc45b808f0137026c0a081351d121fba04dc4370a5233fc3bc812f06f1023e8788141026d01b604782f9002e046c2f480410dda23ac31984ff00da23d2047c0170082278437689e3112603ec2a98cea811b23cc17c8a9e80bf2af402f80170ab601cc044cd650bb101ce687810900e1017e00b855b042101064f38a9b05f223ba01cc87f05f22542010c23505d1005e00680070072005c08d8a890afa001c0068039002e046c4d88a8900be2d7c5eb82b1178a3a7c5e9808d0a8e45fc3ec87971286096418f8ee902a239bc0448bba802f001c00b803917ae3a7c003800d00be2d7c5e980410041017e1928aa4802f1c4c0068017154600e400b8bc3059a2af43768b9f10c62eb2010c651064603946858020802f00e402f801700e6023c8b3833f060a09d40068239000e0b5445b830115361c4419881c3157a1bb454a8cf1152d023e0068aa105ce0cfc04d8a9e80e700e474f82e7067e01cc0608bbe80e70b3455e86ed01822e6c6758ba8802f00342fb8073067e005c550809b1d3e023a04dc5891aa606b43ee4017801a0c941668b55157a1bb400b8ceb16a101ce00685f704ea08e48b385d500e62a8404785891f4600841838a8c80e70c9431e882b105201cc5aa408f801a2a7a039c6510b1233ec10f886d0f021e0c14f8fdd0f4a45fc2f185e50a0232a202fc039001a133a026c50d10123f2a01cc04d0dda0134389804d023600342ad8abd0b3e126401f805f0a7e00e202fc61b022e01cc5d88ba500be2e5a039c6af0dca1a8c3ec8cd51c5a0dbc0a08ba310962e4a034cba5172e48cc54d404f973a03ec23640398c3623a447a88eb116e151c3198038809b023c003800d009e2e84034861b009a2f5c2d8807317a62eec26d84b90135027e1fb80c4813718c4355868d015a39ba039c06901ae023a026c00717ae026c0268072813712e4290815907661854674848e811f001c5d7804f17422f5c5dd85b10c36017a035cbbb00bf18cc28180b4809f01a400680070ab6189402784b31b5e11fc5eb805f0d0a3a7c0478b5f0c9a24143ad855903da08dc19b806a811f00340038547087e13b42be8a43011e033a02fc069009e11fc1ba800717b2017c5e980410c6204843c08fdd0d8202cc6a9405f80be013e0278007175e2f5c2d886330c3604ac346404f809e01a2047c64f04be16943cc8aa50582362a027c00d000e2eec26f84dd0c1639bc1c3804e80d3001c74f8069001e2f4c5e2861b0c622f5c2d8868d011b13f45dd40738b62186c3498bd9008206b2034c073000e003474f8bd300d2186c3d88e6f17ae021e3558bba80e7001c0068baf1d3e01cc0348bc5107e13fc04385bd1cde190c1c383cf0e6e2eec1e1843b1faa12640dc87610dfe121409a88f8810f001c5e28baf09fe186c3464073800e003474f8bc50c362f642db804100e645543d88e6f0852366a039c0071d3e2f642db8bc50c3645545d786e117a501a60039154808301045ec405f82b233a419040598c6602fa026c4db177500ee18d836e807310dc43b8136802f464c54a4007800e015c01c800d00b2031c00b82ff138e098c2df803b13c213a404f403b800e00e40068059002e0bfc13180c7009a015c01d847f06ea279402f89ec8077001c01c800d002e0bfc4e385bf00b2098c063862900ae278c2528b6b09be279200bc039001a0164063804d0a3218a400380570c36156c45387e90fca15042df801700761764474833309d2236c20d901b0d661144226860500e623b201dc47f06ea026c80d4017800e229c2df800d018e18a431d803b038a005a01dc00d0a82156c2768069093200ec038c26505d101a645385bf0c52015c04d8b6a80bf137c12240598072003400380570ab6152c68780f3008e0994172833f00b20bfc4f089e50956036a02cc5a908ba23d2026c039001a001c02b804d018e01643dc8fdb00be0bfc25689e680bf23bc2a088f509ca21a202cc61b00b20bfc4e3851713cd016630d88a70a2e23ba026c039001a001c02b855b0a96343c079804704ca0b9419f83111fb62bdc3dc86ad0e960bfc4f08da313c900e600380570ab6013401c881500b2017c034820b01ce16fc20d84ab015222da034c4531b5e0444012821680bf18ec30584eb09d239bc3d8820a80b318ec01c860b000e2054026805701ce16fc02c805f0416071408588b7011a2a5a02fc00701ce16fc40a80570c36017c348870b0dfa02e405e405f800e039c2df881500ae02ac54b862d16d5016631d80390c16137c5374039800e015c30d80e70b7e00e4105806900b212ac45b832b0d221acc80d870b0c0a1144167405980d2001c07385bf00ae106c0438b60807300e402680570c7611fc1ba8a6f0f6239bc03880748073001c07380570c7601a402c820b038a02ac45b8a9716e610dc3dc874b1b4204bc0c2803880b301a4026863b0aae016424c804f071e023c02f40bd916e129454b4059800e039c02b80ab116e2a5c5b987b908ea2a3419b805914dd01a6034820b09b629ba034c04d0c76155c02783871cde1374537404d809a001c07380cd0c76182c272805700d20324054ca8100e901a600380e70b7e18ec30584e5102a015c2e9404d80ae013418880cd0152))) (q (ReplayFast.packedGroup 6 0x3a00ac00f000e1c4c5e6400f801e00542ab400f801e012c0664031847e0184018814b0ce9012e00780570096013407b82e705d20cfc10d824b00ea0a8c11f404d801e013402b8c11152d013600782fd11d6128402b84ff0d3d012e0078045800e1d62007c00f002a2f12018c1d300c209741a4400f801e005401880f705ce0cfc0228091121d01165448a4317a62f5c0268d6c801f00545528045002a00c454485c30c3e2ebc521863309fe012c7fa8bd317ae16d44dd868d00ce0f3c00786431cdd012e5d7861f07120e3473780a71742003c2e082ca808b011400a8aa4808b011400a802f01ee012a026c4d71b2e003a025c0150c3e2a245218bd317ae45542a98d6c80870e340214045802a2a9430f8031002a2a245d78bd9148616ec0228e9f17a5011603386e11cde139400783890c16010e02a8c46806f44147b7403588722b247fb837507b100c600a802f800e2f32015c0950142345200fc52719da45fa00ac621000e005428790410cc2195c00f802b1ec1007e00a83d4803b017c4f040158dda046c00f802f157a167c24c90410cca198c3308e9f20ca18840b184cf002a00d40188bbf0c620b9c19f904300ca354c00e80770fb235ec37a89cd0cd209f2018c03f006100d63fa8886806300c40df8fe10c2e150c00a8031006a00dc021861d0bf63384559813503ad010e550868d1b2618c428e40358c3e1a4c36686af0dca00d40b0804f011e364c05b8a34806b23cc37088ea806300c401b8e2d0a5218743ba8b9b1fba012a018c61f006100be08d80070c0e0d6c01786ed000e2e9c8b385a1230a18cc19f910f0c3e2a72017c6ed000e046c5de835b0c0e2af40098289174e1b845e3401f8dda007c5e18815157a1b1c017806911dd00be2dd85af14e100ae4a980d4803f1bb4015881503aa00d400f8115005e010c3fa83da8087143466a8e7e805f22842dd8122803f41043318661005e055c1c9801f012d00d62cf8499157a1b1c01a87690ed6183c3198553221d00d608a81d5006218742fd861f19c23394559812f082900c666a8e2c805f167c820866120ca005c2b5402b902a0d6c37680070b3e12645de83350a16075428685a11a7e38b2010c5d51d0500762ea861d0c3e2acc55b84ff1b71005e310845f0c2d004e30e861f1571001e009809b0c4e005c2ad80b3000e00740398425088a2abc1da91450316195c27887d70109007600380b30026026c09f8030800f004c04d8021002e001c2ad801d0a96343c081810900e607d4079802b09a62f5c0228ba1103a00d200ec0b30026008400b800700620ba4001804305ce27c45eb801d0c9a0ee4871904307a2144409a856c803b001c0108ba101360b9c19f8bb7003a081c174800301e6156c21e802f1b962e4414b8410805f0ce431384ef02e617345ec8597005e016448d4043813600c410380b305d208c405d801280630084003809b0026189c00b855b027200c42ec866f0cba2f5c5d0908905d20274132804303b6107c5c84035813e2e42018c09b002e156c018904f05d2043c13240318026005c04d86270ab61974168908905d20274070402f881a018c0bd4013813600d419c81f5040e2edc02681cb002600843138017000e02cc0178031020606740f483a7228a1a641db865b000627c412483d7051a019410c4031805e00c401080070136013401a8339040e07d40598bb70396005c08984b105d2000c4f8824d049202ac32690ef005a37ba055c3b3024900be04d804d002600d42e38339040e189c0fa80b3176e072c00b80ab020606741d39145005d02ce00b83d48063026c01a833903ea2edc026801700610136059809b006a07d41038bb70042189c00b800705d2000c05c84c5014e27c4263804d049a09246f5828d1b8e02f40ce81e90c8d02f60ea84b11bbe02046ed8171111d02e62a580b8816701340038017004202ca01ac09b002e156c10980351a1e06740f182e8816727c42c68bd28027026c0108627002e001c2ad86870166004c687804717b202f421280bf0b22165c09d8699155e28245038add2286000c27e8510817f189c212844503ea0cec2a580bf155e451432c802e817f17546de8d7f0eb63ea406090ec817b156c03840138042005c003801301550046083801081730ba400186270a761434404851104a102ce0268021002e02ca026c09b0042001c02680ab8042001c05588f8806b005c2ad8021000e0754174800304ca011c01a404d8a96029c262804c8167001c009409b8042005c2ab406d89c210dc31984ff0135002e2b2800b06ea0f3c1fa40218e26008202fca9505f223a2010c05f007e008202fc02100da017c5db804703ea083c2a5900d17f501b60368017008101b6036859e81530be4473406d8042138400b84c113c22a5417c81c8807300e449e402180be005c03681f5023602e401080bd11de02a405940bd80da017c55e8017176e07d4376802105ce0cfc08d80b901e602f405f859719d62eb205fd0410cae081c5db8621015a0aac2a1811b0dda03cc2ad80b30a7e157c3c486e50fde23aa05ec06d00be2af400b81f50042046c05c8b9f0b2e02cc47440b9802e01b402f8bb701e62af437680b913cd02b68208657176e188405640b9802e2784173833f016b33ac4f140b3a082195c5db8621015602b60f484250c2e0ba41b283af06a1) (q (ReplayFast.packedGroup 6 0x5600a8df304823d8a015c4c1001d00a62148025803e00045308021003e2a6a010c01f11de003400e801f0521007600f8001161e006c0158025001e046c007859f0052128c30d802d00022c5c2db803109822c2200dc02d0052000400d801d056e010c14d8b09150e12a40178b0b09fe18cc89680370e9604d46af401d8042006c000801d0c3a187c584854b150d00860008b06803b003c01680290002007409a814d006600840008a87001e13fc319803700fe2c2201bc84f225900ce0008029003a053400d802d0412152c5118b090b8200bc585803180da023a017c6ed001d007600e8025801e0004010c6ed16150076007802d0052000425184ff0c6614a43bb87790e961bfc03f8b09024e368200dc00f00fe0074016802900022c1c58489610c3a03e40e1801b04122a1c0ff82ec8037258425b801b1445007601782b7001e00b40008b090c3a00845438209014612dc51180251b52150c8208b15003a1a047398d9304be2bd2010c00f000200a44b081c3005e2c2407c801f03aa0b1c08a8da90a9e046c010402f80fe003a016c4d900022c32015c001162100a600088c8803f1c4c00740118002007a007c011001d009e199907923f9007e17688b6803b2e0c199821501d63a9a00dc5c1242d004600680108027186c009401982ea050a00bc83b05790056121824d1bcd000e0018011800200a2001c1bf061200f40019083002a1bb438980830d6e00441df81350d763b3c7708ec50a46014200ac1bf0d11004609a814d1dbd003e00081dc8013126c27f84e1086e0dbc0eb87d90fbe1d2c37580f51b41001e4e9811f13c5000600086270012003c00386130c223304023801703f2196453b83b307f63d841348131050a017425c8036800f003c0048001000e153c14c400780120004313800f155e0034003801500360044023801903ea109427d843d097a3c0200cc001001a006c0238070802f0024000800d000e1bb400a4009800200340078009002e08247fa80190c9a195c8cb8cf91396334a00cc00f002e00040048ff50412003456f84c905ce2e0c32f40178002002408d800d000e0052004c0090002003400b82090572003c1748003003a195c1a283d72082006200ec54f0c4e08c456f82d90c7e132404983c68033015c00c40098002413c33886651706002417390e3208614f2004c001209e003c00b854f05d2000c3329041198208340fc820f0cde343c10482c7098a029c0ea8a771ec2475414280ef001204045068032802f000400b800f001a01cc00380ad0029005e0038001001a0054007801b01e60ba4118801d1732007c19c87131cfa000c28581d50b3e03b407582e707a21264016833f002e43bc28685db0c723d6200bc1d50906410c62180170b42029429f401f801a022400a401d801e00041748231000e003400a86270a76094432b90548037001c000800d0036005200bc53906b1003e0078000802b037c5e6400f801a0f52000c001001e0132000c00f0aae1bb400080150b96003c2ab804100b2007c2a78f610b3e0dd482084990cae005c00e84e10075007e00780410aae046c2f48059002a007c00080270b3e126427f80ff0fbe1bac4078d5700a9007e000801503ee000400a85cb001e155c020803909ca007c7b083752082167c32b849901320074376803b00b1007e0078041007213942ab8001002a172c31186ed00fe016400e849b00760dd4029856a802b003c003850e801f00040ff8045000207fc0038bcd0dda00040ff8045001e07fc000400f801e046c017400f800207fc0078713000e105a007c00103fe001c20b80310002001c55e859f177a2f2c1448499002a003c0df84291712022c2b2400f800e18ec5de8ba7005613fc03c801f067e003a018c00103fe001c3ac8bbd174e142c19a801500571264251859f125d00560038ba70c662ef427f806f0a520cfc3ba8fdd01fe003e8b38bc68003005400780070eb20004278804b00561a142e1872b09720b244b6402b802a18ec2ab80070eb2012c07b824b01ce015c30c800f035600ac73784b901b2082c03a85d509ce29bc7e786ab09560cac45b402b802a18ec02b802b1fb61edc7ee87bf0d961ee43cb80e70aae08e416a89c322fe06bc018807480970054073863b009639bc2e08057001e001c3ac805f1fb61edc7ee855701b23a7c105824b09ce45fc20d832b0309012e00a80070eb2003c0258685009e29dc39b82d28097005400387590b92003c02f800109e218ec2ab81ab1d3e0e24125807b00e900060078015000e1d64073863b009639bc2e0881500ae182c275841b00fa186432a86e3018647542ab88b701b2045408e800080bf18ec2ab80d90231012e00a863b0aae015c007802b009606ac1a58fdf067e2b1a025c02b002a001c3ac800f0c76182c40a80e70c52155c02b85bb16d613a406c820a8057005400387590c76155c00784990056012c08c4015802a0134007405993c62a5c17c88ea80ab277c0548a92809b1c4c2ab4027811a27aa00ac015004e03dc013800f002a1c4c54480d9121e2e845eb8bd3009639bc2738086809712e411140279d3e005402685c3001e1a140258713121e2a240b1896d175e2e840138437206a013c7378bd7100a2eea027c5c30712299a026c00f0e262ebc5218bd90b76012c5d0890f151201aa025c01501b2) (ReplayFast.packedGroup 5 0x3e003c005800d03fe0004018802b007e000c26780330012001c01d802519c200dc37040018066000c53b80050001002e00180090022000c018802b0026007c01f802f004a00e43308033093222dc016801711ee23c427f84370b6e03f443f80150656229c0058020802b00d40104011803e00c4015803f005e00940198499000600140048017005a23c44738377195e423a007c00300210036017802c800f00244794005801200ec01488e68003003c08d800f0b3e000426080168003003c0018007116e0004478801d007600142cf8499059a0094376800d00590016007801f004a000c00285b7116e187c2cf84990e8e0052002c027007d0006001803b000e22dc30f80110002006c00f80250c6a00144798023006e0064271803f09ca239c021887e806f16bc47a40238006004400388b7065607fc4534019801e1b8400ac6ed0059001600781ff114e16ec00188b70656153c82086610ad6187c0028d7b071a00fa002c00f000622dc0ff854f208219842b581f30c3e0cfc00286ed00fe0124016803f09fe0102006c7ef086e1d243aa8fdd09fe0062003c0090007000400786ed000e003c001834f170603cc00f8015004600342608037016a005a003c003069e2e0c41d8015001a224c01e876d0101000e00a800d1126005400680070046003402280030c8a3ae2022c023003e00540a781491a4a210477080450041008e000800d0046003c19f800d223e1dbc01884bd0042007400f850d12b60054022403d834200f2022c00d0a0613f44ff40418a821a3200cc0190a09006e00d8024807b0ccc554403b801223da01cd041001d00b64758015005a002201bc01513cd009e55e800e804700544244021804200244764021801a00544f2401985ba206a00bc017001223a200bc00d13c2005600a8239000241a200ac01d05e6008c45b801d002e0b7c11d82430472000400a80271dad005600e801705b608ec121801506123de200bc01900b6005a00cc0211bd2007411c8001003220ec3b64021802e003c00e82f3004622dc124803d003a08e4000801f0042420c3228309015e02c441d8f230dda14547ad852312b5005e18c8017002a00cc00e82f304720ae4140828b000247f40024017863200cc11c8001002d009e1a7883b004d00ce08d800e804708e401b401180220026007811b004a0074177800f0dda2a5c27f811f0066008c0eb8009086a403454a4023803a0bbc00780230dda2a5a011c025003a0bbc5518a93085214641c284ff004610ec54c40238946008a01bc00105d900ce24c80318b3e003a016c00d13c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39380 : (runProg 6 (evenMask 217) (s39380,get4 s39380 0) p39380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h63 h64 h69 h75 h76 h82 h87 h89 h96 h100 h104 h109 h116 h117 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39380 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4221 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z904 82),(R Z5161 u117 117),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1972 u104 104),Z5736,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6880 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4741 u76 76),Z269,Z269⟩,⟨(R u82 Z1103 82),(R Z5307 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2207,(R Z5847 u117 117),Z2207,Z2207⟩,⟨(R u126 Z3301 126),(R Z7080 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z461,(R (R Z4860 u76 76) u109 109),Z461,Z461⟩,⟨(R (R u28 Z1416 28) u32 32),Z5426,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u63 Z2411 63),(R Z6188 u75 75),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3533,Z7300,Z3533,Z3533⟩⟩,⟨⟨Z678,(R (R Z4985 u32 32) u96 96),Z678,Z678⟩,⟨Z1743,(R (R Z5598 u32 32) u96 96),Z1743,Z1743⟩,⟨(R (R Z2661 u116 116) u123 123),Z6580,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3775,Z7719,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5204 u117 117),Z938,Z938⟩,⟨(R u71 Z2022 71),(R Z5762 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6906 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4768 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R (R Z5348 u32 32) u96 96) u117 117),Z1182,Z1182⟩,⟨Z2248,(R Z5934 u104 104),Z2248,Z2248⟩,⟨Z3351,(R Z7168 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z514,(R (R Z4881 u76 76) u109 109),Z514,Z514⟩,⟨(R Z1499 u89 89),Z5464,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2461,Z6268,Z2461,Z2461⟩,⟨Z3610,(R (R Z7397 u55 55) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),Z5016,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u36 36),(R (R Z5615 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2738,(R Z6656 u104 104),Z2738,Z2738⟩,⟨Z3823,(R Z7795 u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4443 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z978 28),(R (R Z5244 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2117 121),Z5786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R Z6987 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4793 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2282 100),(R Z6028 u55 55),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3388,(R (R Z7200 u75 75) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z558 28),Z4911,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u63 Z1566 63),Z5496,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2506 u104 104),Z6340,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3690,Z7468,Z3690,Z3690⟩⟩,⟨⟨Z765,(R Z5051 u117 117),Z765,Z765⟩,⟨(R u100 Z1859 100),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2792 62),Z6723,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3863,(R Z7839 u55 55),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4606 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1038,Z5278,Z1038,Z1038⟩,⟨Z2166,(R Z5817 u109 109),Z2166,Z2166⟩,⟨(R u126 Z3201 126),(R Z7038 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4818 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨(R u62 Z2360 62),(R Z6104 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z7262 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z631,(R (R Z4953 u32 32) u96 96),Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z5534 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u18 18),Z6468,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3737,Z7602,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5117 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5711,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2897,Z6790,Z2897,Z2897⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4231,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z908 82),Z5176,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1976 u104 104),Z5741,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6888,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z289,(R Z4746 u76 76),Z289,Z289⟩,⟨(R u82 Z1109 82),Z5318,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2217,Z5855,Z2217,Z2217⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩,⟨⟨Z483,(R (R Z4864 u76 76) u117 117),Z483,Z483⟩,⟨Z1455,(R (R Z5433 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2432,(R Z6212 u75 75),Z2432,Z2432⟩,⟨Z3560,(R Z7306 u55 55),Z3560,Z3560⟩⟩,⟨⟨Z685,(R (R Z4989 u32 32) u96 96),Z685,Z685⟩,⟨(R u100 Z1750 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2667,Z6592,Z2667,Z2667⟩,⟨Z3782,(R Z7729 u55 55),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4369 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5219,Z943,Z943⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6913 u75 75),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4774 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1204 u32 32),Z5366,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2255,Z5968,Z2255,Z2255⟩,⟨Z3357,(R Z7173 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z4887 u76 76),Z519,Z519⟩,⟨(R u62 Z1510 62),(R Z5469 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2477 u64 64),(R Z6288 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3632,(R Z7432 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),Z5027,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R (R Z5620 u32 32) u96 96),Z1791,Z1791⟩,⟨(R Z2744 u61 61),(R Z6672 u55 55),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3829,(R (R Z7817 u55 55) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4458 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z988 28),Z5261,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2131 u109 109),(R Z5794 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z7005,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1289 28),(R Z5386 u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2306,Z6040,Z2306,Z2306⟩,⟨Z3424,(R Z7224 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R u28 Z563 28),Z4921,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1574 u32 32),(R Z5503 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2518 57),Z6408,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7473 u55 55),Z3707,Z3707⟩⟩,⟨⟨Z780,Z5071,Z780,Z780⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2815 126),(R Z6731 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,(R (R Z7845 u55 55) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4642 u109 109),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1054,(R (R Z5288 u109 109) u117 117),Z1054,Z1054⟩,⟨Z2183,(R Z5825 u109 109),Z2183,Z2183⟩,⟨(R u126 Z3205 126),(R (R Z7051 u75 75) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),(R Z5408 u117 117),(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R u62 Z2367 62),Z6120,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,(R (R Z7267 u75 75) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4961,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1698 65),Z5549,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u82 Z2605 82),Z6484,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3752,(R Z7658 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5121 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2908,(R Z6816 u116 116),Z2908,Z2908⟩,(R (R (R Z3999 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4261 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z912 82),Z5184,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u7 Z1986 7),(R Z5747 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6893,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4753 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1121 82),Z5335,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z5864 u117 117),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3322,Z7154,Z3322,Z3322⟩⟩,⟨⟨(R Z487 u76 76),(R Z4869 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1469 u61 61),(R (R Z5437 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z6228 u75 75) u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3582,(R Z7369 u55 55),Z3582,Z3582⟩⟩,⟨⟨Z700,Z5005,Z700,Z700⟩,⟨(R u100 Z1754 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2673,Z6604,Z2673,Z2673⟩,⟨Z3789,Z7778,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4427 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z5236 u32 32) u96 96),Z958,Z958⟩,⟨(R Z2055 u36 36),Z5772,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6927 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4781 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1221,Z5371,Z1221,Z1221⟩,⟨(R Z2267 u36 36),Z5988,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3375,(R Z7184 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z550,(R (R Z4894 u76 76) u117 117),Z550,Z550⟩,⟨(R Z1521 u32 32),Z5476,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2487,Z6308,Z2487,Z2487⟩,⟨Z3647,(R Z7443 u55 55),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z733 71),(R Z5033 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1797 100),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2777 62),Z6692,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,(R (R Z7825 u104 104) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4521 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z999 82),Z5266,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2151,Z5799,Z2151,Z2151⟩,⟨(R u62 Z3192 62),(R Z7021 u55 55),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4807 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u82 Z1331 82),(R Z5392 u109 109),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z2319 u61 61),Z6056,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3430,(R Z7242 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z4939 u32 32) u96 96),Z599,Z599⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R Z5512 u32 32) u96 96),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6432 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R (R Z7482 u55 55) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5088,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1877,(R (R Z5644 u32 32) u96 96),Z1877,Z1877⟩,⟨Z2857,(R Z6749 u75 75),Z2857,Z2857⟩,⟨Z3878,(R (R Z7852 u55 55) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4683,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5294 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2188,(R (R Z5832 u109 109) u117 117),Z2188,Z2188⟩,⟨(R u126 Z3209 126),Z7064,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),(R (R (R Z4832 u32 32) u76 76) u96 96),(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R u28 Z1398 28),(R Z5413 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2390 126),Z6144,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R (R Z7283 u75 75) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z654,(R Z4971 u109 109),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5559 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6508,Z2623,Z2623⟩,⟨Z3756,(R Z7679 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z5125 u32 32) u96 96),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1931,(R Z5725 u109 109),Z1931,Z1931⟩,⟨(R (R Z2927 u104 104) u116 116),Z6852,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4282 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z916 82),Z5197,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u71 Z2016 71),(R Z5757 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4760 u76 76) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1137 7),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z5890,Z2242,Z2242⟩,⟨Z3333,Z7159,Z3333,Z3333⟩⟩,⟨⟨Z491,(R Z4873 u76 76),Z491,Z491⟩,⟨(R Z1495 u89 89),(R (R Z5441 u32 32) u96 96),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3591,(R Z7387 u55 55),Z3591,Z3591⟩⟩,⟨⟨Z704,Z5010,Z704,Z704⟩,⟨Z1758,(R (R Z5611 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2681,(R Z6636 u104 104),Z2681,Z2681⟩,⟨Z3805,(R (R Z7790 u55 55) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R (R Z5240 u32 32) u96 96),Z970,Z970⟩,⟨(R u57 Z2089 57),(R Z5779 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6941 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4789 u76 76),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5376,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u100 Z2273 100),(R Z6012 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3382,(R Z7193 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4899 u76 76) u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u126 Z1544 126),(R (R Z5484 u109 109) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2502 u104 104),Z6328,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3670,Z7457,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1817,Z1817⟩,⟨(R u62 Z2786 62),(R Z6705 u55 55),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3859,(R (R Z7832 u55 55) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5273 u117 117),Z1023,Z1023⟩,⟨Z2161,Z5809,Z2161,Z2161⟩,⟨(R u126 Z3197 126),(R (R Z7030 u55 55) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4811 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1344 28),Z5397,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 Z2351 62),Z6080,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,(R (R Z7247 u55 55) u75 75),Z3446,Z3446⟩⟩,⟨⟨Z621,Z4946,Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5516 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,(R (R Z7488 u55 55) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5098 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1893,(R (R Z5650 u32 32) u96 96),Z1893,Z1893⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z6762 u75 75) u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨Z259,(R Z4734 u76 76),Z259,Z259⟩,⟨Z1079,Z5300,Z1079,Z1079⟩,⟨Z2196,Z5840,Z2196,Z2196⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7076,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z453,(R (R (R Z4836 u32 32) u76 76) u96 96),Z453,Z453⟩,⟨(R u28 Z1408 28),Z5422,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2401,(R Z6168 u55 55),Z2401,Z2401⟩,⟨Z3524,(R (R Z7289 u55 55) u75 75),Z3524,Z3524⟩⟩,⟨⟨Z660,(R (R Z4981 u32 32) u96 96),Z660,Z660⟩,⟨(R Z1735 u36 36),Z5574,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,(R Z6528 u116 116),Z2652,Z2652⟩,⟨Z3760,(R Z7703 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u82 Z899 82),Z5148,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1955,(R Z5730 u109 109),Z1955,Z1955⟩,⟨(R u57 Z2933 57),(R Z6858 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4223 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z905 82),Z5162,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z1973 u104 104),Z5738,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6884 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z4742 u76 76),Z270,Z270⟩,⟨Z1105,(R Z5308 u117 117),Z1105,Z1105⟩,⟨Z2210,(R Z5848 u117 117),Z2210,Z2210⟩,⟨(R u126 Z3302 126),(R Z7081 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z472,(R Z4861 u76 76),Z472,Z472⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5427 u117 117),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u63 Z2413 63),(R Z6192 u75 75),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3534,(R Z7302 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z679,(R (R Z4986 u32 32) u96 96),Z679,Z679⟩,⟨Z1744,(R (R Z5599 u32 32) u96 96),Z1744,Z1744⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6584 u104 104),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3776,(R Z7723 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4317 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5209 u32 32) u96 96),Z940,Z940⟩,⟨(R u71 Z2023 71),(R Z5763 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6909 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4769 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1189,(R (R Z5349 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2249,Z5956,Z2249,Z2249⟩,⟨Z3352,(R Z7169 u55 55),Z3352,Z3352⟩⟩,⟨⟨Z515,(R Z4883 u76 76),Z515,Z515⟩,⟨Z1500,(R Z5465 u109 109),Z1500,Z1500⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3611,Z7412,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z714 7),(R Z5017 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2740 u55 55) u61 61),Z6660,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3826,(R (R Z7796 u55 55) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4447 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u28 Z979 28),(R (R Z5245 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2119 121),(R Z5790 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u116 116) u123 123),Z6988,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4794 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5382 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2285 100),Z6030,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3390,(R (R Z7201 u55 55) u75 75),Z3390,Z3390⟩⟩,⟨⟨Z559,(R Z4913 u109 109),Z559,Z559⟩,⟨(R u63 Z1568 63),Z5497,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2507,(R Z6344 u116 116),Z2507,Z2507⟩,⟨Z3691,(R Z7469 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z771,(R Z5052 u117 117),Z771,Z771⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5635 u32 32) u96 96),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2809 126),Z6725,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,(R Z7841 u55 55),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4607 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1044,Z5279,Z1044,Z1044⟩,⟨Z2171,(R Z5818 u109 109),Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R Z7042 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4819 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z5404 u117 117),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R u62 Z2362 62),Z6108,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,(R (R Z7263 u75 75) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z646 u69 69),Z4955,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1692 65),(R Z5543 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u18 18),Z6472,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3738,(R Z7603 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5118 u32 32) u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5712,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6791 u116 116),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4239 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z909 82),Z5178,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1977,(R Z5743 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6889,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R Z4747 u76 76) u117 117),Z291,Z291⟩,⟨(R u82 Z1113 82),Z5324,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z2220,(R Z5857 u117 117),Z2220,Z2220⟩,⟨Z3318,(R Z7144 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4865 u76 76),Z484,Z484⟩,⟨Z1458,(R (R Z5434 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2434,(R (R Z6216 u75 75) u104 104),Z2434,Z2434⟩,⟨Z3566,Z7349,Z3566,Z3566⟩⟩,⟨⟨Z689,Z5002,Z689,Z689⟩,⟨(R u100 Z1751 100),(R (R Z5603 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2668,(R Z6596 u116 116),Z2668,Z2668⟩,⟨Z3784,(R Z7731 u55 55),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4371 u32 32) u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,(R (R Z5222 u32 32) u96 96),Z945,Z945⟩,⟨(R Z2052 u36 36),Z5769,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3020 57),(R (R Z6915 u75 75) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4775 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,Z5367,Z1205,Z1205⟩,⟨Z2258,Z5972,Z2258,Z2258⟩,⟨Z3359,(R Z7177 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z547,(R (R Z4890 u76 76) u117 117),Z547,Z547⟩,⟨(R u62 Z1518 62),Z5471,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2478 u64 64),(R Z6292 u55 55),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3642,Z7435,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R Z5029 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1792 100),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z6680 u104 104),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3830,Z7819,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4459 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z989,Z5262,Z989,Z989⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7008 u55 55),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4803 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1291 28),Z5388,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2310,Z6041,Z2310,Z2310⟩,⟨Z3425,(R (R Z7225 u75 75) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z564,(R (R Z4924 u32 32) u96 96),Z564,Z564⟩,⟨Z1591,Z5506,Z1591,Z1591⟩,⟨(R u57 Z2524 57),Z6416,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3708,(R Z7474 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5075 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5640 u32 32) u96 96),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z6733,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7849 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4651,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5289 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2185,(R Z5826 u109 109),Z2185,Z2185⟩,⟨(R u126 Z3206 126),(R (R Z7052 u55 55) u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1393 u75 75) u89 89) u123 123),Z5409,(R (R (R Z1393 u75 75) u89 89) u123 123),(R (R (R Z1393 u75 75) u89 89) u123 123)⟩,⟨(R u62 Z2368 62),Z6124,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,(R (R Z7276 u75 75) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z4966 u32 32) u96 96),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5551 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),(R Z6488 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3753,(R Z7659 u55 55),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5122 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z5717 u109 109),Z1925,Z1925⟩,⟨Z2913,Z6835,Z2913,Z2913⟩,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4262 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z913 82),Z5185,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u7 Z1990 7),(R Z5748 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6894,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4755 u32 32) u76 76) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1126,(R (R Z5341 u32 32) u96 96),Z1126,Z1126⟩,⟨(R (R Z2239 u75 75) u123 123),Z5866,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3323,(R Z7156 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R Z4870 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1470 u61 61),(R (R Z5438 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6232 u55 55) u75 75),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3585,(R Z7381 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z701,Z5006,Z701,Z701⟩,⟨Z1755,(R (R Z5608 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2675,Z6620,Z2675,Z2675⟩,⟨Z3793,(R Z7781 u55 55),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4430 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u87 87),(R (R Z5237 u32 32) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2056 u36 36),(R Z5775 u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6928,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4782 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5373,Z1224,Z1224⟩,⟨Z2269,Z5996,Z2269,Z2269⟩,⟨Z3376,(R (R Z7186 u75 75) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z551,(R Z4895 u76 76),Z551,Z551⟩,⟨(R u126 Z1533 126),Z5479,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2493,Z6313,Z2493,Z2493⟩,⟨Z3649,Z7453,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),(R Z5034 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1799 100),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2780 62),(R Z6696 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3839,(R (R Z7826 u55 55) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z5270,Z1002,Z1002⟩,⟨Z2157,Z5800,Z2157,Z2157⟩,⟨(R u62 Z3193 62),(R Z7026 u55 55),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4808 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5393 u109 109) u117 117),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R Z2320 u61 61),Z6060,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3441,(R (R Z7243 u75 75) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z606,Z4942,Z606,Z606⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z5513 u32 32) u96 96) u109 109),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6436,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7484 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5089 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1879,(R (R Z5645 u32 32) u96 96),Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6755 u75 75),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5295,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨(R u126 Z3210 126),(R Z7067 u55 55),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z440,(R (R (R Z4833 u32 32) u76 76) u96 96),Z440,Z440⟩,⟨(R u28 Z1402 28),Z5415,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u126 Z2391 126),Z6148,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R (R (R Z7285 u75 75) u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z655,Z4972,Z655,Z655⟩,⟨Z1706,(R (R Z5562 u109 109) u117 117),Z1706,Z1706⟩,⟨(R Z2634 u55 55),Z6512,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3757,(R (R Z7680 u104 104) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u82 Z894 82),Z5138,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1937,(R Z5726 u109 109),Z1937,Z1937⟩,⟨(R Z2928 u104 104),(R Z6854 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4286,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5198,Z917,Z917⟩,⟨(R u71 Z2018 71),Z5758,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4761 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5345 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z5910,Z2243,Z2243⟩,⟨Z3335,(R Z7163 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z492 u76 76),(R Z4874 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1496 u89 89),Z5454,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2455,Z6252,Z2455,Z2455⟩,⟨Z3596,(R Z7388 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z705,(R Z5013 u109 109),Z705,Z705⟩,⟨Z1763,(R (R Z5612 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2684,Z6644,Z2684,Z2684⟩,⟨Z3806,Z7791,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z975 28),(R (R Z5241 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6942,Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4790 u76 76),Z334,Z334⟩,⟨(R (R Z1232 u87 87) u96 96),Z5377,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2274,Z6016,Z2274,Z2274⟩,⟨Z3384,(R (R Z7197 u75 75) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z555,(R Z4901 u76 76),Z555,Z555⟩,⟨(R u126 Z1545 126),(R Z5490 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2503,(R Z6332 u104 104),Z2503,Z2503⟩,⟨Z3675,Z7458,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z751 71),(R Z5043 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1846 100),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2787 62),(R Z6708 u55 55),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3860,(R (R Z7835 u104 104) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4590 u109 109),Z141,Z141⟩,⟨Z1025,Z5274,Z1025,Z1025⟩,⟨Z2162,(R Z5811 u117 117),Z2162,Z2162⟩,⟨(R u126 Z3198 126),Z7031,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1346 28),Z5398,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2354 62),(R Z6084 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,(R Z7258 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z623,Z4947,Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6457,Z2560,Z2560⟩,⟨Z3732,(R Z7583 u104 104),Z3732,Z3732⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5102 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1897,Z5708,Z1897,Z1897⟩,⟨(R (R Z2876 u87 87) u127 127),Z6775,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨Z263,(R Z4736 u76 76),Z263,Z263⟩,⟨Z1084,Z5301,Z1084,Z1084⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7077 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z456,(R Z4856 u76 76),Z456,Z456⟩,⟨(R u28 Z1409 28),(R Z5423 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,(R Z6172 u75 75),Z2402,Z2402⟩,⟨Z3527,(R (R Z7290 u75 75) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z663,(R (R Z4982 u32 32) u96 96),Z663,Z663⟩,⟨(R u100 Z1739 100),Z5575,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2655,(R Z6532 u55 55),Z2655,Z2655⟩,⟨Z3762,Z7714,Z3762,Z3762⟩⟩,⟨⟨(R u82 Z901 82),Z5150,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨(R u57 Z2936 57),(R Z6869 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4226,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z906 82),(R Z5169 u109 109),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1974 u104 104),(R Z5739 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R Z4744 u76 76),Z287,Z287⟩,⟨(R u82 Z1107 82),Z5310,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2212,Z5850,Z2212,Z2212⟩,⟨(R u126 Z3304 126),Z7103,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z473,(R Z4862 u76 76),Z473,Z473⟩,⟨Z1447,Z5428,Z1447,Z1447⟩,⟨(R u63 Z2415 63),(R Z6200 u75 75),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3545,Z7303,Z3545,Z3545⟩⟩,⟨⟨Z680,(R (R (R Z4987 u32 32) u96 96) u117 117),Z680,Z680⟩,⟨Z1746,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1746,Z1746⟩,⟨(R (R Z2664 u116 116) u123 123),Z6588,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3778,(R (R Z7725 u104 104) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4318 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5216,Z941,Z941⟩,⟨(R Z2024 u104 104),(R (R Z5764 u109 109) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6911 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4770 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,(R (R Z5350 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2252,Z5960,Z2252,Z2252⟩,⟨Z3353,(R Z7170 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z517,(R Z4884 u76 76),Z517,Z517⟩,⟨(R u62 Z1507 62),Z5466,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2472,(R Z6276 u104 104),Z2472,Z2472⟩,⟨Z3613,Z7428,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),(R (R Z5618 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2741 u55 55) u61 61),Z6664,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3827,(R Z7802 u55 55),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4454 u32 32) u96 96) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5258,Z980,Z980⟩,⟨(R u121 Z2123 121),(R Z5791 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),Z7001,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4795 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1256,Z5383,Z1256,Z1256⟩,⟨(R Z2291 u76 76),Z6032,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3413,(R Z7218 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u28 Z560 28),Z4914,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u63 Z1569 63),Z5500,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2509 57),(R Z6348 u55 55),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3694,Z7470,Z3694,Z3694⟩⟩,⟨⟨Z776,Z5058,Z776,Z776⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5636 u32 32) u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2812 126),(R Z6726 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,(R Z7843 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4635 u109 109) u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1047,Z5283,Z1047,Z1047⟩,⟨Z2175,(R (R Z5819 u109 109) u117 117),Z2175,Z2175⟩,⟨(R u126 Z3203 126),(R Z7044 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4824 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5405,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u62 Z2364 62),Z6109,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R (R Z7264 u55 55) u75 75),Z3469,Z3469⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4956,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u18 18),(R Z6476 u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3739,Z7656,Z3739,Z3739⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5713 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2900 u55 55) u64 64),Z6807,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,(R (R (R Z3997 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4243,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z910 82),Z5180,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u7 Z1981 7),Z5744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6890,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R Z4748 u76 76),Z292,Z292⟩,⟨(R u82 Z1114 82),(R (R Z5327 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2226,(R Z5858 u117 117),Z2226,Z2226⟩,⟨Z3319,Z7148,Z3319,Z3319⟩⟩,⟨⟨Z485,(R Z4866 u76 76),Z485,Z485⟩,⟨Z1461,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1461,Z1461⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6220 u75 75),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3568,Z7362,Z3568,Z3568⟩⟩,⟨⟨Z692,Z5003,Z692,Z692⟩,⟨(R u100 Z1752 100),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2670,(R Z6597 u55 55),Z2670,Z2670⟩,⟨Z3786,Z7772,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,Z4393,Z35,Z35⟩,⟨Z947,Z5224,Z947,Z947⟩,⟨(R Z2053 u36 36),(R Z5770 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3021 57),Z6923,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4776 u76 76) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u32 32),Z5368,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2261,Z5980,Z2261,Z2261⟩,⟨Z3372,(R Z7179 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4891 u76 76),Z548,Z548⟩,⟨(R u62 Z1519 62),(R Z5473 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2480 u64 64),Z6300,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3644,Z7437,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R Z5030 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1793 100),(R (R Z5622 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2772,(R (R Z6684 u104 104) u116 116),Z2772,Z2772⟩,⟨Z3833,(R Z7821 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4462 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z990 28),(R Z5264 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2138,Z5797,Z2138,Z2138⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7016,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4804 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1300 28),(R Z5390 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2316 u61 61),Z6044,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,(R (R Z7236 u75 75) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u28 Z565 28),Z4927,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5510 u32 32) u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u57 Z2525 57),Z6424,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3710,(R Z7478 u55 55),Z3710,Z3710⟩⟩,⟨⟨Z788,(R Z5080 u109 109),Z788,Z788⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5641 u32 32) u96 96),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z6739,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,(R Z7850 u55 55),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4659 u117 117),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5290 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2186,(R (R Z5828 u109 109) u117 117),Z2186,Z2186⟩,⟨(R u126 Z3207 126),Z7059,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1396 28),Z5410,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2386 126),Z6128,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z7278 u75 75) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z652,Z4968,Z652,Z652⟩,⟨(R u65 Z1701 65),Z5552,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6492 u55 55),Z2613,Z2613⟩,⟨Z3754,(R Z7673 u104 104),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5123 u32 32) u96 96) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1926,Z5718,Z1926,Z1926⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6837 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4263 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z914 82),Z5190,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u7 Z1992 7),Z5750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4758 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1132 7),(R (R Z5342 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z5869 u117 117),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3326,(R Z7157 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R Z489 u76 76),(R Z4871 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1475,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1475,Z1475⟩,⟨(R Z2452 u127 127),Z6236,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3586,(R Z7382 u55 55),Z3586,Z3586⟩⟩,⟨⟨Z702,Z5007,Z702,Z702⟩,⟨Z1756,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1756,Z1756⟩,⟨Z2677,(R Z6628 u55 55),Z2677,Z2677⟩,⟨Z3801,Z7783,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4431 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u87 87),(R (R Z5238 u32 32) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6937,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4785 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1227,(R Z5374 u109 109),Z1227,Z1227⟩,⟨(R u100 Z2270 100),Z6004,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3378,(R (R Z7187 u55 55) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u28 Z552 28),(R Z4896 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u126 Z1535 126),(R Z5481 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2499,Z6316,Z2499,Z2499⟩,⟨Z3651,Z7454,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1805,Z1805⟩,⟨(R u62 Z2781 62),(R Z6700 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R Z7828 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4543,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1008 82),Z5271,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2159,Z5805,Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7027 u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4809 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5394 u109 109),Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z6068,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7245 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z609,(R Z4944 u109 109),Z609,Z609⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5514 u32 32) u96 96),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6440,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,(R Z7485 u55 55),Z3716,Z3716⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5091,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1885,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6760 u75 75),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4713 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨Z2190,Z5838,Z2190,Z2190⟩,⟨(R u63 Z3230 63),Z7073,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z450,(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),Z450,Z450⟩,⟨(R u28 Z1403 28),(R (R Z5418 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2393 126),(R Z6152 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R (R (R Z7286 u55 55) u75 75) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z4975 u117 117),Z657,Z657⟩,⟨Z1712,(R Z5563 u109 109),Z1712,Z1712⟩,⟨(R Z2635 u55 55),(R Z6516 u104 104),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3758,(R Z7686 u55 55),Z3758,Z3758⟩⟩,⟨⟨(R u82 Z895 82),(R Z5140 u109 109),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1948,(R Z5727 u109 109),Z1948,Z1948⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6855 u55 55),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4298 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z5199,Z919,Z919⟩,⟨(R u71 Z2019 71),Z5759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4764 u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5346 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z5918,Z2245,Z2245⟩,⟨Z3337,(R (R Z7165 u104 104) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z500,(R (R Z4876 u76 76) u109 109),Z500,Z500⟩,⟨Z1497,(R Z5456 u109 109),Z1497,Z1497⟩,⟨Z2456,Z6260,Z2456,Z2456⟩,⟨Z3599,(R (R Z7390 u104 104) u116 116),Z3599,Z3599⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1765,Z1765⟩,⟨(R Z2689 u36 36),(R Z6648 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3808,(R Z7792 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z976,(R (R Z5242 u32 32) u96 96),Z976,Z976⟩,⟨(R u57 Z2102 57),(R Z5783 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u28 Z3080 28),Z6976,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4791 u76 76) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5378 u117 117),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u100 Z2276 100),Z6020,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3385,(R Z7198 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4908 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u126 Z1546 126),Z5492,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u104 104),Z6336,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3677,(R Z7459 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z754 u75 75),Z5044,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u100 Z1848 100),(R (R Z5632 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2789 62),(R (R Z6712 u55 55) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3861,Z7837,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z158,Z4594,Z158,Z158⟩,⟨Z1027,Z5275,Z1027,Z1027⟩,⟨Z2163,(R Z5812 u117 117),Z2163,Z2163⟩,⟨(R u126 Z3199 126),(R Z7032 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4816 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u28 Z1347 28),(R Z5399 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2356 62),Z6092,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3449,(R (R Z7260 u75 75) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z625,(R Z4948 u117 117),Z625,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5518 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6460,Z2581,Z2581⟩,⟨Z3733,(R Z7586 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z811,(R Z5107 u109 109),Z811,Z811⟩,⟨Z1898,(R Z5709 u109 109),Z1898,Z1898⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6784,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨Z267,(R Z4737 u76 76),Z267,Z267⟩,⟨(R Z1101 u18 18),(R Z5303 u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2200,(R Z5843 u117 117),Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7078,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R Z4857 u76 76),Z459,Z459⟩,⟨(R u28 Z1410 28),Z5424,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2404 63),(R Z6176 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,(R (R (R Z7292 u55 55) u75 75) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z675,(R (R (R Z4983 u32 32) u96 96) u109 109),Z675,Z675⟩,⟨(R u100 Z1740 100),Z5579,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,⟨Z3763,Z7715,Z3763,Z3763⟩⟩,⟨⟨(R u82 Z902 82),Z5154,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1960,(R Z5734 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z6874 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4227,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z907 82),(R Z5170 u109 109),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1975,Z5740,Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,(R Z4745 u76 76),Z288,Z288⟩,⟨(R u82 Z1108 82),(R (R Z5314 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2216,Z5854,Z2216,Z2216⟩,⟨(R (R Z3315 u96 96) u127 127),Z7124,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z476,(R Z4863 u76 76),Z476,Z476⟩,⟨Z1449,(R (R Z5432 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2423,(R Z6208 u75 75),Z2423,Z2423⟩,⟨Z3550,Z7304,Z3550,Z3550⟩⟩,⟨⟨Z683,(R (R Z4988 u32 32) u96 96),Z683,Z683⟩,⟨(R u100 Z1749 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2665 u123 123),Z6589,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3780,Z7727,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4319 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5218 u117 117),Z942,Z942⟩,⟨Z2038,(R Z5766 u109 109),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6912 u75 75) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u32 32),(R Z5365 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2254,(R Z5964 u75 75),Z2254,Z2254⟩,⟨Z3355,(R Z7171 u55 55),Z3355,Z3355⟩⟩,⟨⟨Z518,(R Z4886 u76 76),Z518,Z518⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2475 u64 64),Z6284,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3620,(R Z7429 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u36 36),(R (R Z5619 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6668 u116 116),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3828,(R Z7807 u55 55),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u28 Z987 28),(R Z5260 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2125 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u92 92) u123 123),Z7003,(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4796 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5384,Z1288,Z1288⟩,⟨Z2297,(R Z6036 u75 75),Z2297,Z2297⟩,⟨Z3422,(R Z7223 u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u28 Z562 28),Z4918,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u63 Z1571 63),Z5501,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2512 57),Z6404,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,(R Z7472 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5060 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5638 u32 32) u96 96),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2813 126),Z6727,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3873,(R (R Z7844 u104 104) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4639 u109 109),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1049,(R Z5286 u109 109),Z1049,Z1049⟩,⟨Z2177,(R Z5821 u109 109),Z2177,Z2177⟩,⟨(R u126 Z3204 126),(R Z7049 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),Z5406,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R u62 Z2365 62),Z6112,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,(R Z7266 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4959,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u65 Z1695 65),Z5545,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u82 Z2596 82),Z6480,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3741,Z7657,Z3741,Z3741⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5120 u32 32) u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5714,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2902 u55 55) u64 64),Z6809,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,(R (R (R Z3998 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4247,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z911 82),Z5181,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R Z4749 u76 76),Z293,Z293⟩,⟨(R u82 Z1119 82),Z5330,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z2236 u123 123),Z5860,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩,⟨⟨Z486,(R (R Z4868 u76 76) u109 109),Z486,Z486⟩,⟨Z1464,(R (R Z5436 u32 32) u96 96),Z1464,Z1464⟩,⟨(R Z2449 u109 109),(R Z6224 u75 75),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3570,Z7366,Z3570,Z3570⟩⟩,⟨⟨Z699,(R Z5004 u109 109),Z699,Z699⟩,⟨(R u100 Z1753 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2671,(R Z6600 u55 55),Z2671,Z2671⟩,⟨Z3787,(R Z7775 u55 55),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4426 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,(R Z5227 u109 109),Z952,Z952⟩,⟨Z2054,Z5771,Z2054,Z2054⟩,⟨(R u57 Z3022 57),Z6925,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4777 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u32 32),(R Z5369 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u36 36),Z5984,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3373,(R (R Z7183 u75 75) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z549 28),(R Z4892 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1520 62),Z5474,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2486,Z6304,Z2486,Z2486⟩,⟨Z3645,(R Z7439 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5032 u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1794 100),(R (R Z5623 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2774 62),(R (R Z6688 u55 55) u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3835,(R Z7823 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z997 82),Z5265,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2145,(R Z5798 u117 117),Z2145,Z2145⟩,⟨(R u62 Z3191 62),(R Z7020 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4806 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1313 u18 18),(R Z5391 u109 109),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2318 u61 61),Z6052,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3428,(R Z7239 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u28 Z566 28),(R Z4933 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R Z5511 u32 32) u96 96),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,(R Z7479 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z799,Z5085,Z799,Z799⟩,⟨Z1871,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1871,Z1871⟩,⟨(R Z2821 u117 117),Z6744,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3877,(R (R Z7851 u55 55) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5292,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2187,(R Z5830 u109 109),Z2187,Z2187⟩,⟨(R u126 Z3208 126),Z7061,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1397 28),(R Z5412 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2388 126),Z6136,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R (R Z7281 u75 75) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z653,Z4969,Z653,Z653⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2621,Z6500,Z2621,Z2621⟩,⟨Z3755,Z7675,Z3755,Z3755⟩⟩,⟨⟨(R u82 Z891 82),(R (R Z5124 u32 32) u96 96),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1928,Z5723,Z1928,Z1928⟩,⟨(R Z2926 u116 116),(R Z6838 u55 55),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z915 82),(R (R Z5195 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),(R Z6896 u104 104),(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4759 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1135 7),(R (R Z5343 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2241 u75 75) u123 123),Z5874,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3328,(R Z7158 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4872 u76 76) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1487,(R (R Z5440 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2453 u109 109) u127 127),Z6244,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3589,Z7384,Z3589,Z3589⟩⟩,⟨⟨Z703,(R Z5008 u117 117),Z703,Z703⟩,⟨Z1757,(R (R Z5610 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2679,Z6632,Z2679,Z2679⟩,⟨Z3803,(R Z7787 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4434 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6939,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5375,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2271,Z6008,Z2271,Z2271⟩,⟨Z3380,(R Z7191 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z553,(R (R Z4898 u76 76) u117 117),Z553,Z553⟩,⟨(R u126 Z1536 126),(R Z5483 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2501 u104 104),Z6324,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3663,(R Z7456 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1808,Z1808⟩,⟨(R u62 Z2783 62),(R Z6704 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3858,(R Z7830 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5272,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2160,(R Z5807 u117 117),Z2160,Z2160⟩,⟨(R u126 Z3195 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4810 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1342 28),(R Z5395 u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2348,Z6076,Z2348,Z2348⟩,⟨Z3445,(R (R Z7246 u75 75) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z620,Z4945,Z620,Z620⟩,⟨Z1659,(R (R Z5515 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6448 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7487 u55 55),Z3719,Z3719⟩⟩,⟨⟨(R Z808 u96 96),Z5092,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1888,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1888,Z1888⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6761 u75 75),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z3881⟩⟩,⟨⟨⟨Z247,(R Z4715 u117 117),Z247,Z247⟩,⟨Z1078,(R Z5299 u117 117),Z1078,Z1078⟩,⟨Z2194,(R Z5839 u117 117),Z2194,Z2194⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z7075,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z452,(R (R (R Z4835 u32 32) u76 76) u96 96),Z452,Z452⟩,⟨(R u28 Z1404 28),Z5420,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2394 126),Z6160,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3522,(R (R Z7288 u75 75) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z658,(R (R Z4980 u32 32) u96 96),Z658,Z658⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨Z2651,Z6524,Z2651,Z2651⟩,⟨Z3759,Z7701,Z3759,Z3759⟩⟩,⟨⟨(R u82 Z897 82),Z5141,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1949,(R (R Z5728 u109 109) u117 117),Z1949,Z1949⟩,⟨(R (R Z2930 u104 104) u116 116),Z6857,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z5203,Z921,Z921⟩,⟨(R u71 Z2021 71),(R Z5761 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6900 u55 55),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4765 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z5347 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2246,Z5926,Z2246,Z2246⟩,⟨Z3341,(R (R Z7166 u55 55) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z503,(R (R (R Z4879 u76 76) u109 109) u117 117),Z503,Z503⟩,⟨(R Z1498 u89 89),Z5457,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2459,Z6264,Z2459,Z2459⟩,⟨Z3609,(R Z7393 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R (R Z5614 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2729,(R Z6652 u55 55),Z2729,Z2729⟩,⟨Z3809,(R Z7793 u55 55),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4442 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R (R (R Z5243 u32 32) u96 96) u117 117),Z977,Z977⟩,⟨(R u121 Z2112 121),(R Z5784 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u28 Z3091 28),(R Z6981 u55 55),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4792 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5379,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2279 100),(R Z6024 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3386,(R Z7199 u75 75),Z3386,Z3386⟩⟩,⟨⟨Z557,Z4910,Z557,Z557⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R Z2505 u104 104),Z6337,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3689,(R Z7460 u55 55),Z3689,Z3689⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨(R u100 Z1853 100),(R (R Z5633 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,(R Z7838 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z162,Z4595,Z162,Z162⟩,⟨Z1032,(R Z5277 u109 109),Z1032,Z1032⟩,⟨Z2164,Z5814,Z2164,Z2164⟩,⟨(R u126 Z3200 126),(R Z7033 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R Z4817 u76 76),Z387,Z387⟩,⟨(R u28 Z1349 28),Z5400,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2358 62),(R Z6100 u55 55),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,(R Z7261 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z628,Z4949,Z628,Z628⟩,⟨(R u1 Z1677 1),(R (R Z5519 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u18 18),Z6464,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3735,Z7601,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5116 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5710,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2878,Z6789,Z2878,Z2878⟩,Z3885⟩⟩,⟨⟨⟨Z268,(R (R (R Z4738 u32 32) u76 76) u96 96),Z268,Z268⟩,⟨(R Z1102 u18 18),Z5305,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2206,Z5845,Z2206,Z2206⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),Z7079,(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨Z460,(R Z4859 u76 76),Z460,Z460⟩,⟨(R u28 Z1414 28),Z5425,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 Z2407 63),(R Z6184 u75 75),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,Z7298,Z3531,Z3531⟩⟩,⟨⟨Z677,(R (R Z4984 u32 32) u96 96),Z677,Z677⟩,⟨(R u100 Z1741 100),Z5584,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6576,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3764,(R Z7717 u55 55),Z3764,Z3764⟩⟩,⟨⟨(R u82 Z903 82),Z5158,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1971 u104 104),Z5735,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6879 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39380 ok39380)
