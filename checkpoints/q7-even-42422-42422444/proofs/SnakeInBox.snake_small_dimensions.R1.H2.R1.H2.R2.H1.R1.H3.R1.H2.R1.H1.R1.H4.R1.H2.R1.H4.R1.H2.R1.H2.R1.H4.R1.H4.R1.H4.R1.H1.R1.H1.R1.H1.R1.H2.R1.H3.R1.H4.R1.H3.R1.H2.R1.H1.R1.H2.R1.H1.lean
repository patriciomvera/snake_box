import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s41183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 909818389160312854) (lf 57349)) (node (lf 1333091880732491784) (lf 864774695634141208) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 134703731900490) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379382255801213173892) (lf 100059182333963) (lf 828759099465662500) (lf 7379382255801213173892)) (node (lf 11215908654132681343016) (lf 8486484142194890063896) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206733) (lf 8486421113790339317824) (lf 15101206733) (lf 15101206733)) (node (lf 17249018041) (lf 828753600028393480) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940489) (lf 100062269456395) (lf 8781559999676346351658) (lf 9731940489)) (node (lf 35738356244535) (lf 112156897542184) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 8486511192379956658252) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 6125012663782550487052) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1144024265575612488) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1103472078054785036) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 909817294615035940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335429) (lf 3375485) (lf 909835981346619414) (lf 1335429)) (node (lf 59926403964965) (lf 774702705502683160) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 1144019866924613690) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248690353) (lf 1103512764549021776) (lf 17248690353) (lf 17248690353))) (node (node (lf 5167751181) (lf 119856096297000) (lf 7674728330355460833316) (lf 5167751181)) (node (lf 3959873587) (lf 918828887084204072) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108257235077) (lf 119856096297018) (lf 891820490707484740) (lf 117108257235077)) (node (lf 140200551833775) (lf 1035951066443415592) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 9150593983432754987092) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 7453232280287582666764) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 1008922873824018516) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 9372062976718496792620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 134703328952388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 93468421193770) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 9328607239) (lf 7453232287984164061210) (lf 2483134469)) (node (lf 103915728511117) (lf 83569595072536) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 1008922871206674490) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 891794099207192584) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 900814492534374444) (lf 855785095410728998) (lf 385035)) (node (lf 11437512780695877238806) (lf 1035927976698888232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364884) (lf 8265096218100487585864) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018081) (lf 8191246156226359771144) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972893705) (lf 900825487919087680) (lf 8191291221909447508030) (lf 5972893705)) (node (lf 106115557171377) (lf 9371765739143089799212) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913153249393756454942) (lf 9371981937213971415130) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 7674755338759085572108) (lf 3391789) (lf 3391789))) (node (node (lf 6778363941) (lf 119853479051275) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 864791190724673590) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 1103489671180615706) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 909831588266197054) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 954846689523597323) (lf 7453376403172240179226) (lf 319495)) (node (lf 7449468967) (lf 900803495069286424) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 139646433263674) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 6125012661583527231496) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 100059450884107) (lf 891803991590617126) (lf 1695879)) (node (lf 136901614297241) (lf 1008911876090232872) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 1144024264971419720) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 792714907673296908) (lf 3383707) (lf 3383707))) (node (node (lf 119857170497674) (lf 1116998270033264704) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 8043681230626878980140) (lf 14161584323) (lf 14161584323)) (node (lf 17114587295) (lf 1103466580228128776) (lf 17114587295) (lf 17114587295)) (node (lf 3408183) (lf 747682210471264282) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 1144037459110920203) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399305) (lf 8486421108292781178934) (lf 14027399305) (lf 14027399305)) (node (lf 7315693645) (lf 134702523793446) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 999913476418420816) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548869) (lf 3424627) (lf 891809487940616214) (lf 548869)) (node (lf 90067113590792198824411146) (lf 981868287690604568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1144014369366769718) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 1103496270666399806) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 9328607272) (lf 7453277329477995986980) (lf 1138699)) (node (lf 11879702701) (lf 8486511163792654336024) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 8265096213702441074752) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 7453232278088559411208) (lf 1007675) (lf 1007675))) (node (node (lf 14026940553) (lf 1116992772475125814) (lf 7453340386469849055280) (lf 14026940553)) (node (lf 69823350956063) (lf 981901273039798312) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 1117004865827799116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 122058542669978) (lf 981896878281670732) (lf 122058542669978) (lf 122058542669978)) (node (lf 117111747289221) (lf 8486484153190006341676) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1103490769752735756) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 101166211039270) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3473789) (lf 1071967769371164694) (lf 1597575)) (node (lf 11068262641749675245580) (lf 819738698957897752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1008916274136809530) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 7231754255613330292744) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 6711214091) (lf 7674755351953225105444) (lf 112711552835717)) (node (lf 20669939748) (lf 94564711235624) (lf 20669939748) (lf 20669939748)) (node (lf 14698569923) (lf 1144019866924908608) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544365527102) (lf 7305766411889671651336) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 954846693886673028) (lf 123154631229498) (lf 108863999901766) (lf 954846693886673028)) (node (lf 1144019871287656606) (lf 136347495727144) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 761941) (lf 1144030862041186388) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 7453277316283856453644) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 116554944118795) (lf 12013838499) (lf 12013838499)) (node (lf 13490512067) (lf 954863182198292534) (lf 13490512067) (lf 13490512067)) (node (lf 13208400242012120989734) (lf 134704134258768) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 909823891684802608) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 83565568262155) (lf 7453250302382673575962) (lf 10000343173)) (node (lf 846773498580123788) (lf 7379562404179991855128) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 1144030862041055290) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 999880490264281096) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 954857688331354156) (lf 936849888703545382) (lf 647215)) (node (lf 105015777091751) (lf 109955995090984) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 9371900862525073948744) (lf 14967005383) (lf 14967005383)) (node (lf 17248821441) (lf 8781559980984648679432) (lf 17248821441) (lf 17248821441))) (node (node (lf 101165338624136) (lf 954868679756480523) (lf 936856480538820676) (lf 101165338624136)) (node (lf 1153027620231151800) (lf 1008900880973905964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025195679) (lf 1144037459110953056) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 84672327663638) (lf 3178801) (lf 3178801))) (node (node (lf 11544076450) (lf 1117012563684425818) (lf 11544076450) (lf 11544076450)) (node (lf 48933703852041) (lf 7527172402059630149686) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711999689) (lf 1103473179177041956) (lf 16711999689) (lf 16711999689)) (node (lf 3359067) (lf 909834886801080388) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 981868290979348504) (lf 8191264180520473935898) (lf 1630343)) (node (lf 12819243183) (lf 7822338305145354944536) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 7527172407557188288576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 7453178234893030866952) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 900819990360948790) (lf 8781559997477323096102) (lf 7600842271574581133446)) (node (lf 1116998273120780440) (lf 1144019866924613672) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769369) (lf 8043735291414593568844) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 891794099475628044) (lf 3260681) (lf 3260681))) (node (node (lf 761869) (lf 918844284206678088) (lf 761869) (lf 761869)) (node (lf 15235342531) (lf 9150485875051465343020) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 1103478674856214536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 855768601528352794) (lf 3359035) (lf 3359035))) (node (node (lf 127005875298467) (lf 136347495727115) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 8265096208204882935862) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 134701315194918) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424613) (lf 101165404733462) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 108863999754262) (lf 548875)) (node (lf 11745468587) (lf 1116976278524985368) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 900825483422728250) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958097) (lf 134703328460868) (lf 1958097) (lf 1958097))) (node (node (lf 614411) (lf 109960223064104) (lf 882806693040783396) (lf 614411)) (node (lf 11879686289) (lf 1116976278525476888) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 9371900858127027437632) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 7453250292487068925960) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 105562444922938) (lf 882802289893998640) (lf 1812127763)) (node (lf 69823216672799) (lf 1117009263874179112) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253801626) (lf 9372062994310682837068) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 6272631652368769122316) (lf 3391773) (lf 3391773))) (node (node (lf 794649) (lf 1035940073541779532) (lf 794649) (lf 794649)) (node (lf 954873085387358340) (lf 8486511174787770613804) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930162274341) (lf 16442884118) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 909818394126663718) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3383707) (lf 6493992588950267789338) (lf 1335443)) (node (lf 97318390292645) (lf 9150404799263056248856) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1144024264971190330) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007667) (lf 81372987441160) (lf 1007667) (lf 1007667))) (node (node (lf 918828891648401546) (lf 136348502523944) (lf 936838888352776228) (lf 918828891648401546)) (node (lf 1499191) (lf 100059450884136) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731908) (lf 7822338331533634011208) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153061708850118846) (lf 8191210127429340741640) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10256524826167014998022) (lf 126450682773515) (lf 7674728344649111994430) (lf 10256524826167014998022)) (node (lf 1581121) (lf 819749694074175532) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 1008926170010091610) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 936849886958714892) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 1117009264881107028) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 1035927976698921014) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 134701985955862) (lf 16040911015) (lf 16040911015)) (node (lf 3260753) (lf 104465953882174) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074117765) (lf 83571943882776) (lf 792718202718519322) (lf 11074117765)) (node (lf 3288719403) (lf 864774698050256920) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1117012562409111610) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 792708304429301768) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 94564711235595) (lf 7453340380972290916390) (lf 1302673)) (node (lf 135802505322663) (lf 123151745237032) (lf 135802505322663) (lf 135802505322663)) (node (lf 16510599378) (lf 9150566955237920948296) (lf 16510599378) (lf 16510599378)) (node (lf 3252619) (lf 999873890375893000) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 1008911876090232839) (lf 936857580050448454) (lf 6107127827)) (node (lf 1597507) (lf 7527136367765052981292) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 1117019159478976612) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 12349243414) (lf 3309873) (lf 3309873))) (node (node (lf 11544076420) (lf 123152013983755) (lf 11544076420) (lf 11544076420)) (node (lf 13490512069) (lf 900819987743703094) (lf 13490512069) (lf 13490512069)) (node (lf 16040878251) (lf 1103489671851704356) (lf 16040878251) (lf 16040878251)) (node (lf 3539291) (lf 936857584076980294) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926082057) (lf 1035911486239457304) (lf 7010510435711887654948) (lf 40134926082057)) (node (lf 16040452267) (lf 9150503878454858579992) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 900825485301841984) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 6493992579054663139336) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 954863182198259723) (lf 909828291207708714) (lf 3288473613)) (node (lf 34638576050203) (lf 1008916274136809512) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 9150539935839179931724) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 999880490532716556) (lf 3195149) (lf 3195149))) (node (node (lf 253975) (lf 1008916276754251848) (lf 253975) (lf 253975)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1103490769484300296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 936833394821169178) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981531652230) (lf 1117019160485757030) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 9371900852629469298742) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740299874350) (lf 1103489672657010736) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3359079) (lf 84668301131798) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 104459510726678) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 7527046284777389129752) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 1008911876090232890) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040730801) (lf 1103496271471706186) (lf 16040730801) (lf 16040730801))) (node (node (lf 1663115) (lf 116553870016523) (lf 7305766427282834440228) (lf 1663115)) (node (lf 450611) (lf 819749693805658152) (lf 450611) (lf 450611)) (node (lf 6107586579) (lf 9150566950839874437184) (lf 6107586579) (lf 6107586579)) (node (lf 2007229) (lf 7305703361494888349704) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 116557292929082) (lf 909823887658270768) (lf 12013756563)) (node (lf 106115691372703) (lf 1035947767908483112) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 9150566961834990714964) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 7453223273088327909388) (lf 3522845) (lf 3522845))) (node (node (lf 6510092313) (lf 981901276059746388) (lf 6510092313) (lf 6510092313)) (node (lf 56629748359235) (lf 1116987273641754668) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134568224772871192612) (lf 134701584121898) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 792727002838073386) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3506559) (lf 7453223280784909303834) (lf 1089541)) (node (lf 95119232770189) (lf 918817891968040984) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 112156897542202) (lf 5436465223) (lf 5436465223)) (node (lf 13651140118577370775602) (lf 792714907404861448) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 253969) (lf 819749699509993516) (lf 828759099599880230) (lf 253969)) (node (lf 65425170161687) (lf 954863182198259752) (lf 65425170161687) (lf 65425170161687)) (node (lf 1531274456747122756) (lf 8486421118188385828936) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 2105599) (lf 8781532959386884407304) (lf 2105599) (lf 2105599))) (node (node (lf 1253401) (lf 136348770959418) (lf 891817185730150462) (lf 1253401)) (node (lf 106115691421873) (lf 7822239236948668891180) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008927827197329612) (lf 1035947767908565082) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244331) (lf 7305793435686459179020) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1144030862913814612) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 7527136373262611120182) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 134704133701654) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 114361558532176) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 900803497418096664) (lf 101165405241370) (lf 13221798021)) (node (lf 3154468903) (lf 7527172385566955733016) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1117015860944044090) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 936823494652641288) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 7674728331454972461094) (lf 1433739)) (node (lf 1107989974287311014) (lf 139646432919592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287332425) (lf 9150593976835685220424) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 693635715870965772) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 105562445217856) (lf 8191291228506517274698) (lf 120407194820755)) (node (lf 5033746499) (lf 8486367059599694495788) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 134699302215688) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 114359142055958) (lf 3473717) (lf 3473717))) (node (node (lf 56628003282983) (lf 1117015861950873696) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 7822338321638029361206) (lf 13490512009) (lf 13490512009)) (node (lf 15973761194) (lf 936838890701586468) (lf 15973761194) (lf 15973761194)) (node (lf 3318163) (lf 111060607238218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014209030) (lf 1143997877564981272) (lf 747687704002871332) (lf 79791760605869320014209030)) (node (lf 8781505959783715651750) (lf 9150539907251877609496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206735) (lf 7822338327135587500096) (lf 15101206735) (lf 15101206735)) (node (lf 25233924214) (lf 7305649318299359805448) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957257) (lf 1008906381149601846) (lf 891806190613872682) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 1144024264971190312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 8486484170782192386124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 792710503452557324) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1035937872303685639) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 8043735273822407524396) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095056) (lf 1103512759717183496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 792723704303190052) (lf 3277119) (lf 3277119))) (node (node (lf 26940786663433) (lf 1144050653250650123) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698520779) (lf 9150566945342316298294) (lf 14698520779) (lf 14698520779)) (node (lf 1958095) (lf 134701986283568) (lf 1958095) (lf 1958095)) (node (lf 3162479) (lf 909817289648668694) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 91265370996758) (lf 90117)) (node (lf 1400875) (lf 900803493189976088) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 9371954895824997842998) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 134704134553680) (lf 17114718439) (lf 17114718439))) (node (node (lf 900799099506311300) (lf 100064886702120) (lf 7010555471708161441828) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 9150566928849641881624) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 9150503900445091135552) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 7010510420318724866056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456909) (lf 100064887078966) (lf 891813893100847152) (lf 11879456909)) (node (lf 69823350956091) (lf 1035940071326973992) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733439179) (lf 9150593979034708475980) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1144024264971190283) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9371900847131911159852) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 738667312957390860) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 936838892379308068) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597573) (lf 3391869) (lf 108857557303318) (lf 1597573)) (node (lf 59926403964941) (lf 8486276976612030644248) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 918844280247222330) (lf 121510062301381) (lf 121510062301381)) (node (lf 140753461969072) (lf 134706147213400) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 81000834017446539126980612) (lf 123154362794024) (lf 882795692824231972) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 954857684640038952) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 9371954901322555981888) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529118) (lf 909828288926007304) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83572884127876) (lf 123151745236999) (lf 909834889216999492) (lf 83572884127876)) (node (lf 140200551833759) (lf 1117015860944044072) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 747674509863337996) (lf 3227941) (lf 3227941))) (node (node (lf 2886000675) (lf 1008922871206674443) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 864791188308705334) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13208400242012121219142) (lf 107762072641604) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 101166882127920) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 136348770959367) (lf 747682206444732442) (lf 4630618117)) (node (lf 103915460010125) (lf 1035911484024504344) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 116554944118842) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 909808497716707336) (lf 2023651) (lf 2023651))) (node (node (lf 647179) (lf 900814488306286603) (lf 882806693175001126) (lf 647179)) (node (lf 11437512784544503480342) (lf 1116992771199516712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098995421161226388) (lf 954873078876897352) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018049) (lf 7674755336560062316552) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094446217) (lf 918839882200645643) (lf 7674737355146901635140) (lf 101715094446217)) (node (lf 141300197695665) (lf 900814488306401324) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913288357932668928030) (lf 9372063002007264231514) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440941) (lf 909804096448970764) (lf 3440941) (lf 3440941))) (node (node (lf 6778298373) (lf 119856096378970) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852101) (lf 8486367065097252634678) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 1103492969715548186) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 936853186030469182) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 954846693215076376) (lf 891797394520850458) (lf 581639)) (node (lf 7449600047) (lf 8486403077401597247512) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 1117019159478976570) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 828747002958528520) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433759) (lf 100064886734902) (lf 7674755353052736733222) (lf 1433759)) (node (lf 136902151184537) (lf 105559827677224) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865689) (lf 9150620998433449492552) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 101165003014156) (lf 3178761) (lf 3178761))) (node (node (lf 981871590588432522) (lf 1144019867529101376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 8265042159511796252716) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 1103472077786349576) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424567) (lf 765696608980779034) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 1144037459983581280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 9150503894947532996662) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693613) (lf 1103489671985922086) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 1071971070456479824) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3539315) (lf 909823886718533654) (lf 286727)) (node (lf 10994466657705893576714) (lf 1008889885857480728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710733) (lf 9150620988537844842550) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452495) (lf 1103490773510832196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 106507) (lf 105562176487464) (lf 7674638258362913259556) (lf 106507)) (node (lf 12953460911) (lf 9150593950447406153752) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 954868680830386240) (lf 14027399313) (lf 14027399313)) (node (lf 1007725) (lf 7674593206973476683784) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 1144014370239397942) (lf 855780692129726512) (lf 14027202705)) (node (lf 69823216705591) (lf 1008922871206674472) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 1144026463994675276) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7453178237092054122508) (lf 3293463) (lf 3293463))) (node (node (lf 532511) (lf 1008918473160097803) (lf 532511) (lf 532511)) (node (lf 954875284611965122) (lf 9150566939844758159404) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15504007331) (lf 1103496267310956556) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 855775198598119462) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3506557) (lf 114355115524118) (lf 1204363)) (node (lf 11068532859376786292772) (lf 7084369463003828371480) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990906280989769924) (lf 109957874253882) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 7305541231908302716936) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 9328951336) (lf 909817290588504100) (lf 774698310208405636)) (node (lf 2523186) (lf 1035922479140667432) (lf 2523186) (lf 2523186)) (node (lf 14698569875) (lf 9150620994035402981440) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 7453340364479616499720) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 116558232961156) (lf 6711361547) (lf 936859785516154954) (lf 116558232961156)) (node (lf 1144019871287591070) (lf 139646433263656) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 761933) (lf 9150621005030519259220) (lf 761933) (lf 761933)) (node (lf 3260711) (lf 792710506137124876) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 116557561495636) (lf 15235063971) (lf 15235063971)) (node (lf 13893181639) (lf 981884780365168694) (lf 13893181639) (lf 13893181639)) (node (lf 15504007367) (lf 16442884184) (lf 15504007367) (lf 15504007367)) (node (lf 3178833) (lf 936845489449074736) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 774702701744422923) (lf 765696604954247194) (lf 11074084997)) (node (lf 846771849111306380) (lf 7822284261949826400280) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 1008926169741606970) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 693629111150755848) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 981879286095626284) (lf 101166210547750) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 112155286781992) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 8265123239698251857992) (lf 16577716423) (lf 16577716423)) (node (lf 3187075) (lf 936823495189987336) (lf 3187075) (lf 3187075))) (node (node (lf 12349284488) (lf 954868683447631936) (lf 999906875724726340) (lf 12349284488)) (node (lf 1153027620231151792) (lf 94564711350316) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321423) (lf 9150621011627589025888) (lf 15101321423) (lf 15101321423)) (node (lf 3211569) (lf 90169885884438) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 1144034160575987723) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039095364) (lf 7822320307239519846454) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040009) (lf 1103478676735262756) (lf 2040009) (lf 2040009)) (node (lf 3391835) (lf 936856484565352516) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 8781559990880253329434) (lf 1122313)) (node (lf 16040468655) (lf 8265060162915189489688) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 7822320312737077985344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089207) (lf 693629115311538184) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 918834388602028086) (lf 936839987864404006) (lf 1187857)) (node (lf 136351858475160) (lf 918844280247222312) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426767385) (lf 8265096220299510841420) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 909808497985142796) (lf 3293449) (lf 3293449))) (node (node (lf 156136825372684) (lf 918844284475113544) (lf 156136825372684) (lf 156136825372684)) (node (lf 14161633475) (lf 9371846803936382615596) (lf 14161633475) (lf 14161633475)) (node (lf 6510338137) (lf 134702523547656) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 882790199292624922) (lf 3391803) (lf 3391803))) (node (node (lf 819750800901554310) (lf 136348770959460) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 954863183272247350) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 1103492970789290026) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457381) (lf 855768595756695574) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 111063023042582) (lf 286739)) (node (lf 11611234467) (lf 1143997876691861528) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 918839882200645690) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958065) (lf 1103512763743715396) (lf 1958065) (lf 1958065))) (node (node (lf 1155211) (lf 109955994943499) (lf 909828290805055524) (lf 1155211)) (node (lf 12953460881) (lf 1143997876692353048) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 8265123235300205346880) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 765686709349597192) (lf 2105565) (lf 2105565))) (node (node (lf 10403094675) (lf 109960223064122) (lf 7453376415266868084784) (lf 10403094675)) (node (lf 96111964126363120197550110) (lf 1144030862041055272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 8265123246295321624660) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 828752500785184780) (lf 3440925) (lf 3440925))) (node (node (lf 532497) (lf 1117004866834595916) (lf 532497) (lf 532497)) (node (lf 954875284410613892) (lf 9150593961442522431532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603340847750594628) (lf 134700510380058) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227975) (lf 936839991890935846) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3408255) (lf 828752501724708890) (lf 1597587)) (node (lf 103915728511147) (lf 9371765728147973521432) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989720716) (lf 954875276826345530) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811091) (lf 693635715602530312) (lf 811091) (lf 811091))) (node (node (lf 918828891447050372) (lf 136348770959400) (lf 828755801064947750) (lf 918828891447050372)) (node (lf 34638307680279) (lf 864791188308672552) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531274456747122770) (lf 8043699260418551283784) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1153061708849987774) (lf 7305793433487435923464) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10256632912558071889926) (lf 126453166161978) (lf 882809986475393086) (lf 10256632912558071889926)) (node (lf 4362592305) (lf 7084369473998944649260) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 8486511200076538052698) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 101164465717260) (lf 3457321) (lf 3457321))) (node (node (lf 12013887651) (lf 1117009263874179083) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1116992771199549494) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 16443179030) (lf 16577781959) (lf 16577781959)) (node (lf 3293521) (lf 107764488765508) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 83572212318232) (lf 855785094605422618) (lf 13221601413)) (node (lf 3288719399) (lf 8486367048604578218008) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1144034160575987770) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 101164196741128) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 94567328940076) (lf 855775194571587622) (lf 1433745)) (node (lf 855785096552530086) (lf 6711361576) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16510501062) (lf 9371927884122838220872) (lf 16510501062) (lf 16510501062)) (node (lf 3260675) (lf 1071931485487562760) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 1008911876090232843) (lf 8191291226307494019142) (lf 6107389979)) (node (lf 4765294659) (lf 7822284272944942678060) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 1144040757645852772) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375413) (lf 104463537258518) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 123154631262304) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8486403093894271664182) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040681643) (lf 1103490771363348516) (lf 16040681643) (lf 16040681643)) (node (lf 3162463) (lf 108861583982662) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79790579942186610048679940) (lf 1116976279532273688) (lf 7231871364596804927524) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 8043735262827291246616) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 8486403099391829803072) (lf 14027448525) (lf 14027448525)) (node (lf 2023607) (lf 828752500516749320) (lf 2023607) (lf 2023607))) (node (node (lf 5435957261) (lf 954863185889493046) (lf 7453340383171314171946) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 109957874253864) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 9371900864724097204300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 1071938084570775564) (lf 3244301) (lf 3244301))) (node (node (lf 516127) (lf 1008916277022687304) (lf 516127) (lf 516127)) (node (lf 55530505183301) (lf 918828888695078956) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212113) (lf 1103492968507588616) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522875) (lf 84672328171546) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707295297670) (lf 1117019160754192486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 8265123229802647207990) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 1103490772168654896) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408231) (lf 765702099425329174) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 891820483057057814) (lf 1106053)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 105559827677242) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105553) (lf 134703731114058) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 116557561364520) (lf 7453340379872779288612) (lf 1155085)) (node (lf 483379) (lf 94561892663336) (lf 483379) (lf 483379)) (node (lf 1745107) (lf 9371927879724791709760) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 7453277314084833198088) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 116553870163979) (lf 909831590682116158) (lf 14161240211)) (node (lf 140200686117047) (lf 1117012562409111592) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241869909) (lf 9371927890719907987540) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 738667310608580620) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207314849808) (lf 981901273039798283) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 56630151028807) (lf 1144008871808630828) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603340847750348836) (lf 134701986775088) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408201) (lf 101166479474730) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 3539327) (lf 738675007189975066) (lf 872488965)) (node (lf 103915460059277) (lf 954846689523875864) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 1117004865827602490) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 101165002981384) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 94561892663307) (lf 7305703377987562766374) (lf 385041)) (node (lf 11437260579116744491030) (lf 981884780365135912) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 117112149942421) (lf 9150503904843137646664) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067233) (lf 7453376393276635529224) (lf 17249067233) (lf 17249067233))) (node (node (lf 1677910025) (lf 139646432919563) (lf 7674755366246876266558) (lf 1677910025)) (node (lf 106115691389105) (lf 8043600165833586163756) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 1117012562409193562) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7453367388276404027404) (lf 3260715) (lf 3260715))) (node (node (lf 3020234789) (lf 1008926169741606923) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 7822284278442500816950) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 16442392598) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 12349243480) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 900803493189845003) (lf 999900282681540634) (lf 1105927)) (node (lf 4228243499) (lf 7822320290746845429784) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1144037459110920250) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 74772696449032) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 882796792335859750) (lf 1695883)) (node (lf 1107989974220161190) (lf 900825483422728232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 9371954905720602493000) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 738671712144752652) (lf 3449251) (lf 3449251))) (node (node (lf 86871821664394) (lf 1035933476472012864) (lf 1071971067906162768) (lf 86871821664394)) (node (lf 6644359235) (lf 9150449846254446313516) (lf 6644359235) (lf 6644359235)) (node (lf 140202699612367) (lf 1103458883646619656) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506485) (lf 9932832790) (lf 3506485) (lf 3506485))) (node (node (lf 56628540153895) (lf 1117015860944044043) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 8043699250522946633782) (lf 14027399365) (lf 14027399365)) (node (lf 15973564586) (lf 134701180977188) (lf 15973564586) (lf 15973564586)) (node (lf 3342687) (lf 999910177883537482) (lf 3342687) (lf 3342687)))) (node (node (node (lf 110511187370117) (lf 94560953106443) (lf 828755800930730020) (lf 110511187370117)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 8043699256020504772672) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161176) (lf 7453223270889304653832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 401425) (lf 1008906378532012043) (lf 7674755355251759988778) (lf 401425)) (node (lf 12953559213) (lf 954875276826345512) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357895706) (lf 9150566957436944203852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 909804095509020684) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 8265096202707324796972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668572) (lf 134700107661324) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309887) (lf 101166076821540) (lf 3309887) (lf 3309887))) (node (node (lf 26940786647049) (lf 1144050654123114616) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198019) (lf 9371927874227233570870) (lf 13893198019) (lf 13893198019)) (node (lf 1958063) (lf 134702926594110) (lf 1958063) (lf 1958063)) (node (lf 3244399) (lf 90165859352598) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 909820588183601174) (lf 155653)) (node (lf 32438747504683) (lf 918817891967893528) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 1035927976699265078) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 16443179096) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803497552822404) (lf 9060171816) (lf 7231916400593078714404) (lf 900803497552822404)) (node (lf 11215908654132681342992) (lf 9371927857734559154200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432081) (lf 9371864829330008408128) (lf 14027432081) (lf 14027432081)) (node (lf 1040507) (lf 7231871349203642138632) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 909828291610361904) (lf 14026940557)) (node (lf 35738356211759) (lf 1117004865827602472) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 9371954907919625748556) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 6493947545257412608012) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 954875276826345483) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 8265123224305089069100) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778806307) (lf 1103473177566429196) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 90169886310436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3416479) (lf 936859778536783894) (lf 1204359)) (node (lf 26941055082509) (lf 9150359763266782461976) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 954873077803057210) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007735) (lf 666609719791681544) (lf 1007735) (lf 1007735))) (node (node (lf 95117487743109) (lf 123151745089547) (lf 7674737337554715590692) (lf 95117487743109)) (node (lf 12282388627) (lf 981879282806915112) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 1035933474257403968) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 101164197281800) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954846693886673028) (lf 123154362794042) (lf 936856486981271620) (lf 954846693886673028)) (node (lf 864796144030826654) (lf 1144037459110920232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794717) (lf 1035944469373681748) (lf 794717) (lf 794717)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 1008922874092453972) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 900819985864540214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 134703463170118) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293515) (lf 882802293920530480) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 83565568262151) (lf 6494019610548032061466) (lf 4630814725)) (node (lf 846773498580123812) (lf 1116976278525132824) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 1035944469373550650) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 936830095480979464) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 918828891312324652) (lf 891813892429758502) (lf 385055)) (node (lf 105015777091763) (lf 1144014369366392872) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 8486457146985404858440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105569) (lf 909801897425715208) (lf 2105569) (lf 2105569))) (node (node (lf 10268868744) (lf 918839886428602432) (lf 891820484265033796) (lf 10268868744)) (node (lf 869299194305118384) (lf 918828887084318764) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321435) (lf 1035951066443448416) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 8781559983183671934988) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 1117012563415990362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 9150449851752004452406) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040039) (lf 1103496268250480666) (lf 2040039) (lf 2040039)) (node (lf 3227993) (lf 104463537471550) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 981868290710913048) (lf 7674755346455666966554) (lf 1122439)) (node (lf 11879702699) (lf 9150485864056349065240) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1144040757645852730) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 7010456377123196321800) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 864791193073483830) (lf 909818390100131878) (lf 1695903)) (node (lf 105565532897432) (lf 1035933474257109032) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769417) (lf 9371981927318366765128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 855765302456598540) (lf 3211529) (lf 3211529))) (node (node (lf 221197) (lf 1144019866924613643) (lf 221197) (lf 221197)) (node (lf 13624729795) (lf 900814490185564204) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1103473177297993736) (lf 1843297) (lf 1843297)) (node (lf 3473719) (lf 792718206745051162) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952419553286) (lf 126452897726564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 9371864823832450269238) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1103492970520854566) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 122055723565144) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 936845484885409814) (lf 155659)) (node (lf 10994520702001000833034) (lf 83569594925080) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 9371981917422762115126) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1103492972534120516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 105557411561483) (lf 792723700276658212) (lf 221195)) (node (lf 106114751766673) (lf 9371954879332323426328) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 8486457142587358347328) (lf 15101206673) (lf 15101206673)) (node (lf 893021) (lf 747672310840082440) (lf 893021) (lf 893021))) (node (node (lf 936845489248239752) (lf 105562176487482) (lf 7305793455477668479024) (lf 936845489248239752)) (node (lf 69823216705567) (lf 116554944118824) (lf 69823216705567) (lf 69823216705567)) (node (lf 999920078253867210) (lf 9150621000632472748108) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 693631314334793740) (lf 3326231) (lf 3326231))) (node (node (lf 204817) (lf 1008918476045942860) (lf 204817) (lf 204817)) (node (lf 7822338331541218279556) (lf 9371927868729675431980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 134699570364428) (lf 1859779) (lf 1859779)) (node (lf 3342661) (lf 882796796362391590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 3539325) (lf 6125057707475405668378) (lf 1335435)) (node (lf 11068532857727317475340) (lf 7527091320773662916632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936861435992506508) (lf 1035937872303685690) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007715) (lf 7453115184498247565320) (lf 1007715) (lf 1007715))) (node (node (lf 918813498284261508) (lf 126452897726504) (lf 8191264186018032074788) (lf 918813498284261508)) (node (lf 20669939748) (lf 1116987273641295912) (lf 20669939748) (lf 20669939748)) (node (lf 1744981) (lf 9371981922920320254016) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 7674701293364533772296) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 116558434312324) (lf 9328951354) (lf 111063023157322) (lf 116558434312324)) (node (lf 9371810785588483047582) (lf 1117019159478976552) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305051) (lf 9371981933915436531796) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 882806691430170636) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 1035944471588290644) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 1008906378532044854) (lf 15503794375) (lf 15503794375)) (node (lf 15504007335) (lf 134706147524718) (lf 15504007335) (lf 15504007335)) (node (lf 3211601) (lf 96766956077104) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 819738704125280280) (lf 7305703371390492999706) (lf 13221568645)) (node (lf 846773498580074636) (lf 8043645190834743672856) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 119853479051322) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 738665108095549448) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1008900880973791243) (lf 999900283486847014) (lf 1187979)) (node (lf 135802102669479) (lf 116553870164008) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 981894676641169480) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195139) (lf 8191291192222633558024) (lf 3195139) (lf 3195139))) (node (node (lf 101165338624136) (lf 981890277923356683) (lf 1071964470836396100) (lf 101165338624136)) (node (lf 1153027620231119024) (lf 1116987273641410604) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114603743) (lf 9371981940512506298464) (lf 17114603743) (lf 17114603743)) (node (lf 3244337) (lf 91269397528598) (lf 3244337) (lf 3244337))) (node (node (lf 11074289796) (lf 1144034161448697946) (lf 11074289796) (lf 11074289796)) (node (lf 12101460473106039078920) (lf 8043681236124437119030) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16644882632) (lf 134702523777060) (lf 16644882632) (lf 16644882632)) (node (lf 3440987) (lf 107762072354884) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852274697) (lf 1008889888743620632) (lf 6272640672762163413028) (lf 40133852274697)) (node (lf 11745452199) (lf 918817893578801176) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 8043681241621995257920) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 8191047997842755108872) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140957193) (lf 918834388870463542) (lf 1071947978161979430) (lf 1140957193)) (node (lf 1116998273120780440) (lf 954873077803057192) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691792317210304249880) (lf 954875277900152908) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 936830095749414924) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 954873081225707592) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 1103486371437723656) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 891797398547382298) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583015338118) (lf 139646433263627) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 8486457137089800208438) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1648386740300070958) (lf 1103512761998884906) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3506533) (lf 891797393312530454) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 12348751894) (lf 548883)) (node (lf 783720904639398026) (lf 774702702684110872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 954868679756480570) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936145) (lf 1103496271203270726) (lf 17248936145) (lf 17248936145))) (node (node (lf 1269899) (lf 116553870016519) (lf 936849888569327652) (lf 1269899)) (node (lf 864788446912544912) (lf 9150620972045170425880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 981890278594658368) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 828759097586614280) (lf 2105533) (lf 2105533))) (node (node (lf 12013707411) (lf 112159246352442) (lf 891809489148756016) (lf 12013707411)) (node (lf 96114251527134608588390430) (lf 1008926169741606952) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 981901273710936148) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 7010501415318493364236) (lf 3473693) (lf 3473693))) (node (node (lf 794641) (lf 1117004865827602443) (lf 794641) (lf 794641)) (node (lf 954875284611965060) (lf 9371954890327439704108) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1603340847750594596) (lf 134701181468708) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260743) (lf 91269397938214) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3441023) (lf 7010501423015074758682) (lf 1597603)) (node (lf 97318390292621) (lf 864774695634288664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 981896874993221690) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 738671711876317192) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 139646432772107) (lf 7453250308979743342630) (lf 139275)) (node (lf 30239992635415) (lf 900819985864507432) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522516036) (lf 8265060189303468556360) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153061708313116862) (lf 7674728314962298044424) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10256632915856673923078) (lf 136348502523962) (lf 7453376422963449479230) (lf 10256632915856673923078)) (node (lf 175926223028272) (lf 7379517379178834346028) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 9150593986731289870426) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 7453340366678639755276) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 1117009265149542484) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1144014369366425654) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 134703328296982) (lf 16577781927) (lf 16577781927)) (node (lf 3342673) (lf 108864000393286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 864774695634010119) (lf 882806692369694746) (lf 11074183301)) (node (lf 4228259887) (lf 9150449835259330035736) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 123152013983802) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 882780298318888968) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 7305793449980110340134) (lf 1695889)) (node (lf 1107989974287311026) (lf 126450682773544) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16510599366) (lf 1008916274405441608) (lf 16510599366) (lf 16510599366)) (node (lf 3293443) (lf 8781650052977196253192) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 105562176782400) (lf 999907975236354118) (lf 50031738740763)) (node (lf 5033730115) (lf 8043645201829859950636) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1144050653250650212) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 108861583835158) (lf 3391797) (lf 3391797))) (node (node (lf 30239321546787) (lf 1035951068658057312) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399367) (lf 9150485880549023481910) (lf 14027399367) (lf 14027399367)) (node (lf 15235375275) (lf 1103492970386636836) (lf 15235375275) (lf 15235375275)) (node (lf 3244383) (lf 999907978860281926) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279800709144) (lf 7305658340891777351716) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 8265096191712208519192) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 9150485886046581620800) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 7010501413119470108680) (lf 2039929) (lf 2039929))) (node (node (lf 139273) (lf 981884780365135883) (lf 855777393594843178) (lf 139273)) (node (lf 11585104751532957909018) (lf 1035937872303685672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 8265123241897275113548) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 693631310174011404) (lf 3293453) (lf 3293453))) (node (node (lf 778271) (lf 109960223293512) (lf 778271) (lf 778271)) (node (lf 55531042054213) (lf 9150503889449974857772) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 1103496267042521096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211583) (lf 747687708029403172) (lf 3211583) (lf 3211583))) (node (node (lf 26940786663461) (lf 1144040758250029158) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 981884781036519478) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958119) (lf 1103492971191943216) (lf 1958119) (lf 1958119)) (node (lf 3457383) (lf 792723697592205334) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 936856480001851414) (lf 1138821)) (node (lf 59926672416811) (lf 8043555118842196099096) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849541) (lf 1035933474257109050) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105521) (lf 134704133767248) (lf 2105521) (lf 2105521))) (node (node (lf 42334217707533) (lf 119855827861544) (lf 855774095059959844) (lf 42334217707533)) (node (lf 417827) (lf 864785690750451752) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 1008911876358930496) (lf 14698586323) (lf 14698586323)) (node (lf 140753864720572) (lf 792708307113869320) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 945853788618653843) (lf 116557561364538) (lf 936853188446388286) (lf 945853788618653843)) (node (lf 140200686117039) (lf 1144034160575987752) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869901) (lf 1008922871475208276) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 8781388846397831544844) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 981901276328181844) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 9150620983040286703660) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 16443179156) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 882798995385647146) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 9060024331) (lf 6494001596149522546714) (lf 2483101701)) (node (lf 103915728511141) (lf 981868287690752024) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1144026463994478650) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 855765302188163080) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 94567328596012) (lf 7453277330577507614758) (lf 647185)) (node (lf 11437512784544503578662) (lf 1008906378532012072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 9371864833728054919240) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067201) (lf 7674737322161552801800) (lf 17249067201) (lf 17249067201))) (node (node (lf 5972893719) (lf 900825483422728199) (lf 909831584239665214) (lf 5972893719)) (node (lf 141300197744825) (lf 819749696892747820) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825498701915) (lf 1144034160576069722) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 7453376395475658784780) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 1008926172627337306) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 8043645207327418089526) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 134706147213334) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 122058139926622) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 918817895927611416) (lf 7453340374375221149722) (lf 73735)) (node (lf 7449468971) (lf 8043681219631762702360) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 126450683117626) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 999873890375352328) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 1144008871808172043) (lf 7453376409769309945894) (lf 1302663)) (node (lf 106115288719513) (lf 954868679756480552) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 1035937872303915080) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 747678911399510028) (lf 3514795) (lf 3514795))) (node (node (lf 981871590588432522) (lf 1116998269764829248) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 7527172396562072010796) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 134700107628552) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522869) (lf 130851816718358) (lf 3522869) (lf 3522869))) (node (node (lf 56628540137507) (lf 1117015862219309152) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455598217) (lf 8265060179407863906358) (lf 114912455598217) (lf 114912455598217)) (node (lf 15168258218) (lf 1103512761596231716) (lf 15168258218) (lf 15168258218)) (node (lf 3408225) (lf 1071967771921596490) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110511187435657) (lf 94567328481320) (lf 7010528450110397169700) (lf 110511187435657)) (node (lf 35737416605737) (lf 8265123213309972791320) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432137) (lf 8265060184905422045248) (lf 14027432137) (lf 14027432137)) (node (lf 25233924184) (lf 7674584199774221926408) (lf 25233924184) (lf 25233924184))) (node (node (lf 663569) (lf 1008906381418037302) (lf 909820589123387434) (lf 663569)) (node (lf 12886450348) (lf 981896874993221672) (lf 12886450348) (lf 12886450348)) (node (lf 104576584816600607743361050) (lf 9371927886321861476428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 76971719704588) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 954857685714108460) (lf 112713432342723) (lf 112713432342723)) (node (lf 140752589668560) (lf 81373256704012) (lf 140752589668560) (lf 140752589668560)) (node (lf 3350935) (lf 882795696850763812) (lf 3350935) (lf 3350935))) (node (node (lf 1333091880732508196) (lf 774702701744554008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698504387) (lf 1008906378800791606) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 134703329247300) (lf 17114718439) (lf 17114718439)) (node (lf 3285391) (lf 792724797103849494) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 882802288551657494) (lf 286725)) (node (lf 32438613270563) (lf 954846689523728408) (lf 32438613270563) (lf 32438613270563)) (node (lf 59928551710789) (lf 1116992771199893558) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 1103492972131467326) (lf 16040911023) (lf 16040911023))) (node (node (lf 900803498022609030) (lf 3892641803) (lf 7305703376888051138596) (lf 900803498022609030)) (node (lf 11215908654132681310224) (lf 1008889886126374936) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101206729) (lf 8043735284817523802176) (lf 15101206729) (lf 15101206729)) (node (lf 1007707) (lf 7305658325498614562824) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 1116992772206690358) (lf 101166881636400) (lf 11879456905)) (node (lf 69823350956087) (lf 1144026463994478632) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 1035940071327170636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 828747003226963980) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 954875280517398604) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 981879283478380588) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892579) (lf 134702523580428) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 792724803814817830) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3441021) (lf 111056580591638) (lf 1335431)) (node (lf 59926403915789) (lf 9371720692151699734552) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 981894675969933370) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 5682227753418909384712) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 9060515880) (lf 891802892078989348) (lf 112711552868493)) (node (lf 100067571941522) (lf 1008900880973791272) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 1116998268758032448) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 7231979435594699227144) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 116558434312338) (lf 123151745237003) (lf 107764488273988) (lf 116558434312338)) (node (lf 1144019871287656622) (lf 126450683117608) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6241820749) (lf 1117009263874310228) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 765688908372852748) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 116557293060180) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 918834384642457654) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400238163494748198) (lf 134703731605578) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457357) (lf 891809493175287856) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 83571943735320) (lf 828755800259641370) (lf 9463472261)) (node (lf 792728653582860428) (lf 1143997876692008984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 1117009263874179130) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 81372987981832) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 954857684640038923) (lf 909828290939273254) (lf 647199)) (node (lf 101717107957927) (lf 105557411708968) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 9150539933640156676168) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105537) (lf 8191264170624869285896) (lf 2105537) (lf 2105537))) (node (node (lf 12349284500) (lf 954868679756480519) (lf 8191246189211708604484) (lf 12349284500)) (node (lf 9445602264933595545776) (lf 981879282807029804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862875) (lf 1117015860944076896) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 1071933684510818316) (lf 3522861) (lf 3522861))) (node (node (lf 94569074278532) (lf 1117012562409111563) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 9371810780636921724982) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892553) (lf 134700509888538) (lf 1892553) (lf 1892553)) (node (lf 3277145) (lf 891820488291565636) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 981868287690473483) (lf 909811793030365210) (lf 1368199)) (node (lf 11879702695) (lf 9371846792941266337816) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1144050653250650170) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 7305604282303086018568) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 900819990092513334) (lf 8191264187117543702566) (lf 1695919)) (node (lf 136352328261814) (lf 1116998268757737512) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 9372062992111659581512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 882786900220870668) (lf 3227913) (lf 3227913))) (node (node (lf 761883) (lf 918844280247222279) (lf 761883) (lf 761883)) (node (lf 14161600707) (lf 8486403088396713525292) (lf 14161600707) (lf 14161600707)) (node (lf 6510338141) (lf 1103475376321282056) (lf 6510338141) (lf 6510338141)) (node (lf 3522871) (lf 101165405732890) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 136348502524004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 8043735279319965663286) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1103496269055787046) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 738675003700232214) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 96762929217558) (lf 286731)) (node (lf 10994520702000933650442) (lf 1035911484024356888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162573) (lf 9372062982216054931510) (lf 59928820162573) (lf 59928820162573)) (node (lf 2105583) (lf 1103496271069052996) (lf 2105583) (lf 2105583))) (node (node (lf 352267) (lf 109955994943495) (lf 855785095276511268) (lf 352267)) (node (lf 12953460909) (lf 1035911484024848408) (lf 12953460909) (lf 12953460909)) (node (lf 8265082710607389065360) (lf 9150539929242110165056) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 208915397443676) (lf 8191102041038283653128) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1204243) (lf 105557411708939) (lf 7453367408067613327408) (lf 1204243)) (node (lf 69823216672815) (lf 1035944469373550632) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867162) (lf 9371981929517390020684) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 6125057699778824273932) (lf 3375389) (lf 3375389))) (node (node (lf 532505) (lf 112159514984524) (lf 532505) (lf 532505)) (node (lf 918844288368394372) (lf 1008900881242652716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 1103512759985618956) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 891803995617148966) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3359103) (lf 6272631660065350516762) (lf 1597579)) (node (lf 11068532859376786243596) (lf 8043600154838469885976) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989769868) (lf 1117002666804314170) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007699) (lf 630578720528236552) (lf 1007699) (lf 1007699))) (node (node (lf 7527046280383705464964) (lf 126453166161960) (lf 8781559996377811468324) (lf 7527046280383705464964)) (node (lf 2523172) (lf 1144008871808172072) (lf 2523172) (lf 2523172)) (node (lf 51132995625029) (lf 9372062987713613070400) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153061708850118878) (lf 855758701897170952) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84022336846697872777953286) (lf 126452897726522) (lf 7305793463174249873470) (lf 84022336846697872777953286)) (node (lf 1144019320927797406) (lf 1144050653250650152) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832853205) (lf 9372062998708729348180) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 909828289194442764) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 1035944471856726100) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 100062269489206) (lf 15503777987) (lf 15503777987)) (node (lf 16040911047) (lf 134701180551190) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 1071953478270435376) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 819738704393715736) (lf 7453277323980437848090) (lf 10000375941)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1035947767908483130) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 747672307484508168) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187975) (lf 1008900883859898412) (lf 1071957877524906022) (lf 1187975)) (node (lf 105015642841255) (lf 119852807700520) (lf 105015642841255) (lf 105015642841255)) (node (lf 14899888326) (lf 8486484168583169130568) (lf 14899888326) (lf 14899888326)) (node (lf 3227907) (lf 8781587002582412951560) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 981890281211904064) (lf 909835982286176326) (lf 1269787)) (node (lf 1153027620096901296) (lf 7379562415175108132908) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321375) (lf 9372063005305799114848) (lf 15101321375) (lf 15101321375)) (node (lf 3260721) (lf 93468420816918) (lf 3260721) (lf 3260721))) (node (node (lf 94569074278532) (lf 123154362826848) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 8265042165009354391606) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040878283) (lf 1103486373316771876) (lf 16040878283) (lf 16040878283)) (node (lf 3490139) (lf 1071964473386713156) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926016521) (lf 83571944226840) (lf 828753601907441700) (lf 40134926016521)) (node (lf 12819226795) (lf 8486421091800106762264) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632368042000) (lf 8265042170506912530496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023655) (lf 6125057697579801018376) (lf 2023655) (lf 2023655))) (node (node (lf 139277) (lf 954863185621057590) (lf 7453277332776530870314) (lf 139277)) (node (lf 136352328261784) (lf 981894675969933352) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900407449987383320) (lf 8486457149184428113996) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178765) (lf 81373256417292) (lf 3178765) (lf 3178765))) (node (node (lf 253979) (lf 981894678989979720) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 1103489669972656136) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 909811797056897050) (lf 3473723) (lf 3473723))) (node (node (lf 1035927981061849222) (lf 139647305891940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 9150539923744552026166) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1648378493358686254) (lf 134702523875376) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3539301) (lf 909811792090447894) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 909831583300042774) (lf 548899)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 981890277923356730) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936113) (lf 134703462678598) (lf 17248936113) (lf 17248936113))) (node (node (lf 1400971) (lf 116557292929064) (lf 1071957877390688292) (lf 1400971)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 8486484164185122619456) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 7231916385199915925512) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 112159514787898) (lf 7674755358550294872112) (lf 14161191059)) (node (lf 106115691372719) (lf 119853479051304) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 8486484175180238897236) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 7305649320498383061004) (lf 3490077) (lf 3490077))) (node (node (lf 794689) (lf 1117004867103031372) (lf 794689) (lf 794689)) (node (lf 1630279) (lf 1035922479141126188) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 134701315686438) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 1071947980712296486) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7305649328194964455450) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 900803493190123544) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 1008918473160097850) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 747678911131074568) (lf 679987) (lf 679987))) (node (node (lf 139271) (lf 819749693805658123) (lf 765703202024013862) (lf 139271)) (node (lf 34638307581975) (lf 918834384642424872) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531274456545771588) (lf 918844281857867848) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 17249067257) (lf 882780299661443080) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256632915856606773254) (lf 136347495383051) (lf 7674737351848366751806) (lf 10256632915856606773254)) (node (lf 106115691421881) (lf 7527091331768779194412) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 9371954915616207143002) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 855760900920426508) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 1144030862041055243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 134703730999318) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 111063023648842) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 900803493189844999) (lf 909828290133966874) (lf 13221666949)) (node (lf 7449485359) (lf 9371810764144247308312) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1035951066443415610) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 909801896485765128) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 1116987274648551468) (lf 7453367402570055188518) (lf 1302667)) (node (lf 1107986675685277862) (lf 136347495383080) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135254830104774) (lf 8486511190180933402696) (lf 135254830104774) (lf 135254830104774)) (node (lf 3318163) (lf 81373255876620) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 105559827677195) (lf 1071965570348023878) (lf 50031738707987)) (node (lf 5570601027) (lf 864785693166534700) (lf 5570601027) (lf 5570601027)) (node (lf 17114587355) (lf 9372063008604333998182) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 111060607123478) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 1035951068926492768) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973761226) (lf 1103496268921569316) (lf 15973761226) (lf 15973761226)) (node (lf 3277151) (lf 936859783100235850) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605864921497911300) (lf 1143997877296545816) (lf 7453232293481722200100) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 954846690597830680) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 9371846814931498893376) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 7231862342004387381256) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 981884783653765174) (lf 7453376411968333201450) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 1117002666804314152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 981896875664425036) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 738667307118805004) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 109960491728968) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715013) (lf 9371864818334892130348) (lf 55530236715013) (lf 55530236715013)) (node (lf 1153045214564942032) (lf 134699301928968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 765702106538917924) (lf 3244351) (lf 3244351))) (node (node (lf 22542605918217) (lf 1144050653854679160) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980291) (lf 8486484158687564480566) (lf 13758980291) (lf 13758980291)) (node (lf 2089199) (lf 1103496269726875696) (lf 2089199) (lf 2089199)) (node (lf 3539303) (lf 101166075904022) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 107758045659158) (lf 1204357)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1116998268757737530) (lf 112713566560397) (lf 112713566560397)) (node (lf 1712305) (lf 1103503968455868496) (lf 1712305) (lf 1712305))) (node (node (lf 42334217674757) (lf 119852807553035) (lf 7305793448880598712356) (lf 42334217674757)) (node (lf 417811) (lf 900814488306286632) (lf 417811) (lf 417811)) (node (lf 14295916739) (lf 8486511185782886891584) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 882806691161735176) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235091) (lf 119852807700491) (lf 104465953390654) (lf 117108257235091)) (node (lf 140200686117023) (lf 123152013983784) (lf 140200686117023) (lf 140200686117023)) (node (lf 761947) (lf 8486511196778003169364) (lf 761947) (lf 761947)) (node (lf 3277089) (lf 828753600296828940) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1008922871206674439) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9371981911925203976236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 134702926299198) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 909820593149919274) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 828753601236353050) (lf 4630585349)) (node (lf 97318390243469) (lf 1008889885857628184) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 981901273039798330) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 882786899952435208) (lf 2007251) (lf 2007251))) (node (node (lf 253963) (lf 864785690750451723) (lf 792724799788285990) (lf 253963)) (node (lf 11437512784544503578646) (lf 100062269456424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269653364932) (lf 8043735289215570313288) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105593) (lf 891787498916200456) (lf 2105593) (lf 2105593))) (node (node (lf 48929945346057) (lf 900825487650652224) (lf 936853182003937342) (lf 48929945346057)) (node (lf 141300197744817) (lf 9150404810258172526636) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364451407) (lf 9150621008329054142554) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326251) (lf 891789697939456012) (lf 3326251) (lf 3326251))) (node (node (lf 6778331173) (lf 119855827943514) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 1103472078994309146) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 891817189756682302) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 954846692946640920) (lf 855768597501820954) (lf 188423)) (node (lf 4228243495) (lf 8265042148516679974936) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 136347495727162) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 6051225685288554807304) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 1144008872681259052) (lf 7674737338654227218470) (lf 1433735)) (node (lf 136902151184567) (lf 981890277923356712) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 1117002666804543560) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 765693309909024780) (lf 3547567) (lf 3547567))) (node (node (lf 119857371897994) (lf 1116998268757737483) (lf 119857371897994) (lf 119857371897994)) (node (lf 13624713411) (lf 7822320301741961707564) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 134699301388296) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 738675011216506906) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 1144037459715145824) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 918834386253217846) (lf 13490495625) (lf 13490495625)) (node (lf 130857051963562) (lf 1103478676869480486) (lf 130857051963562) (lf 130857051963562)) (node (lf 3440993) (lf 114359142121552) (lf 3440993) (lf 3440993)))) (node (node (node (lf 684626317392527492) (lf 100064618266664) (lf 7453250307880231714852) (lf 684626317392527492)) (node (lf 91880723694654925561987088) (lf 981868288362102808) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724066449) (lf 918839883811356736) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130745) (lf 738665111585325064) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436219409) (lf 100064618643510) (lf 8191264189316566958122) (lf 5436219409)) (node (lf 1564735) (lf 1008918473160097832) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1008918473428697164) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 6051225687487578062860) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1117002668079775816) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 8486457131592242069548) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589652176) (lf 134699569823756) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375425) (lf 891802896105521188) (lf 3375425) (lf 3375425))) (node (node (lf 1333088032240467976) (lf 83566776352792) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8043708269824413548682) (lf 8486511180285328752694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 134703463465030) (lf 17114718415) (lf 17114718415)) (node (lf 3309935) (lf 101166210138134) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p41183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6439681e10026001c916526b80ba1bac385926aa4a7494c0f252e980ba04ec09a47798ffa1de238dc0cb0e36066a973c21705294b961a98439247b0064065923d0d994b8e3ec873ca5c3069c12447998efa1e62392c72501954b7e02892dd84724b6e0d381c68df31be4065518b8196462c23352d9819611b48c5d18b0ded4b5e0818294a497069492552d5a51a1bca969c111025d08261788208a42b019c90a52d184d20caa967c08f041149f6412927ca59b0c0c19a52cb90661dae412876aa593498c38e4755902220943aa91b48deb1f6437a423f820608fc14a52c7842e0a12962c093020608fc91952c390220ca2960c7d90da94afe13381eaa57b19e495dc68f1022209441152b98eb21cce4018732a547025495152b785364ace95982aaa56b4a0415552b38eba1e1c40d83288cf7124c271851b0cf548561339214a563082c91ad2350e711f2e41287caa55f14ec26852ada4c61ce2409c81510254aae37f80caa4f3121c2bf47b9904a1ee28dac29b05551cd639a91b504fd1dfe0d1927924411da619a877f0ed14aa62408622a54f0a6c15452a583060cba951c11302c14a86150830b05e920be418882f23f9480e14d9202a53f1144074529d88ba158a94dc1010db14a2614d9288a533082c065923d0e6d4a5e40e8734a52b019408483e1010d4a4e1988286a5232034394528f8e3a4a3640686e6a517017c098525b80be496a944c2a923ca0bd2943c8310ed14a16072832ea5070aa4940d1fb0cf149fe39b9267050549f63aa82a88de3207c3785211a43e0a0a8bbc6390d1e45dc40246a7a4221a9a93dd21123f91b86370882f23d5489e2ca8639244e1f92937c08f00c2068c9379279841649de393925f903e1cda929d25f0e51493e030926e8e4b1bdc40e86ee8db3024c92746d78f32032c36c87008d971c9439686cb0dae1b8c3cb9252a4eb1bec06546d181961bdc37d86cb0da21b8c3c99253a4a601da939c80d0f2549c639687d90f2d49be0d181e2a4db0d641d2526b80e6001409752698096464a933c81f0e95499604c844b01d1498693080caa4bb49740655263901a1c1a930c70724bf203437d525d8dfa469c097525b81961bec92cc6d10e0e04da92bc0cb0dfe495614287518dae1d42929c009073d486e049921aa4a32074381524f808e02aa91cc05f247101fe09c807ea49b017c01e80f50276487603980cb243a1b8a925c27300ce0b240f55249879e0e3a914d2290e49491e0bb812ea48b1b2c3818130a4872074392524180ca01fa3c7c81d0f1d48fe06586fb0da21e4c1ce523d903e1be238dd21d0e3548ee0688294a473044491bc0cb0df648d63688707026148ce02880aaa463050c03f522f8e121ff4395522d825e01cc915c70324532074371522790622012912c6d70e59488e023807e83a31cb406586d70dfd07260e4802103a1057e04a815ea443068c0f0521f81961d2490ec81d0ded486e02780aaa4330344069832ea42f019c1399215834a07aa042c0650109484e32b91f70d49460e0269182a42320bc370882190421a3a0b1c09502c5483e1cb84d2a2d7195c8b5520d88b215da194c6570cf10c9e19480e3064d482e072832aa413146c8f052078d7217f435852058ce60b7415182d48ecf194c1c18537097d1b7e36f8766a4070bd43b486e1101e19e28f2d1e50ed1480632986828dbb06bc0d8864e8cf712cc3df867b0dba20628fbd1f7105d47fe32c8676a3fb195c8f551d1a3a21da28fdc81123f320943aa46db90261b6c3c18334a3ef1b84407867aa3eb09ec19a51f38cce194436182df0d0547c632b867aa3df06a401b477f8dc21dfa8f6c65f0d4d1d7e418875ea3d71a1435351e98cb619e28f3c82f23cb20c43a9519d85561d5e347919d0ead478e14c82aaa3c3124c25951df8532076c15e4809901218e28eec4850c451eee40a87baa3b7198c35851d98232193a8ebc055039547563e787e30ee1474e3db87c990621f228e8c831101d473e27c86390f9a205440451cd8e26472e40a8756a3930a4c14580e8a38f09bc10a51c58a620fe421551c38ae2204c40a87dea383197c18382bca37f007c019838ca37b0194083807ea3770bec5a2518986ca46228dcc123006207328dbc2830e4a46d640e8748a367034406a85630cd6134a8d8c6bd235f0bec34e51ad80d219bc1d951ab801200140008439077a0e7409891a98f2a469e3fe8708a34b01a422985b3876616ac2d9864ea347036c0708036a343166c8cfc68f0fd2467640a8826835306a40d5864e899f19bc267806908a60eca8cdc45d01d1466629a842ea32f190c32484d08fa720743e951958a6a10ca8c9c06507c2020a8c8c6510cc61a0a8c7c065020e020a8c6c06507be020a8c5c81d0f55462604c845307fd135626a8645099d15d62ba85730d39461e26884cf0cde46128bec09906be45f28c2c44d00d20f3c1ae83b2a307019408483dd01054606032844d07ae0eca8bfc06502120f74040517d882e112c1ff517b8d1e0cd441188250f0145e627b868f0f9245de4188820a2eb06b410a51738cf2165440887e7904a1f9a8b8c5350d3945be2df915ca2db146427c447588ea1224074516b8cf21a948b4c80f22cf20c4417415d823605728b2c4e50cf9458e32d867aa2c3127c2508036a2bf1a24150830105e545760d6826d03e5) (q (ReplayFast.packedGroup 6 0x1a3a405c8290d1d2016413868e8c73202c31c46d5900a18e200cc6d500311b4e36980188d9f1b3c00c46cd8d9a00629b4c2f102f2096c189532b80c24caa923c11100be491a9b3c101008e490295fc067257d48063329200a38f025c8e3536580b246321ffc09907fd02ce04980b2815f024c057516f80ce45ba0f5c06703d507ce03381f283df019c0f741ed80ce07b20f8c06703e1085604b8214a2eb025c8ba44c18ca613021d9c069076502060328080810f019404340ad812602b2055c093015502c604980b0898f194c26344c38ca6130a25fc653097d131632984c48107019404146838ca21a0a0aec09502b9056e04a815a82c302540b0535d8096463a934c10924d14576033915ca6931aec34e470380ca10d4074827721d210f422387028e6b1cd41054f299e52413a9a2c1651c594c6e2b783c926354cd62c68036a65b050487e46e78dce20343a682868e8b200c3a252fd8666095414352f385f60912976c69d0c7a1772794c1651e514b4e08483d920ca10e4830526782ca3cba919c1651dd51cde12a80fb066609fa098d2670e6d01fe098923321a2442482e90f3202e01fc958c1651e6901fe82e811102ee023496380470202019403f92b0a58f04049a252b18346094c03092b0a46b07d41415233a466413c85e90ef201602340bc82f10222018412f81a3056e4dba919c6d9246648d4935d0491e4b05947925235a46a3fbc92cc1651df548d60d1808f04aa48d478580f104360ccc1058737103e1d2c1425235856e05f40d1808f04aa0bc41078737103e1dd419992f2a4674104910c1651e411c1e2228703a1c60f5c86e46d980ca0404023834d0e0e4124802807f0202095489e8703103a1d2407d8333258e1b62383c707244148c6023810100ca01fa910c0470202415c03292311edd1c1e0d1808f04aa0bc41078739101a1c1c023810100ca01fc023810100ca44f480992311ead44f60bc8061056e4b4a1a6c34d20811dfe088872980be48d21a6c0470202019403f90010222017c0bc90b505e2040412a92350e5104c63bf834d21a2442482e90f31d56405c088817701ee068c04681f904a604c239ec11102ee1b8c40e870325b104c69b3813b01ee07e40308093042e086484d80510156041489d8131227a1c0c1e4881d26691bde9a4843b0ada1bdc40e87ab08d50d363bf834d217a42d4744904120020bc40bc81111f224bf4027808f04aa083c106819d0342085c0e390768e53023c049820f041a068410b923320ed1c269ae817901ee0174178808f04aa4b4c38187090e0e20743fe880d0dc61ca439d8777041a09f4979472980ba023c93587d90e7a4cb4107434d84be0d3415b8fef2016395c802808d03f203dc17881a3041e1cdc40f874b25d90d361a68e69209e3fbc0be92ee869b097c030808d02f2496417881a3041e1ce439b880d103e1c1c394877524424bcc1a6833126ca402c969813905c94d960bc806126d949660bc825f26ca43ba3bfd3690efe496485e90b51d1241048008f2104aa023c17881790222086c1068739101a1c1c02e813126bb04fc8725259856e4d747f7477fa6d21dfc9b4808d02f24dac85e90b51d124004790825505e20174088821b24b208329b5c179011a018412f936b21de402c17881a302224dbe1079259a4b21ce29b5c25f00c205e4046936b05e2068c1078739101a1c1c394922126db07e472b8111026d4dae12f817926cb401474881f926c94da6868910920ba43cc7558f3504a602340d181f901ee086c9b3d27f04151dfe8208e69209e3c2c824806104be07e4045821b0efd4d9607b922d027e43f29b1c56326c3128c289535f8d721ad29aec08d04be0adc8058e57200a3bec0fc80f705e2068c10d927f041d1dee3ec877a869b44140fc8ea2868b0d3434a8344a583012c8de472d80324b04396535b80660e4a9acc095030a4cf29abc5cb05cd4d560d2827526a7019c2d881eca6a306940e646fd875a134a065c0cb0dfa1ff43eb8540a2ff01348bf534f80ca012c041534d889e188a9a5c5c701054d2607f843b01954d1e37e80caa68b085c36c5343804e00849a0c3d901054cfe085844d01d14cf6085844f01d11c9639280a2a677187c2bf4793811e496a37dc0cb0df620343c99304a6731e3c371530781964c1c37b533780ba024436b9308a66b1b8c03c53338b46201c3f95331a592066a997c35907dd4cb60038072a4a7494c065532b84b24882994c7910f47207c3d15327812e0994074532580ba032c37b881d0dc601dc00381d0a6470a44074532181961bdc37d881d101a1b8c3c9807500120e7298fc06704ce03a298ec3c508cd4c6e03c9319a51e066a98ac179011a4c5298bc2b724594c560889313856e496a988c03b01451bfe06586ff261f1f643ff85f2a61b4a3439c5309886e01741ac9308a6170174984c3bf073d4bfe97f80caa60f20743d58468a60b01741df83a2a60712140745301820a093297fc6fb251a01da380c70101954bf639c880d0e0e4b6602e813b02611b462b692d88573017436842b385720acc8bb52fb8dee032a97cc217050507460e881e2900f209440386388deb1bd439652f786062ac297ac05d03ee00f403952f385e20c4a978d28d0e99491602e8075248a1b8a977c13b01ea07e4129922ca5db0ccc14352eb8ada11b2916c05d24d6) (ReplayFast.packedGroup 6 0x194049807f0e0601840d180fb26ce050c9c38fdb82de497c7ed86f8a21303ec9a54ec78e0601fc88480d301a204040828ec71d853b26356832e9d8f03ec0b781a300c209440478ec7255648943a881e105624a4c1924ec79cae10ec21e8ec71d921ab4197939b027a3b12884c703272e05bc9cf91090272395c088804f26fe4c560d182510e0d442603f8703272e4e7c07d8d7304a24dd473d804f034602ac98a82170562442410550019d764aac97193869d7710d421d8439087a3b1c75d8ec9030e01a4800539f809e4e760a19240a72f4e749cb939f1c854e8e21e93a1a5561f642f8539f8272068c1288047270e05bc39c926326f23d5a7edc4351fae10ec21e8fdb1fba061c800539d8202390a9cdc2b121ba395a9ccc75125264e4a9c0d38106494e5e9b38e42a72b009c0e353938346490c9c8c1e105620c9293fc0f703460944055821724fd4c56028931b015a04b41218537262a1a729c7c1a9039d4e369468076a717116c9c4c35d07654e1e9bf820aa61b03dc128821926194e1636a8752a213442439c5383864e0c94335938184ee1aba9bfc21701554df633586aea6f705dc9bcc11125154dde0e381ab0bb94dd60d1937384a2086493f537186ba0f441c8536f8f56119a9b6d1a725154dae356827706594d2e0d1933f84a249fa997d19f0b314376995922f248d400613b80e88e0701fc86e87031d124cfc91087031d1207ec83b80fb04a24004977c2170391439619e92eea003400483b50d786620b9a800d0c720020444872932f0dc6435c003820b0e72498c412534187a216ca86bd0d700ea0f2487150d780a2379408280ab015a090c212842721ae1a741e3833d0d0201d417386e30562494492350e786620c9286ed0e71d124374910533f8276400286ec0fb1f22013c80090e502764cbc371807300f200fc1da83c90782435c87190dd266f10941ae838ea65f044492888248c730af436f8638a63b0d741c8531b809e048c01881cea62b0cf417486b7064d4c360d0803d04164c3403950e780fe1c0e910809302024d9c09c80fb02de0944047900100be04448739077269e1c0c91b50e784a208640d087078e52082a381c703030e439c21d8706a62309440d0927fa4fe082a1b0c36306c2193a0bdc17b0fc54c2e03992fba456491a977c68105cd464635b9190a5d71aec335854d0d5d49ae03987758dc61c26928928a85b31d7c3a9407f85b201fc794420d8092490203fc2d924d6083412982d903461dd492f874b00fe4174785833301de086c142407f841a01fc15881a304a60b643ba873b0ef205943848f348eeb082c3ba821b1e154b6639591a7026d4426948932a8eeb083c10582f104363cd216cc20d00fe0ac416c87752212413c8778e9b04b60bc40d1820f0e72498c80592718276491a3bac2d9041a01fc15887751d22208c802513b842e44d608280aaa1a319cc16d4775841a0b6403f82b10eea3aac41190168eeb068c12982b121a207e4734833305e24da4107925f0ee943460d1825305624cac393925f041e0bc473488231fdd1b66931813685b30b647d493670286441216cc20d04a6011c080806100fe0ac436c901721e641740bb8111011e03ec16c81f526ce020c84d813924d20f64097913b226a469c21c934685b34cac39591a72462491a169c2d30c8e0b621a6d271073d083603f82b12082434485a90bd05e2096c1a68f210436083439d87790e130ccc9b4434da082434485a90bd00fe0ac41a68e890e1240021a6d0d1069a42f237bc0ff0ded4a860bd9238a513017498d473584a21cd2392c08b0e49074603081d0a4a7018492946a78d0a1a9a901c65b240516ce03485b2a4f710fc99b46cb80c61b2a926c1712499133e26784d0a34b0d948d24209811e0822937c0f9263949b621d92eaa4470244997521384be4c528f6c44124d946e6342927aa2d71a148b5516d80aa46e2418c065269520b603493409057041c911482980d24cfa412c17125b1208e0b892ee903f10e4985481d81164c4240ac25924dd2036344928890131a2495048038d0a484a400c68523d901de02e807680e70174039407580ba01d203cc05d00f113ee34384fa89ef1a1c27b41e180c20782051c08b0145082e047820a8743018c1d0439f80c60e7a1f6c09107d90e76031839c874b018c1d243a380c60e8a0f3c06103cd078e03081e283cb01840f2413780be04da099c05f026504d602f8134825f017c09743eb81220faa107c08f041d0fbe04883ee8d471a1435142f38d120bca27ec68709f913e634384f88fff1a1c8b642f98d120be217bc68905ed0bd634482f48d4b1a1435246a98d0a1aa2106c08f04191ff640a88088ec720543b147e9902a1fa23fcc82510451d0641287408e23209438846cf901a1b3a3e2c80d0f891c8e40687228fc7207497d47a1903a1fe23c3c81d0f411e163c387848ee71e1c3b9475d8f0e1d723a3c7870e8d1c663c387188fc31f8c3f047cf8fc61f3a3dfc7e30f7d1ea63f187a88f3f1f8c3cf47178fc61c5a3fac8030fe91e9e40187a68f3b200c3ce47eb90061faa36ac8310da91fc641887f08efb1df440047db8efa1f6a3dac77d0f691e363be878c8fb31f643ff47d78ffa1f5a3e3c7fd0f8d1c7e3fe871e8d9b207c366478b903e1e2a390c81f0e411a3e416868e904f20ac34748239046))) (q (ReplayFast.packedGroup 6 0x44647b7512d889210ec835861920c9446682b9117820e44227edcfdb020e42d608193449fb73f6c85a8e56a227497c21e86f8a16b4d1404981771ae609640d1808f00c242d410b82411c86082c027925f0df23aec761927f0c41440688086f89fb705947ed510f8bee176a7edcfdb1e5e48cc884c04927393f6e7ed816f04b2068c85a821704161ce4931937920253f6e023826904b2068c030833b21d20a5404182170416011c0498065011e02b423e8fdaa20b09640d1808f00c249d49489390a2030a5492f821704153cd603f8f35020e040c9a28e689e6b02cc03f8f3520ba39a47f78f6f056e43bc7858173220240e4960814320ad440612c81a3043e082c87fc73924c604d2877cf6f21d2415a79ac1651e691ca639492c70415437621e93069e6b01fc059825903463cd4810ceab05e2083c39c9263227a395a79ac2590346408486e8f34a04305bc12c81a3011e018494d82170416497c37c90211f82446c874c06521d140860d182592536085c105873924c6011c056902108fa020a810d13d008e409421c882d204143a60a1882aa1c705e40bb9016a1bb0bc41078efb0e7242f6931913ca16b4a6c055804f1c8541062c185989d13039c24740b3a082488403f810301663a2402e9041011a42d49629077034205bc07a8f91009e02ac10b86130c3e43a4871825d087a4a62855c43d0fc541860c38324a09f14dc34e40b3a082488403f80b3218d1886310869ca01709a40c3933c8def061c37b4f3d8b0e1772794c49b0ecd1dfe2b784668e7b0d4c1ce47078bf203a2059c0651056050c7c8407f81664414059807f21e11c0e1b083908def09dc8cd407f8166415c0b280b320ae02cc7978703016601fc3838ea30dee050489646f7a02607e40b780fb04a61cf406980d1020a44ac37b912c8e7b44b40fc81111f6e013c0b780fb262a085c057873d00e601e401f83c9224610948954707a46202cc8098703258e05bc12981a30efe082a059c0b31e5202cc381806104a603ec38390491e16023c0d1821b04161ce492f928d1fde05c437c8f3d1cd207e401d813b00e53cf67b780490286490496980848e0f1c1c79e8f249f030a6c1794f3d82ca07e477d813b261a3c640e4821722111c1e3838f248e6b4a9c8f282f28e0f1c1c0b28efb02ca04f47a147078e6a1c1c92c48158212464a383c06104a6068c0fa8815000a05bc9a28f3d04361c1a79ec03902de3c649348f412466050c04283d91e8646ac79e4f3b8a6e130240ac0fb02ca38b478c8efb24d23d04025816f011a044440a8085028648ca40ac3df07b23cec9728f3c8e6b496486e82b1011a03ec0b28e2d2466068c0248143102a3c64172833127361cd240ac1b90432091c4fe47098dc649449bd4703a0821c0c85a40b3a0c202cc85e904f21de3a6c03081a31f021c2488b881503ee422487f90ab201543fe028803f221e10941ed838f21ef00d40e650ab82223e0407a816f248a02340b781111f0243dc84490ab223143f615491f90f020cd2855c3c70782443c8898051266d20567c080f502de023440a900b022249aa40ac10504b2068c0308039007e443c21280af042e082c40a873924be167494686f9230a01e41cd91129f0304ec805470981ea05bc80582590346044438481f71f024222384c1110e121b8c8558078a1ef0f541ed9113221e0d4c94591a70da54396226848ea15b186c34e50ab87924462059d06100fe02cc85a8deb20923a44030825303f203dc7cf804f200a05dc0888823056242ac87d810524fe42b4872907ea15b04ec3bac77525e942ae802813b209205dc0468093215a42ac21e843b01a6034488090ff0d5a0cb4198928921f942b609d87e30dc601e41e490fca1574a4c21c806921ed02ce830807f04a24dd40d180b3020a42b40fa81f91cf60144721927f2276082c85592eea277014489d52ef9cd2395c0288d730e72498c92382b121cb439405582430d3949fe0828427015942b6059810524fd4006943882081674dd40d19061016607d40fc8e7b1cd205bc7218e5702224004855c13922d90cf619e869ca003395c1288f818e523b1e977820a816740040759375034641840598e691fde04ec986933f25de40e2059d00101d60344069937504a201fc76380b302724c3488482171f024e6403c83c9039242aa7c0d109042e4c340e490a88def4a241e4833100f24e4c37140b381d6068c7c080b302764dcc7fc934b042e4c6a059cf81261a44249d28217009e05bc07580d101a60184128808f0166100437b931b1ff242b441182b1065e1a7c35693a3215d4e968848217261a4c6c8545397806a0e3a7c0d3971f014e1e3f187010dc61e649c34f8181d6068c7c0933f042e01449bb53998dc64e64375539f879201e2800d37503460184128808f20c2024c03f927f03ea07e473d8e691d8601440b780ff200149fe9ba81a320c203ec93f8e691ede013c7f7813b261a4cfc81c939b842e4dda93fd3751d8e49fc02780511f024e5e09d8f56a70f01dc004839c9f034c347c052c9a5924a2a830d061008e04048c953758e064102830d06126ce050c7d45061a0c24d9c0a18f9ea52710ec949818721fd4a4e21a843d01d209dc8805061808e04040478251252641048328061034603fc0418fef02e24b1c105925f0df210e41ec9060a527094404780470202) (q (ReplayFast.packedGroup 6 0x3d129e2c44306b216841d253c38b420e8a9e0c09108821f8a9dfc13f02694ef62b48542a777060c0ad53b98cba1a929dbc2650462069c10a53b5905e203a9d9c4a509960da432753b1880a100c77352bba576458a761cec307394ebe777813f1dad4eb61728682a75701a426a42c388b61aba15dc2bb0c560b0a7cbc25304ae3e5a9d4c05502514e9e1348324a74b09a414a53a3812e09bc074539d8232058c2ab8326a737044476c53998d9a1b9291bc05f246d4e4e02c81cca72315341935379851a0bec05382488263094413f8131259d4dd612881a10432082a9b9c0e701aa07b40108082a62b114c98a526182e2498409a534b830609bc19247df8a421f7c2b850218a56028420a902102d54d168e58782a67f0c2c8b1916923d5415e2999056a673076c86053378b061652913c583244d4cd6361869ca65b14cc34e412d8a6612fa093c12d003e049a991c49d0ecd4c6e24e84bea62b0d941d953118e3205aa82bc57f0af60d3c80583489263415c3b6923112610e5615686350b310e2e1c5802307294c3635f869c815f0414057530785321d7415452ef8f7e209a972c52f093a1302969c6350b254b1e3dc87e70b2618cc25852c5893a1312960c30305ed4ac633984d6a54b126c26152798d8a49e294bc53b0d454a4e14c8307057d4a2624d84c0a4cf044c0ad525987f20632922c58f006d48ce3b69231a39646d2910c67305a947b631b82aaa35714c41fc850ca3371f742b851938ce613428c6c297055544b629e84faa2371f3488cc7bb0965444e137832aa203204433b50ff8d8e1a723efc7dd0fbe1ee487dc813096618a433b50f38946143a82bc08d011e415a878c289264543be8148622a04f146c81350e98c0203a2871c66b20c942f61fc863d0bad42d6943870ea15f1f3c27d50ab8d1e189433b50698d12208414d928705f141962fb86b0a0af24c4824c29b05f140e695d8676a053113c24680e8a04f124c27e502584de4a92810c7a70e29404e030879724e6489493a800f03c5401604884430fc53fbe29885129f83014c0564f9f80aa07327b7c39f267201da79ac05f23da46a409b4f258b0e175a785c03f07760e7c761d33900e93aee7559115078e4432755c3bb07824442716c0f51c593a8e02380ac9d2302542a8854701d239a601281629caf1554251850c8a0f141c0ae457d8cd61ac22bcc57d0d2615e2415c1070e7701348c6420d82fa0adc097418d894614b42a2850c82f303cc021840d014502ce10c931080ff01fc0bc80b3031a4cb4748418da09204e4032882b1e4902ce059818d02f102ce0bc820d016516f62c793348b7316e42de864e841b050409d9026816702cc0bc807f041a39a430f8ea31d861cec75590b502de4d1419d826904b2068c030808f01263aec880473b9cae068c12c82f1041e1cec3bc82b7031e4da2106c07f02f23c2c09c820c9e173dbc91892329df719b43574e438a9a15da3bac36906ce193a106c107041908fe29a842a82f301fc0bc823f0eea3a4407c861f21f51dd611f8efb00fd08fe0bc80f5047d1ca622683b2847f05e403f823f1cd243bc0778f0a847f05e4059807f047e1dd43948e431c5b03bc7164e43a22e390a763c49b097d1ca63ba872901fa187c7614729817602e487481a32026044439447758eea48ca721c0ef1e5d1dd67218775028e4d9a3bac269034602e405d80eb06760a5410b820b0e72498c07e861f26f2409211fc07f016605e476387750176059411f47758176445c3ba4ec7816605e405d81a31f820bc4107873924c644f47ab423f834608fc3bac1a3204108fe797929b042e082c39c911b217a404a0bcc0b300fe3b1c79a817921e241247929005022205dc19d8269047e1dd483f41799d8e41240598f3500fe05e40fb907f258a3c920bcd0f304be41240bc931720093d060cf92f52452078279acec700fe3a4477dd0f1222e3e7a763c0b300c201fc04782591e6a3b1c77d8f411e1600ec30f906521c601d437186131fde41ac0b890aa9e833bec1348f4103ee40e482b833b047d3d0677d905704d2096419d823f20724bd47a086e302da4e4a7a0c26904b2023c03092f50dc61f8c9c9912d030e41a277dc16f04b2068c0308efb1e82499a7a2c3d107653d067a280d11e820cec134808f255649d43ec9263064a0cac158869f248e17c430990289e8b0cec134808f052a085c105925f0df23d060b2861f0c263d0421e8f44a15310ec3f1505d8eae0ab277dc2591df61b8c0d192970416085c82e8fb70206486a82ecefb0dc609640d192970416085c081826906760a5277dc26925ea3bec19d92c521253bee08182590346023c030823f052a085c30f8613041642a488990ae9d8f3bec82e81731e6a3bec0598ec720b9438e83283c920cd3b1e87181f7207209640d18fef056e43fc76350e384b24c5c7f7509b86821a7280bc66b0d7615343594ff9879201d47edc6ed0f6a11b277dcf3501663bec0fb807f1fb64ac403f80b31e6a3bec0fb8fdb04b2068c178820f0e72498c89e92589fb73f6c12c81a305e2083c39c9263227a4b147fc4efb80fe02cc79a82590346426c80b82f1041e1ce494692f500e63fe401d8efaa137438c12c922d056e4ac412c90e3245a0adc08887751fb74b1484d4efba58a3bea79ac0b300fe3cd47ed91191cd144ee30486aea233) (ReplayFast.packedGroup 6 0x21f67b381651dc5218e03f80d9005a21e446581eb10fa22e406c80d70132025c04a81531fd240fc0ed82b711aa414c19785fd0bb501fe43189fb11422474a1988b905420364066801d005a02540f5887d00fe47844628337038e3c548849405055621e43a988cb250e054c17a8fe7288240f40fd8e60918b0a8497688cf0d92231446f88c90ca61a7246fc8cf0a5250740a982a10d121a3c3b9880905ea237c17f9016918b0264049802f003a3bd434e88c50ca64d06218842f08f60e42976c65b25da232426d90faa5db194c87f523d8cb64af28f0c2a10cb61a2428b91e1119214dc4628ef52579478643e801d005a0254256940521f6136ca0e81c702a650d47b281f51ebd43ee15590838eba206c33b407f81b200b40f5943311720d0c19d834100fe420a77ac5e111a501fe04c8093012e025478a93f9280a1a7443c8537119623140a98ef5081601fa841d43301b20cec01681eb11720a843448f15280a21e49ff88caa0fb472c1554f638a56147c4c44f159ec64f6c1788f149e13024c04b82489def165473ac7eb0eb1247645094331179228643189fb01b200b445088e303d63bdc444865b1cea24a429291e910221fe4343892110f2247449684db037a4f8a37ec66f0df93bde2f1892c9ceb39d4a028ef71e121b244448217003a00b434e8535122e02840e381bb01263b6a784c01d005a07344558d949def222410b801d005a0cdc0e393db03763d2c15b8f749ceb1b2444482170126007401686530a661a7419b8341038e06ec7848e7520e2245c0508ef7056e3c3a81ac53325111bfe22186fea05f1f649554ff382ca3b6a1f3c3e707d248f2784c097012a3fcc81748a18132025ca1488a09e033bd410f8fe720693bd677a8f01056e3c227a9d3110d1d3c5604a943f27b52286450869b0d26036406b941b06953c163ab92a6914322843638f529e07504c40848a18126025c04a834120fa22847818093012a087c10c8f0491430cdc0a988a11e2a3d8a83ec3370682085c00e802d038e3bfc0a98ff311423c5617893da9ceb3c5410d90829143085c00e802d038e0d0419b80d903d60334a02910910f223dc73a88a0915706ec0e088aaa0e302640498481085d41b604c80950a8e14427b1cf6302ca024c04b8ede9fe7024c04b81651e213d4e04c809725d93d3e29084db104e20143df90fa931f178c4c74e75812e06ec77f8e3d05e241c473a81f9210538f683e8ff3056e41b24f1c4dd23c1218e016802b054e0b8c431802b003a048c06d802f0ca2126c33292a52682134a43cc099012a14bca22486380560b8c00e81230126025443188e3109e23cc14d82ab0a521d6c3df8e3d13c6026424988f7031a064447e4869831a23da431c8630a5221a2431c02b05c6007409182e310c6033400e92410126025471e813d0276391a434c02b05c60074091886910a60a64155875b0f7e21e404c8093012a38f40c689210926278e09e84b290f3214c0c8892890d300ac171801d0246036401681eb019a4904049809510f221a44f18e3d1e9e054c0c889bc9e9f0254719813f281938f67a481651dad278e06c802d03d60b8c43480cd003a490406d802f13c64bac2a684d50af216bc1ea83b293c7036406b8097012a0cbc71e89e31ea538f604a8e3d056e3d3ca134e3d9c7a04fc7e24f4f82a63d824f1cf4f05e23d22434c2a1012a21a415581530ea63d247b09287056e0bd243cc2e327ea00ac00e81230a5a21e4a1080d901ae0cbca2189e290f3036406b819128420cbc43c944386164f6a4fdc9391212510c0a989c90542026404a82ab0ea6459ca1084a313f614541859438a88f12cc822c2ab20631d743e04f039e0608948224eff8126025c04a8eff205e086c8185445893a144aa21d445288622cc0dd880ca88b510c48480d9005a0254a2281eb116606ec7f35445842e007401681c6a88750cc46d502d8126025c1254fe7a05a0adc7f35441856e392c0fb8fe6a87f50d415b8f48a87b00ec039543b8d7a1acaa1cc53b100150de35f93eea86b02547b050018d12400417c543385f650c6049801d012e00b4a17c1cd049550b617193eea857202c3f58592a853184c2ed4f63812e02547b15427939a0c2c47b54258496508e00e802d0399508604c80950946155c28a541f8d121fe2a0ec09911960634467541b865e506604c8097221d505e3c09413a3f24a9aa05c65b28154f6e04993db282550563b58760a82702547b45411a8120afaa07c65b05424ad2a06c0951ee5502e15f867728131b7c40d54078a32124c26d84b2a80b00ac00e812aa8071a2428c815320020bd2a00c54d0af5240e2f18902a7ff147c8ce53fd853646729fdc53b061646e29fcc02b003a194c09553f78a7a13e24a7c301129d4fd604c809526c1253e4a7830b0d7a27329f9c03b00ea4b5440e53f1933a136c4de53ef8cca1a0a9f6c7fd10694fae17d828f069d446688c8804a7d31a6c1a753e782ca3cca9f2c5f70c454f8e33b88110fce1fe43168594a7c319943618682a7bf196c9eec29925694f6e0b28ee4a7b3178495e53d784da06b40f653d584ce4f1a9e9cb0d15f60dcc57653d1893612fc26884d308b23d129e7c4590b65089e8fc87f9044e0aba9e6c821250e0bca9e5c1b3036a193a9e4c08f04a24aaa9e3c1a503d90fbe21f8359074a4ca41f74f4586ba)))) (q (q (ReplayFast.packedGroup 6 0x5006435885f09b24fee2e58858a7f3019c7a6806700ca04fc71b535b8cca4d0416f82e326b64e349f8c06927c7126c269538da71a17244d0886b10be136442c49a19342138426e897093432684273896ca71b424c9c693db09ba26b40ed88eea7b723e40ed89d4a71b228c26e8896a6b74d049ad806505c601a4012801b0cca134c24d93778252391a9add34126b60b8c034802500361994269849b02523d6a9adc2df05c6171409d9093908e424c4265341a7564bb607080dd00d24fbc35b85630cca4b6625184d2a3c347840a091e1240f04ec80a51e180ca394e752813d1ca5473e71d813b1ea1468e96c81e6a2ef009400d81289d63019472e82b71d61442645181991115440e3f085250ae1438e1838801066a1e1441d5097a3f20aaa849c1db10e142461188294a11f40c48da501180d20194808813b1d4142060fc81f7210141ee448907191ce076c4bd506d80d2019475081f92205416e00d80270399414e033831b05a5411e34c942ea07b1ba43ca83bf073a002403a502fa30219cc3ba5001a45604d27fbc25303a11b2e36581e29fd30d4c1dc839c9fcf067c7b1c26103c53c569c687ae9e27011c08080809e0f468c1d94f0188b60eca77fc5b7278d3bd635c913a9cc30d7c1ff4e5781a6155c1974e3d8cda1ac24fdc25701e249d24f7c6dd03d51e961f685ef0fb21e924e9c05f02fe4aaa4dcc509231126d612c81e6933b05f409b499785620adc1978eac87e314c41f88e56931f0404041498d84161cfc3be85ee931340bc2f749878b9e193a4a7c6bb280124ce014801b0d8a24762bf927909020e3a484c065028923de0e081bb114d233e03381ed005a03a245ec8110fce164a459c51f0d0e0a840a991ce911317f4434c6690d5d218e24d88438ce6193a113c5e1044d210636491ae8f4f0124042439586ea0e5425a86330c6e166473a82aa872b1ef43e087eb0eba0e5237fc635055910c6314862b288d1056336831b28750f9e251850d262a135a113c3730b25081e1fc8430840b08442ec41d78bca028440587a70829055e8e587e925a60aaa0aac5190a7a13da04fc01f26b5027604c80971e790226a19807f80fe027445e88e301b20334049801d005a07ac444809f03ae076c4998831125a072c0de8e731e2603b47fb80952066026484989331082238c06c80d701120adc847832f02ee1a7c2fe86ff212d027e45e8093003a025c01690b31e3e087c0e5906e813b089c431807f10d222cc4cb88791392236c42180990126022400e8097005a02544f581cf038240cc789909320f605540ab809f013a081410383e6916721e44e488db0132024c00e8097005a14dc2ed89eb085e18640e7815303823bfa434c22710c6233c46d886901b2035c04c8093003a025c016809511ee10bc29889c902a650644f581cb065e07ac45981bd1e0238f2481c2ff11fb19a490348f78132025c479c6110bb5233e03f822710c622cc4cb89b511b600bc00e802d13d60e4c0e58379037a4242465c1bd0b3522ae01681ea90d3089c484886380fe4f82113c07f0132218c11388ab11fa233c43488f30a52240c34481530d1e1c6446588ed8a6a41c2467c87911ee054c04c8093003a025c04a90471e0e087c9bb9032915701fc4318227115621e446789bd0a6623b42f29071131d23b643c853311d241c47b148e98d124ff246ac75d2369233e06c8093012e00b404a851f02a60a8434490471e0e3fa4111868f0ee60bd415b81eb207d22ae43182270d1222ac4d2852913a6178c427c68f0eba213a455c86300fe22ac04c8093012a235446789ab130e178c050852b1e0e054c4ce906d0a224fec4dc48df88f615fa46ac86300fe22ac29488cf0542196c34480990126025c04a85db0bba179c32485810a2623542f280a11e0e17dc4108153284e27348b386a4919f0264049802f003a4d02455c863044e233c29a852d0a2e0a8432d868900fe0264049801d012e00b42ee85810396235405088ab1e2523564c7898722ee124c4c448cf8a2e0a8432d86890132025c4d288cf0a6226f424985dd13a616042f19176919f01fc4c680a1134a024c017801d13a60e4c1bc8f2c91931efc258484f83824a9a113c8630d1201fc29282271192240c479868f10f21c6447b81530936233c46a8191109d235624d8093012e0254786904b0142086c10f88ed20a240ec3b3935d0295233e29284e511d21d9c465c8ed014205aa464c2270a4a1594431868900fe0a8446485e30d1e1fe43b98811119e458c46a93f102a6500c40482ff119626e246ac099012a508425189b927f61452467c07f10c6089c29286891192178c41091670d1e1dcc150865b01b2035c04c8097119e0bd40a988d5065e126c33584d10d5a176a46ac8790aca036c06b8099012e23542b189cd232e1a942f385de91ab1af487148cf90f20bfc4678153284e253c87148cf80fe089c29288c905fe21e42b280db01ae026404b88cb0ac6465c2ee48cb90c60a842f1900101b2024c00e802d012a1af433586b10c0607cc0e58f009193159406d80d7012a26ac43c94191386158c4f781530a7a416a113c86300fe089a462c5e70d4922e63fc88a1902219f2113c52509b622843df84ad0d12024c015801d025612cc31486771dc6089c40848a18d12206441391631205218e03f8863012600ac00e80950256) (q (ReplayFast.packedGroup 6 0x440c3ce869b084e3ba4126822511ad1e760348fd10c3e3e9c0338f8f03f222c433e881710321e743f083cb0ae20dbc2908519112e4b1444e4f5580ce01a47c78fd10c3e3e9c0fc8f55116219f440891f910460ad41544f4d88c20ed41dd83c10dea3d347aed05b1f053d360338f9303ee18e4716d10311611bd607080cf091e184471680671f1a3f3c2d08261088e100437a92391f911bd60338f8d0c3e3e940fc80f71f9e098420080df004e106c773808b1eba08547ce821b249e1bd440e4e2d8802187c20b84251c5a3d327aec0dd004a085c0ad8f5d1dc205947b24f5d80b603dc0fc825324220a0c3a586f1103a3d5e0b88ed69e9b019c02d8f871e9a3e4476e80f71f2e10fc01d8f57042e05c43924f5781be009c10a85da9c5b016c7168f5d1f5e3f7477980f703f2094c09d8171012210fc01d921c9c5b019402d844725da38b47ab8fa91dd604ec0b881f9011600ec039928d13f54bb621f835904c216843d2523986b21e92881c67d220620623efc8b10fbe225a836c06900ce431430f906ca427009400d812aa29b49440974ed582763d6a758c6570d4539762c385c28daf0fe42eb44618dae0f141e48461076a18e472e4e6d856e097c9304e5d80d200a400d914507224fc441fc66f0b991b5e2b7846100ca01a475f44658dae0e92230c46508c611841de83bf107e1b1c30786b91cba39b4758806700ca3a32758c4a309e2019475885091da645347624eb181be037403480651daa135c2d086730cde0cb47588904a29b0d649e2932907d53a3e18191fc9cdb119423083bd077e20fc34986c70d72183c72e90f301ba037c03380651cb63a3496c8e6b0ce6484c1968eae9cbb038406e806700ca016c2b18e8f1cba3b5413085a11cd239b40468177131120fe1db83bf077a019441f8eb6a213009400d8122a1fb0d641f5507582ee48e2734c0dd1cd120fe014801b076a0e441df83bd08c2119403290751d4a20fc876c66b27e120fe03380651d1a396c32980e101be0374012801b25b2158c33992e50a5e1a740918139107e3abc19b832c907f016c15b825f107e498286fd27d102142ee0df92a6a1271d5433e4e339c4a059471950738382178c2cd4f6f802e001c7b748cb8bc6232a838c1291d8301948e7467f8dc61e3c1ce46398c723b0433f907110b119fe83991f31d8219fc2e4907121265032838d0df20e219fc85d50df8c724f6a839cec120e218e433f907327f642ee00d8027283607dc0e69426a0e7442442350719d8219fc3328065004a006c9f893768c733b0433f86390cca01a4033801b004e42ec1df907121c241cc42350bb876a01a4032802900363afc1db94131d6d41d603480651da20efc8aa507180d20efc09d90229d8319fc31c93ab0cca4fc497682e11d82225c45393db00d20194014801b076a0dd41c88eb7077e4512760c06900ce006c0138ec120e20efc870907383ee0734853507180ce019400d80271d1a073473f85c521d93b06033801b004e073483890790b9626860df89748cff4d6c33f86c3285a19948f99403283a4e3233fc67f0cce3b042e589a09d830194170814a8cff172c33f487f853243f233fc87f0c72037c06e806900ca006c01381cd20e60ef41e48ea11d8239e433f868125b207d474c8613064a476a839c8e703b63c2e2e2897a90ff18e443f85cb0ade25c24ccc3531e1525560df895491df41d40fd90ba90ff01a40338065077a0f24743463980d2019c032934127561994a0082e110fe4d6c8a69073270a18e474590df0782172c9f8896c8c73199496c86b70b8a124430891db05fe4fc42ab88ef135a269c4cc86610b060a643438638a70b199403484d2a0e7199403484d30cca4b649ad914d0b8a4e1447c907313a94e1633292d926b6172c2e2914d09b2239c4bd90738aae124400d8027039a172c25680670052006c1c8938509b2273c0df837520e54e16330897512de0a640df85830d0e4e14154535b8cca228c9ad93db8b9622429adc4d927e2225a8a6d071229a17149ed84d927e226b28a6c59d03b64f6c26c93f111dd41c62e285cb20e143b60df88ff03b6279243fd34128020b8409c93ab26b6172c43f502b83ea07dc74e48f79cea0aa243fc06700ca006c01381cd10fe3a3487590790c3e184401e88f7217e43b40fd80f704ae50a4039487f8036009c33281cd0b8a019443f902b03ee50ba815c0651cfe42c40fc942090ff01a443f88ad03be40ac308943b0c3e4534a1a9114a87701a40328ed30b423afaa1ac01b004e073403480f7229a429c47b92f528534bc4141514d912200a400d83bb0b424534a09d3f1072140ae06e80692056454415b85a1227e4dac8ad49a1a8524fc44d05401a8265002a14c86b10b24fc426c885ea80350a4a0e9400a5b3038406e806925b2158aa14c84700ca50a4a17cecb00ce0194746801b004e187c74e81cd03ea39faa14c8470036009ca0681f703f250840e690b0a843006c013861f039a4232a09d35b0cca019400d8027039a504ca10942728523b2c88481f50c3e3a72a14c1f72211509e0328ffb027639faa10d41d0b962682a0ec66527e1504e00d80252836504c9fc541b80ce0194746813b20054d6e332934100ce009400d82e326b6500c7ca9413a7e204a2a06c84700ce006c01381cd10de06fc83c5403804a006c9f8812927f2) (ReplayFast.packedGroup 6 0x7b28a9c3c3081a010c079843906a63fa43c892730f161ebc1bd84dd08cd453e1a9843902f21bcc8a5d2730739451e02683df010144862f08592917b19642c188bd0cf121ae435806909b621cc26a853b0c713d8e2d08f62a20714dc26244b18a36124c25850eda3ee1a8a7d7c19f1f5d407e0b8901ea1371ae4357508385624d2a836d1a907493c8604580911e41418e47c8638a04701a426a80e101ba4b948768562a03f03ec91b50118d721a72802c7a307d93fde0bf928a871b123c81a838c9fcb05f47cb4fdd86063b4a7e9c42721593db60fb90869ebb01a400d8027039a374a79fc01b27293aae06e802502b53a8615b882289af19bc26b4e9f844a028a1a1c343213511ae38087b508d53a460cf81e09c571d741574e299c523a841e391209c530f041dc8e9e80b7016c47cc53b27551bd68fd82aa8ae703dc0fc825307971f8c91b86e3000a01ca02dc3b50dea23e471486c500b60efc1dd83c10ae64cec1e549338b423f9a2b9ce2b229615cc8a443cb91f21b142bf88f91c52016c1e583c10776037c06e80671266449c80f90db1d5603d409d8171104607e41299317056244cc19b83249cab068c0e849339eda3f723cdc5e30382108e15783cd9cea166a1e5c3b507760f041e686c5215a0f2a1e6cf5d1c210f2e1e083bf1c3a1a7202dc6f511f238a436283b500d2016c1e583c7079239548a143cb80d20ed48a883c51caa451215ac259249d016e71480691266408c47c86f5084604ec07a806721c20f3415a9145007e016c03981f90c3e3aea02dc069204605c409d80f500ce438407080df01ba033c02d80290dc61ba438f819b0662187c88a825310460ccc1589139065a4dac2a38e9122ae418c8028165229e3cfc20d83fe856b01a449990231c52019c870845f06de0f2c3cd91f90c3e0ad488a493380ca24cc0a5901120da211a7a0c1f71e8124ce71483c711f21bd421185731fa63f944998ff6a03719cc9e84ff781be037403480672036435441182b705620c948974fe580d2019c499901b21aa382c41182b7215a0cdc8974fd38c3e01a44998eba88471b141da806922aa0f1c1e4914722a6108c2bd4e2991f21bd41da806900ca38a47f28ebf1d7a0f0c7e98eb29fcb01941da8fe51d960edc7e98eb69fcb01941da83bd07723ad47e9c6c51ca93b4e9da83289cab15fc715c029003612f429a838c9c5323e437a93ab1eda3b4c1da806900ca39547ea8fd31c560ee47144e559da60ed4034806700ca00a400d8e551d0e0ee41c78e849cab3b4c1da802900360e3c72a4eb9844a484272ac06900ca184472a8fe51d66168475c4e5580d2019430f86111caa3a5c1dc8e989cab022c034806500b6094c07d8fe51d66395475c813d02e2111c91b8997002a0e927f2c3b901ba01a40328025003605940958e670a0e04b2769c06900ce019402d8ebf1cb63a340b88fd31c5e022c0778fdd1d6e0d4c30f86111d3a50ec7698253088e11927eec3b51fab00a400d838e9fa7033c00d80ac9f9f4a440f14faf83ea3fda7d4c49b02593e9e09e817103353db624088f89ebb00a400d86530721108e014801b084612f41c64f55a10646d247cc6f511f2484a734c5371d8d277e31582aa91f30f3431c89d921da4fc44ef8673065223e472cc8110f3b47e48f146f58dea01a40328e410f3a3f441e48fd29c93085c19882fc8f3b019403486f51c823f541da879d1fa60f1c7e380690052006c81a8545071a39a421289099eda0594774479d879a1bd403280691c82019c7c7861f1cb23e9a37ac79d07760f341da89090dea392272cc1f9114539261df8f5d00ce3e4c0fb88a292130ed43ce83bb07820efc7f290350a8a3f7c014801b1f9a0e342128e690f3f3bbc0b28f728f3b0194724879d0c72391c1de83b91c8a1e7c71f479d879a0194724890900ca1e741de83b91c8a38fc3cf886b09d627623cfc065076a00a400d8545206a0e342128e691c651e760328e46879b01942b2879d0f3e0f3472349978f2a49cc8d39275001a4a2a1e6c56507991e7e2b2863901c2037403484e509b226c426a90ed0ac64b941e6c79d0c720f343cf84e509b23d544d889f127e219cc48388b1055e076c3efc7590e6607fa3cfc3cd0f3a019482d8e7e88c3192432184d2879b009400d81230f3a265c30f84610c720f343cf84e509b226c23cfc06700ca3a3474e81f50fbd0f36032814b076a0384067848f08c218e429b8e591d8e0dbc76884e50cfa0f343cf88189da3065c4ae4e59876a0384067848f0a6e186c329869d0c22037c06e802705f60cdc93382151cb212fc32485d89cb30ed407080cf091e18e406e8065082e12ec7f785cd1eaa23f42b18ed0932f118431c80df01ba019c0328e8b1cb23b2c27284d9136243b49f88673132e241a7d2c50902c538b617d90fe8f3b118471683c122061e7215ac823056a0aaa7cec5830b253e5e12f93168f3b38b41e0879d08c218e403380271f3e22c47c8cf9103ee07ec875861f217d3e4683c90b103f2187c8464e2d8c7238b427284d9136243b49f889f70ce6241c8f1875322ce200418589349c5b118431c806900ce4544870861f222a07e47164f5589ca13644d88f4d8cde4fc246bd1f9055d1e7623083b50c72038406780691e9a3f44247879d09ca13644d8889d8a6e4a223cec0691fa2187c7d38f550372))) (q (ReplayFast.packedGroup 6 0x566e27c95998a761acaacbc53b28ad56568e18676ab27124c3ff50aba1561d7415486310c5640e29fbc49327ed563eac79106ab23136c26f84e314bd563e26e84e119b1563669184e51991562e60084d917a95616ac28c88ab1309f419a55879a6a124c690558589ca31aaac1cbe909be2f3a883ca8b14ca136453c485980b6216280ad01521963a948838ea1223d560632b865b0cb230328a0c56b0ade4502855c81b215555fe32b90faaafb06ec154557b83724a0aabcd49f0e8555de0dd950ea6b719a49ad55198d6e546245cc8b90c4a18c487d5575aa4a0ca247bc62b11ed55cea4b867caa2f07042f19516aae3178cab855418bc65502553c1c1037e2a9aab8c1c1260d162e338858b0c9d55be0e081bf155955b6292851f1a6955ae2318570aad355a463e851d192555a628c852318f5559e0e08aa4aacb472c15651cd853247340b555638a5e127425f92e52ac30d7caafc057071d5576402862b20f9556e32b86591a1d55660dd8b1eaaaf3bdc15755558a56149468155538a4a14ac67f55518a4a14ac682554f8a5e127402c80550989553668e8b7b28922c2aaa5c1c12a69552628f85251a251b6e36d867890ff0c1c43f55478bc61fe2aa2c8c90fd9550e0e081bf153955060e091a0aa7f07ac2e1553d80b20e42a9dc379258d54e626d8ccaaa6f178c715550b8a52542aa84c5292a11546e29a951aaa6b06ec5865533890e15e2a98d045097154be0df8aaeaa5b008495f552b8eb21fac99b55298532198436a552785fe47d2a92c81123f20aa431a9172aa4706fc55155219cea0aba86fd0df22c5547e342868eaa3b049c6ca551b890215daa8cc6630d5d545e2c18ef72a1d545633092bcaa27117c2f38622aa230704a87c299055154360e086851c5738ac347550ba9e62e52a84d4f31a9144861bc9120aa0f042c14a5505900a1fa48905307a60e1a3aa81c63f0a1d540602d88e6a9ff14a4292852b19d553f602880aca9f714ac67854f9837e2b9aa7bc7ed0fde1d743df94f1055953d613d8244a9e7136ca3252b189464ac2a78c637096d53be32c8678a9db19649ee44318862534aa75c14f21e553a622584570c45539e0df9336a7b31a1432b93d8a9cb1d6c3ae87bf0d1e18bc25b54e38bc222f2977d2ef097151962189464a9c3467c2ca50df8532437aa6fc2770c455376337864ea9b746d41558299175d53660cb818f150d535e79485cca9ab187412654d3a92e19daa68c4e509d22982a67c0e50659533631491eaa99719ac32754c985f64cd2a36c6b728d9531e02d8980a98b016c4be493f80b624faa61c153209153060848082a97f00cc0118128a97b1944360869ca977129401b54b985de3732a5bc65f060e1a92a5ad0f10c4552ce35e86aea96319bc2e154afa3ca3e02a56c303065247447c054ab8cd2170aa40d481106952a68f191e70d49519633b881123f21ee4a3254a78c6e12caa52d0df0cf951e6342947893bf1fe440288112396277c33c54a38f7e12daa50d2ef096d527e8e582aea93b1d4c154549b865252660df949791ae2042a4ac49302a9524e8f684b6a92314f4769548fa3961f32986c6512619523601181cca66b194499a548b80aa0932a44d04923ca4a9aa43c7691f014ed69da8676a90b0c0c62f548385321bd48b1548190260ca2a3fc28f267551f6402947ba396478aa3cc7f92585498602f9260a8ef0c0c406547589b2136c66f547383222942a38cfb90ada3ef2a37c4b920620aba4b6c05b12d951b633186b2a8d7044c0955469834e0732a33c30b240551968f684b2a8c71a1432b9038a8c30b9c70247a588861e920ebc52b03ad4cfe32f933ea4071a2490153d181f24f4281ec0f9207927ee04589faa77b03fc14350218bca40829cec43b277949ee0c3939c9e6b05fc79a4e9f81f249ea020c0411d3d278e28d89e2840f14c410348638ca6218a9e1c447278544b628c912c8413096c104526d81fa49b297ec0fb25f9488e21f9222a88706bca2152db80b24b6a1f5c43707d5493e0c2924ea8bf06147d25023a06a408a9f5c6c727d551761838800a6d7061c9b5545b820a02b2416c10710592076076881ca8971af4a2551f78b5a47daa2cc6c127dd515e35c8888931f011c4c7527f85c64f82283c1850a0d476e027927ea2eb1adc8ed508984da45d24c1c5c713051b2e2d086ca9d37023404790489cf73a6c73d81f921113a6e0fa81f71d3547368e682aaa8ab1a1434389caa8a71a244055451838208b2a27c1a503d551362a28576a8970c6c71e5449837a178c99b544784ce07c2a22c031003e0732990d321000600447615443858e07baa20c1a503dd50fe008839ca877193416b5435a45601d27b7c10501611cde10c87368d973dbc365542f88ba061c3568562936b068c4da542d8cd6509e2518557099950862ab90f2a8270154095540d8a3e29caa01c67305ad50061bc837515d54fee69583791a194f461e4856f08d94e569178134a71b067c12f81e09d47040475152db84624b6a9c2c49d0a1d4dde0c2926681e703cc21e8724a6b7193c1b093418b1600da876c65721d94cee363862287d70d5420183eaa5db16bc7804f6d82120f84040450b8236142c0b148ef91de07e47b64efb86563bec192524f88aa14242b152398b1a0fdc2eb51fb8046048a8fbc6430c7a192436e915784ce) (q (ReplayFast.packedGroup 6 0x258e29187f891cb033c339866b132223944b193b5061624324c8c197114525d6223819f069925a61f285d690df538c437490585360bd247fc2a1057923ae94780749183053c40440cf9f16033c3328673120e0a64451866b13ee1a14a628f291326148c4f385e12339033e7c5866b0cde19cc451805b019e27d4482897b0d0a3ca44c8852313ca1784a3e40cf8c8a3e2c47f80cf01c314dc25f40cf9f1619ac02d88eb1302228c31d80e1019e123c4b4852312ea230417d86c728fe1a742f3852f2bce14f44b749758bca51e247fc8eb0c763f541b7805b0a6e25d445e85e31c5a2302475c66b0ce6038406e8f292756158c98d836f29da23aa37ac6f529dd23ae47594e311fd3e2e4518f8b1f7e4eac29d866b0ce6509c426885f10ee136c9da830b10a1509e03280250036484e09581449f7f228c7c58065004a006c09c84e902523b527c5d2130cca19cc335866f13e2241c4fb80df01ba01a40338935065e46d418587531f163efc8b385a127714e661758ec093b319ac034942693ab14a425c49718d120a6c36a4925a73201da451c8a3124a276402d85cb12e1273e1508301057924964e7969513aa196433c881123f242ec492569580b6171c4b8569385b6193426956638b7e5832396c19f0e5a4e3281ec43920794ef612b93bcaa9314a4aa4404181e20102b2cc52d2cc556de3429658a63714bc98d52a18cce1b04adb4e6d80c239b292ec05f24b9415e36490569ec70234950499780be265a1a6c5a1069a3d8ab48c3c5007e01d2b47c72b0dd201cc00381e29d8704ec81e83bf234e209400a80051d855a360469074ad17147440256898a66253ab43c04901011836334860d0d6143a62ff90e8ad0b154477a5683863e0c7407456818a7a2002b3fc04d010942262ec90890b8559f6735903b20be410c7f881f71f2d59ee04a80990a2559e62699677ac561342b3ac2cb0c9d59ce8c996718c9a4882b37c6450c8e0472b36c67309a559ae325864305a9562e24984b694530c0c5145583ab06562a250c49d0942058ab14d629195d59a6a569624accf08c431155a18ce65682b32c53b0af5598e2a290f2acc3020c0a2565f8536594aa0bc1bb282d597610c8334acb715142bd56598d0e1a2462956578bea1762b2ac2191f01590e04c9642aca70c0c17a5651819a036414a564fac2a210e2518842ac9b4d8c288564581ce5912b25c26504d61762b24c2650429591e176911eab570344ad5523b81c648ea9d2d61d2749591606a8294ac870d7c01b564187fe115426a5625ac4a30a426f8c40ac4b136cb12563f8a763b4a76aced51c8d58f658581db1a3d58ee945800d0fc558e6147824cac6f0dac1ff5583ab061394afb55fda3d62004afe56358ed6201c27982f4ac674b649d55631a8064884b17c27303d958b61999050ac5711641d952938cbe4a4ab14cc670602303aa0bd4172b114066869910b1d5e208c80c56118222407a16cd50f05b24a4aafbcbcb179e136c5ea54118cae50448f855ad8ce2585432752f7abee56b2840c30317492ba65628ad906022ba2559d61125ee2aca74ace951ce642048375627837607f2b12c4e51849588e0dd92a6ac43323c1818c46ac3f061c26a561d81a60344195561b8bba17ec10a561996c6136c5af5617ab0240e2b0ac2a32c2957a603380df2bd1581e5b48b9309b22e0274ad6071d2958561528036ac27113c2475611860e0c2c563560f80b62242b06c27503d9582eb058a5b09d23302b05c4e309b6297ab04c6a30d5219746318303195515ce0308572ab5b307c1858bc4ab1f15bc88e5107ab1e441cad68d2085ef0c0c8f592cb05ed581e0fd81f51d01580633984a7054a193aaffc53b2bcd5636b0095ff2b1958169538c48ab17562c5f7560389b62ea2ac2d58518ea323c26c8ca0ab0b561426f84db18dd58066738d2f09b2353aaffc4df09b6336aafec65d181557d6a5b95f50d4957ee1808a469d2b42e48408e9486c30a9c1b0532180c64c82afccc1506162eeaafbc3072beb0c0c5d955f3993214f465048358ec620d2af8c115022e193aa57d2a7060652baaf7c29b05322eb2af6cf03065156eeadd94b6abd72c8c0ed8d4aabd3037419582d2abcf520475855e5950a13846694029803600a4032806907260f8aaabc1c12aad578e249851b0d6957861e682a8aaeb0704aba55df9506147453855dd81a6034419655db83822e72aecc53b28b9575e134832caa471534a2b546d8382548a721c6bb1c851ad6a368820845f1d1c11744838aa21ad2238c48308e203a2370c53b0dc15756363834a91ef23dc2ca53418cde193c2c4c5892681574e1c084c4aba318dc27c55cf8bc6573a9dac6572769573e0e08e2aab9b01649c755cb87ca13daae4c13905d908ae13d822aab8f1f24ac955c58d721ac2ae1c55f0d5d38f635c8e3cab8340c425b552f838254baab3c1bf2acd529e26e8805233a1eeca5355bf8df21e8c1f555bda8ba56ee8f3950eaabb557435355b9838255e411655b785c21a0a3a3c7470fdd0e9e0ed85a486db0e9c1b655b583762bcaad9c2e527dd56c626884d308b2158aad7c29913c556b62738cc6ab57039424755a98cd21ac2ad3c5e705fe45d2ad2c4a52995568e25283a906d95686252864ea8db1f2427c50458a760bfca3649e3a08a278aacfc45f0a7615c2acec4e328c9) (ReplayFast.packedGroup 6 0x1fc19257778132025c2ee5775a4e60e7a3efc7df05595dcea4b8328aee300d401982a6aedf14942948c40aabb00cc2548fef2aba1432bb6c52519115dae3468a1eaed3147c2948c3eaecf147c2928c4aaecb149428f8c92aec7092c08180acaec3155c9be575fa7ae47dc2ec575d8a4a1fe26f9c6531be24dc46f9575b8d2e1a442bf52d5a5aa2072bacc53b2355411e0168097003a024c823807eaeaf0f6426957558fce49f693e86350b2d5d4e1d584d2aea3178447b574f81f203dc6fb574d9b72187c6d8574b9bae187c6e5574986062b32ba3c65b2502543a87bc05921ee0e42aaccaa72ab22e3ab9dc1bf1019552eaa586532e762a8aaa5c6532a955d1602581cd034e072434c898f26ba0922ba1c78f0f855d0631d863f09a55cfe269973d8d320f64416898f04915cee0df8b7ca58f178c9635739830e4e8ab9bc3c70792383ab9ac25303c55cce3c78788ae6310947e0572f8b0650aab96c0f92d215cae200809eae53153c2bd57278abe3bd2b92c48d0afd5c8e32886532c0e0704b90cd2728ea351ab8ec4df2e395c7e66a947519855c762728d1cae37013498e521f81fe487ab8cc67105b55c5e2c385d8ae2b06fcaf657138a6e4cd21d3c661074d589e95c9626ae23161c30185d8ae1f044ca2f54f58602457c19a820329e95c36294919ca2f71a248bd473585361cd2b85cfef2e134ddc28652c7838223da880d2c722010b3e32785c30dba0b3ab75ce7d078242929cbc021272d0b3e13982cf03d529aeb75928890db2a1c50585c5151621b450fc1bf11ed21b6543886d1146178c2f08a1f14d6161c30196e52b321ae4a2b88fd07e6061c9d190f123b95c1e33585610d655026185865b11fe5024194570588ba11547925703894658da47fc1db11fd0a7614e82aaae0306947cf4fed9cca07ec7f655758cae178caba56ff86360d12b7ec49b2cd95bee329852f0d395be6a8c900b22e95bde29e8eb0adeb14b40b156f38d360922b78cb4b037e2a6ab77c49b23255bb681a85332dd7015c25f56e986160a8417956578b0e595a8dbc22501e246dab73c74d050508fe240823eadcb17d479241e584be0792b71ccad183a0c2c5e146cb888e1b2ab70c17301fa1c024e7c66103b6273a947c5290ff13d867b08edc9ed705947b54f6182ca3d82903c1bf03762cf2455c8ab01d1399601e8e64a01f00f403a474f8e3e1d3a729ce530282481a728ce51028204ec8074e51adc23942726ce4d02824a3ab70c13d1d39393673f813d1c995b760fc968eada707c40f682cd0db95b060188122ad7f57c409152c980ae048a835d3cb0429413622a85091cc13fae22a8e609c9706b49a941cf839e40d2475c541021e13c40b141cf8ca614cc36496db11d65b4c0e7857b09760cc42b28feb066e392a81bd3cb238d392e9bb844f00ae059404d814b0246045472596c09fdb4bc413f4e4b8066399c1da8fed0b66392a7f6c10f01de05c49648fa69fd714cc32990ad2db5399eb6e8e6b02763fc20e7d6db039e187c1a241cf8d9214cc0e7857a9cc716b432741cfa06a4ddc2b296d302ca23acb6d86530a661b24731834b05f63fac02b83b501de0cc41c7803500660d441af835d039e048c09c82e31c9605c40cd871d24e64a3473385cd0c22167483583a49fd71204b6d4e679cce40dc826803b1ccb07ec0394e4b9c963fc41e08fec9cc70d0431048eb8a661b2481a857b2da60cc42b293771cc60594b6e88ea9cc71b2429980ef02ca40d42bd865326ee1a741988565095a398cb6f86e90e3e1f1c0cd817302e2399427696be9ccb0cdc7f54e638d9214cc07796d302ca40d42bd865326ee1a741988565095a39ac731817303361c743e284ec9cc7399419b8e62adbf00ec03a56dd828204f472548eb81de39ac7f8803b02e204ec475819aadb71b24b6cc5330afd5b5600f96d4adaf0a8417a555d830a056a9dec6852ab9487e12b921f277904c60d0821902615b56019838e86c300d40198360a66305c4998812eada71b2429991830afd41ae21f844720d55b46360857ead9f06b413681eaad9b012409456cb9a8a349426d8d50ad930f5c04140178022005c0e856c789361342546ca8d1946064452b4a8d832e063c546477f877a1dfa160c05f00c20b02b62c3f91fdd5b0e13a81f0ad833cccb5fc1651f764ddc82c55258a5e508247bd5250c4e23daa92d5250cf15af62949464ad7703dca148076ad7310dc23441cf80b2073a9f6d3ed23d55ade33586af0aae5ad622a83fead67193432384d0ad6331541858bfc8bf353a42fc85d6ad5f0c641a256ad8bce51fab55c4a709a55aa62959478ad4f0bec14795d4ad4b4a1c17a56a3a3aa13e216cc65f05b14dfe9bf82088da70d5402286d2a5ff017497f56a18dba07bab4fc5b71e895a7621c8fe8ad37025c13680e8ad3310fc1ac839c836b08540da85d6ad2f05fc09b5695820a112c20d80ad00460ffaaccc5f70bb14e162979384a51f04ec7fd502385fe56627eac0f700ed3efe37480749f1748cc17a4ed18a4253ca4f3c79d1065239614d957e819f199406788a311ca279c27484db004a006c3398ed10246408c42f4ed180ca27de173814a93cf033c483ced1114523e68f391b491cb033c47289e711f218e406f80dd0ce619ac48389f7065a0c1c173911e93cf19944ae499186022412472c8f911c9))))) (q (q (q (ReplayFast.packedGroup 6 0x8d620684031dd505e607c8f151b8103ceb3181b10bb9027e0bc809f0ca60a3c07982b12f6624cc11a4d5b8ab2462211ac28f0ca203cc15882e71b3903ce04f828f01e608d46ad86532d9a5e926adc0f3046a027c329814712670124095423582f20a3c0a597a881e703cc04f863b0d32194431f828f05de08d40a289332f5a16dc26949338ca6491a11ac61f222e03cc147865105ce36440b882c91b3e0bbc09c8067013e18ec31f829109a2134c09a84590e0a36f492f81851b2605946bd8235008e24cc6cc819d26fd03ce0bc80f31aca378488b8d9681e703ccba04721887215bc1de846c81e71c840bc863b0c821944329828f1ace0bbc173813905b603cc6af8d5b011603bc6ae94051b0e35d43098d7904c236126c3c0690c7e402c8c940f38e42359c88b861f01e535fe01183b281e736a46c88061042e05c46bd8613105620b46d68da10072098420680f29acf05e434b863b0c820a4414782d72f66361c6ce80490106381493c83d707a6380c2198dfd0ade10345ee493380d2024c34b8047131e0f4c01b836508563a8a390c721046a05e431d8641051e0b5c6bf97b28e4324cc11a86130e42187c0bc8651051e0bbc6b38d7f9afe5d026b3c1391abe359c6ba808f01fa361621e92609aff011cb9e49338c2608d40bc863b0c7e35e4023973e8e4309641308dec872710f47fc4179a84a374c01e828f0e42361407c8d8900ea1b8c92881791b0e194417382b11b1635fa0bccd8501f21c846e9803d1b1201d437286f1042e4fcc0bc8401080a0e4c1478d890e42085c6c280f91ba600f403a86e50de205e43719251013e194432982e7056224cc09580571b6a362e0b881349267362439082171b0a03e49f984050802374c01e80750dca1bc40bc86e324861a640dc824b0ca636846d3838b0ba636b41e885c71b4a5eb46cb81f712650e4e3298dfd1c020d7c1c980571b39362614786512f4d3616328828f1b0a04e417797b89b0b1c8434c8dd30372092c04f8653042e36140958057297203b49f996df0dc636249dd861f02ca37126c4c0ed0116017430f8e091c3205cc0b28dc50ba6517c7108e1f04c611243f14d858c3e36a2390cdd30ca2085c1da861f0c2617342ce8d851b1638843908de70b6e38541e08e1c8e4303b41da803d0ca607dc0cf8fe70e4e490c37887210dc620740e292f508020dcc09c838b024e36826c2c651076a17343098dd3051e03e41e483bf1b0a36246c7813905de38126c7c6510b9a4bd46f485b71c2d36261e483c5076a194c10b86e50de22074200838b1c2136162ce92fb1b1e362409c85b71b0a07dc97a92291fcd5ebe07693f29c33383c2048e18ae9b595c2e654b98c3e362a97dc65105de361a6e9cdd304624bea6e9d74d284a36046e980ed051e3d7409c821727e610043298405081a37546e8835f0726015c6ca4f5d8ca252e26e9d4251b0203b404586990496017434b86510ca60a4413d8217076a173430f86132e9637741e283bf087a37446e98f5d071616dc200842f1b92207422982610dde4c9c0b687e2af470d542018dc1200b40143d6574d84f65d2ab95cdd70792376ab5cc0570255509611a92fb8c7a184c2ec5247809e04aa6e0c4032d7136f634c829121e24c9c0499424813f1944147827b288a5ebcbda81132f760bbc17381390562027c6ed8daf1b7e491c38691a70f6a1ba4ba580f50ca60f242b797a32e5611ba04fd7af01ea194c6de809f003e00cc1c8847d0ca20a3cbdd82ef076a100417382b102725ebc08792fb201e1b8c37692510f6a04cc6dc856f08dd36f6bd7828f0ca25eec17382b12f6a0bbc09c811301ea4bec6de8dc11b6a491c8d386e90c3e5cdc8074dbd851e1944bdd82e705620bbc09c97af021e4bec1e3900f0dc61bb492887b5026609ec309974d1b7a10f49e852fb851e1944bdd82e705620bbc09c97b502265ebc6e397b71b764bec80757bbaf6a5ebc03586530296049abdcc61f1c055edebd78033003e194c1da83910c3e38441e28e1ca8c31944a3057b5af5e01ac14781452f4b1944bd24ff981f23fe2bd7c01f2f5e20b4ba057b1837e2c8abd7d7af0c3e35d2bd7c28f0522007cbd797b31abe0ac4a228d630272043c01986510ca65ec41da83910b9a184c0b8812f1ade16746bc870b076e48946b885b71aca09840cf81e6af630a3cbd982b10522007cbd78139021e35740898d5f1ac205dc097870d0f6a5ec2bd9c65105ce35aabd8d7b101fa11bc2b78d76af6300cc00f865308020e4c6b7840d015a356abd7d2412f515eb69eb93d504955eae1779220af5319441778d6aaf4f194c09c81272f4b0bbc6ce57a381f2403cb488dd0af4309742f8579da46e265c515c015073914060c2850102bd28a65148a2aaf375e74bcd511b8926446c27b579f86060c1c5d6579d8322063c570579b94165e660cb8a00af2f158c10f80e8af2b1944b6957938232056ab43c1092d0d42061839080af232fc4624830119215e3eaa18ae2af1b1a143448c30af1746d46144b5d8bc22d72bc4c04d01055e1e0838086af0b107427f8feaaf07008401a8390a9e353c48ce57818a5214ac677577f82a651daa6ec49b29b95df634386891241593614d89e2843f036c06b8099012a593210dc21f04363de27f9d1d509f93d7e7f98f5eaef749ccb4c52b9a5724a9abbcc0d901ae) (q (ReplayFast.packedGroup 6 0x16742d88ef3088e26649c98ee6afa349c476c57cf9cca3b6abe6d6cf011e3b7abe5c6191dc15f2615881eaaf8f16dc7744fa784ba3bcc1288ee10b623e9a20ec41d1dbd5f1612a82631dc23bcc0858451263d4c162ce9304af875b3c76f57c18e421ed438657bf886e0d541f657bd88721ebc9398fe8a0db09cc08481712306020c773802106a607b42ce906d02694db63098ee0a6d73bcc21e80ff0b3a093c76b805f02fa476476e826d1dbe4f24914c7d90bdd47660be805f056e468c93a925b2522004c0f351a3801a003c8d1511784e64b3c76e50e784a208641414fa7820e38940858eed01d6034c8738edd1f4e445c0f65181a4564ba27d3c0eb020e38940858eed21ce3b7406991811dd23e9c0f65181820e38940858eed01d63b0a7d3c0eb020e38940858eed21ce3b7401a813b02e2017406a8d7b07660ed46d38eef201e3bc42b786e30dd24a3492887d30e3e5b8c09a85431f4e3b94158869f0662577288bcd7b087210ec7748da71de1439e047813b02e209640fb8f41249a3e5c158843b087a3b8c7728ef11de60cec9b546d184a208648738fec87bb10ec368438d87aa3bb21a8c0690a0e061c6bd83511dd6142426581630baa47621a8c3510a0e11640c393a31af63bbc075805f086e02449a3871f012e04f42b7819b06624eec9a5801f0066161cad64351ac5600cc9dd434d84c204241a683511dd211341ee838d0b3a1c9e914918087bb0194393872b24be469c09a928b056e04449cd8ee5012a4d3c0c193a31db603a476f8269222e3b821c6cfe7269e3b6a1a8c34d021209842d0844707ba4f148a483a51dd63b9c1a8844b082e01341c643dd8f2a1e5c8d392252516078e00981e2869b0ed41eb83dd1dd23b9c1a9844722920d343ca801326d95eee1f097b982124d3c76d97b783ea5ed630f8ee0af43012c76d81f51dc2041c030804d1dce008c9768ef304c25e84bd3c61f1dd95e8676b8171010e04e477780fd2f420f0c2b7843d1dd6114c98a866f2d1a3b64b1d8467080226e4b8184d0ac771ebc3d592632c755e8621b809101fa0f6439d80831dce4ec401192ed1de65dec76e806104c23bbc76b856f078605c48c5577b87b216dc9b983b2ae93007404c80cd1dd6020c1f08eed07b25b84774573f80ca041c074573d82e609543f1570782b63b62b71c08f04b649d2b70d37501fa5decb66c7af0e423bbab31c6131de5392e127825104a6095c76f8edd1c963bcab30c45d08ae3bc4775809102ea49d493993752d3158a677081fb01fe095c9eb82832c17086476f560386763b8aafdc43d1de54d0e9a180d507b200d42db83b2ab2303e403b552d81fe11b29bac3bd1ddd48d610c92348ff74b3c76e80ff0ff649cc3ec844700c61be42ce93d7278e3b7c13993c90e973b9439fc17d1dad1be61df8309888e0e8a142c251011e4dd410c873f24be1df43a586f92f420c24142498daa5a020a2e1d44f1db5142e12e898c8177174c7798ef10892099414a8231046602ec76d8edd033e142c13086451af617bc3fd92911fce079c0fb82b11c4a3b8c30e806505ca0b9c34e86af264e172cb308503064e062400f81608a173b7477982610c921914072843508a6115477485c31de23bd42d0832b0bde3b943fd86a12522303415881e681774f5c30f8eed0b6e02ea20ed6cf06d70b2477140bb84ca4f5c2fa8ef3087a167414a823306d635ec774861d0d3a140c28580e507fe100420e8ee706a60edc1cf879724e61f643d785ef017611a2285d3d70c8a3ba403185f51de610f42ce80672b22142c7728ed904c602342f7877d2dc1564699391132e0a3bd272ac08f1ca9562615894b99dbe52169a58ed8a8e307d40fc8edb1c4a4b3c9348eeca59f168422380ff1dde1c841de92cf0f5d509607f826103f250161df86ca83a3094c03081d1242206740d18217238e3b7a9f9c7d90f654dfe08681730dee3b9298bced7275e4c5a9a6c1fb1db54bee1998ee4a59f49cc1d1526787823bba914c023102945262d08353088e0e9288bc1a104324b3c883d23312093f5e1e892ec9f7b56249a2957c9e2b499c2604da58d7203a4874934d1de9361e6c38eb7077e45226c3c3b707763b2a52bd1072c16564427584e514e903ce07985bf08b64c541d983690bb903ce079818701a2035c03383a914ae0b4416496c71e2a192425184a70bba462423e8da5006e06947eb9117248204a48e78f7b1c763ee47de9471007a361a7ebc2c91fae445e09581469faf04947dd4f1581e6061c8c98a569c432884536c5e514d938662f18e189c3f34a4a328d549c3317845bb4e098bc22862700cca7193a136c6454dedae922c4a6ebd485194d3036b718c65060230326e9cc0919520c046304dc59b7a2f041858c1a9b7b0c1c1818bae9b5b5b8c18383031761369e26484cb0db928ce5198a2894af16fcb614a33abf6295a514ca291465369601096629b3f4bdcb144d99a5ee3664181979f060e580a6ccd5f909b6364e5df830b1831363e6488ca309b632ba6c0cdd71ba210346c04d89894613426c3c43b1ff103ce07985bf04ea07c48c984a32cc600c40b0818881e7019c06b80f306ca16fc13a81f12cc600846c381a508b64c54068855909924624b69847d0d321a5c309969f048a02ac2194d87ac2a48826c2c6b92e0d359e9d88fca846b08d47eb84091dd9) (ReplayFast.packedGroup 6 0x3b724b3ceef0212113c0f28ee900ca02049348edb12ce3b8441597491dce03a498f8353077209ac76e8ef32f7225d24b3d18324d2042422781e51dd201940408ee706a60ee46ad8eeb013203a472580fb04f63b6c76b81711afa111c779827504e23b7476f824703ea259a6bec9970739356e0f28ee91dce0ee472580fb012210fc76b81712f39259e10c8a9e83cb079401188150e77008c4168ee11c9603ec1b28eeb01220d747738eed085a08d421b8eef0ade0f0c23389670f563d5c3f141e5ac56079428ac5b71db91076040824f04ae1cea0f2c4591dae1324b15859d00ca02046bd85151dda107407e85ab0b5e16cc77982612d1a47640f28ed91dca5e8404a8119010656b472b81628e775cfc77041e5ac56167476b817103ca3b9407e8e552d1a3b7c1a88ed8883b1454776843d0839079615b939503c91456159841da5da3bca1a6d22513690ace76b81712f760d32040c2b31c4a02041da8d7d1dda0344777978907863b9a159c0811afa3bb4106c3c91ddd038eb488ee681033bbc0718edd1afa3bb4040843b1de2061c7728ed7030a4e6c1598ee9086e3bac07e856f027a083438687b508de10046ad40819afa3bb40b680811dca060c0c38ed727363bc4836928b0e1a0d9e3da926c810335f477680fd01023b5c0718edd1afa3bb40ecc0fd04be47620d7d6631dc102062ce82b31dd206bc71283d905663ba46be8eed01c63b7407280d107664c54011835d06ce3bac216808101224ec409c8ed71cda3b940c181871db2145477884f5196506be20e80e31dba097c0ef81d91dca4ebc39d81ae883b16741598ee901ca10746c5cf451dcd10769d78d7d1dda038c76e806102da00fcb48841d0dc6076c92887e3001a04bc76b43a3876e1cf2159ced71dde35f477680fd2f8204f40718edd1b160acc1d14ff7856e4e326bec0e31dba187c770825301f635f471283e101a23fdc89ec139010d3fde6be8e2507c2038c76e913d1de248ac935808d001a3b640c18ed71dca3fdc15b9342a27b3b5c0c28ed9030e3b940718edd056e44f49a1d22f268548ae222922b1dd14d0e77280e31dba35f471292691db65edc9c6526b81c63b74030816d268e469c76b80e31dba3fdc9cd81831cda3b927fbc16d251535f66be8ee503063b5c9cd8ff72483469c4124ff79afa3b940c38ef1275e3b5c0c1939b01ea3fdc9208ee924563b6404680e31dba01840b6926b268d48ae22484411de648ac775526b81c63b7412997b4a48335f477281831db202340c38ef11dae4ebc0718edd02da11142b997b49fef0ed41ed8ee7007e50d47fb522b86ca4bb26beced7275e35f27cbc6111de535f60718edd1afa07e4bda4d7d81c63b740b68f9701ee5ed239dd22b00f110769d780e31dba01840b6921d011a3b640c193171dc90e8e15b8ee4856705b40c182b31dad0e8612b8286859b03dc73241af83065f4476b40e387463b5c0d78ef301c6389416693af2f8d038e76b906d01c506761b58ee481c7067415881af1de63b5c06880e307423ba439d859d03da008401a841d01050e86071934306b716dc0f642cd9dae0e8c0b680e31c4a4ebc07a8eef277e469c374807900e60f0401e8ee91dfe3b6a0d7d36d01a2008416681af24810b367128ed7027649aa159d39b251506be0ce8d7b028e0b1c16681af0eea5dea0d7c14702723b5c0ce82b11b161c2c3bd84d51dd2067416482b1074606bc0d693d726da167439d8ef2835f061476c8ee51dbe0bc49b481970a9e2b420cec3a302da03440718d7d1af607c40f596cf289e1674010819d036206bc9a18edf1db649040418ee902720ed476b97d9030e06147728ed927360bc49458ab10e0a1c340b394dd0ab2497c3cc8acd159e08241d0849304420d6c15957d981c607ac9a184d487473b5cbed97d91c4a4ebc1d157db81a2038c0f580212fb604e492093af1c495f6e07181f10b6e038c0f885b11dd2038c0f5802101a20e8c04196cf1dbe023c0b68ef3088e09741da97daafb35f7c2ce85b10b6e3bcc774873b20db04f4777473b888e034439d8ee705625f8477683e120da3b94bec80fb2f695f86223835301fa0edcbec839f1dca1e540c18187234e4e6cb4b8ef0afbf034407181ed03e2008401a82b12482020c09c841cafa7111c779441d8e765dec1f08eef1dce3ba47768d8b23525a721d1c0e3074607c476b8ee305925f4a1d1ced70b623bcc2db8ee9088e38941d180e303d6069476d8ee3083a1714173441d9c4a3b8c0fd8ee106765f4a1d1cee91de616740b682b1026a1c343cc83a3074a01bc008801524ba098c12e841d1dc94db60719352a4d738940b681a51db600f4bef936d1dca060c76b939b01ea49aa9b6c1ad1dbe38940d297df1db600f407a80730dd61d4439b936cafbf3b6c0fd936cafbb5e9c77057c785625b3c76f825d011e038c0f581a51db600840f8816d01a25f1c0419343076a3ba422397dbaf3a03f41f08eecaf8f389492684472f8d5f4e71280f51dca05b4071805d2fa60ac4a2796cf03e23b6c76f85b70b6207ec7748ef31dc2111cb71928d201e0efcbd357d39c4a03d477280e31af65f4c76d81fb1dc2184c77982632fb23ba42db81ed27ae3b7c6d3808f1de2112493057d982da098c22397d7932e498404797d580223b7c1d2859d27ad5f4e71280f501c6069477f93c71dd2))) (q (ReplayFast.packedGroup 6 0xcb476f9519011e398c07580fd01ea03a47768e2508ee020a731c17f2b9248da2ffced7021e09941348edf1dca0adc917969688a314543a68ee104d6114476b817f033a043c91b925b02763b8c15882b71c4a17fc772474d9dae05fc0ce810f01f61d34779851507251d3607d8ed702fe038c774819d0b4251c400b4515811e024476f85d31dd5005e809801707490e360a7966f01c65aaa0e8c0e31dd23b5c08780250056020407580fd01d23bb4227844b1de23cd4775413386d607aa071ced702e23b5c0718e631dba3b8c15b8ee50266389428a838d0b3a0ac40ce808120160744770833b064907460ce80fb0a2a0e342ce81331c4a07e472a8edf1dae038c15b8ee5056207443a6808d066252123a6c0fb03a20a1c0078fcf0e99402e134826f1dc23b7c07d81f91ca9398e2db838c82670e341d681330066007c0f2808301aa46b425384d08a2b3b5c7318ee520da1452731c38d01c60ac476b82b71dba5b3cb2b45158a2a389421a838d004a02047318fbfa746595a731c3d902120794776843b1de1145673193af0a29398e1c685b70b5e3b7477981f9087a5f7228ac0bd018e0e342ce8ed7033a043c94591a72d1e14526c5cee527463b7a36cced7004a00ac0408e62871b00cc36c83b31b160e32731d00b02163b9498f82b71db9362e01986d907660ed476b845f01fa3efc7788e631c4a4ebc6c580c702ee3b641e88ee72d221bb43da8469080226e411a57cf807e03f40bc84691dd610044dc4d8b8066398c71293af01fa3b5c087928b1b16469c21e86e91de65a447eb8ee69cc700cc36c8e629f7f03f401986d907660ed476b805f033a05fc21d906d2c7649b26c5c0330db20ecc1da8ed7033a043c9d7928b246e469c0018fbe8db33b5c0ce810f086a1164229844d1de23bac776817f012203f41c9d237026741b476b40e39dae067408780e3086a1164229844d1de23bac776817f012203f492d40e3803e038c1c98eed0266530471241338db23b8407d803301c60ecc2ce819d275e04cc8d396dd0a291b661c98eed0066038c1d980250102042c9939656872700cc07183b30b3a3b5c0ce80fd07263bc477795fb1c4a362c09993af07923b8438591a70db248943748edd00ea001c0f355fb827a07926c5ceef033a04cc38591a7275e48941e486e924d65f4476e439381fa00cc07183b30b3a129c76b819d021e35ec0bf843b24b602348d18ed91dba04642dd40e39b16469c37483931c4a038c76e86d91dc20f5477693af24d703ecb48969f1dcd1b6601880810db2099cbe740e3872638946c591a70dd21c2c91283b5033a5f440718ee1017a1b621c9cd8b0e1a1ed41da83d707a63bb47738eef0ade49ac1c98ee10db241d4afd40e387aa0f449d780e31dd95f460fc9347000e07826c5ced702e2362a099ced7021e4ebc0994d8b9dae043c09b46d99dae017c0ce810f0066362c133826904ca3b747728edf02fa023c36c927501fa3bb41ea83b30b3a2674917d22f1369362e76b819d021e00cc012802b010235ec074973f01d6389409d8171025e49748d3808d00061ba476c80750232046c6c557cf8eee3bcc2df81eca6a70674087803124b64c9615881ee9cc70f641d94d8b876a16ca2e0d32525fe167401f8d8a88a30094015808101d603f407484511dd916ee2dd85c10c9d0a366bd866f1cc50676146824f006207ac14693531de6098c0ce5353851a093c0189352851b3b741298ee1010200ac12797cf04be3b9401280e904b23b7c1308ef3006235ec8e385d1051a580419257cf9dba094c770825f1dca093c04097cf2c060caabe7c2610c123bcabe3c6af0c86175abe0c3b50ad210ec3da952caf7701742b4843b01fa1f8c3d5926f24d610048c484f101955ee60d881ad0bb1401621e845f1dd608d49358355200920a60ba83dc8eef10f422384431dda3ba4775809910510c5634f8171056203ac0668ee104ea0204035813b021a3b8c1648ee52f8a0ccc18a87770b624a349e397ceaf6f05f4946805f01fa5b8c76f86e3001a1f8c12f8edd0b624f5abbac17d027650d48c0969d81fa08361068074a86b05f402f80fd00060024002803d025e3b6c386926327aa1e642ce881f1dd216fc779937f887a098c93a536d80c23b7c04786e30e961f8a9a3c1f91fa94d0e77483b51dde5ef493653059dce3ba41a9843900c602641da80fd010211543098ef3260a0194083973f263e4c9c1348edd1dbe3b942d081732eea5b8a982c45f07c50e4e3ed87991dce0e4cb4e8ee887270ed42b780fd07263bc421d817525f7119c200929fa45646221c9cee70ade0f6494f8e251de600fc0a08392a53f0ed42b780fd08be116c034827b07b216bc7a28e25021a3b9c0a096910dd21bb438f87b524d602649bf86f725f6066a935c0fd08be3bac11a843708cd41d622d808104d65cfc00e882c91d704f4030809102ea10ec2b780fd0102094c3809075246e1f6c4758ed8a45713c42a045ff84ee0194040810706765d2419685ff01d139b6135929e873f00fc1a98447077216741cf87990dda187c77080f7275e01d272bc0f5028201d237dc6fb145705fc76b46fb877e03f4223806304ba023c9a38701234e1e6472b86fb0b423b74a2382b11dae28acb4b46fb811e0974223806301fa1bea72bc06301fa1c043cc93049ab709741054975a7ae) (q (ReplayFast.packedGroup 6 0x4e821d2c3d11dce3bbc1da80111c4a28acbdd402f80d203a401783b286a35e9c2ce93d71dbe02043098ef304ce233c1a88ee9002238948fb86fb1de211542ee435184ce004436c8e2485a31b740f642b381064dcc6bf41e584ae49d2008c2b305a23bcc0088ee907b21cec976401183ca3b8472582b31dda03f476b8eef087205c409e83bd06a20044bce42d183ca3b8472582b31dda03f476b817100be10f41688ee91dde04f4b1d872086a304f41de879285a30acc776843d0bce07947708e4b01fa3b5c0b883d91dc60e9476e841d011e02440468edf1dd63b6498a859d23464764772835105620b4220ec3d91dae107477895fb1ddd10761598eed01fa10f476b805f03ca3b8472581710e021f6c2f38ee3074a3b742b6846b0802107494f8eea883b079477082b31dda3b5c4758eee874b35ec2db977b28865ee41b495a103dd0796ba483a503ca3bca1d2c2b31dda020483a88691dd25b8477541e590563b9c083974905663bb420e8083227a008c777856f07860e9477481e52ef615e44ba43a585663bb477783c3087a03f476b8171072e5b841a98d7d074a135220ec82b1dce0acc77683d91dd24d0cb708ef1260a3baa1d2ceeb08aa1072159d7b5074a184477983e1021244f404180232ef60aca1d2ce4b01f6184477983e11dae042489e89671de211240b88ee9102a008402689971dce45241a98edd074a167499297d692eb2bc4bd08edc90d3115c135973e8f2705c46be477b9dd23b74129806301fa10d496796611de5117677984571dd61174778937506b2024403180fd086a06b476f825102ea48fa36cc6d908b6038a36cc6d90102233a3a6c08108b21d3413386d9119d1d3622c8d7b1dc2369c76b93af24d61b8c92881ef03da0ac4139813502fa3b9236cd44702163bb4355cee30bff0ac41648ed72eea3b922eac1f901f64a349d780788b5b3b9c01f83c903f205e477586ed0f6a1b8c92883c903f2005c22993151e8a3b9cbe08ef11dae4ebc2d6928b28be4e6a2d6c0c702ee5f3c76c45159dae05f498b4315888e3bbc12b80fb07820c5476f808f08a23b74a3886ca88a33bbc1e0924b1dca3b5c9d7817d2f390c5612b80fb062a4f5ca388edc87df0f5498a872907270da42eb438d87820f1c77491851dcd0ace1598edc869b099c467431587821b2c4ba41d1a7763b6209bc2750b62233a099c35d1fad046e133813281c716dcbdc81ec817b042c73640b99c4a02f405c97ca817b007404080bd04d64cf200ec017005a007401780991dd610fc77485af07aa3c1a05cc0b90102019c0718edc817b389477080b9086a0204074811b1dba04dc77280bd062a40a415883331c4a02e40638435010235ec2b181d11db24ba4385877b26d23b7c2e88843051b0b1c77140bd9dca0ccc71280b9027602f4064944f1db616c47f6915d2c1507466bd81d0826f389408d81371db907469278eeb087e3ba42df819d9b4e07b209bc0810d5a02e41b5832e823702e404080e390463a841588ec91dc902e613a82771dba3a847724017810235ec015802500663b5c0718ee9071a3b6408c811b002e10d42238445087e10e47798ef11dd63bb428483ff0b9e193c355924f08e211ec777827504d609dc09e8edd1dc23b944b38ea11c49005e05c80171de614540e88ef108a23b5c0ce810f02e20e4a00bc0b903a23bc4012838d1db2005c77093591dda0a3476e819d01c63ba42d09375278648a43cb401781c63ba41468edd0b42074477880b908a23b5c0ce947102e2005a05cc28d1dba038c7748ed7033a0fbc05c85ad1de616848ec8ee504d209bc7708edf28e2445c15a8eed0e5e1e649e291491dd645f477340b981ce0a3476e81d11de2038c7748ed7021e02e407e80fb1dda3b8436c826b04ca04dc7798edf0e1616841a645ad851a3b7476b819d021e09dc1388ee51dbe05f415b879287df0a3476e81d11de20e3476c8ed7033a043c2848eeb012216b41f78ef304ee3b940be931287df0e3476c81d11de2142477584f1051a3b740718ee90b420fba2d6c0e703a23bc476b810f017203f407d8eed1dc21b6409b87050f461752146c5ad071a3b6408d8119051917561c68ed901c63ba4278850924463baa2d6c5ad04ce3b8407d8ed704e63b940be826d1dbe023c9a945ad871a3b6408d8033003e009401580311af607ac0f685ad2b591146012802b010203ac07e80e9089e3bb20e8c03108a23b742ff82732f920742168d34b204a1af443441d188a23b742ff82731dae05fc0718ee9071a3b6408d8119033a043c0188d7b2d2e1c343cc81d124b6023c04880111dbe3bac1d2859d03e61754168864e83a300c40e845ff88a23b7401885ff0e9a03ec770826703a307442ce81ec8e9b3b943a680e31dd2043c76b85ff2d2e1c343cc926308a23b740bf838d1db2046402f819d0062496cb7180111dbe0e94136859d244207ca3a6c0e31dd2043c76b85ff2d2e1c343cc926308a23b740bf805f033a1d3492d96e32fa91d361c68ed9023635ec07d8ee104ce5b4c2ce81d08bff114476e82b101c614ec1c68ed9023600c426b81ee88a33b5c22882b71cc63b92228c74d1dc2038c77484511de616842ff8ed702fe067408781d12346496a731c74d1dc2038c77484511de616842ff853b071a3b6476b819d021e007c012802b01020ac4771833b2696) (ReplayFast.packedGroup 6 0x2ec0718edd04a6004471281f901f61b2c7cb4179872e02ec0718edd04a6004471281f901f60204a12877b077e10e477981791dbe025c13880e91dae099441e81ca84cb05f41358ee482f3038c76e80111c4a02eca128ef3072e1dec0bc8ee504ca3b5c135c277010205dc76c80951d5603a2132c0e31dba023c21c80111c4a0efc05d825303f203ec0e5c05d270d05e60718edd011e10e40088e25077e02ec12981f901f6017439f938681c7004471280bb01f6038c12782751de609b476f81791dda072c77483bf04ca3b6c21e808f08a23b8a0e5c1cb02f23bb407182751de6039c05d80fb00223894b4f85b71dce4c5439d8eea8397038c13a8ef3017605e4776826d1dbe023c1398ee5049e03ec0088e25076a099476d826b076a10f407d80111c4a072c0d28039039909ae05d80e3049e09b476f81791dda023c1458ee904d60a12145c0111c4a16dc1d2874d1de10a160088179072e0f8a0bcc0e304da3b7c13a8ef3017603ec0088e2502f20ed41328edb1dc60f541ed8ee91dde3b9c1cf831484cb00f40fd80770dd61d44873417981c609b413a81791dd216dc394931506d2177a0bcc0e304da3b7c13a8ef302f2111c1398ee5017603ec0088e2500ba09941428eda84d7004471281fb1db609960d2939282f300447128ee7077600fc0bc80e304ea3bcc223826d1dbe023c1398ee5049e02ec13281fb1db60c54771426581f6004471281cb8e7e4bfa0bcc0e304da595a071c067017603ec0088e2500ba02040bc8eed24ca3bac04880e31dd2072c21f835903f6184476d8ee31de64f1c92582570b3a3b9476b817d08c9072e0bc8eed00ce02041f281cb1de2113cb4d88f2839700447129267087e02440bc8eed017603ec0088e250c223bcc12b8a2b05724bfc2ce803d278e3b6a0bcc0bb002238940718ee9087205e42ce85b11de6095c13281cb03f63b6c3fd85ee839703ec0088e2506a200e4004803d103e3b6c3cb81a50ea24be40e5426580223894371878f0df105e60718ee9017609ec0088e2501024f1c76d803d03f60d4437587512c5207b422e88ce81c7038c2db808108b6233a05dc0111c4a3b8405d81791dba099c2db86d882f35ed47768ee1017601a4040828d02f210f421b8ef31dd609ac04c80e882f33b84b318ee1051605e476f82592f6a3bb407e80111c4a017413281791dbe068c7718ee10516031c3a582690676184c14a8ef3042e142a146c1791dbe09640088e252f6a3bb407e8ee101760a2c02e843508b2116c7788ef314560996047898882f3004471281791dc607dc76d97b51dda03f477080bb00d20174040932704ca4b6c22c845308b60cec7738ef11dd63bcc77283c5012209840b983dc82f35ed477680fd1dc202ec034828b01020a349938179086a1164229845b1db63bc47758ef301223f9c130922508d10a36bda8eed01fa3b8405d80690516020476f808f04b20ad49489225083a0a34074843508b23bc4234c9d31dad0a3604c828d115d107676f808f01fa0044712805d04d609a47798ee50e964dfa146c5ab0b5e177a0bcd7b51dda3b8405d806900223894040932725b6114c7738eeb026f00fc1e281788177187c05d8ee90516004471280811dda03f41df8439051a3bac98492730f5e04dc76f8097263e3b7430984691de64ec413088eb25b607dc76d41379dd20a2c77685b5026e3b7420e8ed6826f080c14680bb010204da2dac203051a3bac7748eed017602042da8edd026f47dc09b85de8b6b0a2c0088e2526121e4492f81a304b23a7c3098ef30e96356c13492e6883b10e40088e2501fa0174771833b1dca1d2c15b96e3252226d2146c0bb0102026498f8edd1dda3ba40088e250c263bcc13088eb03ee3b6c146828f1e7e4722146c0111c4a184c7798eed04c223ac0fb8edb0c3a35ec146869d047a0722146c0111c4a098447581f71db6099476f86fb1de210e407e828b2f0a3b9c9d7899884cb099484840bb9dd20a2c0088e251af6107434d85ff0f66184c30f8ef31dda259c76e91f72f5a1e4c2da89751dd6115477886fb1dbe02ec146864e92eb004471280fd261249ccb664967842e10d40088e2504c223ac0fb8edb04623b7c0d1850a91d7004471280fd28091ece14785fe8f275b3c90a824a8bff0a2c3098ef30022389430f8eed077e03f4b22843500ba1e4c76e81c91db63b8c19d8ee50bfe05ccb6793af1dbe403c94696e28f27004471283bf086a0984771833b1dca05cc74f8eeb08aa3bc493686a1261e1eca20ecd7b0f261074b224793842e0a2c21a8d7b0c263bcc30e869d046608f476f8edb0342142a20ec3431dc50d461df959085175e9c14586131de60d4476e85a11dd2167420e93151dd6110c03480111c4a020407e879304ca4c9c14a845904623bc476d81f7007a3bbc434c3c90ad23f6cac847938c263bcc1a88edd0b423ba42ce841d262a176a39dc443078a5e8a20ec3b506a23b743098ef304c20f541e88eed1dce1cec0408069264e0044712803f1dda03f477783511dba10f420e809901d209a49d7936d00e910763c98eec85170d4476e859d0102184c30f828b1de63bb413085a11dd201a420e83b507a23bbc773873b01d202643c9c56f20091cee22c84531de23bac04883a4883b03f404087770022389402e802f262a11647758ef10122580c77286a10302)))) (q (q (ReplayFast.packedGroup 6 0x5e437192512486122c98a859d03c6209205cced70022110c22080b882f3072c76e8ed70022389409d81d1003a0434770800d01c63ba4075807302f2001477391850b3a4904b6e41cb8396007406985c31dae0044712813b03a23b840e5801d01d6034c0408e650dd61d440f38edf0e6e1b4477241e78dd61d4437187a103a23b840e5800d01c63ba400e80eb22ba45bc2ce8ef307424bf41988ee52bba1a7c2f6400f83a23b8400680111c4a003c9a641d1801a007406980810eee598a0e5c00d01c63ba40638ed7003a03ac0088e250562072c76e81d1087a10dc7798eeb06ca04ec7eb8ee723025a420e8ced7003a00447128eed0216208c77041cb8562031c76b801d01d60044712800f1db6072c776810b1dc204ec8008e648397038c77480111c4a10ec21e8ef11de616fc3a640e39dae004421c8447088a3bb405ccef301723bc2007c1a5003a034c0f68eff0b625f4c774400d801e003476e80e3025f0dac76b801d01d6034c0088e2503e2485c76d81fb1dc2042c2db8eed1d863ba2071ced70022389409d80e31dae05dc76c800f002e4eea071c00f001a3b740718ed7003a03ac0088e2500ba4874002803d24ba3b6c158820e81c7005c04681d0801b004471293af001a007407580e31dc204bc19886e7001a007407580111c4a01cc7ab8003039504be006800f1dae04bc0b881cb81c63b8476b80110ae63892097ced7003a03ac0088e25011e023405f8edf1db2420c91640e3801a003c76b801d01d600447128171245a3b8c158833b01c6023c04694b881c73b5c00e817101d60044712805d079500360078ed7003a03ac0088e2500ba07e40fb8ee11db63b8c085833b1dda04ec0b8800d0fc61b8c0718005246d003676b81710022389409d808f011a562400640e3803a03ac008820d1c49003e76b801d01d603540088e2500ba3b940be800f1dc2042c776813b025e3b7415b8f4101c63b6a097c00f1dc204bc77280138022389490a8edb007a007476b813b02163bb40be80eb00ba5b3c76f96e3251a5a72007c12f0022389400781fb03f2079c76d81a51db9003e00e80eb0022389402e8ed71dca05f400792752522498c0e58edd056e0784009899c839704bc0088e25039600f476d820f834a00740f5c0d303d5072e76b8ee502fa0044712805d003a03ac00793af243905e60088e25007e072a007c12f1dca3b5c00e80d3011e000c0078edf02f23b6c0d381e703961b8c92181e1289e3b720f0c2b703c1079e00e80d3002238940fc81eb1db9072e00e80eb002238949d7807282f304bc76b8ee5002238940fd81791dba0adc4404179af9a04be772812f011a3b6400b808102b504be1588ed702fa007407580111c4a017493a92631dae00447128017010249c4b8340e3801a1f8c93a925d0dc64a4400280132d2201d40f38ee7077e16747a28ee8801b00740858eed1dae03ac0088e25011e003476f812f25b6469c77386e92d2102ee2b68542803b05e4774801d017611645158ef08177072c77681791dd201a40088e250176038c76e81f901f602041078ee527463b7c132859d056a490c3718eef275e4e7a132c1cb1dda05e477480111c4a02ec0718edd03f203ec77793af079201e47a285ac841f1cfc00ec1cb1dda00740bc8ee900d202ec0718edd04a6004471281f901f602041078edf04da3b9c01f83c504d64bfc3718091001e490c77581e108a64e8c1328ee484db083c76f809703963bb400e81791dd201a405d80e31dba094c0088e2501f60174040835d04da49d40488eeb08a64e8c0748ee504e24dac0bc8ee901223bac2298f4484db083c76f809703963bb40bc8ee900d202ec040826d050a0ecc9d180e91dca09c49b542858022389402e80bb01f6038c76e825302f23ba42298eeb03f2116477893c10e920a1c198820f1dbe02041458ee5050a1a7c88942858176038c76e825301f60044712805d003a05e477484531dd6024438087db03963bb422c82851de10a2e05d80e31dba094c07d80111c4a017400e81791dd2114c77580910e021f6c22c8ef103963bb422d8ef30d420a169ce8eee841f072c776801d02f23ba405d80e31dba094c0088e2503f203ec02e8081011e068c72a93c924ea167497187d9251a09ac773835d04da3c041d98ef301ce487c10785f106620c0c8828ee484db004471280bb01c63b741da85d484d700fc1e2959083973d5c0e58eeb012205e4774844d003a01a405d80e31dba094c0088e2503f203ec040826d1caa09ac6c5426d8176038c76e825301f6072c77580910022389400e81791dd211340fc85c10b3a0e34777426b803a02ec0718edd04a6004471281f901f6494c132c2b71dad072e0bc8ee904d6167407180bb03963b9400e8edd04a603ec8ec8ed6839705e4774844d00d202049d183d52cae4c5200ec1791dd2072c776801d04ca3bcc2218eeb04d70f5498a41cb83963bc405d80e31dba094c07d80111c4a07e428a8ee502f23ba4034843d086e3bcc77580990ded099604081791dd201a421a80bb01c63b7412980fb002238940fc85151f7e3b9200ec1cb1de202ec0718edd04a603ec0088e2503f2145477281791dd201a400e86f6839702ec0718edd04a603ec0088e2503f2145477281791dd201a4040843b089211047768ef31dd609dc93241798022389493381791dda) (q (ReplayFast.packedGroup 6 0x12fc873853b1c3d439e1e884d4a03317dcbb04e1f8bc21004251869b05f64b942df95631afa387c62a8c9d0b960c0c6a388f923f9387e17d8e1f032e172c6534e1f85f6065c95b8c1a9afb178465483b1832e35221d7c40107625b94b8191890bea0eb42c383af21ce042c2468109049a1a5434c96b72c3a16dc2e295630bc219bc32782970d1a35f417382b1232614ec80c958d1c3d406687e8ed32e42406287ed2b31bad439eb2b821108020ec4b729189013a0eb403480e921ca1564362852d0af542a66218c551da2317a161c55f0585424618594a8a1071b64289507582320582836c11f024200da76bc5e11dad078612f81e0a0cb05c4974472181fa1c8281cc51b2235404e32994dc87eb0fd4aae500f8a5205aa805c43f21f9401620197bea0031b2475045c18d8e17021d1c43907450ad62b282b49fcf1ae4832498d820e26327edc5372ba53f5e07696de9f9f0a3c9794fbf80ce5a6a7ddc2dd2d5d3e9e33597269f2f126cb764f57820a5cc27a0c6892c693cfe75896089e6b0edc8a74f07a3fa57f2781c6bf275910c629484309dff178ca284ef58bc656e2779c2fb2c71237e29a88de9de3146c9fb458b8546162a777c1c9039a069cb794eed879e439275ec05523dd3ae60a19686867f014c1af841f071d03c60788eb886730ce419f869c9b0f1914a1d41e583ca361c1e083bd07723ad20f2c1e51dda0f1c1e18ebc9ddb450c1e48eb283cb07948a24eeb84e607c2774c35d24913b9e291837909b64402772c63705e93b8e3bd824c87cf19942ab83e691ff198447f4ee18bfa512a2adc55b1de93b7e147877b2c713b762f395e69db704841c384c29db3147c0a986b49daf149ca9d4ec98b060e9a761c4e11f993aae2c185e1233e089a750c5330af50e7e329839e9d3f1b14a8d41e583ca45420f3c2fb0d8e079a736c38b0722014c8cc4e6583824cda731c5951cea4a9a72ac1531a85392e0fa91b69c4b19bc2694da782ea05cc9da4d8b8ca21994b81864e9afb3a540a5979a9af7023c94c4d5b893a15140c6835f099d33d6ac7911e94675dc43ba4a2ba85a5d84099931a945306fc4ded521266d0b5633382e10d7e1a0a168c2d505ae09cc168499d9ffe04ec74049998b0644824cbc49b251212fc02b838f06ba134a4c4c5830a6e3b1c1b7846492eb0c2c5a649678e6207fa479c1bf0dfd23ae2ab88cf894646aa37fc80b0d1e1fac3ae86fe907b178c0e087e723f21bfe37f8594903f160431388c50bb11fee09786492d891f6e78191f08f67323c3c98a4a8f4320ec8f545218a42529a3cbc4e523e11e4e17093ee8f23287c564477b83924b840e647778b7a17723a6c5232ad51d2e09d813d1c5d1cfe21c8ec28c2f185c34e473b85365782262c49d07f25c2c2624737ad063614874460b8c161aba383c65925050d2635e83488df747f4419876b0f96574417a46f99f8a3eb47ad8e471d423e5236cc15b02c2061428646d18da21b6458046e780ae52fc1c846d9a7a61b441b88af28da350049e946cb8bee512a355c4450ad60e74ba184ec8bff4e0435945f1a31217b41f142f186020c2c63b413181f60ccc17881308bdb112c1ff45df87aa43922eac1172975170e2a58579089a13522e0c2fb2df516feb8493608b6b013ca2d40ad809e02b22d8c6c50d3916b62fb856d8cd6571228ad2f7181d11a62f285e1170d09c601a821504e248e2232c1bf051a0aba22ec3f9221d11462c7812e886b012c042422f845e165220ec68920710f760c388fc879706fc14d9282874b14dc98643a18d8a45c21cfc6c526590e3610880e886d717ec38343478712440a18ac62d22e509ae349843284cb0ad413286591a6609ac47e42b989364a24b7e84bf0242047c1d7961526b509ae15a8b15056a0ae4698865b056a2fcc1328323064226f4451826b0caa178c2f08b8519ea1ae4b9390f123ba369215cc2b5143e34c215ac26504d64baa132c6590cae18ac3138d371a8234f458e81bf05521d643f5859704ca171c669428d9cea165a136c1bf163909961ba826d04c90a2e25283af09a50a1634a869b2e5109b624d8d1a84d717dc32b86590bea3502132c36f06ea04b468d4263806647ea107c47b23290836b0685d883cf0a3c1a341e59b0e0f1475f41e38d765a14b9280e883a30a6487d41cb8a52071e84784b8835f479c40041ad8eae55da0bcc0fb242104be1fc85dc823714a42928d2081c71a1caf140c9819e58ca05cc139024e473a058c11302c5020607d81e4807328a45198307061628d200ec0fd2151005e02996428027295c7dd4011883602c2007c3f31e49003600782b100263b7476b800d003a004490a8edb1f4e5f0a008c011001a005c00e400f8022003400e800f002f3b8408682571f2d003e0098edd001a3b5c00e80811dca003c76f8fa71db6069408d400f81023b940098edd001e3b5c0088e25027600740758017035a4eec76c930b007200f476d8231038d020600e810b1dda004c76e800f1dae0044712813b001a032406280eb04c650d477980730dc65edc8a6401380260032007c00d001e3b74009c25304c206ba007c00d0192007406680111c4a02040078ee504aa5f147708eed0d56004a007c00d019204ba006c00d03a23b840088e2503f2003c76e400d801a00440e8801d021a02e477580e31dd23b5c71281cb1dba) (ReplayFast.packedGroup 6 0x4aec7ad85711fb205cc0ca9104a2e71a240098dd3053636249bb92e52e1a3c1a8b7c52105f6374c8b791719a9e065c657516f9b124ddc29082fb002645ba315c3030d0a208435392870c56594a8b7d2e5228b1a1408d8805239646d48a28c58a29f319c697840f8d12103a8a6c52518b1452650f8ad8814703bc05145bb8d3216ea28ad149176614544825149a28a20244c88caea28b065c60f50e78a4a518a290ca2b1ba61482515c6651017128c2a284d08a430bec0098a2b228a148434d90e705f630540cb8c408a431a6c87391452ede14846098c2118321a148a486f58b963042290c6950d36439c8a2976f229a202cb8687eb0c6a1bd43c98521186e448462a4521aede5c3431b88270f7e12cc29084d90b9628da8a6c685032e316a37ac68f104e5c343ae87bf053257bca7886f506f2536a8a2c69b228945261b884d925dd451634490e7053653fc8ce50e78cca128c7639289220616fc4cb8453075a3d126e2c64b05a128ae2e28a2a899f128c2674a2b8d36172c1f883f50cca128c1d984d2881f14a49fe40f38a525db2009c0130b96004c87385450a76374c51580f309460bec2078dc5202a1bf4aad9141228a31e426d8c7ca28b19e440791671d1e446a8a0cc3309b630da6e2d0151b8a3b440cb8c789b8b31f461b8dc52235447eb0682da881f004c87385590aaa103c33984a30d320fe48a084d30d363d141ea842a8027103c33984a30026134c34d82fb1456439c8a29361262a16bc2a29149052e1a543c98dd301e65b14b8b8203229a447c80a514dab0a5634b348d0319e2136465d514989461a648d251458ab2155433984a30d325e4c3ba85b28027439c2ac840f0ce6128c34c80132f26134c42187750b5658aa009c2fb1456103c873854500261a6c9b086730946171498a84d28027049c1778012a2870dd40e551418946161cb629793108544f633a85cca23f55fc88dcd051da233ca873c40f0946464a783c1971a45230632f830b0d364ed433b853b102243cc3b588c09b1731247688c66835f06bc8da44cf899e14325d6c8f928b91bd60cb8bb8881f128c34d8d8b07ea0fc437a90e722364964783979f175a0fe48d596c52bde420cb72853b029e594c08c840e9e0f065c873440f881e1dcc41d8f06a237439c37a8d8b094646ac29d911793ce5172873cd8b09465b1437a8d8b07e21a6c1fa82fb0946439c5d1829b07f2420cb7281191786103c32e92b51789441621b925aa1cf0fc434d83f509460bec32f8299195a0fe48418119081e4ad460f4cad8cbe053c34d83f509461a5418588090ee620ec40086a50a76179c28684cf09aa11f431183d1048210ca37acd8b07e21a6c1fa82fb1456374c25186f5178e30841fc91ab24b25b14b7285592f2632b42078661195e363c7aa46f59b160fc434d83f51ba6128c46785450ab20fe4b6296e52f26103c0cb95ef1a9a1bd46a75019a8f61c4a6e9c4a321cd362e34a86990d360bec07984a31ba640646c58c3d17ca0a641558753250e26440a781972cb2341280cd0191909374e17d80f30d36374c5dc8c1305320c2c155875322ce4a1c40088090a7653aa6e9c69501e61a6c6e981972cb62f7287ec8c12cb1374e14c82ab060e197c251869b0d321a543a991f922ce1e04a2e86a5066a14ec2f3827b0a1a188cb5984d507aa46926c5c5572ec2374c6c545bb8b760b5a854c4a325123ee4b7e85bf0b164c52515ca2b0d360fe4251970b113928ae07982fb0d361a5425184bf25ca28acb2d85bf2ac60f448809103202a42a487e51038cca134a880c4a32cd943f664292b7182542a685490ed832e30da854c29b256e4ad432d8be4a02b320c0cb8d029f73128cb3d92892cb641b479fc0cf27e1133e25184ce9c3f0b141934e018892142a6e9c5cf0a19371618193b49b17128c2ab94210cd61acca6581832f250ebea398c9c871b542469441f39b8a374a079c38d01e61554251869b2cf615642a285570f4243c40f9936105f61a541fe8d7d09a60ecc2fa96570c4608dc11d83ae9afb19bc33285cc93ef351c0cb8ca6871b03cc2aa84a30d3659ec2ac85450aae1e8487881f326c214ec70f85e105f6172c8548d7d13ee190c337838d0bce23e479f438da1e21a5431185d909160e324fbc5cb09461a5426983ad13ee2a1e1ea862293ef0bec34c85e70b9e3cfc327883323f246323d0c0cf25b11b661f0862283e703cc2ac85550aae151429d8e1f0bc2128c34d82fb029e493c36c97930066103c85485e103e635f2207c6990cca172c2d984d283e707cc64e96e50606597c6a287730cba1e820f9c29b032e5b94919880905ea41245e082ff040619cc91082db0bb609d4bca85e7194e380487640f39c3e1004251869b2cf61a64879850d09aa465cb5984d123260d942298d8b299619bc8d689f721fa174c20085e121fa13549d5869b0d2a07cc079840f0af62a1a207c2fb048218641738fb9081e0032543c4d507aa0bec19384d505ce0f6405c8149202a2a1c01c914083e717ec17d90f102b600c400f81f3039a0b9c1ec8e950292473c50650fda32e13549d5869b0d2a1764108823321fa03a42458622a1fb03442bd85df0c4527de34d90f3232e128cb5982fb2326135428684531b1651ac093804913ed387e2518e1f21cf155c33584d09c3f1a5434d92e52cb6100425185bf2ac6))) (q (ReplayFast.packedGroup 6 0xac47f8903b034204e44a792d102e2417c09a825b0e0a497c105462b802604c4142815f04120b341208f0d047a042c09c82fb0d361a5428a905f0af6152c0b980ef0f3e050cb3e806704ce22aa290c12b02910b360098131050a057c10482cd1fe20ac4828813905f6085c82c86cd0a4218ac73580f71fda1b4c0be813524aa1c2a369d05920be0b2482181f9101a2b1a366c25504a6417c16490428a43004c098828502be08242908e6b0c57050c7b9452180260a140af8209059a3fc415890510a42417c164882320851486009828502be0824b1642cd8262004c142815f041241442b282fb0d2a145482f90592c5a095409c8217059a148473588150286011c3cf452185f60b9c10b80f71fda07e481d90430b8a5102166c255027205cc1664515a7224e0a104c6950d3615ec0b282091e6604c410486950a42052a166c0fb04fe1d3c0cd42098aca04c42a7854d02ca145409c82fb042e05bc07a862b1dfa4dec382870b24c6469c92f92250e3a1ba40cd82cd1e5608cc11e8f271e36068497a82091e463cdc133832a859b0bec16683331e363cdc11b924b064e3c9c79182b103f24caa315c1310a2a01ac0a284810b69145609881650a29148675188df131d145609c80130a2a4dec8d385210c56050c717823b04863a4c0d08e7e8c57003411d82431f4206847c245218a2a044402f808d0c56050c290462b9c5e5a541218f571d8a39fc3698eb68a4302340a7879f2d2a090c7ab8fd91f0a1b4c7e645159eb6050c72d43e9a37e5ae214ec0ed287904c62b280130d361a5410b85150d0a04c47cb90351f52048c08781130a423fc402f857f032a45f48bf8f570a76419c7358f0d012204ec07a803b104a05a40b8870524c61bc438e80a30336102c315868f147a1d741f4829d0d99148609890352212004c17d85208b73126c80985ab1c49148681a8f9702460454087802b1f52126c34d86990d2a15ec2bf854f22fa45fc7ab8521230a16e47748471049e02340b2816f1dfa3d0c7a38e2f0e96110c07a92368a433ea42bf8f570936440c9f1867305d24f9a098c01302b6153c0af81270a2a1a7c17d869b0d2a04c4195911304ee15fc3cf96950bb504c60ad854f0a961a6c34a857f0026057c093879f01265a5411d82430482041429080e902621be613a85da82633dcc7e28f851f423eb47ca81f502611486093806500ce1be228ac69b0d2a15ec00982fb0d361a5410b854f0a9a057c2bf85150536148454281530f423ea40938f728f432a1428f95b722fa45fc7ab90671cd61e7c78680570246043c7f888250e0a1bc440e840b233914860c78c9b02a63dcc093849b025a45fc73345158a9a0bec610818f148d103e2d58f44832b126c8c3812c82cf423c904415b8d361a542bd40138d2a1a6cb2d82fb0a42004c0ad8673081e14540b3852528f1059e28a82fb002614840ad8673032a103c337869b0d321a540b38c19177e23a4460852b0fba32b463e41678d3657bcbcf84a302ce315c25f836f117a31520b3c8e9236a1d4c0b396a48a2b0bec009852102b619cc20786550a2a57bc95a451582b619cc17d8dd30026148432a840f0a4a23a49ee8bb4881f374c8b8869b25ee103c62c8ca1180257bc5d6853b21e6053c7c5440f8d0a065c5278c1e832b056c339866f0caa148417d8013081e374c0ca86851ba61a6c2928821250e065c3d086a70a7643cc0a78515120a585c26d8c148f431a1497b8d992c2d103e0ad867305f614840098dd3032a1a14af7840f2e1a3102207c15b0ce657bc17d85210026374c0ca86852e1a056c33982fb0a42004c6e9866f032a348468f8be928122c2a0cac19518b6348caf786892e1906568a781950d12362a0cac1971e9e32420adc52105f6374c009819502b6453c6e987a118b6103c69147a19b161a247a78f071921056e0ca82fb02b6374c546415b85f6004c34d815b26c2128c28781951ba61e847478a87194620bc6104a87832e316caf78c030d1246d4180919d0ea64a1c0b396d6905f149447441958d36128c0ad850f26c2148417d8013032a20bc54381971ba61e8429d8c59175a3004747818f15153a3e97284a30d3612fc02b835f2cf61a64b2786950b1e3ee2543cca1183e1a14527c52527f920be17d80130a4245120cac2fb0026065441780f328c61a6c251815b0a1e14ec009852105f6374c3428195105e03cc3fc88331d62179c2ac85552cf61a54ac287a109a643c4543482f905e0654342869b0946056c287853b26c20bec009967b0d321a54527890d0a4a46e4a3e82ff1746439c27492e5097e28d41af80572c2a15c47dc4a4f905e0a6c292868500264672417c1950cae0bec60c8f5505f6065460c829b0d0a1a6c0ad80130d321a543ee970d19111f7660c84a30a1e14ec9b084bf06be1f7488083d118de42a42758a4e8fbb0a6c5df82ab061620bc3a945718dba43420cac1950a4a1a6c251815b0a1e14ec7ee869b02b64d840ca852b07f230da0cac01328f1056e009814f1b1214ec9bb916f02b651e417d85250a5206549728c88832b0654972976e832b3a3c965965e82b736249bb8dd302b6149429492e51a45056e6c493770a42374c0ad8c5b25ca362a0add16f1b1215640ad810f0a124ddc29d814f0a420bec6e980130d122084943917320d2241412d896519461fe43ee92e51b1e) (q (ReplayFast.packedGroup 6 0xbec17c85f109a61184326857705b517c634d86950afe120493c87290046516c09388c08b77050409e8e3085f3004c2e186730d361a542bf84810d9a12342bd854f1f7e1be2166c69b24f21a543c985cc808f011c26a854f0a9a0bec33984d30c9a0b3417c82db0a96118400987dd09021b342bbd1130bb90b3633984d32ce20b3419542f9808e13542a7854b0ce6134c3ee848d069a121c28393e3035e1a5416485cd0f26049c7b483331ec909d60339029278e024c123419d865609a4a6f40478d361a54023857e82a3094c07f972d03f250a2023c151002619cc23a854f02be1534238804705f61a64243802f0e520a249d98297230a3ea4243872903423d9c70f861104f2080c91982f882a3004c33984750a9e057c2388695033a0a2413a8623230a121c0a88fa90e520b1c0d08f66833b1a64339819d08e900be2468487005d11d634d86950aee134424384a50e5111c634d8695089a4832121d183029502f61959672808f004c34a86990d3604c402387930af61534adb853b017a090c09397690b96171423a847113fe290c5208a370b13160c23dc37508c911d65668c43188a30942c18eab08ca30cc1b783c30772120411f93151fa111c62708c27185a2b2461584930b0623cc0df84650bc20abc1b78c230ea608fc3e495ca881f178447942438f2619cc24d8f97206a3ea49f884d12206098c1e8854b2c2a16ca0a8c69909920f549d985b2817b06bc0c78852808f004c023977d1272248428f89df125a17844768916808f054417d828502b61534207869b0d2a15fc2a58047028a0424074869b0d2a15fc08486730026084405e964b0bba5a54366824711be4d3a05ec6990c9611842c3902e808f0bec142815b0a9a103c34d86950afe011c7cb8fa92dfa22ac2c39184808f1a6434d86950afe0bec142815b0a9a103c0a8854b008e050c3398013034202f401884a72c020a94a2284d30b0e0ecc8c2847b08ea17c42da82110486176a05ec69b02b6153402381510d2a15fc17d8285081e152c0d081430ce6004c09592472d72504c01080bd0c9611842c38243076611ec23a85f1040b08442ed40bd8a96004c10280bd048e084481442058bae081423886cc84870bec05e960d048e444c86841a18066008c095415185f60bbc023c69b0d2a5ca42c4867305f61a6c34c86950af61534af4804709363e5c81a8fa904c622acb0a84610b760b42023c6950d361624098801302be06bc0938f67008e38ec2bf805d011a049c0c9818f02ca28ec5228a3d001a137c0a896950476090c1208f571f6e3e6c7bd8fa31f660d540d0804503f62492023c1270026057c7b386a3008e23060b2800c8d471a6c34a8f6d0afd0b3633982cc8b130bec34d8699050a162435182a51039148600d802500ca148240ec1471266052a351d221280609cc4a7832a8b1319cc24d8f97206a3ea49f8811f115616246e241af85f606bc351891d0d2a1a6c00983691f525a247cb8565103a0aac3a9875d250e206c4a58a4f193225844604a4f85561d7440d87530f920ca464d81530af614ec27c86292569252e6108329183d247614b82990536218c5d148c1995e25740a9890525ee22ae43184112c2920e6636815329de4124639882f8406595a40ec81d0a3e305a40ec29b0a3e2072351c6a3035d207664c86fb84ca4ad2369d62b08c11a8e7d48f970d361a541b1891c88230d74b7e43699f52126c332910307a20d7426885c52c5506be0ad813100260bec29d854f02be06bc1b48a4d190e138c2708c990b9631b21b4c12706d230545258153027a3d221b4c8ab146a138c27086f5183d083e0a9882e835f153409882fb0d2a1f740d78793041e324465784df090e31da107c2fb026206bc34a87930fba004c1078c99190e137c2438c6c841f147c3518695035e1e4c339853b05f6104424886370926134c64781530df60bfc10784fb07ca0bec4a58695035e1e4c64786a30a9e153420787dd0a761b4c17c877310763ac42f385db0bae3c94108836908ea1ca2369c3e51296153c10186d32051083e17d8695035e1e4c64786a30ce61f74009854b0a761f443e787731072412475882030bce5c5c2ed91852d2a1b34107931488231a8c34a81af0f26004c2a695b70a760bec2088c8f0cae0a6c0a984f90f9a1f443e787fd0ee620e42c090491d62080c2f385d888231a8c34a81af0f260bec098854d0fba004cadb853b090e12040a98ed909f21f343e887bb0e32104426f8c8306e212da208cc69201e104425b46a38d2a06bc3c982fb026223043ee41af80261534adb853b05f620740d78ba3182e5da460a871d0cbe0a64249875322ce1f2436a84f70d460f942c085e70bad06be0d78bbd177622ae28f8153115506be18581ae8f4314a40a984930f41230660f8c1509be121c60848ab892620be27c8823a4621f3240ecbc71842326c64884930a36054c27c947b0f991f7634d86950afd1e86b5196d68e9f0ca440891f9256e1c768f18ba28e1719d4173470582a6147c37d46d38bba176c325827521a104c634d8695026215fa366d1892c6e134a315c7b302ce3262207c67300ce01a406f84d30656193486842cd89a659c41398d8684b704cc20785d8847b01649b8420986163f12098c013050a057c1049059059a08cc0098131050a057c104904b047a0bec34d82170c56) (ReplayFast.packedGroup 6 0x126c9448ec7220622ac13188e387a258aa40ec5cb103922ae33296c690db2644a0a89ce903b199424d8ec72206265c1c096768f771dac3e582f50c6e1ffa37cc53b2be61acc65746a38eda1dc43dd87cf241215acac940e38926054c34480e30ad6446222bc2fb04b6171422b8c1f002632640a9802f19421a8c65785f52e2e3c9410183e52092475489646a385f6096c2e28457183e004c64c8153005e55b4337869511fa0bfc48287710c061abc792853b07ca42ba22bc02f04b6171440e86f9005e096c00985c505f6065c45189dd1a6a054c41c8c0108ae1a8a41cd1e323ca264237cc02f04b6004c2e2956d0cde1be440ec19718b11be634a91b50ea61f2494386a902a6065c69a46a9920a597c0cb82ff1a9e34d4ac3959a8d4746d40a98753250e597c546818f10d916261f296e488af1a6c34c849b0b1611d217cc49b05f10b0e335835d05860eca17cc4bf2dfa15c4b77425b84b6115c14d802f00261a548da87530f924a1c17c92b7256a18a432a865904ca147c0a982f5209213e427e82ff040614ec1f286b31e7a353217cd1b50eba206c8b2425b85f2065c12d42f984b6115c017801305f65d948da94f30ea61d74943881b0b120be4643815329de41244178c8c8b1346d43ae881b0ea64a1c41c42f988ae46d43ae881b0ea64a1c017801305f65d9414d8689233a1a6c34c8ec7070e4a247948f3f281e16243518c9512b206440a98a5105ea0bfc17c46a38bc253bc4a28c810b0e22aa2f8c2132cad16265e085e11771102e0a3881d0062129c08a86fd2c61096e22b829b0d1200bc00982fb0d2a096c64e8cd51a62147c0a991b5233a1d4c3ad87c9250e1c5c17a89912cbe05ac17f8bfd1a9219cc359853b09f213ec249840b1a3a3ca467f425b88ae19d4017801305f6162434685e10be231bc6498c7d02a63ca46448ae128ca526c0df825b1b1d17c62c485e10d1a115c14d802f0026085c8da87590ea61d6c3ae8733250e1c5c40d94ef0be234cc0a98b21031e0bd40b581bf06665ebc10045f188ae46d43a99287005e004c2f881530b8e332a2f8c82f2091162622b829b002623a495a851f04c9115e01780132ece115c625868713be115c01785f108ae00bc2c445f198aa178461b85f1093600bc22b88a312521a6c25f836f07120e0435195ef0ce622ac2c3967708c11a8e95a862708ca2b422f8c02f08ae004cbb38c4128ca58942c4c5c718ae3154568949929dd15de40891f9055e06fc5664457832e115c009802f2ece0beca798c148ae30d74b154457802600bcbb382fb0d361a640cb8c170d0e115c2b89483174515c6009802f2ece1a6434d82fb032e305c3438457122224342b88c1d0cb243ec48e8191146a163c23a45718d321a6c17d81971222243424d858b08ea14560c88a3488eb126c94496fd20da0d7425f44579222243424d84e909ca4a2425f8a3518220dbc794837f1826306c83685e129c651f460e858b17450d368408c3085f3048424d86732dfa22ac1ae864b0ae241b2166c6031e490a9e83a815f03064882142d615006e163c431425b901a06be17f85ac829314f4382413185fe16b4bc8404785ce051a01cc45707fd00be01c81af04b60c04150869b026200bc4a781490026011c155875323f2459c3af92870f02457cb6b8e9b1caa197cafa945d25264b34224825d027a584213ac75d103647a212dc6950d3606bc0a4894f0072011c63391e302b71d4c2bd91672bb1011e9ef80398d2a1a6c2bd81af005e0bec0098047029200e45d98bab0d36253c5da853b0a9e5204758825b102247e48f6815a84b70ca45da415b8bce14ec28f88e30d2a1f2c27b83e50bb608cc10890ee80731a5434d894f00720c0c0ad853b1fba2fe428f815304ea597a01cc68917f6242c28f8153053646d48ce87530eb61f24943871705ea41240b58203031e15ec01c853b09f213ec24983e508165e445f28f97206a3ea408f85dd070249120a4c02f00260bec34d869502920a144a78bb50af6152c29d829b17f6054c28f91b50ea61f2494384f905ea4124248849304065e447d4825b22050a160a4802f035e004c17d82a70d2a0a1428a901705420b3458e8153132241f43b642cd860217141668761139e35046a982e982a65cea166c2a1212d0a9e0a4813102b615342e58c6118622b640df950f0eb21ccc3fa82a70b8a3192153c66103b6160c2d383c103fd052634d86952cca00bc332869b0d321a540a4849b206a3ea42bd84d307a20d842a58f45026616cc08a82a727965c5a0a4c1af222e00bc0d7814906062ea455883030b9642042e28bb10b122eba0a4c02f035e004c0a491b50ea6459c94391eb2cbe19740a985c517ed09d63b887730f9e20eca6684f882932eac5d4976909264ef40a487530f6e0abc25b8591175d05268b387c90d5247ac27b85e70cba0f947928bb0808f00bc17d8695008e009400d941d025601940a295b2808f09d416682752756153434a82fb005e037428a80650292011a166c0650296442213ac2fb005e0b9a023c2e91d8200e47d8402f805e1f7424084790ce6004c36696e4805f19cc023854b005e3ea47a293e2808f11d426a402f8ce60bec34d8695129e15ec2bf85c30a9e1234023802f0656134c32682db1f7e0d3413a40478026170c339869b0d2a15fc24086cd0af6153c4a782cd008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c96c831b2896416c16d88ad0c820d0430b40df804e414c96c40c9804e019c16e8d8701bd02e643b80c90a760194012801b2426276405c82ff056e217c428884d0f42219215bc025003604949cc40b9804a006c092806700ca0bac05c8f511f120adc7d8490780d24ac2456c06700ca22b44838e3703ea38e2483c1f703f63e1a456c06700ca3dd471a81f91ef1229e7c38e3903ee3de2445c52b257921be329853326911b5603393f91f2918e618d82da81bb14b42d840298a5e4b12013d05b004e1b5403280dd1cfe24540148e9c81bb037436a81f9005218e206ec02728360372013c0dd00ca009c4378f9f0b7521be01480dd0daa019c0328e51028204f472681f51c9d00a6445886f0c3e49e462585350051222e06e888b0332228a31cc0dd0daa019c31c813f211a07dc85f463980ce3fd40fb8ffc81bb037431c88918b962162442d2430dc64d1a06ec63905de037236ac6d51162172cb07486f8c7221640c7888a902f0c04b2e915e8dab037433a82ef0c7325ec06e863905c2205c45888a7115a53bc32c8583101e2214344829b0daa124406f481790de21dc31c80dd05c2241c448863900d2019ca7788110f96205c26a96fd0ce6037c25184610a76269c248864d137e0b6c28d84f707ca25f4a1785d6902f224432c8816912325ec06e863905c227944f88891102247e485d892e922b019c03281fb03ea3a3240bc63910de0374170806900ca160c0df8817122216541b785e107c611f44c983cb1229205e3f787eb0eba205c85d94ef126925f64378877989621da448c0690cfa0ca44fa84d52dfa153444889ac92f7171c437489189b6228a437c05b1122268406e863905c201a4033886f0ce217d472e486f80b653144bd870ba92e53ba31cc05b10de239c385897d00b62244445805b275614ec31c854d13022684ade4c658d0e5a2a4aec58308c921de36288df10ed256e35d95a890ef121c01448718bc23b9a437d35701b91c2e38580dc90bb17842c1950481bf01a4b3640dd81be03748f0887712aa21cc42f895b1e523ea47a6885d06de21bc438495ba3c221dc4aa8f3f10bd2556032814a856f019c17f82b705a6213243bc0dd23c212b443b852110e521de9d5853b00d211842568ed111461534290806900ce009400d812910ee3ed47c48c8710e21684af340df81be01a4b7e895510b201948e7917712ab148406f893f80d25bf2196c0650296394c42c40df80b6239c06e93df2989037606e91912bd1037644580df01ba172c8c8832d127e17144aa8307298d255602d806712f64ce4448493f8b965402486c6c5090e188a445c93f0b8e256c632895d11162554383829b121932b60fd8e8c990f01a40338edd296131962e5893e989714cc93c4c458bea1732610d4e5055618c431b94a0976b1a34a374bad8646361239bc7372d0615b25d1c04901052c560a9906895871bd4b03445388a65c0a558c43d0892110c8ac4a8d8c9e141628284552c6d17ce52793f3087a095c2f94a878a66131a255d06d098512a632784ab095200da527c43d08d9258602581cc9297171440e494588523f0249cc051039924ce2468622925b178439d49258d0a1a2463349218bc241a248ec1a304b2082a48bc58f04261762159c5291c5507861ec977b0b6e00d415980d303d905f60be82b7272a07820bdc08d02f524462c181bf0b2d242e2c6858f20d9238e8e2959f2355208e329904e8e3b458c8b494b68da71b4c8cb46f589be136c5b146a98d0a4c1a0f5c1eb010518ae29494fa8437086c0064543ac2a59d228ad1a926f51406047825124e913e6a7282aa88af2af456184db15710d860e0870684b7402c9949698845f178c13e81bd045d089e28393770a0213020dbc1b71a1217945cc41b78bc617845ba4131837e54ac85d411d8b06089a051c2a5023900be109858f036d004e017825b0026028c098845706c23164ab6869b09f2348469a81531072406c60044f99a6a054c34a84ad236a20e43a98c010f924a1c33986a88883197429e91ea8147028c1b0c1970261028e009802f0d2a1a6434d845706c255240988217014634cc6258b15236a1d4c3af89cf17e61e4c0c78a7c81471a5434c869b06c2028c6208c5715a231542c1846506ea172c61440a382a6028c34a883917d21e4c0c78a748147054c24991b503161d4c3ad87c9250e1c5c3df902709f2597c80784b70882102402180a30a861f4c377413188ae096c01782fb0d361a6434a81311832328464f8361191232742c18ae1037e4a9c3ac87eb0b96165c1ba8c6e8263004c17d845704b61a6c34c86950262326464b8c1706c2321c64a8adf0b0606fc95387590fd6172c2cb837518d904c612d813105f6329c22b8515191e18ac2f094d7190518ae098868705f6096c60f829b005e004cbb2880529f25592098c6950d321a6c17d825b08ae14541b08c1502a62b740c887b3191606fc40695f90261145617d851509b218ac37a86f982a646d42b595c70ea518ae12d802f00260bec34a8c1f02a61a8c48282ff0df219cc31546f985f6096c60f8153095a1a8c48282ff005e004c34a92f71b1e19ac315c6f91046564a28ac2fb0026096c25686950e3a145409c87930c56307a28ad2090f821d748da85148e3b059c38e88aba06248221b0c90b0f26199424d8ec7220622ac1b088e29217) (q (ReplayFast.packedGroup 6 0x2d3a6ccc5170d39363e2f0882318d118e631c80de85d3332c1748af09b170b741a44d8799be534466a45478a661aec2a3857a9a9f147c2958cb2916714944594d33829e549265fc525185132be28f8c26990f14ac2928cb496bf2d7c643840508063cb2643d123081a3cba5afcf31225610248924b5d86365de44c0460b8cd6157c3054ac383822a7a4fac3f9059927c6b44806689071af42a984830695279647e85cc89070a4c35e84828e6f3e9c39b448392aa25f424144a99cea244200dc01b095112ae00d84aa9217006c4854475803611d2142c01b0509276600d8ebc938b006c83645438036150a3bbc01b0eed0ae600d82b88bab006c2ea49bf80364d020f1c01b03c50dae00d836a8e6f006c39b49b18036499200bc01b002d26b600d8da4934f006cad649a180365e5a4c9c01b2df1260600d968292fb006c874497b803658524b9c01b264d25be00d93a292db006c82b496b803643c237bc01b0ded255600d91c881d3006c0744037803600da49fc01b22c124d617f856c8567178c159492f8b1a5692159c1c1056511762fb83f908ba1b5c0da8643123309bc7f349158bc62d72033cdd300cd22ce50f8af08cf714b44a7451d89c619ea033c01b0a3a019c36580891f4e1cdc242829310e717dc99d4839837e160c14c95292939019e0338663107232fc6128cc302a62bb40df88a3101920e6033887311ce20e444886b9116631bcb268793149122ce35c8197031e1e4c52f483980ce21cc47385c51122124c41c8c7118e62edc637829b0b0619840a986a305ea4114459483982a620e44834913a8f61db2483c197179d239e60888b1832e30a2451c2ff1fcd21ce03386630ca2147429a93492d0a0bf442f85f72a31217e00d88ed09021ae42a990f127c9038e73a944880cf21cc0338cbf184a330c6638b5f02a6070414d8707101a240c66240678036019c28e885f1f4e228c26d897f01c5228e00d88591f4e25cc071c737090a0a4c071933a912f5894617485f90e6019c032885f2a92225c6668cd116c2178c402881323fe333c2fe944b22c62f3244bc87302ce21466158c2f1686178c3c846d5803650cc14785f70bf24cec8d8848508e61064b4186d50bad038e2fe85cc80cf019c6618cc710e64b1c5af405b8a3e2084943815328ae23f429d82ff1dca016a033c06710be21cc0718ac3112e178c428953919a12146249866b0d7201942fb885081c75524071889198da065c66540e380ca124c45180e318ea2d3c63785e32eba3b64408853b1121038e07185e3115b065c5b140e381c6124c0328805102647fc0cb806519ae565c76c48a398e222860cb8cd4912f51d466a487390e61472071c0e319b121ce00d86b90bee50642fc889710e6188c2428419221e175cbe382110c8636940c38fe6912f004c34e45f9803650642fb86b90c7618f404f8fe70d5e56642fc8623030e09bc9814891a8ae47fc6394877adca1732439c01b05221734a2b88fd2dca595c22a973890d7161c84448658bee4baa42fc8590a39019e617851d00ce216624085351c852146357853b1db11476423851d0cc6194435c85f728323f9ca8c831f063a037c31c94c9109a14e228ec8470a3a31a44b586630ca21ae42fb8fe72a32061c06f826f064a18e44268cb50f26066452c484d80361ae4b429029296918e613781b50c7240da28ec847109a32fc661851d0bc230942fb951901be080c3318fe705fe0a6c03293cc909b211c42683790bc2149c33185f7059e3f9ca8c82ff01be080c42888590fca4a1c7c0485986f217847ce859b037e2bd2428cc27185a124c7ce94a30fd9213663886630d7217dc7f39519030e037c13783250f264bac530819919a9037e88780df2b31211e2e682cf8036515c47e81870bfa19a435c85872dca595cb8291890c720ffc9d194ab21120b3c011829126a21a6498086228f43161cb72970523120ffc01a953e8dab190c7f346b585fe0bd233dced7114118e632296370a0a44ea2e4c2fb069d16f673691c48a43193c196c01b0b790ade298869c81bf1634b5a40679da230a2032c6870d12309c6e9978c80b7147c35a40278d0e45e2012c38101c1006e033805b27b6019c02d80df1e16037c196801b004e019c93f8025283a04a482d80650b9227940df8e351e9604fc7c240df8a42019c06f94590b3a172c15b4521865a006c013806724fe0094a0e81290da90cb6033802724fe224215bc05b004e019c16f907a81bf418c03340cf9d0a168475940b986a60dea033c0671162019c05c9427112e01a442340b981be583c033c0b900ce5312034c4e32d79019e03380cf027202e4175832c80cf02e4067893f00b625b4271891300ce01a480b88e5130101a6271805b004e0bfc18d89810cae4ed429d89070cf625ba033c673004e01a403393ab09a64b643268638819f02e401380cf12aa0adc16e865b2a010ade013895505ba016c9ee88e6819f216405cc877019e4fc4a1380b910ee033c43993f110be21acb5e40b990ee033c09c82b705d614849f880b90a2e228c3d08919136213a484947a189ba53cc49a81671389148643b89d925b2241a15bc877019e009400d82b702724fc483842b790ee033c05c851711464fc4290885f29e621ca05cc0b901bf21dc79f40c983ea359205cd3ab10ee009c0338025003602e433980c9024a) (ReplayFast.packedGroup 6 0x82c15f83ef0d4e18e4450830b0d8e01940a4834d0bc2178c65a8b6305f6208a353c30b19aa052431c8ccc883b1d4c8f143ef80ca30ac6148cbf2ae22d0c2e08c271166524215fc067099e074410582bf0d8e0c2cb1f8ea085e314ccb2d42bf8a661b1c61582bf2cb632ba15fc5330ca64b0c032954710822d0a10ec8b32d01082e0e8820b256e30ac61288970a52156c9ec8c228417133c0e88e5923e10746267865b00ce016c0328c3119c207441058cdb0a4a4af432986c70bc2178c65e8b6b0a6e46ba105c05b18621b1c29982bf1f52596c669851f2032073e0e7816a83a3016c32d820b2b1a0742105c05b19920a8467080650ab632f42f0970c80cf016c033820b043a196c17883ef083a239c353894118e231bc29284e9093651e452485e10bc631a45a7889d01c20e044e289170bce4242353c65b00b6065c353853b23d620cc8fc978a8d4f065c427814f02a64e14665441da3e2239c408880f0ed6181cb6b815311210fbe02d80670a661b14b1f857a85e3016c6708c77108e196c032855b197a1784445421d80b6019c5eb8bd1176e241c32b86c50a66156c2bd8bc90a76178429586a68417016c033820b043a0fbc20e96252b0a5c7c0cb8cc10a521c142f08cb505e25ba4b6b8203029e054c3fd8cca8e0b507c38e441d883a1c142ad8903196226462f096a89207156c29494790bc2240ca33497788924842481c14f02a65964659470580b61c14427c2f110111c160a796591c3d156e36288b0883b1b146158c250a5251e42f088b118450fbe10e820b00b630c463b958d057e2644178c76d10260bc215fc14f02a65964669421d8416016c0338bd717a22e945e595f70a520fbc5e687050a763a7c9ec8bc88417016c033884f0cb60afc33b8811101e1dac3af841d0272240c47382a110125ba4a0882c1057a05dc0d18259043a156c32d867710220194079954704164ab49bd490398ee211e0cb8cda883b016c03383272c8d0afe427805b00ce0afc09c841d23e24ed4408853b0ed6211c404855b120508768f8881b0f0a4ed44018449102201946618c71251e0cd410e81931af5211e0328c2b184a4a3c2f08846883b1b1432d805b186233846648529083a178465e88b18902228e29a857e857f196c03388a323e24ed44018811101e206c224876b0ebe1e1445882a110125ba415f82bd011a044412c8903259a063c80f4903829e054cb2c8c6c916330440c78a36914731dc0c78a66909f016c0338bd717a22e945db8bcb0cae4ed4294853b083a065c2f0884f179d2286b8a8aee90bf080c7e744cf80b62f5c5e884cf1749213e74f8bc88e3b2044178455b8542458c99f871d2816204440d84490ed61e14b749653259a09442ad48479d3e308a40ec4e31ea91e465ea86398c0e1d4c15082aa8c0f0c2c8b39287100214ecb6b814f2709156e07d8f62869b054c28f834c8aa31b241a744cfae2a2ad21f7d5830a5a15140c684cf06ca13521a6c821250e2022178c6790652196c5eb42e98c0a181c074406780ce2edc03382f11821019e1a6830121022f5a02dc05b05d247cc1f7805b0cc60ba404480670672374c45843399fce0c7418f85f70d72194c29b8361067226b21f7c2e900b6019c2e286630bee51fc1f793e2882b1ae42fb86391fcd0ba6033805b082a374c2e296890aa21714643855b0f22198c0cb88a305d11e466398adb18d2160c0df85e11cc5156e0328c23081e2b222a8c5371039037e13780de88bb198c2fb8fe72a32061c2a885f728323f9c06f826f109910564508c7080b7016c42f43618526477202dc05b0d72019c20a83610bc617842ad8791122a11745b047918b820bec4118cb28ab7016c20a83610bc6156c5a186cb02a6211c59a455b89e2016c03386b90ab50d8602d884f0f2227c420a805b00ce25dc5b383610a4a240c03295cf16690d866658361179d2d9e0328ba5197e51f24bbc0670ca601942e091b1179a145c91e490380ca51f21b0cd3306c11e4602d8791109f0c6c4f247918f221054032897702a6147c4278821250e5b5c17f88fd2a2a0194ab88b6686c30a845b181c106c2240c406484f80ca213c59a436196c60d8466b497780b61e4403386532362145c0a9806510424a1c45cc90511670bfcb5348b18bee194c335849b0b5a52cc81b80de8f231e4420a455d85321c1a20ac05b185610542ae8b650bca32dc36588eb17a233340a988478b5a0bfc901455d80ce1ae402d85c10ab70bec4118846882b30ac4bb805b00ca27c466a852510424a1c45888b3199a1054a3e8bd0882b19b420a82dd0ab615744aa96fe91670a6c0a981af05e922c666a85251b0e22e202dc05b10bf337c35c806713e2217c2f185e116d2369465d485f985e019466c85250a8f1a3c3ae90bb15ed016e35c806700b631c46c78a1f15b5016e35c80671142016c43285471c5e24522a3c6b91b4a17840cb8cb480b72284033885f00b61ae432982fd1b3201944588f05038222b202dc85f1142019c329806505fa151c1d08d4f0ff22044a7787911e0a07045b0805b16cd217e450806710be22cc35c8e3100265bea718c0650ff22044a7788b1143e2bd4032805b15dd217e03388a10a8e38c46a78e9f0aa3154442f4e3180ca1a3c3ae91b50f2138be17e8822914327c44504e1f82a633326d2c0131045363e2f18d8f0026))) (q (ReplayFast.packedGroup 6 0x5c8265bc1b709be2db667685e10bc62db248ac915196e17945b25043888e0e72818d76304890dc681883711a4d33b65be85e519d940ee294851f1a312ea6bc895f906060c1c5d4437186e20dd4684503186e60dd46784a6d8bc629b2650c191031e3282817c6492eee24fa815ca8b032e2952814d13f1d5e0efc89c501987663c0498a80e703693ff6b0d85d687fb00cc29783fd2105294e5448a529feb19ac30495c29fe31a1c3448c509fdb14a4a064fdd87ee17727edd5810cf13f66024918e9f9334741b88cfe9f8b0dcc1ba8cea9f7f2c4c56c8b251426593458e4fb9830e0cba7cdc0d1065d29be1dd90a4945b28b40ed8a6e9d173a2c7cd4f5f8afe15e42a796f49c673d7c7194fb783ee43aa7d8c35d2359359e6b38fb107760f1489b4d67a2623a9c1df912e846b08d46b38fc89f6b38d40fa8e369f6704cc3114efd80660e423a5c74b1df93d862fa886a9ebf3d7c0fb8f609f633aa41db8eac9f4714cc4204ea5a19604fc7ff4e299c523a92742ce8707723a12745cfa31d160f1c86c4fa387920f0c7424cad995a40ac73f81f9211932b685f8cad20f13e8673f90b1077e429a7c8cf9103ee0f148514f9f80ae0e42039c25300e53e6e74690db078a43aa38dc0ef0e350a1e7cd8e8c80e703dc0fc828725e201ca7cdd0db077643827c5ce791cfa0edc73b419b81ea066a75dc3c707823aec0fd909e9ef704240434ea59d4a449a7bcc0e725093a9675283bb22513dceb1782d69edb1cc4100480b8ce6202a7b4c51f1a353d9e2958c389ecb07ec78a4f63a5a64ad2434c43b10d13d6e26f96bc9ea34a9c5d54f4f8d1248f27a6c98f04993d2631984b69ab73ca46ad8fa89e8f25ac3114f438a5648f279fc53b2a653cf629d8e9e9e6f47e4799c1bf2a1d24d6a2396c30c4515b613d8613126a0cd2139c1f12d8609cc2b64e8f83f23a3a798c05b19910ebea6c83ae80cf19d403349338d8a24ca527c0ff149d0c563128314817710ec05d477f81fa1dfa39fc0f50e7d1e4643c87909e5f060c0af4f2b89024652793c54f0af10fd629883f499c3016c6704bcb8d762f2a791c49f1fb5392e1298e4a8573194c15c4f1580ba4872396c0610e593c2e34293ec932f19944cb4f0780be58ea434c0f910d10c563458314898b14c42624f0581f65cf200ec175003902ee0ba80ba9dcf094491a44a189423c52772c5312e151dfe21c877e9dbf1a2478246f5ac0e586437a84e516f53b761ba837314d13b6626f84eb14f503c604580f0937f4fd44df4ed7875a19bc9f14ec58a56342a6c3c52b1b0d3b06364857e9d7b1b2446f4eb78a56147c57e4eb38a562c02758c52b17bd3a4e14c8e389cdb126c7364e8f84a65aea2b0c56126f936b632d8659180930366d68c0c9cdb19ac074856109a139ae245829300fb01f40864b678a522d9a241c6ad0905353669484e315252ffe69684db1a992fb65ff84db17d9399e60184db17e1398e292852b17b93976294852b19e5396e295852515fd17ce07f85f2995f14a46574e598a5631fa72ac5250a523472721c5290a4a2c2a27cc29906f213e271cc5292a6116fe2df92e49c63054ca4447bba06a098c3dd4e1f820a53f26ccc9c52511363e295851f17b5362e24d852f0a1a144c47385592f25361e28f8cf69a9f0c1c57c4d338ea61d7c8e04ce395661a924dfc4a3137d332e197834a97af2f5c1224cc38cb60a6427190fa997f0dc468541e386421ae433685331796078a19ed3d7067932c6053842e86430c843008e3c995f14ac57d433d83da099c1224337866e0cf2643c51f0a5633e2613cec70a5e309c2684c6d830e158a106d3d70419309e0c395b0984b19ccb3c4a89831e065c5444bd7a9fa09225eac2672da52f36242847301d12f2e33683230aa61aca3edd1f110361e14408876b06061f6cb2a92cc8f234b943c8931a92c717844b14ba58a5a1a725b3c52b19d92d8e5be8b619da22e3a577c52b160506d60da85da93e3051c0a58049298116fe24e852f0b7d26b65cd80a11a15250606880d50ac524e617d8ede92070c8c190847691cf194c24e864e88ef11dc24580e891430e14054842c912f013c12644c78a6e131c26084bf07022712263c537093e24fc4e28389098d2246bc481449117091449c8248909f027c91d47dd8cae146429e95948f773e5c1c78fa8841f147c107479186fe271238ed2a7268a4b32382c31b1b151a9e18c80e8899f0eb4b7e4125822604921f7c2992af5052602d806500ce339c66f8bd5185e05241f78cd90a4a133c2a38cd10b82181c5b485e31041151e18596810a7a054c3dd8832899f019c02d8ce719be2f54617814907de3364663830b0542133c668805b19ce0c2c251852523c6151c3a991672eb220021f7c6c7185e016c6738cdf07de14cc353965b19a11a9e28f815310121dc431cc717039f073c7d443ef998e0fbc66891e30ea64a1c87e43ef8542197c0328153092620243b687710ffa1f3c2c183ef204d151e66f8065197617842a344cf8cbe0194b40853d092620cc9f687cb0b0652541f7c58919c50d3628d84932b8246d20a4c06718ea05240cb8cd8857f128cb62414980ce30bc5ea82a119be016c67382bf0ca614cc0a485e1197612043ee85b0857f0194663970d0bc2082e2ad8cba83a312043ee414997aa01941a6879119a1019e03384cf03a2) (q (ReplayFast.packedGroup 6 0x2b6462481bf06f2108a3ffc5e1160e30f40df829b29124ad40a781532cb20ad2168c50b03aa0b446a48fcf040631847688d290b8234f40a990490eda1dc440987cf0cfa19e4314856b0ffd0b462858d0b03aa0bec1478fcf1de60e7c1088d290a4e0b448808ea316e605122dacd771bf207ec6ed450b8b6a0ca4408876b03aa3f3c101850b10e618342e08d0f0bc2526c5bb460d971e1832439c329102247e48da8a4103223152285c5b50a1621cc687d479143e396a439c50b03aa3f3c10185b5065220443b591f90bc218342e0887316ef2b2ca618afc90e717840ea971527d63ccc16e8ba68c1b0ca440891f90cae360c43991b50c1921ceb8a81bf228210c2285c5b5065220443b581d51de63f3c101821127d60b745b98873254a142c7688c432dd22faa2dac329102247e40ea85b516ee343c55786571a9a360c271881d29a606fc5654d8398665c5457d4d4da36a28e2687cb7703aa2abc5c7c5e1143e32bca3c4b7783aa16d45578b67256e2904ace8c428b6b3bcc751828f0d925a9c17f916b0bce188c2da814496e702b47cd96a6955f194c7d14aa181a63e6c1a549ad8c46476c2614991adee544c3ee450b97fa5ba462a41d583aa142c77d92c7143e2aba18ac31520b64af248ad2c716ed206699b859b1a1e0dd42e38cbc8a17075428588192aea3f24b8a8b4511a7178450f48198a6655d4329899115425c548dd90fe8a170754a4d8f4285a334a46a6946483ab0b445cd81d5165606ec77d8ec50a1620644698d49215613942678ce091a707541688ec50a1626b45cd8b2b03763bec3a68d8313bd20661688ec517362cac77d8d530cb219e495e88110c6247e4abe474d9ede5b6a285cd2928ca353426f910319c10b460ea82d111a60ca440c87e10a16171c5b9867116ca1d3436382f1211d142e5b9852b2d5219d45be94650a162452168c1d505a2234e194881123f2195c3428b8f257a234c7594b8f9552588c84b48d383760aba168cd8f1ec6312c5c78e2111a60b74329849b0ce65bf476d82d120e70ea44bd4f639b1e2dcc19488190fc22d94887874d971e13943a6853b2ddd38860c88a209b1f44f4285cb7316fa149cb54959d220629b20eac1d51c42449455486570652363c408880f06de1f9c8488f630a1538867a18b13155e2cac5838ac506f2388473a90729e8732bc84841d583aa42bc96381bf062a3bec5a08f4316ed42be0ea8c09215e2e6a894c37906e63cc26c7c6570d0a4c6c6c75127a3c62cf2892caaf258e2caa7e4ce5b212107560ea8329102247e46838a1e9c432abca888b2a836306c42ec455d837e1572683cf331b0d12267e28fc880fb122403e4aa99a0e2aa2704c6c90af529b67108a6d1c11448e243852d28992d862f08b6d0bca2d824b4c5e712d1446624d84aaa21f14cc17c461d8c3a5bea884cc492986346a282c5050bad4416073920a9d0f23bc7438e789b8b19246e2510385ba102a7ecc1471fb2052a612c49b2512098c612510185ba154258acb1516390d2618d8348a1fb2ee487dcba7295a2f92665c1db1a5921ce36382fb051e3bcc7e782111f823d5c068887319952d762a690171f4e2d742468578a1e757048f150f1820e0932877c679102247e4abb957d1cc618c495e50e98c624ad26c7c679102247e46c792bca1cf1a2456c429da5aa0a7206fcdd301bd42be0dd9746a1531b141784d8fa3c6363a76cced91992138c5334ded9bda2b727b3d3d71d293ac63648ba48963137c2584d878bc2178c59b4d078bc2178c55041d58652203c32b86850a164af484b81d5167a17945ef41d586160752285cd871ece2d9c3038eb083ab0ca4407875f10221dac8b58ed30892195ca0482a12dd20af410181d52cae142c2f28d06a12f30e42f28b4aa123195c3428329257a204455495470bc22a82580c52d0a1d2aa655485e51601423e7b09089a3125b92438c96b10e1420e29594e0a10311f41f148e78b1a17dc473910ea0fb4cac83dd27712393c0698a8f010bb53dde0ae84d09d0f23bc74381f51d3121c62fb86b90c4611dc2e640df8bee1ae433580df0b5918365668ad110e22b2a06fcf7701be1aba18ec6bd063a1832213c0d3051209bc5eb8249084e188a4adc6690c06256c16650758a56147c67d495b92b646c2838c1bd29c121761bc885ca0db192c3238f7704225662834c5ad0bee0c7e18e831f20cf11dca3f4d038a3e14a4584486d82a621b24adc4ff2965222669083791a05154e35d86032e2e22244ad82110aa52a36334858711122a3416650638d0e1a2451e50618a4a351a48cc9191eed417e2958d0c9baf375c6aa4f778d7217dc7bb8fe6a0a7065c62a4f6b8d0e1a2460b4a319ed600322a9c5530649057e0af8183030a1aca180ca45060228c22eac5d509a13dde83086ae86a300f41a84cb784363dda48accb712293bee70c905291cf1ae4b5a83ff26be039477d487990f2239a82dc62729c13da62948f6897db196432d8bec882b1ae42fb84150d5d41661b784c49b2717843474ca399465e7c6c94b718bc2178c5b85057aac616fa829cd0b0bca2e6a828c6850d0e350a65fccbf19c133de2348cf696a317842f18b5091cf0cb44735045a62a4e2c2eb5019a62a406401a9044a09f5a1c2bf4fdd81ce533a138c58d04e23f72651cc5b19460c0460150458b1a3ff2676d71f2e3a) (ReplayFast.packedGroup 6 0xd8439b47878f0e4dba0aad6f712d20552306d4651671115e363886f05a20ca4408868510e20bec411860d08ae55243fc445785a21b1c43882fb0c1a208c4378329102247e434691e3051e1b1c194880f22ce0b4433a88b108ae2fa44c896f72b06179c23e947e88af19d4a32949b08ad22c65f38ed117e5183615b863f0c7a1832438c86f0aa70ca440886850aa61fe447b8525154d21be168882f8d9222c2385c49d0c1b1b5c8d585e72bfd154e16885e30aa60ca4408876b2e8e5bc4b7488090406053c0a987fb2acd154e32b8a9907962cc2258c37509610fbe342868716390b4611683ef05a2028c0dc9747014606e49638bdd17722cdc7688bd90ca61c2c5f0965704062a3487d43ef8aa6196c1f780a28aa70b4411680a317ba1834b2b96e50bea072496f947f1da224e45ec80232a9e17b2168c22d05a2028c0dc9747014606e447b8d87105e2f84b2b8553040643f2417c0a303721c2e383829b174d0b4605186750e16595cb7285f503924b7c17d828f05a251fc1088939126626c401185ed2d4e14b47588549204a540a385c22d014606e4ba380a30c1b06e43858be089d3179c76443158bc2028c0dc8314876341a40e4422d814606e4ba840a3814608b41d88cff00ce065c63f43b1814608b41d888651a150ec611680a306521d5461c42858d724f92051c0a309d20a143298675105e19cc1d88dd3082a506430643b1814608b427483b0905f019c06f822d07630ec41168329102247e48da90528c1b374c1908fa7175a0b3c43844e9850a019c241839e880f004c1cf4285850a08b45b389de850b08b45b38285080e2d84009943109d2183469483210d723e9c5d6896b01d2093408293e48c1b19d476894651a9233b419086b91f4e2eb423b896b27c913a6194881123f246d46218ed118a9101e142880b045a2d9c43284071a5234f40ea849319c2318479f820e880f08b45b38657065220448fc87b90f9646d4621822d03aa4ad4a498637080e31346158f3f09ed0a16051822d16ce0a140ea93df17a20c8e2e38dad256a0a6c5d74285845a2db45f580130cb619e4408881b0ed61e14a7a8c428147019c11683231836183464e84e912b21ffcb7e96ef044e028c08f812121260a1427283a918e1028eb7796fd09364a9497280a306ba3fac14296e5070e58aa3ffd3df178113a6033822d14a2183464e84e92126306a306c3230ca614cc2af8067045a39645ab85e513bd0c8e033822d1cb20c8c60d448380260bf2191cc8b28ca46d426f875d18e2206c2e394ef194909d61bc84b6845b08b413a8a1f1cb6277a13ac60d00ce3124116832304ea120c3ff852f105e19b443790ed0cda0c841678fe711ce0bfc1018f810eda204ca7781971a0121be6098c7b059e3f9c0a98c8105fe24148e894ee905f21bc64247ff8646194c3ff806718920c8c329882f10df065c682482f990a1ffe009901089070bf470c866d090518361168c4900ce4adc8768c12845b3124191822d0a66194c033855f05fa21bc48a422d989208b4a3c8329102247e4bb591b5159508b66248323065220448fc85330ca608b42afc0130b610c8e3ff94ff13be18343ff94ff189209d4033911b0cda1ae42fb832128323f9c35783230abe31e40cb8cea8abf1ae476881d516e232d423b855f1e8d183630687ff98921ffc4178e5d0a3e14a433d8ce8905f0ca440891f90a5246d461947ff989209d45a289df17ca21343ff882f18792136362866d179617dca0c884c987b2c1c61e955b079531b602d8cbc97cb219477d4591855e1644a494b45865220448fc947918922d148da87b923f2524c6194b45865220448fc8591055d08b62f18b44837b06f411649a78b0e269a241c6b909052136190884d0d5d120e32996fb082909d66798c6d17ca120c033867505ce06fc50f8dcd04ea2a3635c906d174e2a3414d870717c1341e278918897cb33cc6368d0709062f92683cc6d19e60ca440891f91e6631b4b8a8ba699e7178450f8c6d98924f7c55b4c498a5617844ef48e791ce566227cc52b0bc213e25a2d1b51689309e342880497ab0dcc39d4b8f88be5ab25bbc45918d9090e1218fa88aa3440c4f88fd91d821a6c2a84b7385321a148ce49df93be18948744b5da86651fc499847913025a9a1fec49d07f90d863638360804b127c0124b158936309a3d0c5f50f4127967d38e6c91a71a4c9f4482981fa20a219cd419067121ce1dd8e108a3b2f5416d450b8d7a3fd2241c1bf2e8d075626f946480cf019c0ea85f71de650cca3f81050e6d0b46a1982fb05a217f424195330b990b46a19828f28fe24cc23c8487130227920eac0670d96142c0ea851d1552396c16848199ba60b3a28ec275143d0b469638a9b1e9e2a6213acd0704ea361a0eac0670d96142caa981d515522b4c7a78abe83ab554c0ea865b17be2cf49038baf0bca3b7a0eac1d52aa64af487782d08a172d7403342d18d122d2a0ead0970cf20a6c40891f92afa449a033c0670a16554416881d51f9e080c28e85c1103217848a48a1f162920665838c3d19fa06fc718451da236234c5898ed11649019e28581d5155e0b4417d828f1f9e080c72e87ff00ce2c1c61e8cf3037e46d473a881880cf1b244398b73037e2c4c28e837928ca284c1a684df22022c74891806696e70a6c39d870722520de42e38d2c90e7)))) (q (q (ReplayFast.packedGroup 6 0x166459bc7bf1e912a562f2880488a355dc596412f98c604bc6868451173a179482f86890eae11445ce8c6305362ed2228c4510d6b0b749f5445198c60a6c097905f1a1a2a548da87530eb64a1c38b8451029e054c69f96590322352a228c6b51c6104be631812f05f6114469f86c7104634ac2498167041e15ac29d8e9f1a95114609789f305050afe59b8ede825f318c6a88b9d2bb6178c09782032912053c0a982bf1a7d04be6318e5b1a7e11443fd812f07f2053c32586430bb6203417f911e9cb7318c72cc51f1dbd392e36382b69c6305ac05096a717392ed6abe8b2c872b2ed41ca4d4f9a9e2ad2716c6610cba303a5f3cd9f205238b45f34d0ba92e342a1a6cb1116360d3456b4cb78c260932284c5092d690f9e29883e68437086c65b4e2f80425b02716c3c9078244da710d56f1c3f2ca40dd8b989c3342d48074e17830e25ba41ac65f057a20d44004dad84fa06ec43f4d0583b655dc13e962692ef1ee48fc928f0b2314a42c841e79a0a079a36dc30b11fd097618183cb295a4b1c8b58ed30db603ec0ba825d12ed363e7d08d87add60f241de8e789b0739c484383c1211935369198f809a1f4a9c6184d0b8cf20ca432c8ce49a0b5a9c173451d8c86192c28e966a92eb25d459f407981ea01e2680c25303ea3a4267fc6732d2533ce0cf8e4b03ea5cd25abd5432f1e06ec5ab4ce989a613542518940996b0f7cb3f4a8982722a240c88c9e993b54d45be4ac3837e2b0a642c093013210ba63fc4c90b6531e614782fb04923f3ca3f85db0836387a535c153254e523c81344a9895242ea4eec1c1208118860098621049917c624d80e106de351c29b8a6b113a00947948653164617c466c8b23151601c43d38d47037e235c39881ff03a645b40918e73022a173417582ef066e5c622f8c9dd138a11942c1879b1a9617c45c94c61899613240d44c499022203c3e5916702a930f621b840324dd30e644e8fc0980700fc07a807497db106434e45bb8b763b52574c13d2012403477c9153200d2ace5598ae897cf3aa41de8eac97cb4a54b684247ad9e511c1234be1803e3bf25e5c529140d2f1e9b390f1010d2efe04381090afd2ee60698e88927f24fc26149939dd65b0c8ba46198322063c63744458c32264a12cd0c5088a43320d1c1a304b235ea460c8c11ee12e9eb17960d22e928c6518879f077224225c1c475203524560d4891496db14c4a644b678a52147c2958d271a764c8c684486b90d6046a5b0c2d123a648225a2c47505f12d0602c803696732f34219486f834a21ba59bc1bf16591546a7b859a8487154412196da96671494591486baada4c8caaa40d78bc6543205ed2a101b6036406b8099012a1e4c8c8869326c602f2301c60310d50d2617d83488b1714942948b7a88eb126c2c584749663139c26c8a4a86331a14873421b801a086c1128f9885a70c641694acb940a0de45034aa7838206fc4fe4a8d82a624124c8c2631e450fee5c9819114490db61fd837f06d925a627084b890bb149c42e49599e760e3c26149278bc6249a1fbc48107ed081600982050a19249e0e094e08c5f1634369462da5de18b431795450b31164e2c185932e5e1fb431794a2924734441bc8d2e9233427c85083bf1f1524569e5903091db147c50448eb8d8e208a103c3f9238a081c7fe8021226922c61f981b481735ccc05c414782962e8c0a34873821210ca437d60d27aa188a42fd44528251abe1b590668c0b5c5c2ee86052c6d19161ba837318f116f635c85f727ca3f9c35781871799154e32286490aa50ba60268390801f0ba400743f787f216f21bec3f706fa1634ad1474f8c2a27623a4c8731c2d185601a948c8c1b072403345539232566222bc3f90b7d0fc62f1907085a3054c77842838d8e0bec286407f85a201fc14185530bf20c9635c85f7002616b42b09011084e0c92141c07f0aa6115c1f882830c1a065c9ef8bc68c1b300c6518c5b0c1a34da141c2170506065c03f874e85070ca440d8785102247e403f8ca32bde3b4c8b582a9089206fc30a833501f6095c0ba80b3050652b43a4892712461f8a30acc19177e324c306c15324050fc622b82d10aa61834102c3f90a62087c25183f126c246ac0c28615085e029c4d0836b0409185630a82051799183622b82d10aa614c410f80130a1915b636288de8467120436285f52cae188c04f8233074108ee2c1952882b323b424086c50a6a0fe428691c5085e014c05382410476188c3fd877702b20daa2a9c2d100fe154c35c8e2f10be18342e3856d0cfa2fb433c456d80fe0b442a985f70c1a4b1c35c847d0c46206c3c2856d1666550cba3460d90be0b442a988eb2a9219d496386f50cfa20448fc860d1e6619d437a86b90bee19ac89e86af059a14ec1f28aa320722a9242fc8650aa721bc22b85528daf1b1471744578ab60b4203fc4570ca601fc16885371c59115e03f82d10daa0b443b382fb0d8e50cc28684572a92217c32d86d690bf399ca328bf08daf552422b8679102247e436b946523c6399a36bc76b23f2581488481b910bd143629883f9056e18fc31e850d1fde1b5c0c285fb06d62f3465847678daa1204a3f85fb2d4e3ee474f407f80fe0b4433a88b10672191433487670b9922c622b886f916254bcba3407f90de01fc22b82d1258e21c4a858b8291634b1c5a048718bee) (q (ReplayFast.packedGroup 6 0x3146f0843d087210dc86790c5218e13242658986818b432c0628e810282042c864856f1ff20314740810b2192032c86780c7218a1cfc7ff40c7818e1d5a065c0050006432c0628e8101963c7c0a081032172095c80f8ffe833701747828450818f432c0628e8101963c7c0a0810b219215bc08190b9003a11ac60186e90dda1c7c3da8a4f219e1ff4063819b06620ccc86086ad280657721a8c437218d032e0628e810076432c00e846b021643242b78e570dda1ed40b2903f06a2430c1f58401080a032a1f5c46b0216432407580d108ce3e2421b86a286a3031474090cb007611ac72b86ed0f6a042c864856f003a034461e86f0818b432c00e846b0216432407580d102023c7c2b780c5218610340b28f89207e162c058827fa18e13c421b878707d5031606290c5003a03546f0835d07a631fa062c1011e3e432c00e810b219209fc86180c508021014863835f0a1211fa062c10b2192432c00e877f0f5a1e8c0808f1f1f120344062816509e20c26058903e84ff040478f810b21921034bde877e8197413486340c581a2402c378401d82164324866801d0ad2432a00ed0cd018a431400e8f1f0116018c08590c908d620a4065810b219210ec235827f1d02041c85c825121661ff43d792730ba65a64863427f82ea042c864843b08d603ac06a827f0f5e1f542338401080a103486390c32456398213fc03b08d64a3448240cba19e018c235810b2192032c93687af0f5609fc3e985eb017509fe23592730611032e045810b219211ac414401d818a4314866801d218e0404740810b2192433413f80cb218509fe61e87ad0f464012065d0c706b205d408190b900c6042c864843b08d603ac06590b322961402065c053218e040c080810b2192032c96e8e811d2a0d4483740cb86b2042c864843b08d619fa00ec10b219210ec23580eb08da018c08590c9087611ac3d787ab24e609fca1f801c818b433406584f5218e031478f827f820609fa062d0cd019613d486380c51d02041c13fd0b904ae094413f90ce818b13d486380c50216432421d846b01d6231437186ed0fa61ed497d48c5807611ac48244f58216432421d846b118a1ebc3d6928d0f4613d485c8103020e3c7c740803b120b395c86544f58216432412a82572182433c3ab83eb09e213d4797903e918b11ac08590c901d6119c2028f1f020654b485c40cb82164324866843b01963c7c08087fd1d02042c864846b01d63a9402e87af0f564a3400e800300e91ff6235810b219203ac23647578266430a235c10b2192432c1e483c3077a3a0486190c5020e040409990b91e3e433c2b7825708d6032e86681750196017c7ff446b8216432486583c91d02041c85c83bd218a0f0c8618133219e095c21e856f02023c7c04580eb01a23ffc02f817108d61014378cf890d47162c86340cb8216432421d808b01d611ac0658401080a13c48c490c68c734eec81f45e5826643122c5c165207e044c7d2427f8ba642ca085c10b0c22433a085d0cb0b16430c08590b904ae0424740805d020a3c7c01d808b01d60f1c72b86e304fe433422481750fc509fe08481051e3e162c8618e8100760f1c72b827f08ff059481f427f8dc6042c85c825702123a0402e81051e3e022c07585e501d6042c08481051e3e162c861827f01aa03346f08447088643148638365137211fc98a91ad1f1213242d595f113b109fe37587510dca1bc494690b904ae3a0402e8e9520de01041128f890812059413f90c7207e062c08989fb28be1124866458b821642e412b81091d0201740828f1f0076022c075858b218a111c86583c11cae1b8c2f2c7e302e23ffa2c5c3cf01aa0d748d6810b2172095c0848e81020a3c7c01d808b1bc2432c0a0858b1ffe179422190c7082e557c7c445e582e20d7407580cd1e2a407c74a810f18c22d022c5c1091d02432c08590b904ae01740828f1f011603ac06890cd0ad611240ba80cb02ca13c47bb903e88a31eac9e842f184f61da4179411b864203a2079ce550a2e03cc986811b2ed6390a103d521289103ce17880f305f63954bb7858b29fe552434681c1254e1d643f58e43119616541b78581040d0bc672480130b150afe5448a52825f04bc65582bf032e352a15fc2bf05fe04bc6558c630606405c6ab42bf98c646d43a99287120a053c0a996591a7d06be3628013174904be63182bf1a7e04bc60582a10d12054c2288d2b092606bc6ab865f061620243b687710ee61ff43e7883b0b02409c1f288c50bad06be0d782f1051e17dc5ae41af88a234ac15f8d3f02a604bc6058d4b0a8e355c35181af1209114615f8d3f05e2354417d812f18162abc6a585471aae1af44118d0d0bc2114215fc2f1057e170469542bf85e235444f982831a1a178429382be88a304bc6058c6523963ccc59642f19aa238c42288d0d18c617941788d4b173a04bc60589f30bc618e44388d568c7314942a388210c0e34fa228c4510bcb1a246314451973a17941788d4b0a4a1d5c5ce812f08a2302a178cd512bb62e742f1812f18160a6436486391a1a2ed472d82f11a7d396e5ce812f181618e468680a120be318c0a991cc8c73318c6a895db025e302c14c8e3124b234fc28f8153055a18e43ad4e3198c61a246a895db173a178c0978c0b053234ac294905c976b14ac2008d2b27f6166615694f70eb6) (ReplayFast.packedGroup 6 0xec37487c709da12b409340b180925b2204ac09500be00548628009218601040018459030a517c28380b101d2431c09684f1049e0244093814b02e2012404183d7219210dc07e95be807700fc72b4015808200540048fa8802b3ffc00180151e3e486c1cb80092186010403e8de109aa15142a78013016215d481f81472191005600a80410012026c79540159ffe0054863843f000602b478f80092186102486583b900fa1cf412d879509e2469c9bd92a3207d005600180ad1e3e0e5c7ff801504b20594b87903e802b432c00490c3077201042b2807d0e7a1e548d387c726f613bc81f80a30226504a004c0152192002486290cb23063a041e080152192460c7408f571e3e015c03e8fd70dc61ba492887c7007612b4095811301d63ffa01dd0cb0082159403e84ec802b002486290cb00fa10e41de803b0f563ffc0b880148077002486287212195002686580410aca01f4092803b1d020f4cb5c84ad1ffe00248648579018a13b43e18f270a8a494405880ea80130494b5c804100123c7c05d81951ab6153c063403b808200ec86484810177015c774403b80123c7c01d8125219601042b2807d0176100420290c723123fe421d8545219902ee03e90cb07923f5c37687b501da01042b28467087610dc86690c728be11fa004d0cb00fa000c0568f57083e100486490c7086e04d474080f9079202ec3d787ad251a1e8c0048074826b015c00183d30105049603e8003021e044c7ff903f02ee049478f83d125161c343da80bb2f123a0205dcf572192000c05690cb0082159407c83c901750496089847e8197432422685b28177100420f835108cd01060928041000602ec20d80ac817702ec740804107c2032a05dcf1f0176430c065804107aa43141a983b500fa3f5c371878f0c22410c8674125a18e02ec861804101960ed41ea83e121964314740803f2d321e643768e56817701041ed80ca80834324865856f0176430c86590c901960ed403e804107a643147ff843902e200543d58720802b1e3c928839d002a4a2a020d0c90176430c02b90cb01960ed474081251e3e052c020412581fa000c0568401083e431c21b84670f5e1eb494687a31cae002600483ec80830104092847e8177432c86480cb076a08548668fff02ea03f421d856900fa09fc05d854109e204d481f937b0e1a1ed412a413580fa044c08c816308ce060c3d78f072182498c187813484ff03f43eb87b104ab046423342159ffe4324865856f01fa032c1da8119042a40fc089818528be09fc0b14215a192046406590cb0ade03f41da819b80fa4dec38687b508dd051e28a83a28233000c200840d015a3c7a085c2991a66478a065d0cb008250dc52b8003028d02e65d18e80808301f402090c9219602e406280cb0216052c52f410b808243242b790ca819702e40018ba2818b000c1e183c921863a0402b80828173010406290c51e520ed486590c9095a01f400180ad1e3e02e486183df1d0240f43e3856f09d902e61d18043081a02e2062cf29076a4324256807d00060f641e88e8121864c6c01f972d231202b437290c716be1e2c08540418006010406290c30196431c1aa811921ca584c86690c5095a01f486583b90d55046606280cb218e0ed48618355095a01f476391db1e3e010c204837b0f121e343c786ed2d323f5c86283d71d01032e86580410006112c24780c5263658dc8c484bf23b63c7c86283b5218601f41f086111d02433c7eb84470dc61e3c7f440c587b601040018eed218a432c02b807d2b562ee44d890c728b63c7c06580831d0101060018de1080203140128041218a113473484250706015c25d8f1f235a208c009938f010641bc03e8e810c3e42e474a82250539042e1aa837a808339a420b90c7087e10947908f1f0706018c8658401095a000c7ff810b00820f048a38e8080833ffc03e8003023e052c9b2882b20de42e402086f30dde498c782937b0c724302085c35900fa016c355969904b643343ca84f1089e158c8d3818501d74dec81f40cb87820d6421f867f1fad031629b86951bc242b203cd4230e9d0076091804f0195000e0628f1f020226740628f1f02023a0408190b90006433408590c908d603ac859801d04723a5403c83670dd903ae02e808f04a220a200ec01d01a606cc10a40c59f12031406880c782ca0c22062c0c5207e031c065c1651e3d031e001801d018a4e147c48115248d031600e80d12f25000e00e810b2192000c861807d018a3a04b9686e30dda49443da90cb1ffe4dec81f81190ade30f4a2f90c6818b040478f8f8902ca4ddc81f407d8196432a001c10b2192000c21e84390bca433a001d0cb00060314740814100f9031600e86470c9a11ac08590c9019a041c02690b90ade134c1ae83d312f658ac90c859d0d3e1ab42f990ce80fb000c7408fff0216432403e870d0f6a4f4203ec171003a11ac08590c901d64194412937b0562001481f927b06620312001d0c1018e3a0408383452196031c740810721720ccc12a817300063c7c235810b219215bc03e80cb827a3ffa03ec08b0e36254449e807d10a9031e0b980031e3e022c235810b219203ac02e803b2196031472b86e324a21f8c18293bf1ffd000e235810b219203ac08081031d0242e4199817321960314001819a818b15bc0a093191cad007608590c9003a))) (q (ReplayFast.packedGroup 6 0x28344fe80412a6d1036202885914151016bcc83fd880a284436183fd1426198c20689fd05f62db44118a09140e064c4ff44238b9605e2206c9ff141a10260e085e31dbd0ff6506840913fa01042f183fc881310145088b6d14120becb8980b9140e282c249853d041e27fa202ca0d080a284c34283292aea20444fe897705f623ac5034405941a100e365807e87fb3b7c4ff43ed87da085450243ed941a171450785cb02f210042f0811d132e1fa42978c6514110f5ea9083d687d7048408f83fd12f621e21efc8ab23c50f6ea0c887087af178c4ee4247a882091a007c0db001d0db624f836c879b161c31740bd85c202f2141d433050509d6293827486f7190c1bd43cb8cf61172008c10500210e8e28d958a83a7074c7c8439d807a3d921c1cfa916290dee31e8dc486cf14a487941938926054c1079023220d05e60bc8adb0326065c57842df8d262d120c9c05b15f205e456d8359111e224c03282df14064a8455a8d4f06ce2bb48f1810b0ea647e40c5819322ce1e0440094b7066a1124130921105660d221b3c05b02f22b6c1ac82df14064a846a78ab50d822be429991e30ea615ec8b3943885bf0dec0bcc35924fe0b7c578835923e62ad48f18753250e1d643f585c506922bd42c1836702f22b0c2ca417980b62be40bc8fcf04065ba456443678692178c2f08a9f0ece2baa16fc191140505e602d8af903920d9c449888f03720b7c55a821702f22b6c32f82af0ea64a1c8b38ac906165ba435282030bce31e20bcd5bd2b7621fc16c810b02fe1124130817885bf0d6417082df14060dee0c78ada86cf016c57c836706b21afc333868286cf2ad40dc835906ce280ca2c819115e10d9e1ac836724fe2b6a1b3c3590d7e56ec43f85e704f627c4311435995ee016c57c83290eaa2b221a9c03d110a34021a8cce719b63b44664434998560d441a48c71031e298416a8bd119c20d2463888d510760d44a2e853b15e61afc0cb8cd50af617142968cdd10da33321a4c35106924a9c3a9875f23e60d446708bd115e61b6c2e28cdc86930d24670835317a20c2c0dc8fcf0406244c7c0435383720b7c57985c503762d941478ef31f9e263c7b3435199c24adc66f4349ab6a2d921a2c01301710cceaf58c0083ab03cc0ea8094861f0b7c1a4430982a63fcc96042b99f4e004c35c85f71fce1584213896b0b7909fe7f395270b79096ebb8892e84b33c4c043967f10e507a60f485cb18b2315418781e929de171c62b41e99252315412d827f18b201fc1848a3f04b2589426386530a6e008401882a305f25bf4b7782b9137e07a45bb971884b309fc62c867d1022096462a430f9022096612c88d686130c240c78c18861309fc62c8c2909d6315403f825b0d8e0c3c5a482fb0d96316c19488110f72208c184430faaea20f462d88111dc219dc32c8c5686130254079837512d109fe2e28c2918aa096c5688c57131209fa182c1bf04fa20f47b6427f8b0611ec04a425d86e617840df83cd1e65096e6148c55186e0dcc2f08ad1037e108a12cc1bf15a109561778f72849f2a44121c1bf1421085629b894a833714cc4cb419588be15e20bbc6110af1052e308857e828f14ac54a41358372028a096d2071532070455f4125aa5e2cac0dd8b9a80832a9c0204119aab2065c5ab4117898e264208ac2dd048503b63298fa91f2e126c7948381134e443a075c321175a2f32063c1db00050316b22923b12e502e629a94bc812b34740638cc10172031464485c51a3e03ac04a8b0b064206fc05c8667134a3f9c62082ff254e12a48fc8fc50f0247d42de40eb81722c2c66080c51912171468f81bf01e6348c3428eab19d63104a5794770406053c0a987fb1a25031605c91f3012b2c2c04a8b7b01722fa407682fb01d658f468e81bf051e0314122824d2d9e172c0018cc1131e0b8c737807114e9044e21a8bc681db02e42e28d1d17d22c2c0768f370ec103b66448be91616347c4e78c4081d7171405c40cb85320af43ce8760818b03148f980b8818b2c2c5f4963d018a29d414c80c7198201c43ef40c78b9602e2062cbe92c7a510405c82e3000502e669080b127be2fa2058cd210162322462080b90bce03142fb8d22818b0c0c8b540bb8cb2097205ccd210162322462080b91a46347405d82032e22347c32c83cb161502ee69080b11912310405c8d231a3a19b44d280bb0bc233ac1908e3d0b7a0bfc13d94868177348468e8a1f161502e668e8c4106063b4c0ba916b0652206c3c28335133e025422489a304ae03ec908881123f242ea058cc411a421b2c95b8d22812b310410b809516160a6cabe87590fd61714aa68d1e812b34849638d1c80fb0f1c1e49085230a422a020ca210376283201dc5350145007632c8e2c802b2c4c6658bf08007000c7c44009812210dc201918a80073ffc00a90c51bc2000c0198115022e0024864844d07aa16ca004c01d1d02000c089903f0012430c03e87092e590076001803b0082002486480fd2186046400e8113207e15940cd403b8006045c08a8033002a43146f0844d07ae16ca00ec117022a00cc00a90c50012430c8658de1076a0f0c06540038012430c8658003003a0ed41e380b8803b0024020803b207e007474080491f5204aa00ec06b0296007201dc095219600548628009218601042b2807d000615e40588e810296) (q (ReplayFast.packedGroup 6 0xf7c58b853107ce0cdc092820915a50a1e9f082e3023a066c05d82871f9a0e24270842287132274586879b1546004c05c83fd08450a1e9f082e3196a02ec08e85bb03371994328812709ea126c79480e10712066c2d596be823b4f8417180bb023a0a1c2738422850f17149f0866505c60a1c2e5819a850f19942e5828707161b447e6428782ba066e24f84f4823b0a1c8f9819b08762bfc8f187590fd604720cdc5cb27c20b8c8f9819b024e32bc55c8afb161a0e2c36885e11b4651f21a0ce751f390a1e9f082e3017612b409385cb02f20e2c3688ec284eb44843198274823b17142e58b21163e04740bc409b8b8a026a123c39100a6093210dc37502f5083e6a6827083633bbc126409b8b96026a0aec49b254a134c2b884d0815745740d881ee813719949f082e323e6026c8ae81ef288207c4a238021006a38bc06980e7010a0ecc26984d50922128c29d80ab048e086c2dd8271041e2872055c0ab0026091204dc287013647cc9f082e30cca13d40ae84d30922128c26a85bb0a7609c4107834082bb5e1cb3f8f13010e10d47bd80d109a6128c0ae84671462001a233c46703ea3e1409e8f4a813719949f082e3093e13b404d449f84c6049cb1596c681b728cc1d9409b8b764f8417191f3050e036c3328651254a4c5424f809b14661ca411a842d1459127e13891b50eb61c5c51983b32c56170c6c480f302d6054c1a0ca8103b628ba06dc66527c20b8c7a280db01aa039422c849f09a2362424d815d047a11ac1a08e33128a4cd224fce2f00ae1752143c66527c20b8c3288287098a46141ae84a9093e4b22254d3e105c659fc71b8f951f260f2425444c5a7c20b8cb3f866509ea38dc7ca8f8f078212a60a08006850f19949f082e3098a12a41438007099613d69f1812689535e1c78987a7086a3dec7c3800d095208947ba44c5898a13b6043808501aa35fa262c4c5000e13b4b1584cb2d8e049a276c263099738dc0a08f94898b3a2c39482631f1a38dc1e38f94897f149c0df85e106f21662229c4a308a6590225dc6610fe254a42d38491241d12a67c9800d1f1e3cd47c6449f8da657c223fc24d00963bba23dd4452751109e21396d488e345448ad85a121d50a1e1438e85078e0f0486a446fa36a07a2236c97d01d21ac4134862288d7229c7da81fb03f23dd2233cae91f5911460c7819118f910fe14c95bd060e438c0fa883488772f745fe843b179e10fc228445d996a1e9c952445186e611421cac375072911462f084011cc6112e2cd87ef0eba0aa431a8631265d111e95381e8887f06fc55e443b80fe172c60044398b6e5102213c0310056131c5f041178126491c08b80ac874b160c4934271874602ec13881e9084e291c3428a41081a28e42e58007042a0e92138c3a30b9629042138a470d0a10e4ae78271087306341d142718872085c138843b095a146c1fb8a3c887710e451d84570a3e28f221cca390a5628e40038a4106e6109c5238685074655040c64427884e21940f444278a4a0e8c2138a390b9617140038a4314823aac6e99062884f0f6c21c43a394820e8c5238a450652204434288532aea2854009807f12ee28ec32984270a6e03b487f81e90873065c51a4427845a28e21d1ca451482109c1d1411b9f4e2eb408d43a3a58e2854009866b10a65d4451c82b90bf240420d1c5831e6606fc77b418d800e068c1d186510b8a288c05d81c9154e19944a78a2717ca1a1432e930d031a363c30f84811432265c1c583731cee3aec851418d94464c54238818d1e8a0ecc50e823f1f521dd45368a1b052e124c91343a38a6a14cc2968edd1432286c50e83a30f7a1fac08e85c51445068e1b480bb000e06fc0d1843907163b7409385c51efa10d430a8fcd1c7e0f241e08fcb0e523f1a21cc0bb037e0e9421c8a4b0796056453d977f14e510e60df92a70eb61efc3ac87eb06ea1cec2cb868d1e910e9651d837504a314a40bd41a3800e02ec0df865105f603747f680b91dba05ec534892d147505ee0df82af08ca2cdc3ad40078692001c50b85e30382019437f8a370e760acc295851f06de296c52c84c514b9001e02d8a67000e299451b97150175001e0038a4905f6016c53393350a2e02ec51b81bf1dbe178452c83a501720a0c52d8a5f14ba05be37c8b60800f109c21c8a6500ca001c50b85c50bc6298c2c180bb0dfe05a60b4822e800f109c02d8a67042e28dc42d885706061c7495394af28ee1d643a9820304a205bc07d873322ce595c531865d277247ac2f4817b242235ec0d186e3000e01d40ff4439884e016c53395ed146d109e0df80ba881b178429188f2880b1f9c0df927c87fb139c270809487db394c74a80bb862a02ec28b894b07f90c5650880bb0d1a283418a8a0f117a0dbc1f683fd979602ea1f6c0bb263623b218aca1101761a345068315142623dc0dc80bb014627d44764315942202ec3468a0d11ee06e405180bb14220c5450385870e1623b218ac0bb095a149c28d80f3140a496450440bb862a02ec50683ed1596281c50285e10b8a164c50743ed87da0c565088a0d01760c5450240bb880a284405d86910d261a544ff92b72022284a05dc9ff080a28441fe8a01141a4b1c4fe80bb14163b446d28a068177283403f92c713fa21244228233109a283c05d8a12880b19442028a0b0a6a157c2068a130d0a) (ReplayFast.packedGroup 6 0x57e0af88d90116023c49b8e9b0ede1d1477f89e882bf057c55782a51365098e81387d10e32403a0afc091011a098c00c89c702be26cc163d0270fa21c64144c08b201d057e16382630032271c28c82ed13f21af4329808d0122023c14484fd09f6124429d856b0cd606c4359815f206e412a144c01905110bb613182c70032271c0468091225a0a263e8877305110b369198e9a858f00644ed42638032276c292826313f21a14046808b058e3d4c46c85e313d10b1e15285c113650a96046808b201e1c3c94382899d3624da131c08d0116098c00c89371d361dc438b852502d50a1e807889884c7023404589db04c623341878b6d11f6262c29591cc84c7098c046808f291207a2131c1bb1149096e05181b90c4e556c2f0908283bf0c5c3534165a36a09c20a6d55f07f23b92023c01705ce011c014814d2abe0d8cab084bd0026194c34e860f0bad011e0a680470052005c24d8fa903be048408f931b04b6098c14389f7202a2d7cad5816306e63cb40b29054850f4c6c09080a3007300e40e64263a31238a426a91b30105096e1a4807f19b2065c63a425586ba557a0a6c01705ce4a94014849b008e053412a8029254a5b54972816310f9095607284d51f6213420a6d2e5254a40d402382010052005c4a0814d030a21f444882ec829b4b9410090350ac6116400b8fdd253a250401492a52c26126c2609785029a0e3c02c804d01462f9c0a4414d86c6175a023c047040202b40688029093605347d4931b107e56c20a6c0ad0052004caaf835d073e135424d802920ae46ca023c093040200a400b849b206a053417692e5254a011c213939700a6250401b835d09ae17320a6d0351d46005c0a681de8403194c00b81b10649077e19b807f075d06c6329801704b6048c01480130d7a142c41196fb07fe0b342e641238ca6005c00c8324822f004c4118029132d011e61c92a48053004c329811721fe1a4c00b8047022e00a4009828f024506ae970824c82470bac1a7411780260e7c01483af008e045c0148336822f005c03f4047808e126c33283d109a5011e9528047005245b2023cec70d2600a400b80472b6600a47948fa904c6011e14780131d8e3ca4349801700523b5c122824d22ba3a8c1f6804700320bac1f64047ab660bb2014c49b00524c6c9528fa91db63ca400b80130072171c2e59431121644641d4836d008e045c1448291288e25ac4f282e7039a587c00180a31b3e0ccc30f8cf4822f00a49528f29263600e4009943112164464ad183a91d8e045c2e9824917ae476c0ef411780523b1c349849b1db6004c4d681b0808f00a49528f29263600e424d80132862242c88c95a31d8e1a4c76d828f111624e42e989ac807300d401c40298b96045c25e8029002e011a01cc58f0071045e1bf80130ca61a74a188d990c1e245a014c0130ca643fcb53837f09363b6c79480130a5e12f408b802d0051045e00981172062084c7978037028a59bc1a64117839a06ac01cc2130071026602b802a80f324647c583c514dd00ae143812280530734816401780560a8c1528029002e026401b83652df9005e015864b05460a94014849b0bba025c01b801706ba59b200bc02b054a005c24d8653022e19cc03c4117840200ac32585dd012e00a415182a5006e19cc00b83eb2dde3ea42eb80130bee250408b8cb6840300ac1528017024600a600b865300ae015402780290a6e18842194029802e00ac02b80550c96013c0148013049a0804763869324020b1c1628cff2312184c2eb4201802e0154051804f02423e5c77983368053004c30e824c802f00ac15282a30c9619cc009820104aa362c01496fb2a9e005ca6a4255adfa00ac100864b09360d1c8c492a5070e5b9482240398bb200e42ee420180560a8c1528013040240b401b841100560a8c0098201205a24fa100c02b05460732019d5ed186900ae01588630b1e19cc009849b0ca64a941e682e3070e073481685208057095433988630b1e1634015803304f61604009849b0ca601e481689c50a42015c7cb80e104c65e6c1d781bf08ca0abc46b87590e62172c3f5820103fa16542f08451000e0f1c0e9426381460cda019c0130936194c78489c50065095601586730026126c3298079205a14840278ef28057218c2c785b90ce6004c143802b04aa19cc18d838284ab0b6cb80833c80673c2413189d9112e048a015c033005600c424d837705c612ac37e85cb04a90dde1528033003e00ac018849b0ca619ccb558959279e17521abcae7032e2c8a1a6c3d32d55095615280310ce60954bd5428785c60a1a19bcca120550a1e14384a70066007c0158f9f2daa194c29b89a718490b8e33983d12d550a1e018802b0066271433996ab07a22f82140c46b069908260fb90a083bf04041f1419b8b060fc2066c0d101a60334149811d88ee0a1204dd6cf288e091200cc09b27c20b8c08e91f30336227414385c504122c3c55c8b0d23c61d643a987eb00322a8c2f18e64803322749f091f315722c3458785831132225433282e301760cc410b801316da2c24343952909760d5c24c81dd03be172c0bc8377051e006405c875107fa0a047d642098b8a0a1c9f082e3017604748f9819b0412004c5b68337157e2c5cad780b9163d0cde1ba84228413172c9f081c905c602ec8f9865102f213841ba8f85157e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae58e83b5150a579403884eb09ce346c6a18d37003234f4a2c8c9b163a0b9400b83051719057e69b868309b21a4c5c18d1a82b3174c2164123895a048c7b48158824712b40914159963a172c10d8cd28247346c7b48d431da209944ef86790d16045e4bb8810820706ac4b040c39aaa19ec6a340c19a4e13841a440919b56357409f8d9081172a4412780911516022c538852304e2178476f408b849e0e8c0458a25062a4a9c3ac875d0fd603041fc96e5025e512454840c18d1228940488a8b1506146434785e31521022e0488a8b01162954363887505f6143436a882315062a5c53c8271254e1d4c3e482d08123022c52a882f012102fe2f19449025e595c2fa820304564cea048ca9114e2178418a8271037e4a9c3ac87eb29ce04bc2e38bd5000d022e1d1808b0122577c5388a910bc2090c76f409181222a5c2fb80c104e20a6c0458a8302a602fc13d876905e9030617f8e3d060102fe35c833125520cda048c27101162a0c047c303011b054c883408b8116374c54b408b87462844181829b1f7a28940458a710662056419b408b81161784548408b86060a6c7de8a25011a149c045865314f1023634293fc8117148c0d78a8a802302fc008808f1022023433c86270652022c04889ed045e22d2048c0bf0022023c40880910cf21964498867d2a464b1c4e884db09ca26a4267805a817f00440478811012219e432c89310cfa0ca405f88dd2a46233426d84e5118e133c46140bf8182004404788110cf219644989523017e171c02d40c18022023c40880910cf21964498867d0652005c4db84df130502fe0088091011e204433e84e509be19d405ac017016102460478811002247a4008807f1201023e3b58e9b018247e404788bb0122543c00b88e081231dac74d8103037e221a047c76b0e82022c0478eff0205023605f80b501220044046808f022e01fc19486cb0185045e05f808d011e522449540bf8022045c091801101220ca405a89ed1dc202fa091c1bf0022024419480b50d9622d208bc07f0122240432d86790021030ea44893a817f53bc4984091816a2044048876b01821704081876b0e82022c04780be81831dac13187110511024640880c110221dac3e58123037247e4046809102be1b2c0818117073e030c48f893b225a07a20afc01100fe543c48041238ed6030408186c70245040e74d892a81831f2c3b5808d0122040c74d80c08247004406281178ed61d04045808f05f602fe77f80be82071dac13140c59046028a061c8110ed63a6a060d027123d02fe74d88ba816b023404780b512ae06fc44640b5a912243a008c1030022057c4468117117e02d42e28957126206f43a39448816b00440af8117117e178c4ab40118022045c05a8197119902d60088117020602d406180bf018223440c7884b254222dc2e2887b12623ccc0df81db0cc2160c3ac87eb0e661fd448881ff0b4e0eec99040118116023c00880c5032e229409187150e8a3bfc454412391020234045828702061b04046808b0a6615ec29d8123113e147c0b541238cf6445c45a40c5837609f4045808f2af208a2008c011038206ec45440118206171408b81c902060244045808f126200447888f1927ae3c3c2e98f1d0b423c5c2e593148023045c0e4812302be0244047929b032a004483f93d7031e41dc42480c51cf5004608b929b002205da0cac5cb020505de045808f067e4c5403c8ef50691048e16a8102822f040c08b812302ee0a940af8195058e02540c88860858f0b1c4dd894d0332219a0cac103022e1adc3c98177054a057c0ca8095032e25220cac08d0116403c163871328f623d20bbc177054a0b3428f891e82ef045cb44808d012205dc38787c9250e065481382639d36246a0cac2a51d36247a0bbc2a5011a022c0ca8177201e266a0cac15f011a022c807894882ef05dc144818f10c105de08b8103011a02440ca84fb0a7605dca8c419582064a843e691cb051222644788f331351045e152808d0122022c0ca89cb022e098c4db411782060bb40ca89e10d82045a0cac2ed032a0a944dd851f02be254c081808d0122023c0f48309092218a417b8665255d0b1e0468091058d0656152815f011a023c0ca894d1382247c960876d239642ec44f419582061b0415294550ca20234048808b061e0654009869d0a66098c4d441958a3e0234048808b0bc2208441387c90f5213ec209853b03290c3e18b87d10e32004c046808b201e0c3a18bc08d0122409c009830f82061b04328869d017214cc4c241178a66045a176c15f05da065c4b242ed832e0a940af808d0122253489687d10ee60bb2152c2cd02be243c0cb82a50cf60b340f442a5859a24ec0af82a50026040c046808b0d7e5bec4a4890f1c323a6a152c19702be023404582a5121e3a6c3b88717201e252422b89430a5605aa152c103054a28ac0f442a5811a023c96087710e2e1db48e5808d0116403c08182a513a226a42e5815920ad0a9685d88a50206172c0ac90571131040e0af895f0206065c4ed4103854a26cc329815f0206271c06e82fd0206271c4f4808d011e056449b89950a562482081c6c5011a022c28f810326221f42081c51f011a024481384fb136614ec75040c5820603120d9c1b32c9102be20d80ae85db3a6c487415f8032057a144c08d051106f6045808f0379) (q (ReplayFast.packedGroup 6 0x44f418d808928ae0c7433483110f41022618d913d011217f433486bd0c160c5218dcee122790c5e95480a2862b1af4358836113010c462ab866b0bee52ca187c0c51fb50bc630d826a84b72fb431141598c220562121c357025e0ccc0ed8197178908dea4b80c4840f139426c8d1883ff263c77941fda0f626d20cad4b728ba112418382990f0a1d7436f83352a1e470407d817505e1047695c81fe80df2b7464581bf062a32340378bbb00fe323c08e950f0ea61d7c56e86611752477a08ec315191a0c3c56e406f832a323c35f806f023a1eca0cac0c5102247e49538c1480df2b740378c8f032a2eec6458207109a0c5a0cac06f191e322c18a855d191901be12d8c8b15ba0c541038243254232345dd81db037e198410b8583128e0c3c0ca8f37192201bc39887610fe607f48ef83a704ae0c442f482368487081c2e5824314962b74635807119160c546468583037e0c9418d833f0772119219fce7908f6390218dd315067e18541ae831a867f1ca4b158578864b39fc23d8e46863708fc18d420799162d4c0e08315191a081c56e431b8c8a39da18bcc912e2a305218acc8b062e30542e28c8f018a20448fc8315254d0c5e645807f0b8a323a18ac1bf15b90c3e2c186611e6e1d843f991df2b4e0e9a12dc5cb18d504760c880948237139404a40c58236031433c8329023a19646a986250ab6096a08ec0c52dca0474187855b08a50c3e40596e52cda156c8c4411d894a0d94b36411b90ca031606286cb02350316062811b8236005c33e86790cb20ca408e84e5061e171c5cf92c71aa50c3e1a492c716d504766a492c71729046e33e86790cb20ca433a958d0b8e2ffa062c67d0cf219641908bad018a047404a84df00b6171c6a289d7258e046c23b8b9105220a1208ecbad1f4e0c8433e86790cb20ca426d84e51e62171c4d7830f12d60472187c6752d964b1c5bf40c5802e19e432a849b06121ae417e80c48613194c0d495cd23ae130a008c01121b90c06008839c8103004404042f780221cb2178c0111f5d0bb6008901e85ab00442b942d18022274a166c01124c10b1e0088700856b004495542a580221b3a144c011242108de00892568307004492640ed8466173204ec09d037e05e204ec289030608dc04e80ed01450a26bb9813900b63b64ab9423780b6342a0d3cd0f2bda2d0a0c1d13d0d8a04e4b2b96e50bea069c30a81c9039a08dc11982110462015431189330bda26c406e85490c7e2c040c195d52f4900ae7cb802a850f22b45a7427d8e6a07a204dd441013508be29685451c11074e6aa8d470a8e317a03ec22f03921714ab3807d163208bc03e8aa50bc64cdc3f7875d254e2b3a03ec07d0d3e006411796512476591407181d3088a1adc331846d020e363a0e9c07d045e0064b22869f01c609f41da86b705860ecc01a8023174e20b483c81d31cfd09f603e8019045e1a7c07183b50d6e198c2e286130c3e0724b289645247611b40838d8707664c541c9407d845e559c03e827d0bc626f213ec27d0d3e08bc1438aa52ace072407183b523220b8450e8071072a39fc22e8b78850f1a7c071919105c228742738865170909f634f822f154a559c0e4807d0b06038c2e2899316763cdc330819503b61fcc2d383c120f101f62e28019045e1a7c0718c97171207040e48b19060a09f4035908d00fa360a136c3dd28ad08be3319419045e17dc7f381872a31098e1318191031e324a131ca4d032e29f2117c22f049f3e9c331896b0b7a25ac35b86630ca2034c300846d22ea09bc0098fd3049108be432822e84872f9434d811281b73e9c6c280db2c3d08be10080130a724c32115c0191e0506be270839482ef480400c82e4826b1d4c34584ba81c7048c09a805b0b9634ec07185cb045a05dc07994190b8e04bc2fb86b91fe23e9c2d6856104560a1448181ae845b5064066873681c7016c2e58d3b1896172c69a94190b8e2c6c0df80e3193206bc336832118a23fc4953840d23f233ec3c0827e835f09cc0d740e38b962c6c0df94190b8e04bc83486cb1716038c0d5422b939225ac5c5819b163508a63f594e7163506be0978b1b05ce031c5fc4135826a06bc02d84031a623b4468a8f2913860ec405141af80b605de243854d0af104d60bb805b035e313409a92a70eba206c0d782cf29de34e20d7c22918f617847b58c17035e55a42e392bd0cb2325a114c229045a30d2114c29b00fe19b419094191fce239c17f890304060bc414241af856a19e440891f9026a4a9a0bbc05b1e5206bc62685c7189e19640bb816a835f0a6c0de81af1612171c0df87071a2d06f668a81af9da21bea0d5d50f1ea105ae33c881123f24a9c0b58c3e82ef06fc567415f9da22c22091c1231a86057c2e58cd28247048c5c692c71a79048e0918d3c82d73b4415782652501048e13681232e8e346c00b8bfa82bf057c58e816b1a8619f440891f91a7a06fc9538c5282d7171458e816b00e22a140bb82d517f505de0bb8b1c82d734f458e8d4102d62fec0cac1db1e6e06fc4b3416b9a7a2c740df816b171a34f458e8d41055e1d643f5891106ea005c68d416b9a7a2c746a094490fde1d74b118c5282bf057c6a184df09ca346c69b8fa906de34f403f879b002e2e320afc16b163a057c5fd81779a7a048c68d825d042a33f20afc651139a4a8433382e102bd) (ReplayFast.packedGroup 6 0x116003865302365c8a01ec03d1ade01146b140678ca60f3c98e403d807e00f46e8406586f218b2008c07900ce0194008863b0c820b5c19d971880f3004431f85b71c49019e03280110b3a09ec328809f0526072482387370b8e184c30f809d06765d6c03c80fd1c42019c03f81250ca238841948811217a47e43dc80f881fb5d2c6d78dcf1bba372421e81d881f3194c0969559193a501c58b9577170d01e6032833b000e072400886510ca64afc4c685b7004200d41c880791ace38840968125061601fc5a581bb15a5027600885c7000e027c0e486510ca63734710807f193a137c70240819b3e01fc0f9406580ca027c427865105ce194c0e48dcd1c422d5c096827f2bae04941838dfa80cb213c320806504d2099c8684065813e5914a8381c92ca25cfcbad80650232358a032c09f0c7e004437e80070392541cb9595072eb6046202dc6970d225ca2008c0110c76194431f97570b9900b67108d948023016c0088651013e07247ae97a905de01040a08e04802318f414980112eee1cda008c65100b6027c0e4865300223884a8e4011813e00b432881c904f6183420080111ac63724ba58dcd00ba184c2e680f9067637741da8dcf04c20202008c09f005a016c03281252a96027c02d8041056200b4271801101fa000c169809c81fb00b431d864106760b6a04ec09f0082138c32b860d066207dc04e95e71006060412f938d0e561de440e8312813b07dc01e82611d221cbc92187990dc61a5c328861f0b9a32141da8955278656441d58e148023027c30684010ca235946b580610676187c30985cd1ada35d46bc83b501fa369c12f8010810305cc00840658ca2072432982eb1ad637340018e21025a01040fb807f19862c3202dc6510b9a027c03281c900b6411c1498737005a09ec34b865124f202047108dc92e96376c2b78332810301fcac08679102247e4a6d406580b600b404f827b0c3e019202bc05726390196328865303920b9cbd980031c063734710812d007a07dc5ab946104fe21a4871812480b700b404f86970c8218fca0190d103920b74134965124764b5ca8396452eb659b47a28b390ca2028c7108d81202900b604f805b04ce18ec31f9157020e00840168083237a07c414a92052ea6077a02dd3d504ce027c32981ed004200c402d81290b7601046ca405b8ca6484a003c09d0032093c02d800718e601941818c2c80cb001c6398149013a01941a68bd280cb001c6398065198a016c4bc81490aca027433a865f23c6063c3a9875b23f2062c8b387bf0f0228ac8f586a5066a333c29f920901021f142774065800e019428f852b199e32e4972849d004b4c6c012814c80cb05240038065069230b446a8d930ab632e202dc007049e016c67241798a7a0d420a4c09d0b8a001c0a48c73032e335a05cc7f90d1e20cc0ca400782f2001c02d8c31029231dc1a482b30262178465e8013013a02e4423400782f2001c0a48c11013a0d241598007050e06fc0a492a70ea61d7c36d8bb7068a027435f81a718dd0a1e1a48007050e01940a4840f18d1001e04e834905660a1c328806502f206fc00388f30026178405c80dd18465dfc6594007866202741a486bf05660a1c00980070f26042c19f40078c32001a1a8c4931e150d36950834c834f02740c881a6867f027403288f30bc22f2405c89068567016c1438349067e01940bc819b16d6027435f810b166a0acc1a6c18f000d042e0ed810a856b489415a433f82920a1c0328b4f0692066c0bc42b38f260272143c68d069228a40bc424f8b8a02720d3c793000d052600c809d8692052403f8149049e02740d380c51026019419f8805050e0d242f0881b069a120415988d510a10d3646a8c228567052436285cd046617d4b2b966701450a1e1a48287029203144088065056625dc00b80948567065c0a482b318210cfe0a483492ed60d620d3c05b0292093c5b58065069203144088977002e3cc204ec149049e0314409834900b60194363809d034e0bec1a68805067e17841a8882318d90d3628b80f30ca646ba19fc1490692526c0bc41a78292016c1a4824f018a20448fc81a6813b031440891f9013a001c16e93eb034f2b0c0d342b3ae2a0d62127d2c70691082e2948c20829305241598b69049e016c673820b19b230bc668816f002e331a105c33f04150ace617824f19a20d242f181c11cb1093e1278b6900ca0d241a682b3198e573c292852b19b21b5c65d434d849e2da41a481c100ca573ca4f85250a561d0c6178cd919764a9c24087590fd602fc0bc424f849e32ec19fc52b185e01941a488d51b25093e02d897f040b496410240df90ca09fc693836100de0d3419f83b517d62c3432889ab0cd6171406d8d251a0a2df412780de86c309fc00c8d26867f09fc19f8d26869b09fc69386b70f2602540c88a76867f172c02d427f90ca02241a6886504fe0cfc1b08ed117fa53b46a2436190ca0d3c76881e8869f1d54062427f90ca01fc062881123f211bc03f80c510361e1440891f9011219ac768806f069e1a2485d8963113609fc57d434f9da201fc2bb80c4867f2194044833f069b02541a3c19700dd0cfe43285c700b6046c079946484ff0c8413f43258372111a18ec6091161046e26f811a863720e434581a2845b470c33e4089845a0222188d559088d091ea9e82468113))) (q (ReplayFast.packedGroup 6 0x1a1427c897719f61fcc23e85c728fe2c6c274812e80e7178c0e082ad0eba019ca8f80e280cf081c1ba8e3880b7006468c8bf9053240ec02d8b8b0bc6070415685510eb20dd43f58007266e171c097405b80322fe48f187590eb61fac3df82750ece33ea022c04500af01fc9ef8bf4808b00645fc8d3b008a0bec69d86c716363ccc3ae8aaf2ada208c7f88d9319f5011600c8bf9171607040228b1b2a1e1d643f5874500ae312c00340578382097467d804f890202fa022c01917162fe4ab685e31636068c09780450d3e19a4071825d067233ea022d051035900fe67b84690bc62dba016c0fb0bde00463be87d9058e0b4403082ba801303ec0ba8288800b001401680670012001402d8eb9007e365434c8005005a0044348898f007e093402b86511c420c5c0224009800e015c002804f1c0600246ff83b9230637f2004c005009e380c0848073089a49a40088def1b9a00140f0800303ea067c09c802d0c7a18ec31f8db309a205f46fd81870011013e0038057077a0f0c6ff804f1bf901ce02b80050d2e1a44328865314ae413c6ce406780221a4436c4057800a016c08483e1000a021c02b8e0480b700b400886910c45015e0338004805b015c00280110d3200fc7a6802c807f5d14002402d800a263c002803f005a050c039805b002236546cd82250019016e00380050c761944329863f17322e041ba8da1009a4c74269402d80e600fc00280110d32194421a8f13049a016c0164073807e001434b86910ca6015c0038073028636ac0a5811a80e7001434b843504b2028a033c1431b55016e00286530286049a01fc03f00af00141ec9740807f184470180571bfe00fc70240579c06001c02b83b71bf9015e00286970ca601341c5839106be263c217404f800a194cb8d403f800a04cc1ec8dfd007b0f0c003400992de1762002d741009e03f429d80110d321a443288653000a171c1ea86230bce00249aa93d71ac60914710827f00e5002600280110c821a64348800906964344bd94009800a013c6bb83d51aea15bc34b86910afe00446b48d6504a6018407f8623007a35bc1da80fd0d5a09dc0c3942f1abe471409e8171001235cc4dc8d61065e0444158819d06624cc201ec3d1009d001602783d5009e0f440028e111c3a00fc01e8ddb025204dc03a8e1a807b00446fc804f0b8e0ed434881c910de085c7478de8800b013c1e88653000a00fc01e885f1b410016027801107a2171cba786910ca6015c3719251000a0724a22886f042e019ca0980110122366c6d481511b2d0016002805b00eb004434886230bce03f429d86990ca217dc2e982451c4201ceaf3812480b7001407e8d951b5e04fc9bd970f1b7d015e02783b50022194c03a8139027e02446d8847b01f2027a002c04f07a2016c008804f2e9e0ed432980570f5e4a34002807500ee04e4048847b0191016e02785c70c7a4f5c2ee40578022013cba783b500ae072410b800500ce016c02783b5002237dc6e08df480cf013c1da801100cd00160088005007e37c47078de31c1a36d421b8253027e0bb2033cdf11d1e378a02dce8f1bca37046f340578022013cba783b50ca200f406480770dc6494402b814d00b637046f38db90282419403982b121ae380a02dc04f076a032403b86eb0ea21b8c92192511b6e37546f2813f26f60d4c7738ff700e6370c1588deb1c0e0cc49a54057802203246f88e0f1bc637447068db5086e094c0c1404f80b6013c09d800700ae0f041e481730902385202dc13b000e015c1e38653009e016c240838b1b6a03f40b8809d0c22384c12b813f01ee116431d85450d9a383422182d5059a0c046f182b10872374202dc0110d22016a027c13b000e015c008863b0d2218fc269804f00b7188c0999736809f18ec09d86530ca218fc003805709a633b41e3805b0716177c6d081050f361bd4027818a80b704ec00380570c76194c31f80fd09a6113c1e3801100b636846cd8425271208f4b4f859d00f2365202dc13b000e015c1e083c70c2218ec32986510c7e134c676800707fa00443cd86f5009e37cc0338db51c26095c0c5841b0256383202bcd5f002235a40c0813b0c2235e412b80fd089e18ec02b805b0a8a120436680fb027a35cc22182ed2d1a043c0b18d6080af04ec6ae80111ad2060400380571ade18446bc82571ab2194432980f307fa33b408d83712b9e1bd4027818b083635cc095c12b0886043c176418b80221a64771404f80221a64027948a80af18ec329863f09a6015c6ae41818276001c00886910c4635d41de83c31ae204cc6b7413b9aee194cba0813b1c220d747cf8daa827700446fc9741000e0f1470e80110d3204ec2008181262a106c2ce85b71b1a37a40fc8cf31bb607243bd821700aa16ec14e4181800e0f1470e813b0c22388c12b84010ca2386c1aa85cd0b3a1e9209dc00701ee0f1407e974108b214ec31d86111c4636ec12b813b0302016c2a286cd1c36110cb4682ed1b8e043c0b141818ca2194c1b880f3045a12220b9c0070ca60e2c3a483c70782382a0a6c0111bee35a409b8df4829316bc2e64129802216d207fc0112e9e03fc6b440fd8c7618fc26840c981fa03246b181f91b9103260fd80c881fb00446b48dcb03ee377a07cc1fb1fa9027e0088dcb01ee01d409f8dae813b00446b483c71be101e66cb8cf30019) (q (ReplayFast.packedGroup 6 0x351a0b1d107236a053c3a986e10a1d057e4748c5e82a300440478ca6829b004c039414b8d825b620a0c367092604fe51580108277050c3d3413783ca0f8c003413183820f5a002c00504b5036e00280da8257001448a4129800a28ca092c00505bd048e002851c8237001423a4111800a43fa087c0051d610416002895a81bb001406e40ff800a404207ec005082903ee00282b68037001400d40f9800a276207bc0050a85038e00283a0819300142d840bf800a185a05cc00520d502d600296a0813f0014381409d800a5802048c005108502260028342810f0014420407d800a1b7203cc00513dd01de00290ac80eb00140d44073800a1a72034c0050c9d019e715947d0259015e14d8c66808b20448fc8310807751b464e40338a620042012c07f004a1ffc019803b2d124f7c5d78033000e00ec9ef820117fa0a6c272812d294900fe2fb909a80774f7c01d8c090066001c0128b3d000a2ebc3ed84e517fa14cc24185b0807700cc00393df18122ebc3aa8797080e2ff2019c00727be3d6c5f5402b81f60a22012c033007612740158531004a4a2201dc033000e00ec117811a8077520c03f96bd17d500ce015855b000e004403f8089006613940f48d492d620232019c07f0112520c60488e5175d00ae306807f000e00ac01980a3037200ec272974717f900ee05181b9011201fc01d90df181100ee05181b900fe47c440891f90862543c5fe8bdf17d6118c2e087dd002100ce044807f00664f7c6044033800e00ec0158033007e1704008403f89ca47c440791670fba2e3cb7b403b805601fc9ef8bfc80670754002811b011201fc1c682fb1da22fac0198e4b002100ce8f8880f22ce0872015c0050d920bec34e803b03722abc03f800700565d1c5f5402b89be10c2008c01100562194091402b8022011401f8d3b00564a842e28b1700ce00ca01fc011007e00ac022805716364a8403e8abb07de51f468182151d6d015e01f8045037e015c034812f2a42539a034c07300d2171c003406980ae01144e4803f002201d40f1905100d223ca03ac0452076086c68c407380ae06fc0228bf9007e004403986a92a46048a039c045002201a62ad907480af06fc019803f00560044950807d0b8a048c342805717ee02e4ade8f3d190d015e008802b254200fc0d18131175500ce01f802b008a00440198c9925422ef42e28c95192e068c56f403f8022015c2ad803e80cf2fd40858d3880af00cc02b8c95000a00cc00885e100ce31ea02bc005008a004402b8d3b0bc233ec033c0130741015e008806700564a8402b80690b8a34e45fb85e1087e3cf467c40578022019c02b8069800a004458b85e115fa07441d0405780560044950805702162eaa033c3cb0245015e008802b25422354181865d107647ac29d8e9f02162fd42f08bda805700ac53f802b008a004404580bb0066293403e81230d0a172c2e2818d1502573c2c18168809f0dd40034045808a015c0628755189a0314408827f02461a140394045808a013c03f80c5102220f40088407168d013e02b80c510362354626402b8056001c02780671e52028c0dc823700ad019e0348067009d01a6027807f0056038c062881123f2001c03482af293606e40518f291611013e01580070b9600cc03a402b8022013c203802b00ee34ec0198c9917162c6c038830480ef13ac008856504ca00cc7aa818f182d013e0158033009e01d60c78c98809f00442b2826509d609fc091868523e23d54408804f00e725dc61f404f89d6013a033c0691a29013eb5e8d148057004402785330d8204e4033802b02ed019e0089035009f04e409380110d820ed4019804f00e2007c270805b831e01ba027cb09162e138402d401f9c8e3c4c0428087177e1e7c00f80d12de900ae0158ec6802300cc13180670022065c6984011809e1afc3c9804f00fa048c34280730eba00443478517129603ca008c07323f21e043a9875f22ce013c03e812300ce178c03a8299060e197ca2e94b72526470419a82c1089205fc13080fb00220a2408585ee80eb019c0cb8bf280e7478c0d581bf1575019e0278033192a171464b8067177a01cc56f81a31e660c6c2f08759092231ec3f580e106de2442039c03300de00cc0278c952eca172c003821b15bd019e019804f0b8a325c64a807d02461a14bb28c9315be066c5aa8c17192a1afc00b85cb0f2601bc0038b312285013e019804f19263264768806f192a015c963801716a9013e0cb8d3504ca19e40cb875503d101161a78056806701cc00c804f0112048c0338045014606e4ba8803280cf0064027808900ea048a022c0451e7a01da022c067008a006402780c50112048c34288111a6225dc05a40778032013c044812311663b4a033c06700e700640278089024601ccaba8075a56e3132039c019009e022409192b7168d019e0228019009e02240918657002e05ac03381bf02bd019e00c804f189a0a6c0de405ba2862b3a027cb1b009e016c5578005009e34ec628805b05f60a6c68c84bf074233ea02dcd3500b60644045405b809e1ad4022404f98a234ec027812f1716178c0e092a704521d62027cb8b008a314402d8d3b03824a9c3ac87eb0e8a34ec3388b8b1ec22c6c027908880b73144ab684091a75011600c804500ae2fe469d903b1a320a6402d8d3500e62e2c033800701c6) (ReplayFast.packedGroup 6 0x17840e98181010e016c0d185c7025d074e043805b037e064c2f082fb051e1c1488081ab03a61bfa0c9c02905f650cc14786c703263af404a811101f641a400880a105ba234a050c0a10a6e06040918547018902860aa818d0a8e045a012c0250141021e012808680af009402b421b804a090a045c0250115081e0128356840b009480a4201804a0a020fdc025066d07c6012917083db00944ba412f804a04ba0f2c0251c41078e01285f083b3009449141d7804a0fea0eac0251665074e012886a83a3009444441cf804a41d20dec025229906de012903a8357009449241a9804a18aa0d3c025036d067e0129620833b0094ab6419b804a55520cac025183d064e0128cf0831b00945f1418b804a2dd20c1c025190506060128bee82fb00945914177804a2cba0b7c025170105ae0128b9282d300945ad4165804a2e820b1c02511b5057e0128c0082ab00946884151804a319a0a3c025181d048e0128d2e822f009461d4103804a2d32076c025176503160128c468187009459f40a3804a2b5a048c025160901960128aac80b7009458840458a461374032402580b60094062881123f2011407680a2808b031440891f9008a005c009805b236a310c76880e303d101fe4c7935d0205011603f80c30376024413f8045292e0c3a061c0910392028c02d8b7d16c63d6c36288df000d02460e480a31e5219d42e680458186031440891f9231a01142c380910022404c33880690922031413f880f22ce20443e591f900b60e340aa846e808b045c11981170b0e404c048867100d21244091855b0089048e2c3801104fe031402d856518920e3208bc1170b0e0244008901304fe19c40348491018a203c8b388110f9647e402d838d0146055419241178b0e024433880690c0a028c9db96e50d8a53a4b1b40ed83720aba058c53b0127233c008407f80fe016c1a78ad280ff016c9ef8abe80b701fc058807f0246031440880ed037247e402d9751012503b602d80a281274a9c619405b828e004c0a3807f0126031440881b92eaa0dbc02d867501da08e411885cd02b25b94178800481db016c33a974c8163005c0a34093828e01fc00b809300b6051c33a80ed00b6001c03f80c510221ee433a85cd2dca0fe400884b10161024e02d81470cea0bec7798111084221da02dc07f046e051c0b18f2904fe01fc06281bf00b60904071815f022e054202dc56d00fe051c02d81630126029c23e81691e5209fc0b2815182a200420b4c1692675058e02d814700fe11f40b19433051e4cec73581699f760daa0b1c1630a6a14c400881659e5201fc33a8117016301bc0cb80b0822f1a1c08b416388fa3ca413f807f018a2044219836f080a0c644bb815f8eaa2b3202dcf2904fe01fc062880f22ce20448fc814708fa156c02d8283051e4cec00885e711ae11bc0df96f71f7d016e03f80c5102247e48da81e902ca3b4402d41518a62087c1024147a58e01fc062881123f2051c8da96f0828f08dc03f411780fe045c0624045808a0312091c0c510221ee48fc85910a52277a08ac649024500969ef83230049030e2e3802481435ec413e40878142349c294808702bd02860a88ca7018600442e080a11731030e62f8087053605ac6aa868527fd028610b81c91c3e2ca40508c5f011646d48e581630a66021c0b58d550d0a20140a38b671a12001c061807104b238d2050cc5f02d200440a981151732058c0a88ca72002089cb6d853324f2156c24680071a121d340508f0d02de0dbc1e38a871c4e048441885cc82df5b6c22f902082d304545cc816302a2329cb6d845f02d63554342931b0b7e0dbc20b81d71a1104560b18151194e317c14d816b1aaa27ac17d896d05ba301c18591070556054c3a986070021021e0a88ca702c6021c55781630ab606da043c16302a2329c0438c5f02d635540b4801102a6441c1858115180d05a60b18151194e043c17d81b707ea3af41fb416382c605a4045416382de301c0b581d30022128c62f8d550616197c0bb817d0a5e058a0bec00702d6317c6aa8d2719da072c0b1853106e105be0bb85cd02de05dc0038d4718be27ac251906102fa349c67691b503961d6c1b783710fc2238a0bec52f023505be0a88ca705ba19cc6a38c5f02d6355400882a702de054c693849b002e0c2470f903282ef351c0bb817d075a1bf423084a3030105f60a88ca702ee0b746a3837b02fa06060088c5f02d635544f5816f1a4e126cb7e8edb20e6218a0bec151194e0b741bd809105461e44205417782d6317c6aa8c070cbe0c2c0e9801102ee04bc59481db019505de25186fc82cf228401b415198be05ac0b3833102a235520b9c0130a7201ca0b5c16b2d121aec33d801102e6317a0b5c16b13ed05ce693866b032505ae0b5866b1ba60f6c07e416b93d617dc36a96a7063e173408282ce82cf0cc46eb8c5f0662441c0a7965913ed01d603a81cc8187022c794800716521e9c03884071c3e07240618d5b0021030e2788c5f2546054c72f40c1913a011a043ca91010e030462f80110d1a46d40a9875b031e1c5c0e78ca68183021c2b280c318be46d43a986071016301a043ca911a4e03042968c5f236a1d4c3ad92870e2e59640c7814f194e4124807808704462e62060ca910022317c69391b502a6063c0b38753194e030494386c911be22e40db41698322)))) (q (q (ReplayFast.packedGroup 6 0x5c332822b00ae004c090849b0cca005c4a58215286212f409591190252134a02bc94b00ae005c28b80cd0a6e1a1c554806680af0da400c811900ae000c24d8665003248ecb22894b019a03a4268405780ae050ca1b4057839201e402b80030b96199424d84d109a6116403e8ec701c20334ad580e880fb172c03e40798392126c2e5866500f232b407b803d09a639dc03ec21504a901e624d8665002e02d403c807d01b202e44e240578b9639f485880ff214212f44a54017802e015c34985170a66033429b8687013200643c980a5024a02b40cc955916e21bfa056cb5116ae02b2092caa714da1bfa056c6870dfd029602b869301321e4c00c8533075d026600b81e500ae14dc00b81a7019a1a1c28b8e2a80af4a2402b8ec7013202b43c996fd07a2049202bc0570122029494480991f52000c0d58091002e021cae781d6814b000c0d58087002e573c0b180a480af000c0d580871d8e133c097858306de005c79481a70122015a0a8c15309f503160a881e9292a03120a3c147034605da0b4c0d101a626820b0c16502aa00fc3cd4159812223a2050c58301420e920a4c039008d05165778b7281af062c06b8154828323bc0828cac823700cc06d80de800f0e6400341138736001a088c3b7000d043e1de8006821b0eec0034107877e001a082c3c1000d01b6036800681ff0f1c003407180e2001a07ec4e1000d03ee1dc800681ef0f2400340eb89b2001a074c4f10ac5039627881608023143c00840df8a22004206ec5130021036e1fc801081a7155400840d18ab20042066c52f0021031e2968010817b19848ef40b98cde0a2a056d27f0179029e06f8d28814b046c17c40a18d1a555a048c0a10122029485481ce814b02840488d5b0a3e0042050c1a9012249640db4091810e066c079819d0d1a06f40ea81bf20b21cea03fc19702d1012600185c50c221c9c02484810cca134c03f84d480931c9c40a804907c2263c00391830cca134c26a84a3089e158c0c28a308117168483c407396260504562400f983a26646094003801e000a01fc373000d003e03983210cda003c35c85f728321b2c7f3803f036a0bf40c383e508aa03fc07485172f0a13fc00880fd0b7a208c07581070116172c80c813681171a1c097808703ca160ca7085e3020629ac0b740738d7201cc0a6407f8c921412039c07f28320ae400188650d72374c039407f8cda000a039c01702e5015e0f2932e8007000c2e580570cc6003c35c80db0bfe01cc26980570aa501ce094962a80af0064001c00f0d72000cb618eeb0af9000e432800f00ae006c173821b0005015e33594190bee015c007803f1fce061c2e6847d050a09a49d3831d0629015e007812f00ae02440c68073018e0b9c00d818b2aee1d643f59449010d01ce007827280af021c02b81e5037e006c432820680af021c2f0800f025e54ac04380731e66015a039c0870bc2003c09785830b2a1fac432817d0146148ca294057a54e03b2007c81911fa015c134826d00e60a440099431001e03a2039c8fd00ae09a433494572cae02e4264860280af23f413685fd0d72188c239848512de595a02ac1c10315006e02a882f2d4e0a3c36380570c46006c622405780aa50cc23c848d03be0bec02a93eb021e00e400d807f05d617340a296e5034217b202ac01b051e1b1c045805700362ee4ad580390d8e0bec039853900aa0a3c2e681052dca26c42e482dd1541015e00d807f05f60a3c36380a100ae01cc20c8876814300e400d82fb051e1b1c123802312723d5c045cc450c4501fe17d807f03fd015e3118149026d015601c801b000e021c17d86c70116295c0898073024e391c038805b035e0dd40dc8fcd1de610a41c54039802e0bec1cf85c100360a3c36396a70072188c2e685af285e011201cc01b05f61b1cb5381b10071011624d84d680733de490c8823091d006eb5380451de6006c01c821100aa039417d81112866077c9f5805728fe0f848ed814505d5015e30880390bce029c00d821100aa0394a1982fb27d6171c09780a503be011470b82ff1de6080c043858302221b1c1758025003a25140d580cd026e05141cb80ad0b46100407d87f5002220dc05084410926015c99940cd87b21352053c01b0072084402a80e51c2e54ca022c01b014a0beca19828f0d8e0114243890d06961bdc2bc40a5a86641a202ad4330d5d011601480870b8e0bec08885170372029c363828f007208e402c80cd01a204bc10180450356012c02a8583076a085c0c980d302720de400680a52f5e0b7471d40d3a9ee165a068c15503b2048c2f08550808b011404340cd88fa056431140458116011406681d112b903360c8808a808b05f4048804500b5029e01c8239127101162f08044814b0abc71587530bc24a1c0c696e9022d00e600d82fb022250cc1478249048a2f5c0288421288a1dda00dc0cd014e006c14782fb049202949f596a7048a0444a19888b0c2a00e4a2292190b1e03dc28187768037034c06880cd00360cbc0f3401b851e0bec08894330d8e074c24585c7014e084c31185d127ae037408682fb014a17241a582cb058a01a400d902f0a71074e080847e81bb0a3c17d8111010e03742999101024e074c751847e83a7043411c846b040202441bc805a814f0a3c363848b0c464de40538159070a24e20c9c0870326) (q (ReplayFast.packedGroup 6 0x3f7c02386a1002a3f0c07e8fdd05c202ea021c35d002e0ba2011c0051fbe3f2c07f80fb1c8a3f440f0898f1f26008c7d585c5262a005c21686d103ea3e0c0258615000a00a47ef8fcb01fe391404180d501f63f440f08f9300463eac4c7800d0d020ecc2ce8cf31f060724777814c804700147e58fdf01fe39144c7800d008603ec7e881e11f260184416861300463d647f1817101de09842e28019001a4c541d9962b046a2ac4b2282170e4901a67ef80ff020a3f2c7a28fd080cb005c093405b820e429a023c065000a01a45928b2b00b602ec35f85cb0f2603ac023407380320c9c559913280d301cc5838069165501ce00280391656016c05d807309023cac2e2823f131e4c5409b4073800a4a841b7801700e5019e1ef806680d301942f083790415016e00285cb002e2c4c02780fd00b5019600b8b1280b7072c56c401d802e35240798095009e05ec5924015802a03cc28f8066802b005400e805b00320014053806f17d617140858d2480b7001400c86bf00de1e4c0c78a76803b2c3400ac05b012a005400292a10032019c343806f0ab6007447985e1031e29a200ec00515f6172c2e2801d161d0056032801480cf04fc002406580b6025400c800500de01942f0855b17b22bec2e2810b19dd01963428b7311e62ae200ac0050cca000c2e28bf1162634b400a8f330b0604d40d1405b80320d1a02bc0191bd900ee00b803a8033006400240558b8a0012024c04f02f5011e562804f1d25011602480048073172c002402f805e00e475480ff227100e607d810d1d5d00be8998ea7020a44ba014d437000900965718197163d00762f0801c800b005c002401d807e5cba00dc29f05ed004e06d842e800b00140ac80030356024400288052396021c15781bf0145001600281a7003a001404385e10036081406380130191007600d8005003a009408b401d800a000c00e802502a90076002801d004b1784043401d811e060a002c55b003a000c002808705360094091958d009e38e2012c01d0536156c043868d005200bc09796572dca080c1f280db004a0bcc29e87710ee61f3c41d94cd09ed00a600e8005053600a400d855b010e1a340cf8303009e5614a98402f8cba0074017803911f247aa01cc14f0a76054c08d402f8cba007414d855b05ea1db43b991cb107611bc22080b123d500a62ad801d000a021c2f1868d02de1bd402781c6803b00740718013010e178c081401d810e178c081801b032a065c0f44005800600bc00d801301c607c4017801301c60014001801b064e02042e3812f003a11f404d80290066024c0688c850072034c4b585fb042209e2014c12f00520654051810b01d900a6097829b010e160c022802902be05e40c0404582fa05e402d403981b6024c6588168805f000c00280870b8e04bc00e85830bc6040c0b281ed01860194014c2a103b623fc41a87610a763d040494005810e178c002800308fa171c00d812f02ca07942c1865d010e178c032810302de0abc232875306de25c42498028800b021c2f180050906038c01c4005802650c423e837d008a027400285dd0426059a002c01301c6000c1f280db000a245c109802f034a092c1228421017d00be151802f21a206e417f82af0ea61f249438a8d0189001600980e3008a02740fd943108fa0df401b80a9070a01ec1359081000a174c309888a800b004c0438003013a036c07283f307ca038ca1885d9000a080c4b5804703120bfc0128d4d032e0652023c6730d1a14ec2648069052e0aac3a987c902a20312022c6490026038c2e3847d000659b48c983ab008a02a41c2842d04d600a42e780e9000a061c08a40458c9259b41d591930b1e192c009943101c6171c23e80030ce601d4196833d05c64344014818701d100e603f816a805300cc06d842a804f053c01980db0a76037a00bc057004e006c02b805500ae009c00980170052126c01c8047018239a41c0811f286235f407c403980ae006c013c1c9002f015c04380290936000c0488039002e0dbc01f80e101ad005e01c807d00ae021c0488017008a112a00bc0170072120c02b80870006038c0f18077004d00e602b8067002e011c009902d018239a401c84c680ef178c03f406780ce005e00b845f00ae00a42e6801b2e9a16e42fa81b32675019e02b8055890607ec0718054802f01e403380170a6e120c03b407980ce015c00b80871cd20dbc20b800300365b9409780270b06178c232806480cf015c014814900060114043809101ae00fc0488157184e058201cd02d0426242c125841f0bb9009e02b81ab012201e404340178006009c02b801705ce019a013c057004e00e40f24027804e39a429b802900ae126c84a85cd0d8e38940448fb280fb015c0f2405580521eea013c04500ae00a404880271d8e0334343805500ae052202ac08700aa00fc03e405580aa1bfa03ec1e52141009e013804580ae05240d3402786de015c0488027008a052404c4045814a0112013c05701220dbc043853b00fa1a1ca15972f0c6604bc2c4802680fb00a406692892ac201f2052c02904aa04cc94480cd1a0e3c9204cc087025e5cbc00186851bb207040b2407d8936033406884a101b9019e1938081223900a62e38057000604bc00b8f290052069c0438091028e1a14033407983ca468202bc5cb00ae19942e2815c80af) (ReplayFast.packedGroup 6 0x17a42f5859d0d3e406402683030172429c73f810d00e201e40988098809b167480c85e700d2015c038804c80af3afc75785a1014e3a32026c59d203207242f38069013a0174036804d014e02c431180570116429a02bc5e700ae471c13780ad004206d40b68e51015e03c43a5405780ae168488a80b321f1015e85f80b3216d01362ce80332272427430f85a12216434c05993d721e900262ce85e70072002400ed315079a175a004c5e700d2002401c89170b3a0074038807b1d7e16840318e8c8057005c00a401d8bce00040268069001200e410b859d00fe00ac07e8057003a41f46a6401d8152016407f81051f1e007486a40578d3e005c02b4059827a393a015c5e70b3a00e42f585e900fe01642d0802a80ff245c031c3cd041900ae03180690072085c746810708e2187c85f802b2005016602685e70bd617a40008069001200e410b859d0d3e3afc02e806d0126438402c80d122721a8418191550a96034c14d801700fe278c02b4093814e5d7c89c9115061a0a2202cc069042e027434f907d21f2025c10880590c3e4454144816d061a024c89c4059826e188c02c896b214e05b415a8e9080d300e4054809d252a5e1c311404d8bce0024034818f009901a62f380090072027400b814d0a2e01a4027801480d302dc07e84b90f7a1fac488818f00d102de2c18465159900260548271015200242ec80390799002610180bb00120c0c10740098012023a03dc01701fa0052030cea900231684741400f9cde168473c40098b0606fc95387590fd602dc2cb40018bd217ac32e8685053200042c180110146003c18380df00c2076c00480e32525003e3428001001e0c6c11d8753236a01a2007c07b0146004400085830d0a179c00785a109761072007c4910146160c14c865d0b3a1a1406e84bb0b4e1f943fb86df057a0c2c0078039247259e206ec58303b6077401c804f00c2125424b8299017a070c1528739123a0aac3a992872dd201a2065c68d095e0d0415540bd851a543a05bc0170072013c037400f8b3a003a008d51700031a7c0008011042e0a6415880b901320aa43a9875f018202f202fc1ef02810046158869f01220c1c00082991f7a085c32e859d03922b4c02f91c10b3e168448980dd0022080c84c80a3007204a47804011860e0a647de8ad305621a14404881701ba053c3c082190442201c871917b092213cc29d85170021017e3b0876323f21dac3c188172a1d000600082b103b6197434f800b8182032a000c099053217ac32e830701ca017c000800b016e0b0416c8763038a1e0c39196e7066903960518307053217a42f5865d0d0a00248e092930b3e038e071853b01ca1e04403849109a10396015833481c700ac87140e182720202015c1710055002636f876310761e0c8f580090669037e2c18299060e197415e883502ea1d843b2876323f21fd43c18f330b4e0cd4031802a81bb2afc04c915f15a5016602c94688053510c01440d5828600a2054c0a90051029e16480288103020401440a5809e32fa042c04f13a901ee00b806e8097005c1c5403580665e2401e4031a69e012c01881cc806700d401980f7021e3aa201acead226e041489f40339d5e041c89c4031806a00c401080d501ba04240808003013a01541d98033243200a409d801705d2029a019c0a500f602a404240138066004a053c03d016a036c7e680eb01923d7c053403d807a44e489f8111226500f601e913701f644c201ec03d021e44ba053c79f1212043c460406580ca029c74e810d2229037600180d5006a01541d9801701465e0c09b848d19d1029e07d80ff1d31019674b910d020a4442011d0b1020a429200ec0170dcd00660148023007204ec00c80a7114615e4b6c81a107d2019409b401981ba007400c40dd802e00e406c8022803b000c00e4019802e008c01c80d90006006206cc1a11f3d00960018046803300a40118039027604dc0128019000a15e40d0806580aa58aa012c13900c9006601c8029004604ec09b809d01ba02a402a8017126a0054012804f0031009675a901d21b203d40d08fe507663de4898401d802e00e401480230276027406e813700aa00740d083b2803b00a40548055126a04ec09b845908b63de442f802501b23b2c7568ecf1d9a1a842b5801c81bb019401140db816a013c06040d981fe3edc85840259d6a082486c401980320092007c019001d00160a5800481af006415f40d180324412066c0191565032600c8ca2818b00641d740c38032338a060c01903e502fe00c8c0c817300645ab40b580322ea2058c019274902b600c911281530b8400240a78d820012052c6670009028e3328004813b1afc002409b8032327a04cc01915c501be00c806e812b0064640409380320caa048c019064d023e00c8a5081130064652408780322f0a041c0191781020600c82e480ff0064570407d80322b9203dc683000901e600c8a9c80ef00645ac4075803232a2034c019158d013600c8c1a8087006460e4023800a172c00b800500523f7c0218fd1020a39140118cb51eb205c44c7800d05c220ac7d58063009a3e4c12990f71f0607d4679811301e10136026978303d5010e01180431c8a0154034801701ce08f47c1807503ee3e4cbc1835a80eb0064002802306ba0154b158fe10052005c34082c30086391403481331fc6))) (q (ReplayFast.packedGroup 5 0x4c58185e10289004e457803911aa1f042638b0f010a03ac2ad8b208023001400080090d3e00442f08013012a3ccc0df8753017e010c8b39287101a2a3401388008027004c00440118026085c000869f1e6606fc3ac87530fd6459c9438595017e010c2c288011c025ba2002c001001202743428011002601dc79985e30eb21fac002809b0a4a06b2002c0391196013c01f806f012a12040024013860e000479981bf087e1d4c43f84490ebe05d412b802c802301f455585e3038254445b995bd0a2e159c0ad8b20801f2c9c0448dad172d00260008009001b015460240098002179c34f809100aa2b040438bb1017e06fc85d9417295e1d643a982030fd6459c01c81fd103e02ac869811d01fe165a000c039002e0004004800f0022020409c806b0d3e1a142f380131572220c55f804f10ba2adc91c801d004203641c88053001a2a6409683a500321204079400d8272085c14e800c80432ae4342885d156e013c34f813709022af40758072803b16742f390f70392511400e8217122e00dc2d0829d00a23ce2009c009001e00442ce806b0d3e004c87b801d026e07e430f80648027179c2ce80090002003c00880ab00d61a7c0a0861f026e00641c5812d00260a440608091006900760359441012200bc06d90d5020a436a00cc02301ee016a009c5e724720024007801100d61a7c0488019026e00cc1b7839121ee02d402981bf1222004c01187ed0a36124c07b88c88033002434f80910b3a003c008806b08be187c24080f3003200bc35080db016a032420280eb23350066035978321ee017a008c59d0072179c00e400f8072179c2ce801d0bce1a7c0008009001e00e400c8021012216742f3812d019a245c75481ef0021008604e80450c4620ac04880cd0079006601c800f001202742f38019008a188c415869f012200f40df80c08033003c00480010b3a1a7c2f38019010604b448b81ef012236f40304019837e003e0078039001200c434f81c90b3a51042f389172726024401780cf002e036a007c00f00120382007c009000217a42f580810072028c00780d5131e01147bf80191ff63c6c07782cc8033043c00c400f8b3a39fc0078e7903de00a407d80211cee005c04f40098b3a179c0548009009a00e403481c9203200ec05d80410096015c007404b839203fc07b8105213e008c30f8e8727ae176c20b804a80770024026803901fa00ec2f381c900d23932026c039001202a42ce804d0082072402c9019214d01662ce85e70b4241e402bd3d7079a1762026c0090bce01a40e4804d00ae01c473f81bb2de1015e02680090d0a2a6c0508ad2809b00240e485e700d2) (q (ReplayFast.packedGroup 4 0x942005c00100aa01f2003c00100aa0222000c0170032004c005806f000e14a48f187590eb61fd43df801700de000c03a80010072076c330801a8033005c04e800b00de004c00380830152023c0938019007201c400f80c4803716942d48633096603ec25b400b8026001c001801b003a02a4604866103b6002a00ec01b0006001c0c78a928037005c00a8529000e006c8fc87b923c60aac8da863709662ebc054801c8037000432e800710661a94181801b015236f200ec01904e1006e0c782708027001c012801b157e02a400980ba8037026400089e7296d001e01580070072160c0278464800f008c05d8019000e1a3401c804f1f3a1fb43df801d0c6e12d2003c0230176000c02380210072000432e8583009e03f425c87bd0f6e1fac3fa91670b2e168c2d281c3000e54c400d86a48047000c02380010cba1a1405489771066030a010c039009e00843ce80010cc2160c3f988330b460e5c1b380a309224a5c2664021809e160c0018047037e02f200ec04f096a032ca984019807203f2009c18f0131003e18391e30ea647e48b3875f0f0252dca2e9293066a0004224825702fe00b2004c0a3255e5172002c05500120004002800f18ba004c04e814c80270224183808d018e00460cb8d44800b002400085e7000a0044040891715aa) (ReplayFast.packedGroup 3 0x1c80070002002c0028009000602a40158055001e005cbc04009802e0014005838b024e0054294804f009202ec00b801501fa3f32002c0050002004c0c78006800b005c00a800b000e02a4001800d23c600243a980a522ce0014a5b4009800e00048f183670ea612448b380550012354a005c001000e002c00880a9031e004e02a8a8e8023002c000800700260154008400d80020032009c0170002002c00a801300ce0032009c0eb00aa156c6a2400b800e01542ad8017000603cc00a800b0152003e0248001008e003c560400b8002035a003c01700de001c0058039009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41183 : (runProg 6 (evenMask 217) (s41183,get4 s41183 0) p41183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h16 h26 h28 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R Z7221 u75 75),(R u1 Z3 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4755 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1924,Z5492,Z1924,Z1924⟩,⟨(R u120 Z2860 120),(R Z6546 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z189,(R Z4131 u84 84),(R Z7512 u28 28),Z189⟩,⟨(R Z1204 u56 56),Z4878,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u120 Z2070 120),Z5603,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u116 Z3115 116),(R Z6808 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4347 u114 114),Z7677,(R u71 Z361 71)⟩,⟨Z1554,(R (R Z5142 u84 84) u114 114),Z1554,Z1554⟩,⟨Z2325,Z5733,Z2325,Z2325⟩,⟨Z3390,Z6919,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4510,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨Z2507,Z6046,Z2507,Z2507⟩,⟨Z3615,(R Z7089 u10 10),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3873,(R Z7272 u75 75),(R u65 Z22 65)⟩,⟨Z1083,(R Z4778 u114 114),Z1083,Z1083⟩,⟨Z1959,(R Z5520 u93 93),Z1959,Z1959⟩,⟨(R u120 Z2924 120),Z6686,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4160 u84 84),Z7541,(R u14 Z267 14)⟩,⟨(R u57 Z1248 57),(R Z5062 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z481,(R Z4392 u93 93),(R Z7741 u28 28),Z481⟩,⟨Z1597,(R Z5173 u84 84),Z1597,Z1597⟩,⟨(R u62 Z2360 62),Z5772,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3489,Z6965,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),Z4562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z5312,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,(R Z6138 u10 10),Z2632,Z2632⟩,⟨Z3661,(R (R Z7114 u10 10) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3918 u93 93),Z7326,(R u1 Z41 1)⟩,⟨Z1116,(R (R Z4820 u93 93) u114 114),Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z5544 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z6741 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4206,(R Z7588 u28 28),(R u7 Z309 7)⟩,⟨(R Z1365 u28 28),(R Z5097 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2185 u108 108),Z5665,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3302 126),Z6866,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 Z564 16),Z4424,Z7788,(R u16 Z564 16)⟩,⟨Z1643,Z5221,Z1643,Z1643⟩,⟨(R Z2423 u43 43),Z5831,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3528,Z7022,Z3528,Z3528⟩⟩,⟨⟨(R u26 Z882 26),(R Z4627 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1827,(R Z5437 u114 114),Z1827,Z1827⟩,⟨Z2659,Z6262,Z2659,Z2659⟩,⟨Z3715,(R Z7139 u10 10),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,Z7377,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4843 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R (R Z5576 u93 93) u114 114),Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z6766,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u93 93),(R Z7614 u108 108),(R u71 Z329 71)⟩,⟨Z1430,(R Z5120 u84 84),Z1430,Z1430⟩,⟨Z2257,(R Z5697 u114 114),Z2257,Z2257⟩,⟨Z3341,(R Z6890 u10 10),Z3341,Z3341⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4464,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),Z5250,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2446 107),Z5966,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3574,(R Z7055 u10 10),Z3574,Z3574⟩⟩,⟨⟨Z938,Z4671,Z938,Z938⟩,⟨(R u116 Z1863 116),Z5459,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u62 Z2789 62),(R Z6410 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3762,(R Z7164 u10 10),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7241 u75 75),(R u1 Z7 1)⟩,⟨Z1044,(R Z4760 u84 84),Z1044,Z1044⟩,⟨Z1931,(R Z5498 u114 114),Z1931,Z1931⟩,⟨(R u117 Z2865 117),Z6582,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z194,(R (R Z4136 u84 84) u93 93),Z7516,Z194⟩,⟨(R u120 Z1212 120),Z4884,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2074,Z5610,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6812,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4364,Z7699,(R u71 Z367 71)⟩,⟨Z1563,(R Z5149 u84 84),Z1563,Z1563⟩,⟨Z2336,(R Z5741 u114 114),Z2336,Z2336⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4524,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1756,Z5287,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6074,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R (R Z7097 u10 10) u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R Z7282 u75 75),(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),(R Z4799 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,(R Z5525 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z6723,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,(R (R Z4167 u84 84) u114 114),Z7552,Z292⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5067 u84 84) u114 114),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z5642 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3235 u64 64),Z6849,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4396 u93 93),(R (R Z7750 u28 28) u108 108),(R Z490 u90 90)⟩,⟨(R Z1602 u93 93),(R (R Z5181 u84 84) u114 114),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5778 u114 114),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3501,Z6986,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4567 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1793 107),(R Z5421 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2638 u52 52),(R Z6150 u10 10),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,(R Z7122 u10 10),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3979 u84 84),Z7337,(R u65 Z63 65)⟩,⟨(R Z1126 u118 118),Z4826,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),(R Z5550 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6745 u10 10),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4216,(R Z7592 u28 28),(R u7 Z316 7)⟩,⟨Z1372,(R (R Z5103 u84 84) u93 93),Z1372,Z1372⟩,⟨(R u107 Z2226 107),Z5671,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3306 126),Z6873,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4431,(R Z7808 u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R Z1655 u80 80),(R Z5228 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2431,(R Z5842 u114 114),Z2431,Z2431⟩,⟨Z3545,(R (R Z7037 u10 10) u75 75),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4644,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z5443,Z1836,Z1836⟩,⟨(R u116 Z2700 116),Z6350,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3733,(R Z7146 u10 10),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4020,Z7385,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z4849,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z5587,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3055 121),Z6773,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4324,Z7622,(R u71 Z333 71)⟩,⟨(R Z1443 u90 90),(R Z5126 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2261,Z5709,Z2261,Z2261⟩,⟨Z3355,(R Z6894 u10 10),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4470,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u65 Z1701 65),Z5256,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z5986,Z2459,Z2459⟩,⟨Z3589,(R Z7059 u10 10),Z3589,Z3589⟩⟩,⟨⟨Z958,(R Z4687 u114 114),Z958,Z958⟩,⟨Z1876,Z5466,Z1876,Z1876⟩,⟨Z2842,(R Z6434 u108 108),Z2842,Z2842⟩,⟨Z3778,(R (R Z7178 u28 28) u75 75),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R (R Z7250 u28 28) u75 75),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z4766 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1943,(R Z5509 u93 93),Z1943,Z1943⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6614 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),(R Z7523 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R Z4892 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z5616,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z6823,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4372 u93 93),(R Z7708 u108 108),(R u1 Z398 1)⟩,⟨Z1572,(R Z5155 u84 84),Z1572,Z1572⟩,⟨(R Z2345 u125 125),Z5752,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,Z6947,Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4534,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1762 u114 114),Z5293,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2579,(R (R Z6102 u10 10) u75 75),Z2579,Z2579⟩,⟨Z3644,(R Z7101 u10 10),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7309,(R u65 Z31 65)⟩,⟨Z1103,Z4811,Z1103,Z1103⟩,⟨(R Z1975 u118 118),(R Z5531 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2944 57),(R (R Z6731 u10 10) u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4182 u84 84),(R Z7557 u108 108),(R Z297 u78 78)⟩,⟨Z1341,(R (R Z5088 u84 84) u93 93),Z1341,Z1341⟩,⟨(R Z2157 u58 58),Z5653,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3259 u125 125),Z6853,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4403 u93 93),Z7771,(R Z515 u43 43)⟩,⟨Z1606,(R Z5208 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2382 126),(R Z5817 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,(R Z6996 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),Z4582,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),(R Z5426 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2646 116),(R Z6190 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3692,(R (R Z7128 u10 10) u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u93 93),(R Z7349 u108 108),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z4832 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5564 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6753 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4231 u114 114),Z7599,(R u71 Z320 71)⟩,⟨Z1385,(R (R Z5108 u84 84) u93 93),Z1385,Z1385⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5685,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3322,(R Z6878 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z606 14),Z4441,(R Z7823 u108 108),(R u14 Z606 14)⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨Z2435,(R Z5855 u114 114),Z2435,Z2435⟩,⟨Z3550,(R (R (R Z7043 u10 10) u28 28) u75 75),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4651 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u116 Z1847 116),(R Z5448 u114 114),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2758 117),Z6370,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3741,(R Z7153 u10 10),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z161,Z4030,Z7492,Z161⟩,⟨(R u71 Z1171 71),Z4857,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z5592 u114 114),Z2058,Z2058⟩,⟨(R u121 Z3059 121),Z6795,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4331,(R Z7646 u28 28),(R u7 Z337 7)⟩,⟨Z1461,(R Z5131 u84 84),Z1461,Z1461⟩,⟨Z2295,Z5715,Z2295,Z2295⟩,⟨Z3373,(R Z6898 u10 10),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4486,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨(R Z2475 u64 64),Z6002,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3595,(R Z7063 u10 10),Z3595,Z3595⟩⟩,⟨⟨(R Z968 u84 84),Z4702,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z5472,Z1899,Z1899⟩,⟨(R (R Z2849 u53 53) u56 56),Z6502,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3784,(R (R Z7184 u75 75) u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R (R Z7261 u75 75) u108 108),(R u1 Z18 1)⟩,⟨Z1077,Z4773,Z1077,Z1077⟩,⟨Z1952,(R Z5514 u93 93),Z1952,Z1952⟩,⟨(R u120 Z2914 120),Z6654,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4151 u84 84),Z7532,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5058 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2102 57),Z5630,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3206 126),Z6832,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4382 u93 93),(R Z7719 u108 108),(R u65 Z430 65)⟩,⟨Z1585,(R Z5167 u84 84),Z1585,Z1585⟩,⟨(R u62 Z2351 62),Z5766,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z6953,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z777 16),Z4558,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1768,(R Z5301 u114 114),Z1768,Z1768⟩,⟨(R Z2585 u58 58),(R Z6122 u10 10),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,(R Z7107 u10 10),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z7314,Z35⟩,⟨Z1108,(R Z4815 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R Z5536 u93 93) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6737 u10 10),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z4196,(R Z7578 u28 28),(R u7 Z304 7)⟩,⟨Z1360,(R Z5092 u84 84),Z1360,Z1360⟩,⟨(R (R Z2162 u10 10) u58 58),Z5658,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6862,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z546,(R Z4416 u93 93),(R Z7778 u108 108),Z546⟩,⟨Z1634,Z5212,Z1634,Z1634⟩,⟨(R Z2396 u78 78),(R Z5823 u114 114),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3521,Z7009,Z3521,Z3521⟩⟩,⟨⟨Z864,Z4588,Z864,Z864⟩,⟨Z1820,Z5432,Z1820,Z1820⟩,⟨Z2651,(R Z6214 u75 75),Z2651,Z2651⟩,⟨Z3708,(R (R Z7132 u10 10) u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R (R Z7358 u28 28) u108 108),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z4838,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z5570 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z6759 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4247,Z7607,(R u71 Z325 71)⟩,⟨(R Z1392 u75 75),(R (R Z5114 u84 84) u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2253,Z5691,Z2253,Z2253⟩,⟨Z3328,(R Z6885 u10 10),Z3328,Z3328⟩⟩,⟨⟨Z638,(R Z4448 u114 114),Z7834,Z638⟩,⟨(R u1 Z1672 1),Z5242,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),Z5875,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3568,(R (R Z7048 u10 10) u75 75),Z3568,Z3568⟩⟩,⟨⟨Z924,Z4666,Z924,Z924⟩,⟨(R u116 Z1854 116),Z5454,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6383,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3756,(R (R Z7159 u10 10) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z166,Z4048,(R Z7497 u108 108),Z166⟩,⟨Z1177,Z4866,Z1177,Z1177⟩,⟨(R u120 Z2064 120),Z5598,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6799,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4342,(R Z7669 u108 108),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),(R Z5137 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z5727,Z2318,Z2318⟩,⟨Z3384,(R Z6906 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),Z4493,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5269,Z1729,Z1729⟩,⟨(R (R Z2502 u80 80) u108 108),Z6026,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3610,(R Z7084 u10 10),Z3610,Z3610⟩⟩,⟨⟨Z976,Z4731,Z976,Z976⟩,⟨(R u117 Z1905 117),Z5486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6518 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3818,(R Z7209 u75 75),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R (R Z7223 u75 75) u108 108),(R u1 Z4 1)⟩,⟨Z1023,(R Z4756 u84 84),Z1023,Z1023⟩,⟨Z1925,Z5493,Z1925,Z1925⟩,⟨(R u117 Z2862 117),(R Z6550 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4132 u84 84),Z7513,(R Z190 u84 84)⟩,⟨(R Z1205 u56 56),Z4881,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2071,Z5606,Z2071,Z2071⟩,⟨(R Z3120 u108 108),Z6809,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4348 u114 114),(R Z7690 u28 28),(R u71 Z363 71)⟩,⟨Z1557,(R Z5143 u84 84),Z1557,Z1557⟩,⟨Z2326,Z5736,Z2326,Z2326⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),Z4511,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5276,Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7090 u10 10),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3874,(R (R Z7274 u75 75) u108 108),(R u65 Z23 65)⟩,⟨Z1086,Z4779,Z1086,Z1086⟩,⟨Z1961,(R Z5521 u93 93),Z1961,Z1961⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6698 u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z270,(R Z4162 u84 84),(R Z7542 u108 108),Z270⟩,⟨(R u121 Z1276 121),(R Z5063 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5637,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3232 u64 64),(R Z6842 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4393 u93 93),(R Z7742 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1598,(R Z5176 u84 84),Z1598,Z1598⟩,⟨(R u62 Z2362 62),Z5773,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3491,(R Z6967 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z823 1),Z4563,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z5418 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2634 u52 52),(R Z6139 u10 10),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,(R (R Z7118 u10 10) u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3966,(R Z7328 u108 108),(R u1 Z42 1)⟩,⟨Z1119,(R Z4821 u93 93),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R (R Z5545 u93 93) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6742 u10 10),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4207,(R Z7589 u28 28),(R u7 Z310 7)⟩,⟨(R Z1366 u28 28),(R Z5100 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2186 u108 108),(R Z5666 u114 114),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3303 126),Z6869,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z586,Z4427,Z7798,Z586⟩,⟨Z1650,(R Z5223 u93 93),Z1650,Z1650⟩,⟨(R Z2426 u43 43),Z5837,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3530,(R Z7023 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u26 Z884 26),(R Z4628 u114 114),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1829,Z5438,Z1829,Z1829⟩,⟨Z2665,Z6270,Z2665,Z2665⟩,⟨Z3725,(R Z7140 u10 10),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R Z7379 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z4844,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z5579 u93 93),Z2041,Z2041⟩,⟨(R u121 Z3045 121),(R Z6769 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),Z7618,(R u71 Z330 71)⟩,⟨Z1439,(R (R Z5121 u84 84) u114 114),Z1439,Z1439⟩,⟨Z2258,Z5700,Z2258,Z2258⟩,⟨Z3351,(R (R Z6891 u10 10) u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z651 u93 93),Z4466,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),Z5251,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,Z5974,Z2451,Z2451⟩,⟨Z3575,(R Z7056 u10 10),Z3575,Z3575⟩⟩,⟨⟨Z940,Z4672,Z940,Z940⟩,⟨(R Z1866 u108 108),Z5462,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2790 62),Z6418,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R Z7166 u10 10),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R Z7242 u75 75),(R u1 Z10 1)⟩,⟨(R Z1046 u53 53),(R Z4761 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1934,Z5501,Z1934,Z1934⟩,⟨Z2868,Z6602,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4138 u84 84),Z7517,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),Z4887,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),(R Z5611 u114 114),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3181 62),Z6813,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4368,(R Z7701 u108 108),(R u71 Z370 71)⟩,⟨Z1566,(R Z5150 u84 84),Z1566,Z1566⟩,⟨Z2339,(R Z5742 u114 114),Z2339,Z2339⟩,⟨Z3428,Z6926,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4527,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1759 u114 114),Z5290,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 Z2548 121),Z6082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7098 u10 10),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R (R Z7283 u75 75) u108 108),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z4800,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1971 u118 118),(R (R Z5526 u93 93) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2941 57),Z6724,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4168 u84 84) u114 114),(R Z7553 u108 108),(R Z294 u78 78)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R Z5068 u84 84),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5645,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,Z6850,Z3254,Z3254⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4399 u93 93) u114 114),(R Z7754 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1603 u93 93),(R (R Z5182 u84 84) u114 114),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5781,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3503,(R Z6988 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R Z4568 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1796 107),(R Z5423 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2642 116),(R (R Z6154 u10 10) u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3689,(R Z7123 u10 10),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R Z7339 u108 108),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),Z4828,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5559 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z6748 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4224,(R (R Z7593 u28 28) u108 108),(R u7 Z317 7)⟩,⟨Z1374,(R (R Z5104 u84 84) u93 93),Z1374,Z1374⟩,⟨(R u107 Z2232 107),Z5680,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,(R Z6874 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4432,(R Z7812 u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R Z1656 u80 80),(R (R Z5229 u93 93) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2432 107),Z5845,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3546,(R (R Z7039 u10 10) u75 75),Z3546,Z3546⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4647,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1839 u52 52),Z5444,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6358,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3735,(R Z7147 u10 10),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4022,Z7387,Z141⟩,⟨(R u71 Z1165 71),Z4852,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5588,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6775 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z334,Z4326,(R Z7623 u108 108),Z334⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5127 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2262,Z5710,Z2262,Z2262⟩,⟨Z3357,(R Z6895 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4472,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R u65 Z1703 65),Z5257,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u16 Z2461 16),(R Z5990 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3591,(R Z7060 u10 10),Z3591,Z3591⟩⟩,⟨⟨(R Z964 u84 84),(R Z4688 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5467 u114 114),Z1893,Z1893⟩,⟨Z2843,Z6470,Z2843,Z2843⟩,⟨Z3780,(R Z7179 u75 75),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R (R Z7251 u28 28) u75 75),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z4767 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,(R Z5510 u93 93),Z1948,Z1948⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6626,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4143 u84 84),(R Z7525 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1228 120),(R Z4893 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2089 57),Z5625,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),(R Z6825 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4374 u93 93),Z7712,(R u65 Z418 65)⟩,⟨Z1574,(R Z5156 u84 84),Z1574,Z1574⟩,⟨(R Z2346 u125 125),Z5761,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R Z6949 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4546,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1763 u114 114),Z5296,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6106 u10 10),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3645,(R Z7102 u10 10),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R Z7310 u28 28),(R u65 Z32 65)⟩,⟨Z1104,Z4812,Z1104,Z1104⟩,⟨(R Z1976 u118 118),(R Z5532 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2945 57),(R Z6732 u10 10),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4184 u84 84),(R Z7568 u28 28),(R Z298 u78 78)⟩,⟨Z1353,(R Z5089 u84 84),Z1353,Z1353⟩,⟨(R (R Z2159 u10 10) u58 58),Z5655,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R Z3260 u125 125),Z6856,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4404 u93 93),(R Z7772 u108 108),(R Z517 u43 43)⟩,⟨(R u16 Z1614 16),Z5209,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u126 Z2386 126),Z5818,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,(R (R Z6997 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z854 65),Z4583,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5429 u93 93),Z1814,Z1814⟩,⟨(R u116 Z2647 116),(R (R Z6194 u28 28) u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3694,(R (R Z7129 u10 10) u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u93 93),(R Z7353 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z4833,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5565 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6754 u28 28) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4232 u114 114),(R Z7601 u108 108),(R u71 Z321 71)⟩,⟨(R Z1388 u75 75),(R (R (R Z5109 u84 84) u93 93) u114 114),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5686,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3323,(R Z6880 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z609 14),Z4443,Z7824,(R u14 Z609 14)⟩,⟨(R u1 Z1663 1),Z5237,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,(R Z5856 u114 114),Z2437,Z2437⟩,⟨Z3563,(R (R Z7044 u10 10) u75 75),Z3563,Z3563⟩⟩,⟨⟨Z917,(R Z4652 u114 114),Z917,Z917⟩,⟨Z1848,Z5449,Z1848,Z1848⟩,⟨(R u117 Z2761 117),Z6374,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3750,(R (R Z7154 u10 10) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z162,Z4042,Z7493,Z162⟩,⟨(R u71 Z1172 71),Z4860,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2059 120),Z5593,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4332,Z7654,(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),(R (R Z5132 u84 84) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,Z5716,Z2308,Z2308⟩,⟨Z3375,(R Z6900 u10 10),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4488,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1724,(R Z5262 u114 114),Z1724,Z1724⟩,⟨Z2482,Z6006,Z2482,Z2482⟩,⟨Z3596,(R (R Z7064 u10 10) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z969,Z4704,Z969,Z969⟩,⟨(R u117 Z1900 117),Z5481,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2850 u56 56),Z6506,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3786,(R Z7203 u75 75),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7265 u75 75),(R u65 Z19 65)⟩,⟨Z1079,Z4774,Z1079,Z1079⟩,⟨Z1954,(R (R Z5515 u93 93) u114 114),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6658 u108 108),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z247,(R Z4152 u84 84),Z7533,Z247⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5059 u84 84) u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5631,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),Z6833,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4383 u93 93),(R Z7735 u28 28),(R u65 Z431 65)⟩,⟨Z1586,(R Z5170 u84 84),Z1586,Z1586⟩,⟨(R u62 Z2354 62),Z5767,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z6955 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z783 16),Z4559,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1771,(R Z5302 u114 114),Z1771,Z1771⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6126 u10 10),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3653,(R (R Z7108 u10 10) u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R Z7316 u108 108),(R u1 Z36 1)⟩,⟨Z1110,(R Z4816 u93 93),Z1110,Z1110⟩,⟨(R u7 Z1986 7),(R Z5540 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R (R Z6738 u10 10) u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4199 u93 93),Z7581,(R u7 Z305 7)⟩,⟨(R Z1362 u28 28),(R Z5094 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2171,Z5661,Z2171,Z2171⟩,⟨(R u126 Z3293 126),Z6863,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4419 u93 93),Z7782,(R u16 Z551 16)⟩,⟨Z1637,Z5214,Z1637,Z1637⟩,⟨Z2401,(R Z5826 u114 114),Z2401,Z2401⟩,⟨Z3522,Z7010,Z3522,Z3522⟩⟩,⟨⟨(R u26 Z875 26),Z4623,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1822,Z5433,Z1822,Z1822⟩,⟨Z2655,(R (R Z6218 u75 75) u108 108),Z2655,Z2655⟩,⟨Z3710,(R (R (R Z7133 u10 10) u28 28) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4003,(R Z7359 u28 28),Z88⟩,⟨(R u7 Z1143 7),Z4839,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5571 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R (R Z6760 u75 75) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R Z7608 u108 108),(R u71 Z326 71)⟩,⟨(R Z1393 u75 75),(R Z5115 u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2254,Z5692,Z2254,Z2254⟩,⟨Z3333,(R Z6887 u10 10),Z3333,Z3333⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4450,(R Z7845 u108 108),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1675 1),Z5245,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2441,Z5954,Z2441,Z2441⟩,⟨Z3569,(R (R (R Z7049 u10 10) u75 75) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z926,Z4667,Z926,Z926⟩,⟨(R u116 Z1856 116),Z5456,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6386 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3757,(R Z7160 u10 10),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z182,(R Z4123 u84 84),(R Z7502 u28 28),Z182⟩,⟨Z1182,Z4867,Z1182,Z1182⟩,⟨Z2067,Z5600,Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6800,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4343,Z7673,(R u16 (R u7 Z342 7) 16)⟩,⟨(R u126 Z1541 126),(R Z5138 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2319,Z5730,Z2319,Z2319⟩,⟨Z3385,(R Z6911 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z4494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5270,Z1734,Z1734⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6030 u10 10),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3611,(R (R Z7085 u10 10) u28 28),Z3611,Z3611⟩⟩,⟨⟨Z982,Z4732,Z982,Z982⟩,⟨(R u117 Z1909 117),Z5487,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6534 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3821,(R (R Z7211 u75 75) u108 108),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7232 u75 75),(R u1 Z5 1)⟩,⟨Z1025,(R Z4757 u84 84),Z1025,Z1025⟩,⟨Z1928,(R Z5494 u114 114),Z1928,Z1928⟩,⟨(R u117 Z2863 117),(R (R Z6554 u28 28) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4134 u84 84) u93 93),Z7514,(R Z191 u84 84)⟩,⟨(R Z1206 u56 56),Z4882,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2072 120),Z5607,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6810,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4350,(R Z7691 u28 28),(R u71 Z364 71)⟩,⟨Z1558,(R Z5146 u84 84),Z1558,Z1558⟩,⟨Z2332,Z5737,Z2332,Z2332⟩,⟨Z3424,Z6921,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),Z4515,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,Z5285,Z1751,Z1751⟩,⟨(R u57 Z2516 57),Z6050,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R (R Z7091 u10 10) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7278 u75 75),(R u65 Z25 65)⟩,⟨Z1088,Z4782,Z1088,Z1088⟩,⟨Z1963,(R Z5522 u93 93),Z1963,Z1963⟩,⟨(R u57 Z2938 57),(R Z6713 u10 10),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z285,(R Z4163 u84 84),Z7547,Z285⟩,⟨(R u121 Z1277 121),(R Z5065 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5638 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3233 u64 64),(R (R Z6844 u28 28) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4394 u93 93),(R Z7743 u28 28),(R Z488 u78 78)⟩,⟨(R Z1600 u93 93),(R Z5177 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5774 u114 114),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),Z4564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z5419 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2635 u52 52),(R Z6142 u10 10),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3668,(R Z7120 u10 10),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3977 u84 84),Z7332,(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),(R Z4824 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5546 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6743 u10 10),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4212,(R Z7590 u28 28),(R u7 Z314 7)⟩,⟨Z1368,(R Z5101 u84 84),Z1368,Z1368⟩,⟨Z2187,Z5667,Z2187,Z2187⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6870 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4428,(R Z7799 u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R Z5224 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2428 107),(R Z5838 u114 114),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3531,Z7026,Z3531,Z3531⟩⟩,⟨⟨Z887,Z4642,Z887,Z887⟩,⟨Z1831,Z5441,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6274,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3727,(R (R Z7141 u10 10) u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4018,Z7383,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z4847,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R Z5580 u93 93),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6770,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4318,(R Z7619 u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5122 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2259,Z5701,Z2259,Z2259⟩,⟨Z3352,(R Z6892 u10 10),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4467,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1698 65),(R Z5252 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z5978,Z2454,Z2454⟩,⟨Z3577,(R Z7057 u10 10),Z3577,Z3577⟩⟩,⟨⟨Z942,(R Z4674 u114 114),Z942,Z942⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z6426,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,(R (R Z7167 u10 10) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7243 u75 75),(R u1 Z12 1)⟩,⟨(R Z1047 u53 53),(R (R Z4762 u84 84) u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨Z2869,Z6606,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4139 u84 84),(R Z7518 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z4888,Z1222,Z1222⟩,⟨(R u120 Z2076 120),Z5612,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z3191 62),(R Z6814 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4370 u93 93),Z7705,(R Z386 u80 80)⟩,⟨Z1569,(R (R Z5151 u84 84) u114 114),Z1569,Z1569⟩,⟨(R Z2342 u125 125),Z5745,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,(R Z6928 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4528,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1760,Z5291,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6086 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3641,(R Z7099 u10 10),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,Z7307,(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),Z4802,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1973 u118 118),(R Z5527 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2942 57),Z6725,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4170 u84 84),Z7554,(R Z295 u78 78)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5071 u84 84),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨Z3257,Z6851,Z3257,Z3257⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4400 u93 93) u114 114),(R (R Z7755 u28 28) u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨Z1604,(R Z5185 u84 84),Z1604,Z1604⟩,⟨(R u126 Z2377 126),Z5782,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z6993 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),Z4570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1799 107),(R Z5424 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2643 116),(R Z6166 u10 10),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3690,(R (R Z7124 u10 10) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,Z7346,(R u65 Z65 65)⟩,⟨(R Z1128 u118 118),Z4830,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z5560 u93 93) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z6750 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4227,(R Z7594 u28 28),(R u71 Z318 71)⟩,⟨Z1376,(R (R Z5105 u84 84) u93 93),Z1376,Z1376⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5681 u114 114),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3319,Z6875,Z3319,Z3319⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4439,(R Z7814 u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1657 u80 80),(R Z5233 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2433 107),Z5846,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3547,(R (R Z7040 u10 10) u75 75),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4648,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1844 u52 52),Z5446,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6362 u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3737,(R (R Z7148 u10 10) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z159,Z4024,Z7489,Z159⟩,⟨(R u71 Z1167 71),(R Z4853 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z5590,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),Z6776,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4328,(R Z7629 u108 108),(R u7 Z335 7)⟩,⟨(R Z1445 u84 84),(R Z5128 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2264 u43 43),(R Z5711 u114 114),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3359,(R Z6896 u10 10),Z3359,Z3359⟩⟩,⟨⟨Z705,Z4474,Z705,Z705⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨(R u16 Z2463 16),Z5994,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3593,(R Z7061 u10 10),Z3593,Z3593⟩⟩,⟨⟨(R Z966 u84 84),(R Z4691 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u53 53),Z5468,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6490,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩,⟨Z3782,(R Z7181 u75 75),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),(R Z4770 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1950,(R Z5511 u93 93),Z1950,Z1950⟩,⟨(R u120 Z2912 120),Z6634,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4149 u84 84),(R Z7526 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),Z4896,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2091 57),(R Z5626 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),(R Z6829 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4378 u93 93),(R Z7714 u108 108),(R u65 Z421 65)⟩,⟨Z1578,(R Z5165 u84 84),Z1578,Z1578⟩,⟨(R Z2347 u125 125),(R Z5762 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,Z6950,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4547,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R Z1764 u114 114),Z5297,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6114 u10 10),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3647,(R (R Z7103 u10 10) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,Z7311,(R u65 Z33 65)⟩,⟨Z1105,(R Z4813 u93 93),Z1105,Z1105⟩,⟨Z1977,(R Z5534 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6734 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4187 u84 84),Z7572,(R u7 Z302 7)⟩,⟨Z1355,(R Z5090 u84 84),Z1355,Z1355⟩,⟨(R (R Z2160 u10 10) u58 58),Z5656,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R Z3261 u125 125),Z6858,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4414 u93 93),Z7776,(R Z518 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5210,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z5821,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,Z7003,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),Z4584,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5430 u93 93),Z1818,Z1818⟩,⟨(R u116 Z2648 116),(R Z6202 u75 75),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3696,(R (R Z7130 u10 10) u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R Z7354 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z4836,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z5566 u93 93) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6756 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),Z4236,Z7605,(R u71 Z322 71)⟩,⟨(R Z1390 u75 75),(R (R Z5110 u84 84) u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z5687 u114 114),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3325,Z6882,Z3325,Z3325⟩⟩,⟨⟨Z615,(R Z4446 u114 114),(R Z7827 u108 108),Z615⟩,⟨(R u1 Z1666 1),Z5239,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),(R Z5862 u114 114),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3564,(R (R Z7046 u10 10) u75 75),Z3564,Z3564⟩⟩,⟨⟨Z919,Z4654,Z919,Z919⟩,⟨(R u116 Z1850 116),Z5452,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u117 Z2764 117),Z6378,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3753,(R Z7155 u10 10),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z163,Z4044,Z7494,Z163⟩,⟨(R u71 Z1174 71),Z4861,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5596,Z2061,Z2061⟩,⟨Z3071,Z6797,Z3071,Z3071⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4339,(R Z7656 u108 108),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1470 u30 30),(R Z5133 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z5725,Z2310,Z2310⟩,⟨Z3378,(R Z6901 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4490 u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1726,Z5266,Z1726,Z1726⟩,⟨Z2488,Z6010,Z2488,Z2488⟩,⟨Z3608,(R Z7082 u10 10),Z3608,Z3608⟩⟩,⟨⟨Z971,Z4706,Z971,Z971⟩,⟨Z1902,(R Z5482 u114 114),Z1902,Z1902⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6510,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3789,(R Z7204 u75 75),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7267 u75 75),(R u65 Z20 65)⟩,⟨Z1080,Z4776,Z1080,Z1080⟩,⟨Z1955,(R Z5516 u93 93),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6674 u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z263,(R Z4158 u84 84),(R Z7535 u108 108),Z263⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5060 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2115 121),(R Z5632 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6835 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4384 u93 93),(R Z7736 u28 28),(R Z436 u75 75)⟩,⟨Z1588,(R Z5171 u84 84),Z1588,Z1588⟩,⟨(R u62 Z2356 62),(R Z5768 u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3471,Z6958,Z3471,Z3471⟩⟩,⟨⟨Z811,Z4560,Z811,Z811⟩,⟨(R Z1787 u43 43),Z5305,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,(R (R Z6130 u10 10) u28 28),Z2613,Z2613⟩,⟨Z3656,(R Z7110 u10 10),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3903 u84 84),Z7321,(R u1 Z38 1)⟩,⟨Z1113,(R Z4818 u93 93),Z1113,Z1113⟩,⟨(R u7 Z1987 7),(R Z5541 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6739 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4200 u93 93),Z7582,(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R Z5095 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,Z5662,Z2180,Z2180⟩,⟨(R u126 Z3294 126),Z6864,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 Z553 16),Z4421,(R Z7783 u108 108),(R u16 Z553 16)⟩,⟨Z1639,(R Z5216 u114 114),Z1639,Z1639⟩,⟨Z2404,(R Z5827 u114 114),Z2404,Z2404⟩,⟨Z3524,Z7016,Z3524,Z3524⟩⟩,⟨⟨Z877,Z4624,Z877,Z877⟩,⟨Z1823,Z5435,Z1823,Z1823⟩,⟨Z2656,(R Z6230 u75 75),Z2656,Z2656⟩,⟨Z3712,(R (R Z7134 u10 10) u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,Z7364,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z4841,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R (R Z5572 u93 93) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z6761 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4251,Z7612,(R u71 Z327 71)⟩,⟨Z1426,(R Z5117 u84 84),Z1426,Z1426⟩,⟨Z2255,(R Z5693 u114 114),Z2255,Z2255⟩,⟨Z3337,(R Z6888 u10 10),Z3337,Z3337⟩⟩,⟨⟨(R Z647 u78 78),Z4462,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1689 65),Z5247,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,(R Z5958 u10 10),Z2443,Z2443⟩,⟨Z3570,(R (R Z7052 u10 10) u75 75),Z3570,Z3570⟩⟩,⟨⟨Z932,Z4668,Z932,Z932⟩,⟨Z1857,Z5457,Z1857,Z1857⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6398,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3759,(R Z7162 u10 10),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z185,(R Z4124 u84 84),Z7503,Z185⟩,⟨Z1193,Z4876,Z1193,Z1193⟩,⟨(R u120 Z2068 120),Z5601,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6801,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4344,(R Z7674 u108 108),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5140 u84 84),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2320,Z5731,Z2320,Z2320⟩,⟨Z3386,(R (R Z6913 u75 75) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R Z5271 u114 114),Z1739,Z1739⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6031 u10 10),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3613,(R Z7087 u10 10),Z3613,Z3613⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4751 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1914 117),(R Z5488 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2856 120),(R Z6538 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3823,(R Z7216 u75 75),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7240 u75 75),(R u1 Z6 1)⟩,⟨Z1028,(R Z4758 u84 84),Z1028,Z1028⟩,⟨Z1930,(R Z5497 u114 114),Z1930,Z1930⟩,⟨(R u117 Z2864 117),Z6578,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4135 u84 84) u93 93),Z7515,(R Z192 u84 84)⟩,⟨(R Z1207 u56 56),(R Z4883 u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2073 120),Z5609,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6811,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4362,(R (R Z7693 u28 28) u108 108),(R u71 Z366 71)⟩,⟨Z1560,(R Z5147 u84 84),Z1560,Z1560⟩,⟨Z2334,(R Z5738 u114 114),Z2334,Z2334⟩,⟨Z3425,(R Z6922 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4516,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R Z5286 u114 114),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6062 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7096 u10 10),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R (R Z7279 u75 75) u108 108),(R u65 Z26 65)⟩,⟨Z1095,Z4783,Z1095,Z1095⟩,⟨Z1965,(R Z5524 u93 93),Z1965,Z1965⟩,⟨(R u57 Z2939 57),Z6715,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,(R (R Z4166 u84 84) u114 114),(R Z7548 u108 108),Z289⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5066 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5641 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3234 u64 64),Z6848,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4395 u93 93),(R (R Z7744 u28 28) u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1601 u93 93),(R (R Z5178 u84 84) u114 114),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 Z2365 62),(R Z5777 u114 114),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,(R Z6978 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R Z4566 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,(R Z5420 u93 93),Z1792,Z1792⟩,⟨(R Z2637 u52 52),(R Z6146 u10 10),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3675,(R Z7121 u10 10),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3978 u84 84),(R Z7333 u28 28),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),(R Z4825 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),(R Z5549 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R (R Z6744 u10 10) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4215,(R Z7591 u28 28),(R u7 Z315 7)⟩,⟨Z1369,(R (R Z5102 u84 84) u93 93),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5670,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6871,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z4429,Z7800,(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1654,(R Z5227 u93 93),Z1654,Z1654⟩,⟨Z2430,(R Z5841 u114 114),Z2430,Z2430⟩,⟨Z3534,(R Z7033 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4643,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z5442,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6278 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3729,(R Z7145 u10 10),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4019,(R Z7384 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z4848,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5586 u93 93),Z2052,Z2052⟩,⟨(R u121 Z3048 121),Z6772,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,Z7620,(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5125 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z5707,Z2260,Z2260⟩,⟨Z3353,(R Z6893 u10 10),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4469,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u65 Z1700 65),Z5253,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u16 Z2458 16),Z5982,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3579,(R (R Z7058 u10 10) u28 28),Z3579,Z3579⟩⟩,⟨⟨Z943,(R Z4686 u114 114),Z943,Z943⟩,⟨Z1873,Z5465,Z1873,Z1873⟩,⟨Z2825,Z6430,Z2825,Z2825⟩,⟨Z3776,(R Z7174 u75 75),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R (R Z7244 u75 75) u108 108),(R u1 Z13 1)⟩,⟨(R Z1049 u53 53),(R Z4763 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1940,Z5508,Z1940,Z1940⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6610,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4141 u84 84),(R Z7522 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1223 120),(R Z4889 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2078,Z5615,Z2078,Z2078⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6815,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4371 u93 93),Z7706,Z387⟩,⟨Z1571,(R Z5152 u84 84),Z1571,Z1571⟩,⟨(R Z2344 u125 125),Z5746,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z6946,Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4532 u114 114),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1761 u114 114),(R Z5292 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6098,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,(R Z7100 u10 10),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,Z7308,(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),Z4805,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u118 118),(R Z5530 u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2943 57),(R Z6727 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z296,(R Z4172 u84 84),Z7556,Z296⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5072 u84 84),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2141,Z5652,Z2141,Z2141⟩,⟨(R Z3258 u125 125),(R Z6852 u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z514,(R Z4402 u93 93),Z7769,Z514⟩,⟨(R Z1605 u93 93),(R Z5192 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2380 126),Z5788,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z6995 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),Z4572,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),(R (R Z5425 u93 93) u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2645 116),(R Z6178 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3691,(R Z7127 u10 10),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,Z7347,(R u65 Z66 65)⟩,⟨Z1129,Z4831,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5561 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6751 u75 75),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4228,(R Z7596 u28 28),(R u71 Z319 71)⟩,⟨Z1378,(R (R Z5107 u84 84) u93 93),Z1378,Z1378⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z5682,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3321,Z6877,Z3321,Z3321⟩⟩,⟨⟨Z599,Z4440,(R Z7819 u108 108),Z599⟩,⟨(R Z1658 u80 80),Z5235,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2434 107),Z5852,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3548,(R (R Z7041 u10 10) u75 75),Z3548,Z3548⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4650 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1845,Z5447,Z1845,Z1845⟩,⟨(R u117 Z2757 117),Z6366,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3739,(R Z7151 u10 10),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z160,(R Z4026 u114 114),(R Z7491 u28 28),Z160⟩,⟨(R u71 Z1169 71),Z4854,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u56 56),Z5591,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6793,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4330,Z7637,(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5130 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2267 u43 43),Z5712,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3372,(R (R Z6897 u10 10) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4482,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨(R u16 Z2472 16),Z5998,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3594,(R Z7062 u10 10),Z3594,Z3594⟩⟩,⟨⟨(R Z967 u84 84),(R Z4692 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u53 53),Z5471,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6494 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3783,(R Z7182 u75 75),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R Z7259 u75 75),(R u1 Z17 1)⟩,⟨Z1076,Z4772,Z1076,Z1076⟩,⟨Z1951,(R Z5513 u93 93),Z1951,Z1951⟩,⟨(R u120 Z2913 120),(R Z6638 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4150 u84 84),(R Z7530 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z4903,Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z5627,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),Z6831,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4380 u93 93),Z7718,(R u65 Z422 65)⟩,⟨Z1584,(R (R Z5166 u84 84) u114 114),Z1584,Z1584⟩,⟨Z2348,Z5763,Z2348,Z2348⟩,⟨Z3456,Z6952,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4548,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1765,(R Z5298 u114 114),Z1765,Z1765⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6118 u10 10),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3649,(R Z7106 u10 10),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,Z7313,(R u65 Z34 65)⟩,⟨Z1107,(R Z4814 u93 93),Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R Z5535 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6735 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4195,(R Z7574 u108 108),(R u7 Z303 7)⟩,⟨Z1358,(R Z5091 u84 84),Z1358,Z1358⟩,⟨(R (R Z2161 u10 10) u58 58),(R Z5657 u114 114),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R u126 Z3291 126),(R Z6859 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4415 u93 93),Z7777,(R Z519 u43 43)⟩,⟨Z1633,Z5211,Z1633,Z1633⟩,⟨(R u126 Z2391 126),Z5822,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R Z7005 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z859,Z4587,Z859,Z859⟩,⟨Z1819,Z5431,Z1819,Z1819⟩,⟨(R u116 Z2649 116),(R Z6210 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3707,(R (R Z7131 u10 10) u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z4837,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5567 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z6758 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4246,Z7606,(R u71 Z324 71)⟩,⟨(R Z1391 u75 75),(R (R Z5113 u84 84) u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5688,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3326,(R (R Z6884 u10 10) u75 75),Z3326,Z3326⟩⟩,⟨⟨Z618,(R Z4447 u114 114),(R Z7829 u108 108),Z618⟩,⟨(R u1 Z1668 1),(R Z5241 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2439 107),Z5868,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3566,(R (R Z7047 u10 10) u75 75),Z3566,Z3566⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1851,Z5453,Z1851,Z1851⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6382,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3754,(R Z7158 u10 10),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z164,Z4046,Z7495,Z164⟩,⟨(R u71 Z1175 71),(R Z4862 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2062 120),Z5597,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6798,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4340,Z7667,(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),(R Z5136 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,(R Z5726 u114 114),Z2316,Z2316⟩,⟨Z3382,(R Z6903 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4492 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1728,Z5267,Z1728,Z1728⟩,⟨(R Z2501 u108 108),(R Z6014 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3609,(R Z7083 u10 10),Z3609,Z3609⟩⟩,⟨⟨Z973,Z4730,Z973,Z973⟩,⟨(R u117 Z1903 117),Z5483,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6514,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3792,(R (R Z7205 u28 28) u75 75),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R (R Z7268 u75 75) u108 108),(R u65 Z21 65)⟩,⟨Z1082,Z4777,Z1082,Z1082⟩,⟨Z1957,(R Z5519 u93 93),Z1957,Z1957⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6678,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z266,(R Z4159 u84 84),Z7539,Z266⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5061 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2117 121),Z5633,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,(R Z6840 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z470,(R Z4391 u93 93),(R (R Z7737 u28 28) u108 108),Z470⟩,⟨Z1589,(R (R Z5172 u84 84) u114 114),Z1589,Z1589⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5769,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3472,(R Z6961 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4561,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5306,Z1788,Z1788⟩,⟨Z2626,(R Z6134 u10 10),Z2626,Z2626⟩,⟨Z3658,(R Z7112 u10 10),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R Z7322 u28 28),(R u1 Z39 1)⟩,⟨Z1114,(R Z4819 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z5543 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6740 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4203,(R Z7584 u108 108),(R u7 Z308 7)⟩,⟨(R Z1364 u28 28),(R (R Z5096 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u108 108),Z5664,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6865 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z555,Z4422,(R Z7787 u108 108),Z555⟩,⟨Z1641,Z5220,Z1641,Z1641⟩,⟨Z2415,Z5830,Z2415,Z2415⟩,⟨Z3525,(R Z7018 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z879 26),(R Z4626 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1825,Z5436,Z1825,Z1825⟩,⟨Z2658,Z6238,Z2658,Z2658⟩,⟨Z3713,(R Z7138 u10 10),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R Z7366 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z4842,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z5575 u93 93) u114 114),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z6765,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4252,Z7613,(R u71 Z328 71)⟩,⟨Z1427,(R Z5119 u84 84),Z1427,Z1427⟩,⟨Z2256,(R Z5696 u114 114),Z2256,Z2256⟩,⟨Z3339,(R Z6889 u10 10),Z3339,Z3339⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4463,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),Z5248,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2444 107),(R Z5962 u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3572,(R Z7054 u10 10),Z3572,Z3572⟩⟩,⟨⟨Z935,Z4670,Z935,Z935⟩,⟨(R u116 Z1860 116),(R Z5458 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6406,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3760,(R (R Z7163 u10 10) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4130 u84 84),Z7506,(R Z188 u84 84)⟩,⟨Z1203,(R Z4877 u114 114),Z1203,Z1203⟩,⟨Z2069,(R Z5602 u114 114),Z2069,Z2069⟩,⟨(R u116 Z3106 116),(R Z6802 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4346 u114 114),Z7675,(R u7 Z344 7)⟩,⟨Z1553,(R Z5141 u84 84),Z1553,Z1553⟩,⟨Z2323,(R Z5732 u114 114),Z2323,Z2323⟩,⟨Z3388,Z6918,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4508,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5272,Z1740,Z1740⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6034 u75 75),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3614,(R Z7088 u10 10),Z3614,Z3614⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z4754 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1919,Z5489,Z1919,Z1919⟩,⟨(R u120 Z2859 120),(R Z6542 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3824,(R (R Z7217 u28 28) u75 75),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41183 ok41183)
