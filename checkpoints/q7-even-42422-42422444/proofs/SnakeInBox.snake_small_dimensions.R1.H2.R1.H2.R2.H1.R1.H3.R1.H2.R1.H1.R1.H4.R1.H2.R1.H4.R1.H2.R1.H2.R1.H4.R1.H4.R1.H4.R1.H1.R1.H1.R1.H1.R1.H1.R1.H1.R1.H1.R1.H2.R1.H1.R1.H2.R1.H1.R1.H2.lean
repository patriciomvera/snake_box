import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426187) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 94566456573996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206735) (lf 868442) (lf 15101206735) (lf 15101206735)) (node (lf 9187586568371679461560) (lf 6051207673089068548108) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 81000833945388945089052676) (lf 85765531271196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 126450682773558) (lf 3557187603) (lf 3557187603)) (node (lf 6241869901) (lf 1130485979237498892) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 855785094202769428) (lf 3277083) (lf 3277083))) (node (node (lf 46732801187861) (lf 1008892086894460956) (lf 46732801187861) (lf 46732801187861)) (node (lf 6644392003) (lf 12885426234) (lf 6644392003) (lf 6644392003)) (node (lf 9003074085041039229092) (lf 1130534359360454692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424599) (lf 1071957877390688292) (lf 3424599) (lf 3424599))) (node (node (lf 6375858207) (lf 15301640232) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1008918473160179788) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 5460866824533992112136) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539327) (lf 8191327250706466537534) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597575) (lf 123151745466379) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 125351036928052) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 15301689444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105533) (lf 101166210973708) (lf 2105533) (lf 2105533))) (node (node (lf 1302673) (lf 85767678771228) (lf 1302673) (lf 1302673)) (node (lf 16644571321) (lf 13690830902) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451415) (lf 137999850569748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 7674584207470803320854) (lf 3260721) (lf 3260721))) (node (node (lf 10604437638) (lf 1116987273641295912) (lf 10604437638) (lf 10604437638)) (node (lf 15369543875) (lf 136347495612474) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 1130511270018580522) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 107764488912964) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 1116987273641361452) (lf 2885984291) (lf 2885984291)) (node (lf 113263322349706) (lf 116554273046612) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 828744803935240200) (lf 679987) (lf 679987)) (lf 1138728))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 116554004594740) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907527) (lf 16845684853) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 7453340366678639755276) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 125351037190198) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288977) (lf 1130500273559961622) (lf 6510288977) (lf 6510288977)) (node (lf 3522875) (lf 936849887629803542) (lf 3522875) (lf 3522875))) (node (node (lf 50031738707987) (lf 7113981992) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736546106338197510) (lf 15435874362) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257893) (lf 138001998348358) (lf 15638257893) (lf 15638257893)) (node (lf 3244399) (lf 8560289142783976652842) (lf 3244399) (lf 3244399))) (node (node (lf 29140078370853) (lf 94566456180780) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 136353669906516) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 999890385868931080) (lf 991349) (lf 991349)) (lf 123154631229492))) (node (node (node (lf 1122313) (lf 85765531172892) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 8456454196) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930389) (lf 1130500272620437512) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 747687708029386772) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 9150539909450900865052) (lf 1812127763) (lf 1812127763)) (node (lf 106115691421881) (lf 15435874358) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 891803996690890788) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 112157300195368) (lf 86322065875085) (lf 86322065875085)) (node (lf 15637995657) (lf 123158187999296) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1130514570432561222) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 999906881764573252) (lf 3506553) (lf 3506553))) (node (node (lf 126455515504774) (lf 1116987273641639980) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027448523) (lf 126452293746774) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 5534689831825006821388) (lf 7986798647) (lf 7986798647)) (lf 1138742)))) (node (node (node (node (lf 286739) (lf 116557292945492) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 116553870131252) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322190992) (lf 1032282) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007723) (lf 828744804203675660) (lf 1007723) (lf 1007723))) (node (node (lf 112711552868493) (lf 954848888547082268) (lf 112711552868493) (lf 112711552868493)) (node (lf 12013813906) (lf 954868679756480566) (lf 12013813906) (lf 12013813906)) (node (lf 6510321693) (lf 1130496974353940492) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 1071957876316946452) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 85770363551772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 1035940071326974010) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 138001461329982) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 8191291207615796346916) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 868392) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1026932871938129996) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040706222) (lf 6493884492663606050824) (lf 16040706222) (lf 16040706222)) (node (lf 85771235573788) (lf 8781650089261079969866) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1335443) (lf 1106006) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8456192052) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 15301853284) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058959936815292) (lf 7453250294686092181516) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1433739) (lf 85770363125788) (lf 1433739) (lf 1433739)) (node (lf 34638576115755) (lf 1035944469373550646) (lf 34638576115755) (lf 34638576115755)) (node (lf 15034212558) (lf 138001058529300) (lf 15034212558) (lf 15034212558)) (node (lf 3391797) (lf 8781388851895389683734) (lf 3391797) (lf 3391797))) (node (node (lf 188425) (lf 5771788328) (lf 188425) (lf 188425)) (node (lf 14295867589) (lf 7114276922) (lf 14295867589) (lf 14295867589)) (node (lf 8781695141208057757862) (lf 1130522265135022122) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 118759605190744) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 918828887084285996) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 116555346788436) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007267) (lf 8191029983444245594120) (lf 2007267) (lf 2007267)) (lf 1116987274916986924))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 14227767348) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 138001997799494) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 8781650055176219508748) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 918820091930968092) (lf 5435957257) (lf 5435957257)) (node (lf 69823216705591) (lf 8456454198) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062288) (lf 1130512368188047382) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522881) (lf 1071957876451164182) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897410068490) (lf 7114014760) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503843527) (lf 8456585274) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084363) (lf 127555697860712) (lf 61030211084363) (lf 61030211084363)) (node (lf 3482023) (lf 972878686393663536) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 864785694911365164) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027648652) (lf 7114276950) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2040053) (lf 828759097586614280) (lf 2040053) (lf 2040053)) (lf 9060728884))) (node (node (node (lf 1138699) (lf 1008892084880736284) (lf 1138699) (lf 1138699)) (node (lf 11215841098488869093392) (lf 15301640244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189211) (lf 1130511267736879112) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260685) (lf 8191093040436098662420) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 1026906483659030556) (lf 10403094675) (lf 10403094675)) (node (lf 141300197695665) (lf 136347495776310) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 1130525562596212762) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 1044926384021766180) (lf 3211601) (lf 3211601))) (node (node (lf 103364630364300) (lf 1008922871206674472) (lf 103364630364300) (lf 103364630364300)) (node (lf 14564237449) (lf 126456722931776) (lf 14564237449) (lf 14564237449)) (node (lf 7315693645) (lf 1130517869235929162) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 1071965575314260038) (lf 3375485) (lf 3375485))) (node (node (lf 57727112224777) (lf 8412724198492798189612) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 1032278) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929)) (lf 116557561364538)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 125351036895284) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9150612004428334268512) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 828747003226963980) (lf 1007709) (lf 1007709))) (node (node (lf 6346382602072256233604) (lf 1026906483658752028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461588500) (lf 105560230330422) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 8560262109091584475156) (lf 3522857) (lf 3522857))) (node (node (lf 116558702747780) (lf 94561892663336) (lf 116558702747780) (lf 116558702747780)) (node (lf 8338874188302428700867) (lf 112158642372666) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 138002669289552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 8781695104366632828964) (lf 3277151) (lf 3277151))) (node (node (lf 532509) (lf 136347898544168) (lf 532509) (lf 532509)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 747678911130927112) (lf 974947) (lf 974947)) (lf 85771235835932))) (node (node (node (lf 872488965) (lf 7114276871) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1026926274868150324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 15436071014) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 7453277316283856453644) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 85767947239452) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909034) (lf 6040502326) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123160269275294) (lf 1130514567077117972) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 891803995751366678) (lf 3522869) (lf 3522869))) (node (node (lf 729109) (lf 8456142888) (lf 729109) (lf 729109)) (node (lf 15369543813) (lf 123152416636986) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1130507971886301232) (lf 1908841) (lf 1908841)) (node (lf 3228009) (lf 1044949473900167248) (lf 3228009) (lf 3228009))) (node (node (lf 12013854883) (lf 11543167020) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1026937269984641108) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635)) (lf 105562444922932))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 123151745466420) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 138004682154094) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 747680011447877652) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 112160655638556) (lf 9731940489) (lf 9731940489)) (node (lf 12886466734) (lf 15033172022) (lf 12886466734) (lf 12886466734)) (node (lf 1859683) (lf 1130525562327777302) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 8191327228716233981974) (lf 3227973) (lf 3227973))) (node (node (lf 86871821664394) (lf 954868679756480552) (lf 86871821664394) (lf 86871821664394)) (node (lf 14564253893) (lf 112163071557696) (lf 14564253893) (lf 14564253893)) (node (lf 61030076801099) (lf 1130514569895690302) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473779) (lf 8781695110963702595632) (lf 3473779) (lf 3473779))) (node (node (lf 125355869642914) (lf 8412670155297269645356) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1026943867054456918) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 972878683709308936) (lf 8523817079) (lf 8523817079)) (lf 9060401206))) (node (node (node (lf 614411) (lf 774704901304713244) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 868404) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 1130522262853320712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 972868788909965332) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 85770363387932) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119024) (lf 136347898544182) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304280612) (lf 1130496975964553252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673))) (node (node (lf 253979) (lf 123151745466408) (lf 253979) (lf 253979)) (node (lf 15638077577) (lf 136352327729216) (lf 15638077577) (lf 15638077577)) (node (lf 15906676909) (lf 1130531063778312272) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 999913478834339920) (lf 3473789) (lf 3473789))) (node (node (lf 10920940892388331913224) (lf 1008900882987483180) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714439) (lf 123152416637018) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988130267224) (lf 7231790286609372577804) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 123151745236999)))) (node (node (node (node (lf 1597573) (lf 6040502279) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 8456159284) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 136354475212896) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056429) (lf 7969732107153134878732) (lf 2056429) (lf 2056429))) (node (node (lf 7527046286980775231620) (lf 85770363109404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 112155958018102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 1130534357749841932) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457325) (lf 6272631657866327261206) (lf 3457325) (lf 3457325))) (node (node (lf 5838921751) (lf 1026915279751708712) (lf 5838921751) (lf 5838921751)) (node (lf 11953868503918561476612) (lf 6040502330) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805324288167) (lf 138004682555502) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 972874287676063792) (lf 3490145) (lf 3490145))) (node (node (lf 794641) (lf 954857684640104492) (lf 794641) (lf 794641)) (node (lf 927853687049044106) (lf 1117004865827848268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 7969660047360073564168) (lf 1007699) (lf 1007699)) (lf 10470121500))) (node (node (node (lf 2483134469) (lf 1138778) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 112155958018100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 16644030584) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 855785093665898508) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 7822284264148849655836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953559197) (lf 704566) (lf 12953559197) (lf 12953559197)) (node (lf 6510338141) (lf 1130488178931875862) (lf 6510338141) (lf 6510338141)) (node (lf 3522871) (lf 6494019608349008805910) (lf 3522871) (lf 3522871))) (node (node (lf 32437539397651) (lf 116553870131240) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182341) (lf 15301640250) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738601) (lf 1130525564072607792) (lf 66527500738601) (lf 66527500738601)) (node (lf 3441003) (lf 7969786166841337839658) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 1026915279751823404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 125358553464916) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 101166210940936) (lf 2056371) (lf 2056371)) (lf 5771788299))) (node (node (node (lf 1122439) (lf 1032203) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 136347495612468) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 1130488177992351752) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 8265096193911231774748) (lf 14026940553) (lf 14026940553)) (node (lf 12819218590) (lf 15301640246) (lf 12819218590) (lf 12819218590)) (node (lf 15504023779) (lf 137999850618906) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 936849887898239002) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 105560230330408) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077639) (lf 12885606464) (lf 15638077639) (lf 15638077639)) (node (lf 109412288176133265261609034) (lf 1130531062570352702) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 1044939579503476798) (lf 3408249) (lf 3408249))) (node (node (lf 125355869642884) (lf 1008900880974135340) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 123153758814294) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 8191246156226359771144) (lf 8523800679) (lf 8523800679)) (lf 7113981959))) (node (node (node (lf 1663115) (lf 774704903854850076) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 105557411708982) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584816600607743361050) (lf 666609718516678668) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 7453250299084138692628) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 10469720092) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 1008911876090232890) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 1130512369127571492) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490133) (lf 855785095276511268) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 1026943867054456872) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476048404616) (lf 8412670172889455689804) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 69826438324303) (lf 1071978764957499486) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 1044957171689521246) (lf 3383707) (lf 3383707))) (node (node (lf 58827831894059) (lf 1026915281496997932) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 15301640282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 136904835801273) (lf 7969660049559096819724) (lf 136904835801273) (lf 136904835801273)) (lf 475147))))) (node (node (node (node (node (lf 548869) (lf 105561572507655) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 136350985551916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206733) (lf 136347495776346) (lf 15101206733) (lf 15101206733)) (node (lf 9445854496202495295672) (lf 747680010911006732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 81000834017446539126980612) (lf 85765799706652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 7114014774) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 1130488178260787212) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 936849887495585812) (lf 3326235) (lf 3326235))) (node (node (lf 117108525670547) (lf 125354795368476) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 138000119152682) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490135) (lf 8781532974780047196196) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 1117018059967332392) (lf 10671579287) (lf 10671579287)) (node (lf 50033081294923) (lf 1035940071327055948) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902862) (lf 6051162634893771505672) (lf 16040902862) (lf 16040902862)) (node (lf 85771235426332) (lf 8191291225207982391364) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1204363) (lf 123154631229526) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 126450682773556) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 1117018059967381604) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007277) (lf 909818393589792780) (lf 2007277) (lf 2007277))) (node (node (lf 1433745) (lf 1008892084880850972) (lf 1433745) (lf 1433745)) (node (lf 2031801) (lf 1117004865827602486) (lf 2031801) (lf 2031801)) (node (lf 105784551419033653416149022) (lf 1130496974890811412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 7969732112650693017622) (lf 3309873) (lf 3309873))) (node (node (lf 188437) (lf 94566456066088) (lf 188437) (lf 188437)) (node (lf 117111747289283) (lf 8456421434) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 108864000540742) (lf 3457381) (lf 3457381))) (node (node (lf 3422904355) (lf 94566456131628) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 1008922871206690900) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 7010438362724686807048) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94564040146951))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 116554273030196) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 138000118751274) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 8781532961585907662860) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 864776898818342940) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 126450683035702) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 134702523662358) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 972878684648833046) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 442408) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504854511622) (lf 126452293746746) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712016103) (lf 138002266783818) (lf 16712016103) (lf 16712016103)) (node (lf 3285391) (lf 8781695107665167712298) (lf 3285391) (lf 3285391))) (node (node (lf 55528357437477) (lf 8412580083304722071596) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062963875027697860) (lf 14228111444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958565) (lf 1044926382142717960) (lf 958565) (lf 958565)) (lf 425995))) (node (node (node (lf 2751602697) (lf 864776894657396764) (lf 2751602697) (lf 2751602697)) (node (lf 35737416622121) (lf 1026943867054456884) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885013) (lf 134702523547656) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 6493992585651732906004) (lf 3178765) (lf 3178765))) (node (node (lf 3422773267) (lf 954848891365916700) (lf 3422773267) (lf 3422773267)) (node (lf 106115691389105) (lf 1117019159478976566) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1130512368456482842) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 936839992964677668) (lf 3342667) (lf 3342667))) (node (node (lf 103914386137229) (lf 13690830888) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638077637) (lf 1008911878103760960) (lf 15638077637) (lf 15638077637)) (node (lf 7315742821) (lf 1130517868967493702) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 972886383511928902) (lf 3539321) (lf 3539321))) (node (node (lf 1035923583015338118) (lf 94566456410156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 868438) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 5682263784414951669772) (lf 7986667575) (lf 7986667575)) (lf 136348502523958)))) (node (node (node (node (lf 548883) (lf 116554004594699) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 5771804724) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 136347898544218) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 8781325796003048243212) (lf 1007707) (lf 1007707))) (node (node (lf 95118293049477) (lf 85767678754844) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387172460461703204) (lf 105559156588598) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241820749) (lf 1130500272888872972) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 7674755343157132083220) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747794) (lf 136349911810076) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235342531) (lf 112157300195386) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 138001863983172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 8781587017975575740452) (lf 3473755) (lf 3473755))) (node (node (lf 14966579351) (lf 8456585256) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 13690945612) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 7453115184498247565320) (lf 131407076245678) (lf 131407076245678)) (node (lf 954848892238331932) (lf 8781695125257353756746) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1597587) (lf 704523) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 918839882200645684) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1117018060370149476) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975227999) (lf 7969759128750899150860) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1695883) (lf 864776894657544220) (lf 1695883) (lf 1695883)) (node (lf 34638576115739) (lf 116555346772022) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 1130507970007253012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 792724803949035542) (lf 3424565) (lf 3424565))) (node (node (lf 729111) (lf 123151745187880) (lf 729111) (lf 729111)) (node (lf 15369609413) (lf 737338) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 1130525563669954602) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408231) (lf 122058140074078) (lf 3408231) (lf 3408231))) (node (node (lf 12013838499) (lf 94564040228908) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 14227783764) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 747687707224080392) (lf 2007251) (lf 2007251)) (lf 3624304651))) (node (node (node (lf 13221601413) (lf 868363) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1117009263874179124) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 138002266234954) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 8781695091172493295628) (lf 3252619) (lf 3252619))) (node (node (lf 401425) (lf 8265060165114212745244) (lf 401425) (lf 401425)) (node (lf 69823216705583) (lf 1026943867054456886) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752589668568) (lf 1130514567211335702) (lf 140752589668568) (lf 140752589668568)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 475176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127007486173379) (lf 16643981370) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030211084331) (lf 138004682702958) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359091) (lf 999900284157935664) (lf 3359091) (lf 3359091))) (node (node (lf 125905692565667) (lf 918828888023990316) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 737366) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 8781442887394336833544) (lf 2007269) (lf 2007269)) (lf 9328607286))) (node (node (node (lf 106507) (lf 1026906483658653724) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 1117018059967332404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133398212635) (lf 1130512367248523272) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 8560027921910960783380) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 1035913683047989276) (lf 12013707411) (lf 12013707411)) (node (lf 869299194305118384) (lf 8456585270) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930430971941) (lf 1130531060154433562) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244369) (lf 828755800930730020) (lf 3244369) (lf 3244369))) (node (node (lf 846763051944411276) (lf 1026937269984591912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15637979273) (lf 1035933475868033088) (lf 15637979273) (lf 15637979273)) (node (lf 7315693613) (lf 1130525565817438282) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 936859785516154954) (lf 3391869) (lf 3391869))) (node (node (lf 57727649128457) (lf 1008900881645305900) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 136347898544214) (lf 14966972619) (lf 14966972619)) (node (lf 13872496543863466164312) (lf 6493920523659648335884) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 9328836666)))) (node (node (node (node (lf 1138821) (lf 14227767307) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 126450682740788) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916739) (lf 1026943868799320160) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 7453178237092054122508) (lf 893021) (lf 893021))) (node (node (lf 7526974222789667537028) (lf 1035913683047710748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307680279) (lf 12885426230) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 747682210605383702) (lf 3195179) (lf 3195179))) (node (node (lf 1237015) (lf 864785690750451752) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 116555346772026) (lf 1613893) (lf 1613893)) (node (lf 13208400242012188368994) (lf 138003206160472) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3318163) (lf 101166479622186) (lf 3318163) (lf 3318163))) (node (node (lf 794653) (lf 94561624293420) (lf 794653) (lf 794653)) (node (lf 99740291233317385855918090) (lf 125358016593996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 6493920521460625080328) (lf 974931) (lf 974931)) (lf 1026906486276390940))) (node (node (node (lf 2483101701) (lf 7114276875) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 12885426228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098995421161226388) (lf 16643981418) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529118) (lf 7969786150348663422988) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433759) (lf 1026906483658801180) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909018) (lf 123151745466422) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966964382) (lf 1130517865612050452) (lf 14966964382) (lf 14966964382)) (node (lf 3359031) (lf 936839992025153558) (lf 3359031) (lf 3359031))) (node (node (lf 5972860937) (lf 3892756520) (lf 5972860937) (lf 5972860937)) (node (lf 125908377247941) (lf 15033172026) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 1130512369932877872) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 999917875672891480) (lf 3309929) (lf 3309929))) (node (node (lf 15235080355) (lf 94566456148012) (lf 15235080355) (lf 15235080355)) (node (lf 59928551661581) (lf 14227816532) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603)) (lf 116557561364532))) (node (node (node (lf 73735) (lf 16643981323) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 125351037157428) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 1130480481410842632) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 6272568606372032331796) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 918820094346887196) (lf 11879456909) (lf 11879456909)) (node (lf 12886466718) (lf 1117015860944044086) (lf 12886466718) (lf 12886466718)) (node (lf 6913040483) (lf 1130531059885998102) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 8781650060673777647638) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 105558888153128) (lf 1286173) (lf 1286173)) (node (lf 15637995717) (lf 116561118134336) (lf 15637995717) (lf 15637995717)) (node (lf 61030076801067) (lf 1130517868430622782) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506547) (lf 891817192172601406) (lf 3506547) (lf 3506547))) (node (node (lf 1026915284114751620) (lf 954857686116761644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 123152416637014) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 999900281473581064) (lf 8121147495) (lf 8121147495)) (lf 9328836662))) (node (node (node (lf 1155211) (lf 7527046286976412385308) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 8456585268) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 1130525561388253192) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 999890386674237460) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 1008892084881145884) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620096901296) (lf 954868679756480570) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076771388835266596) (lf 1130500274499485732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 7969786163542802956324) (lf 3375445) (lf 3375445))) (node (node (lf 253975) (lf 704552) (lf 253975) (lf 253975)) (node (lf 15638143113) (lf 12885934144) (lf 15638143113) (lf 15638143113)) (node (lf 15906480301) (lf 1130534362313244752) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 999917876880851032) (lf 3506557) (lf 3506557))) (node (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 15033172058) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299993) (lf 7305577262904345001996) (lf 141303956299993) (lf 141303956299993)) (lf 123154631229498)))) (node (node (node (node (lf 1138823) (lf 9060434006) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 105557411708980) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076869) (lf 15033417824) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056381) (lf 8560027917512914272268) (lf 2056381) (lf 2056381))) (node (node (lf 647215) (lf 85765799723036) (lf 647215) (lf 647215)) (node (lf 1396180759362289686) (lf 1008918473160097846) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 69825498701903) (lf 1130485979774369812) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801))) (node (node (lf 86871553228934) (lf 1035922479140667432) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953940561512599404548) (lf 123151745466426) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 999895885440335920) (lf 3514795) (lf 3514795))) (node (node (lf 794689) (lf 94563771777068) (lf 794689) (lf 794689)) (node (lf 927853687049044106) (lf 136353133035596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007667) (lf 8559955857719852957704) (lf 1007667) (lf 1007667)) (lf 85770362912779))) (node (node (node (lf 4630618117) (lf 9060728922) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1008918473160097844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 137998105485324) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018049) (lf 882806691430170636) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 864776896133988380) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 136347495612470) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 1130493676490096662) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 8781415873493153955862) (lf 3359035) (lf 3359035))) (node (node (lf 50029725442067) (lf 6040240168) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172895966150788) (lf 1117018059967332410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760168) (lf 1130531061630828592) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3457387) (lf 8560081977201117233194) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 1035922479140782124) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 126458065109076) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 891803994811842568) (lf 1859795) (lf 1859795)) (lf 9328836660))) (node (node (node (lf 1237127) (lf 136348502573176) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 8456421428) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 1130493675550572552) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 747682210471165972) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 8412670146501176623132) (lf 14027202705) (lf 14027202705)) (node (lf 1581121) (lf 1117018059967332406) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 792724804888559652) (lf 3342663) (lf 3342663))) (node (node (lf 51129237069845) (lf 12885426216) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027382921) (lf 1008911876090445888) (lf 14027382921) (lf 14027382921)) (node (lf 109412288176133265261609002) (lf 1130534361105285182) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 1071961177267748926) (lf 3424633) (lf 3424633))) (node (node (lf 95668720124038) (lf 1026915279752052780) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989319) (lf 15301640278) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 8191327221019652587528) (lf 8523800663) (lf 8523800663)) (lf 9060565046))) (node (node (node (lf 1155085) (lf 8412490002516081475612) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 5771837494) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825607806998102042) (lf 1103463281961631756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 7010555462912068419604) (lf 3162395) (lf 3162395))) (node (node (lf 3557007381) (lf 85770363420700) (lf 3557007381) (lf 3557007381)) (node (lf 5033746499) (lf 1026926274868150330) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 1130514568150859812) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539285) (lf 891813892295540772) (lf 3539285) (lf 3539285))) (node (node (lf 4228112411) (lf 15033172008) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874094915720) (lf 954875278302806092) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 69826438324271) (lf 1130534363252768862) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408255) (lf 1071978769453793374) (lf 3408255) (lf 3408255))) (node (node (lf 90067113590792198824411146) (lf 126455380754476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513254010252525584) (lf 1117018059967332442) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 9445854497302812360920) (lf 8191020978444014092300) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1138746))))) (node (node (node (node (node (lf 548871) (lf 105561572507659) (lf 548871) (lf 548871)) (node (lf 95669055742090) (lf 11543756844) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027432081) (lf 8456585306) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 6272568601973985820684) (lf 2056315) (lf 2056315))) (node (node (lf 81000834017453136398098442) (lf 864776894657495068) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3691405347) (lf 475190) (lf 3691405347) (lf 3691405347)) (node (lf 6510321749) (lf 1130493675819008012) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 972878684514615316) (lf 3391773) (lf 3391773))) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 105561572507706) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 138000521805872) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 7969885242734605287460) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 125352782102568) (lf 12819095707) (lf 12819095707)) (node (lf 58829174317131) (lf 13690912844) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902830) (lf 747674513084350472) (lf 16040902830) (lf 16040902830)) (node (lf 85771235524636) (lf 8781695121958818873412) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1335435) (lf 7114244107) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 7114014772) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400518164) (lf 125352782151780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007229) (lf 1044926382411153420) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 85769020948508) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 116554273030198) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 134702523645972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326257) (lf 8191093041535610290198) (lf 3326257) (lf 3326257))) (node (node (lf 1543675913) (lf 3624304680) (lf 1543675913) (lf 1543675913)) (node (lf 125907840311491) (lf 123151745499194) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1130514568553513002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 111063023796298) (lf 3506533) (lf 3506533))) (node (node (lf 6644129827) (lf 94561892745260) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 1026937269984608340) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 7305586267904576503816) (lf 2023669) (lf 2023669)) (lf 94567328858156))) (node (node (node (lf 13221568645) (lf 15301640203) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 1026937269984591924) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 138000521404464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 8781541968785162420236) (lf 3195139) (lf 3195139))) (node (node (lf 139273) (lf 7822338307344378200092) (lf 139273) (lf 139273)) (node (lf 69823350956063) (lf 7114276918) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179345) (lf 138001058545686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 8456159272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 868410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 138002669437008) (lf 16712016101) (lf 16712016101)) (node (lf 3309935) (lf 855785096081817648) (lf 3309935) (lf 3309935))) (node (node (lf 29139809902597) (lf 864785693569187884) (lf 29139809902597) (lf 29139809902597)) (node (lf 1062963875027697804) (lf 123151745499222) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958549) (lf 1071947979906990088) (lf 958549) (lf 958549)) (lf 1138740))) (node (node (node (lf 9740061023700435124228) (lf 918820090991149084) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416605737) (lf 15033172020) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 138001058430984) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))) (node (node (lf 5570256915) (lf 85767947468828) (lf 5570256915) (lf 5570256915)) (node (lf 141300197744825) (lf 126452293746742) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139264581) (lf 1130514567479771162) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457357) (lf 972868789983707172) (lf 3457357) (lf 3457357))) (node (node (lf 86321998758028) (lf 116554004594728) (lf 86321998758028) (lf 86321998758028)) (node (lf 14027366537) (lf 125357211287616) (lf 14027366537) (lf 14027366537)) (node (lf 7315742797) (lf 1130525565549002822) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075))) (node (node (lf 26940786647049) (lf 94565114265644) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 8456585302) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791)) (lf 9060728886)))) (node (node (node (node (lf 548899) (lf 116557561380948) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 6040240180) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8486529217773582450784) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 747682209934295052) (lf 1007675) (lf 1007675))) (node (node (lf 112711552835717) (lf 85767947190300) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 1026926274868150326) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 1130507969470382092) (lf 6241820701) (lf 6241820701)) (node (lf 3408169) (lf 8191291198819703324692) (lf 3408169) (lf 3408169))) (node (node (lf 116558232961156) (lf 10470015004) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 13690830906) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 138001998200902) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490139) (lf 8781623046772594769956) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 16643981352) (lf 14966841503) (lf 14966841503)) (node (lf 58829979607107) (lf 8486511192379956658252) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 5534689829625983565832) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967367708) (lf 8781695128555888640080) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1597603) (lf 1138774) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 105558888153140) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070630109380) (lf 15435907174) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975227967) (lf 8560054939110678544396) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302663) (lf 918820090991296540) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 14227767350) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212510) (lf 1130511268542185492) (lf 15034212510) (lf 15034212510)) (node (lf 3473717) (lf 101166211055638) (lf 3473717) (lf 3473717))) (node (node (lf 5972877321) (lf 426024) (lf 5972877321) (lf 5972877321)) (node (lf 15369674949) (lf 8456454202) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 1130531061228175402) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424615) (lf 127555698212968) (lf 3424615) (lf 3424615))) (node (node (lf 15235063971) (lf 1026915279751790636) (lf 15235063971) (lf 15235063971)) (node (lf 51132458688581) (lf 116556688965716) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056439) (lf 6272631650169745866760) (lf 2056439) (lf 2056439)) (lf 9328574516))) (node (node (node (lf 11074183301) (lf 1138794) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 116556688949300) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 138002668888144) (lf 66526426882133) (lf 66526426882133)) (node (lf 3285391) (lf 5682272796012252938260) (lf 3285391) (lf 3285391))) (node (node (lf 663569) (lf 8412634117704157593628) (lf 663569) (lf 663569)) (node (lf 96114251527134608856825886) (lf 1035951066443415606) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140752589668560) (lf 1130517865746268182) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 7969849206241004863510) (lf 3178821) (lf 3178821))) (node (node (lf 86871888846986) (lf 8456192040) (lf 86871888846986) (lf 86871888846986)) (node (lf 1035941177349128326) (lf 1032250) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930565173323) (lf 1130511271360757822) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391859) (lf 1044936280431722544) (lf 3391859) (lf 3391859))) (node (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 136347495645270) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253)) (lf 116553870131211))) (node (node (node (lf 221195) (lf 10469310492) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 125352782102580) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909905947) (lf 1130514566271811592) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 792724803814817812) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 85769021210652) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151800) (lf 16643981366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139018789) (lf 1130534358689366042) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260753) (lf 7969759141945038684196) (lf 3260753) (lf 3260753))) (node (node (lf 103364630315148) (lf 116555346772008) (lf 103364630315148) (lf 103364630315148)) (node (lf 15638143185) (lf 12885770304) (lf 15638143185) (lf 15638143185)) (node (lf 7315497005) (lf 1130534361910591562) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 972888582535184458) (lf 3416479) (lf 3416479))) (node (node (lf 1333122667527872548) (lf 123156845821996) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 16040714443) (lf 1026943867054456922) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 828743704692031500) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 9060433978)))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 7113982004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 828752500785184780) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7527046280383705464964) (lf 10469408796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161687) (lf 1116998268757737526) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825498701915) (lf 1130517865075179532) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 828747003898052630) (lf 3244331) (lf 3244331))) (node (node (lf 5838659603) (lf 954857684640038952) (lf 5838659603) (lf 5838659603)) (node (lf 55530505150531) (lf 14227767354) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643239) (lf 138003608813662) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 101166882275376) (lf 3408225) (lf 3408225))) (node (node (lf 6510092317) (lf 94561892728876) (lf 6510092317) (lf 6510092317)) (node (lf 99740291233317385788735498) (lf 126457528238156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 828743704423596040) (lf 974899) (lf 974899)) (lf 85769020735495))) (node (node (node (lf 4630585349) (lf 9329000538) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 105561572507700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098997070629994644) (lf 1032298) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093884496544902529086) (lf 8560081960708442816524) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695903) (lf 85769020981276) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957843482) (lf 125351037157430) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 1130525562193559572) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 972868789044183062) (lf 3408183) (lf 3408183))) (node (node (lf 729097) (lf 105557411676200) (lf 729097) (lf 729097)) (node (lf 117111747289221) (lf 123153758814266) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 1130514568956166192) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359083) (lf 1044957170481561694) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 864785690750566444) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947084) (lf 8412724220483030745172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419)) (lf 5771788295))) (node (node (node (lf 188423) (lf 16644137080) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 126450683002932) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 1130484879457419272) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 828744804740546580) (lf 3416479) (lf 3416479))) (node (node (lf 14026940557) (lf 954848888681562140) (lf 14026940557) (lf 14026940557)) (node (lf 105565935485086) (lf 123153758814262) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 101166211088410) (lf 3211591) (lf 3211591))) (node (node (lf 1946378261) (lf 1008911876090232872) (lf 1946378261) (lf 1946378261)) (node (lf 13356277897) (lf 954868682575216704) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619))) (node (node (lf 125355399856260) (lf 116559775957036) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 15033172054) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1044936277747367944) (lf 8121147479) (lf 8121147479)) (lf 6040240139))) (node (node (node (lf 1269899) (lf 7822194192156302082076) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 16643981364) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961242) (lf 1130531058946473992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 1044926382948024340) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 1026906483659063324) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 105558888153146) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 1130507971080994852) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391829) (lf 8560081973902582349860) (lf 3391829) (lf 3391829))) (node (node (lf 516127) (lf 7114276904) (lf 516127) (lf 516127)) (node (lf 1044953874766020804) (lf 1116998269160849472) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1957999) (lf 1130525566756962392) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 1044953873154637912) (lf 3539325) (lf 3539325))) (node (node (lf 58826892337187) (lf 125355869110316) (lf 58826892337187) (lf 58826892337187)) (node (lf 8781650092566125297862) (lf 1117015860944044122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456441) (lf 7453151215494289850380) (lf 136905775456441) (lf 136905775456441)) (lf 9060565050)))) (node (node (node (node (lf 1204359) (lf 6040502283) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 5771837492) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 1117015861346893920) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 8781388846397831544844) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 918820090991263772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1573049) (lf 1035940071326974006) (lf 1573049) (lf 1573049)) (node (lf 69825498701855) (lf 1130488178797658132) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 828752501456273430) (lf 3211569) (lf 3211569))) (node (node (lf 86871553228934) (lf 94565113888808) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953940565910645915652) (lf 7114244154) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 138001058709546) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 1044931881714122800) (lf 3375461) (lf 3375461))) (node (node (lf 10625756967207314882576) (lf 1008900880973856812) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 113263389532298) (lf 13691240524) (lf 113263389532298) (lf 113263389532298)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091)) (lf 327687))) (node (node (node (lf 4630814725) (lf 9329164378) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 13690830900) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 137999045009434) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 909828289194442764) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 864776896402423836) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 8456421430) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 137999850586134) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 828759098526138390) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 125351036895272) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 125352782102586) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311464) (lf 1130534360165761072) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3539307) (lf 972878685991010346) (lf 3539307) (lf 3539307))) (node (node (lf 29139809902627) (lf 94565114003500) (lf 29139809902627) (lf 29139809902627)) (node (lf 112713566560397) (lf 14227947604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 936839991085629448) (lf 1728691) (lf 1728691)) (lf 6040223755))) (node (node (node (lf 1368199) (lf 774704900767809564) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 123151745499188) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 137999850471432) (lf 8120967257) (lf 8120967257)) (node (lf 3383707) (lf 6493947549655459119124) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 8486457122796149047324) (lf 1204243) (lf 1204243)) (node (lf 4362592305) (lf 125352782102582) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 101166211170340) (lf 3195211) (lf 3195211))) (node (node (lf 1946329101) (lf 105561572507688) (lf 1946329101) (lf 1946329101)) (node (lf 15638143175) (lf 12885639232) (lf 15638143175) (lf 15638143175)) (node (lf 109412288167125515646877738) (lf 1130525565414785092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583015338118) (lf 94565114232876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 15435874390) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 8560289124092278980616) (lf 8523800631) (lf 8523800631)) (lf 7113981963))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 6040272950) (lf 3691421747) (lf 3691421747)) (node (lf 6510321755) (lf 666609718919331852) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 7969786154746709934100) (lf 3195163) (lf 3195163))) (node (node (lf 5704491029) (lf 8412724189696705167388) (lf 5704491029) (lf 5704491029)) (node (lf 5570617411) (lf 1035933474257109050) (lf 5570617411) (lf 5570617411)) (node (lf 130307497435301) (lf 1130517866685792292) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 972878685588357156) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 1117015860944044072) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766020744) (lf 116561923440716) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 69826438291535) (lf 1071984262515638376) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441023) (lf 7969885257028256448574) (lf 3441023) (lf 3441023))) (node (node (lf 90068884478223274941366282) (lf 11543593004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 15435874394) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854497302812360888) (lf 8559955859918876213260) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 954868683447631936))))) (node (node (node (node (node (lf 548875) (lf 13690830859) (lf 548875) (lf 548875)) (node (lf 94569476931722) (lf 1116987274044571692) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206673) (lf 16643981402) (lf 15101206673) (lf 15101206673)) (node (lf 1040507) (lf 6493929530858903093260) (lf 1040507) (lf 1040507))) (node (node (lf 112710479126669) (lf 918820090991247388) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405331) (lf 136347495383094) (lf 3691405331) (lf 3691405331)) (node (lf 6510321741) (lf 137999850504204) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 999900282278887444) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 10469851164) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 112156226453562) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041038983332) (lf 16845832358) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391835) (lf 8781541981979301953572) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 15435874344) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 1117004865827684428) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 6272523563778688778248) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235541020) (lf 8560289160376162697290) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1597579) (lf 704519) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 475188) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 136354743648356) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941693) (lf 828755799320117260) (lf 1941693) (lf 1941693))) (node (node (lf 1302667) (lf 10469425180) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 1026937269984591926) (lf 16644571321) (lf 16644571321)) (node (lf 105785658223678075989245982) (lf 101165002874900) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 8560027923010472411158) (lf 3375413) (lf 3375413))) (node (node (lf 5972877333) (lf 105557411659816) (lf 5972877333) (lf 5972877333)) (node (lf 125908377182403) (lf 126450683035706) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1130517867088445482) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 114361558679632) (lf 3539301) (lf 3539301))) (node (node (lf 11208532131) (lf 864785690750533676) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 1035944469373567060) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056437) (lf 7969669054559328321544) (lf 2056437) (lf 2056437)) (lf 11543085067))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 1035944469373550644) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215052822) (lf 138001460928574) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3219847) (lf 7969903243938975268876) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 918820091662532636) (lf 3288473609) (lf 3288473609)) (node (lf 34638576148527) (lf 737334) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564909264) (lf 1130507970141470742) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 1044936278686892054) (lf 3375425) (lf 3375425))) (node (node (lf 85232590957989897477251082) (lf 105557411708968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503777987) (lf 136347495776314) (lf 15503777987) (lf 15503777987)) (node (lf 136355080093924) (lf 138003608961118) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342703) (lf 891813893100847152) (lf 3342703) (lf 3342703))) (node (node (lf 55528894308389) (lf 105564659515436) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062962225558880396) (lf 125351037190230) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958517) (lf 6494019600652427411464) (lf 958517) (lf 958517)) (lf 136348502523956))) (node (node (node (lf 79174032212100) (lf 954848888546983964) (lf 79174032212100) (lf 79174032212100)) (node (lf 91880723694654925561987088) (lf 123153758814260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007636) (lf 1130507969201946632) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 7969732111551181389844) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1008892084881113116) (lf 10134659219) (lf 10134659219)) (node (lf 106115557171377) (lf 868406) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139264549) (lf 1130517866014703642) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178833) (lf 999890387747979300) (lf 3178833) (lf 3178833))) (node (node (lf 103364630364308) (lf 116554273030184) (lf 103364630364308) (lf 103364630364308)) (node (lf 15638143173) (lf 1026926276613275712) (lf 15638143173) (lf 15638143173)) (node (lf 7315742765) (lf 1130534361642156102) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 1044943977549987910) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128485) (lf 11543461932) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040730831) (lf 16643981398) (lf 16040730831) (lf 16040730831)) (node (lf 16645021926) (lf 747678911399362572) (lf 16645021926) (lf 16645021926)) (lf 105562444922938)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554273030155) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 123151745204276) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 125359358771296) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 6272586616372495335436) (lf 1007725) (lf 1007725))) (node (node (lf 112711552966797) (lf 1008892084880834588) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716796102272647188) (lf 1035933474257109046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 1130511268005314572) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 8191327227616722354196) (lf 3457321) (lf 3457321))) (node (node (lf 954848892909928580) (lf 94561624227880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 1117004865827602490) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 138002266636362) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539291) (lf 8781650068370359042084) (lf 3539291) (lf 3539291))) (node (node (lf 999903581552459926) (lf 1032232) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99739700883462732043010058) (lf 123158993305676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 6051198663690790535176) (lf 1007735) (lf 1007735)) (node (lf 85771235803164) (lf 8781695136252470034526) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1008911876090232884) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098997070630109332) (lf 136354877866086) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826975096895) (lf 828759097855049740) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433735) (lf 85767678803996) (lf 1433735) (lf 1433735)) (node (lf 32439015923739) (lf 116556688949302) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 1130512368053829652) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 882796796496609302) (lf 3506485) (lf 3506485))) (node (node (lf 172041) (lf 136347495333928) (lf 172041) (lf 172041)) (node (lf 14295801989) (lf 1026943867054456890) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 1130534359763107882) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 130854233096302) (lf 3457383) (lf 3457383))) (node (node (lf 11476983971) (lf 94565113970732) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1008922871206723668) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651)) (lf 9328607284))) (node (node (node (lf 13221666949) (lf 9060728938) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 6040502324) (lf 12819243183) (lf 12819243183)) (node (lf 5973401685) (lf 138003608412254) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 6051207677487115059220) (lf 3293443) (lf 3293443))) (node (node (lf 5436219409) (lf 918820093004709916) (lf 5436219409) (lf 5436219409)) (node (lf 105565935485086) (lf 123152416636982) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589619408) (lf 1130522263792844822) (lf 140752589619408) (lf 140752589619408)) (node (lf 3195205) (lf 8191210135125922136086) (lf 3195205) (lf 3195205))) (node (node (lf 85772310036618) (lf 918839882200645672) (lf 85772310036618) (lf 85772310036618)) (node (lf 14027382981) (lf 136347898544186) (lf 14027382981) (lf 14027382981)) (node (lf 59930564976683) (lf 1130512370872401982) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424627) (lf 1071957878195994672) (lf 3424627) (lf 3424627))) (node (node (lf 94569074278532) (lf 9150503889449974857772) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 8456454230) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 936849886690279432) (lf 2023543) (lf 2023543)) (lf 116557561364534))) (node (node (node (lf 352267) (lf 1116978477548240924) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 15435874356) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 1130517864806744072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 101166211039252) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 10469687324) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231151792) (lf 1032246) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304280644) (lf 137999850700836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293521) (lf 8560054952304818077732) (lf 3293521) (lf 3293521))) (node (node (lf 1302559) (lf 14227767336) (lf 1302559) (lf 1302559)) (node (lf 14564335753) (lf 105561572851776) (lf 14564335753) (lf 14564335753)) (node (lf 15906676941) (lf 1130525566220091472) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 972891881070067792) (lf 3441021) (lf 3441021))) (node (node (lf 1333122667058069512) (lf 9150593961442522431532) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14966972615) (lf 1035951066443415642) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 7010429357724455305228) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9328869434)))) (node (node (node (node (lf 1335429) (lf 116557293273172) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 442420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 15033253984) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 7453223273088327909388) (lf 2105595) (lf 2105595))) (node (node (lf 7527046286980976582794) (lf 1116978477548339228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1396180759832092722) (lf 105561572507702) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 69825498701911) (lf 1130525561656688652) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 747687708163604502) (lf 3309867) (lf 3309867))) (node (node (lf 5838725143) (lf 1008900880973791272) (lf 5838725143) (lf 5838725143)) (node (lf 55531042086981) (lf 116556688949306) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 138004279902312) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 891809494383247408) (lf 3440993) (lf 3440993))) (node (node (lf 532497) (lf 864785690750517292) (lf 532497) (lf 532497)) (node (lf 113813212455107) (lf 13691076684) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 7674512142180183867400) (lf 1007715) (lf 1007715)) (lf 10469212171))) (node (node (node (lf 1409392645) (lf 737291) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 954875276826345524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587207) (lf 136347898544234) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902398014) (lf 8781442889593360089100) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695919) (lf 10469457948) (lf 1695919) (lf 1695919)) (node (lf 12953559213) (lf 7114244150) (lf 12953559213) (lf 12953559213)) (node (lf 53332690051153) (lf 1130534358286712852) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424567) (lf 999890386808455190) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 112155286749224) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 125351439925306) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 1130517867491098672) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 828759099868315690) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 94564040261676) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114897932) (lf 123159530176596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056403) (lf 792724803009511432) (lf 2056403) (lf 2056403)) (lf 9060401204))) (node (node (node (lf 581639) (lf 1106046) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 704564) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1130485978969063432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 7674521155976508391444) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 954848888949997596) (lf 11879456905) (lf 11879456905)) (node (lf 105565935485086) (lf 125351439925302) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7453250302382673575962) (lf 3227975) (lf 3227975))) (node (node (lf 1946378253) (lf 1026926274868150312) (lf 1946378253) (lf 1946378253)) (node (lf 14564335815) (lf 1008911876090413120) (lf 14564335815) (lf 14564335815)) (node (lf 58830516477995) (lf 1130525565012131902) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 999903583229689918) (lf 3375481) (lf 3375481))) (node (node (lf 1026915284114751620) (lf 94564040491052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1117015860944044118) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7969849198544423469064) (lf 8121147447) (lf 8121147447)) (lf 123154631229494))) (node (node (node (lf 1400971) (lf 774704903586414620) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 1032244) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357895706) (lf 1130534357481406472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 85769021243420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 105559156588602) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1130511269615927332) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424597) (lf 8781442902787499622436) (lf 3424597) (lf 3424597))) (node (node (lf 778271) (lf 737320) (lf 778271) (lf 778271)) (node (lf 972891882010476680) (lf 8265096220299510841420) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826438324327) (lf 1130531064717836382) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 1071975470918910040) (lf 3359103) (lf 3359103))) (node (node (lf 58827831877675) (lf 9150611975841031946284) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 123153758814298) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 7674512144379207122956) (lf 136905775325369) (lf 136905775325369)) (lf 9329000506)))) (node (node (node (node (lf 1335431) (lf 9328869462) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 6040272948) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 126459138850916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105581) (lf 792724803277946892) (lf 2105581) (lf 2105581))) (node (node (lf 1187979) (lf 954848888547098652) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 112157300195382) (lf 16644571321) (lf 16644571321)) (node (lf 52232909938767) (lf 1130493676355878932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 7453223278585886048278) (lf 3244337) (lf 3244337))) (node (node (lf 10134634630) (lf 11543085096) (lf 10134634630) (lf 10134634630)) (node (lf 14295802051) (lf 704570) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1130507971483648042) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 1071953479478394928) (lf 3391845) (lf 3391845))) (node (node (lf 1335331) (lf 11543150636) (lf 1335331) (lf 1335331)) (node (lf 112163810721930) (lf 1117004866230616140) (lf 112163810721930) (lf 112163810721930)) (node (lf 811059) (lf 747680010642571272) (lf 811059) (lf 811059)) (lf 327691))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 1117004865827602484) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 137999716098084) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303889002688) (lf 936849886958714892) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 139277) (lf 864776897476165660) (lf 139277) (lf 139277)) (node (lf 35738356244535) (lf 123151745499190) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 1130496975025029142) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 909828289865531414) (lf 3440955) (lf 3440955))) (node (node (lf 50031738740763) (lf 126450682740776) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664488512300269574) (lf 126450951569466) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835916005) (lf 138001461477438) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162479) (lf 7969903260431649685546) (lf 3162479) (lf 3162479))) (node (node (lf 55528088969251) (lf 11543199788) (lf 55528088969251) (lf 55528088969251)) (node (lf 114912724033677) (lf 116556689129556) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 972868788104658952) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9328869428))) (node (node (node (lf 1630343) (lf 85765396955164) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 737332) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 1130496974085505032) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 828747003763834900) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 126450951569462) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 855775199671861284) (lf 3244363) (lf 3244363))) (node (node (lf 10478164980977407000588) (lf 1008918473160097832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14564253833) (lf 105561572720704) (lf 14564253833) (lf 14564253833)) (node (lf 109412288176132714901618730) (lf 1130534361507938372) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473785) (lf 936856486981271620) (lf 3473785) (lf 3473785))) (node (node (lf 126455045701766) (lf 11543429164) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 1117019159478976598) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 8781695088973470040072) (lf 7986798679) (lf 7986798679)) (lf 442379))) (node (node (node (lf 80999653353768227677749252) (lf 774704906270769180) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 125351036928054) (lf 3959857203) (lf 3959857203)) (node (lf 6241869909) (lf 1130484879725854732) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 8560081965106489327636) (lf 3244315) (lf 3244315))) (node (node (lf 5704687637) (lf 123155772080156) (lf 5704687637) (lf 5704687637)) (node (lf 5570650179) (lf 105560230330426) (lf 5570650179) (lf 5570650179)) (node (lf 9003074085041039229124) (lf 1130525563267301412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408215) (lf 999900283352629284) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 125351439925288) (lf 4228112407) (lf 4228112407)) (node (lf 1044953874766004360) (lf 112156226535500) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 13503516619794991923246) (lf 1130534363923857512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506559) (lf 8191246185913173721150) (lf 3506559) (lf 3506559))) (node (node (lf 90068884532267570048622602) (lf 1116987273641803820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513262256791076880) (lf 126452293746778) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9445854497302812229816) (lf 8781316788803793485836) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 105562445103168))))))
set_option maxRecDepth 524288 in
private def p28483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1612c805d2026001282acb7316da15dc5b446a3813a19dc13586518ca21a8a829c003068141462aa8ccaa09f01b40378cdaa08b033c0638c6ea077071c4cf5035807e40a602e8066800b00143d1c2590cab01740ed40058c36186412c8073209a08cc3d28017005200b44eb86552086028405a816f031a025404883a10746054c00281890f45001601489d7033e005c02e806f048e40a402a80052056337469c8d3501c20f7c2378555072640ec0a246818e861a02815c1e5041a191c0338c6c8c8f091c03783d90aaa07f434986470ce2032c04e400599e6335c67f8cfb01c2032c00250298c36186412c904d04660b644a4c02913ae00b405a818d03120e846608cbb1972332c668820d0aaa11bc4f247a3a05632fa32ac7a50052275c01680170c36186412c8073209a08cc15e82d1202e0b6416d8095012202d40b7818d03120e8c0a983a10caa330465f8cd1197632e4665824300de032c1ef846f041a1e8c81446558c3618641198055205624742aa865512812476123806f1a6a33ec6b5820d01960f7c81446558c0a155448e894912ea262c14185dd052e1ad432a86bd056611bc67f820d1a7140ae68d8cdb1a563494065824300da0384002c3df08de00123d2c61b0c321e948158073208a346412c9035046641360d78208a097068403783bf0776357c6b6803d05f2003a824c1c717a1411e17182d0a06b40d41685045a02a3462821c25905b1410680b8fbca05740ac0539040a0571e9481f861b0c3240ac11c9041031233540948123208541063d2903f049e4102821ccb718ee01347eb5041a06a0b52815cc990f4a40fc05f902b049e01ac105821904123404014802d0072275c676815700fe198c321867b20820b5405a818d03120e846bd8cd51ada03842378144a0831e9481a903f8c36186411b823b00ee09540d48208a07b0e8c7e983bd0776359c6af8d7305ee1b846bd8d4b87d612ca369c7650da51b861e7805702fa027433786730c86192c37386d707f2124c19f464d8ece19c2002c1450cfa1a04323864d0ce21b8404e8005071d1e963d28d4aa0771a043a186e0a04b02748128688a07301d40a65023a046055c0398c98a037186c30b82d110ef0b6412782f28f4b1e9402c80af20711e9643b87a51a7a0b8c16a80a104e51e960ec8d2f0f4a0834680820f193221dc80d903998ee0b640c490378252335280dc04913c7034403349d7830a402a43bc7a503b234bc05180b3049e34f4106820f1a0232640248877025e04a465b8cd5136f039c08d487780ce31da3d2c7a520360b623d2c7a510ee278a3d2c7a50f4640ac0ec8d2f014206340c481851af6335467680e1136e35b47e98d670886275a4f1c18d031206146bd8cd519da11bc6b68fd313c6359a81ac2e31a95278e22189e283b301dc0ec503387760e727e2c0791f8921de30d86170142029c05a818d030a35ec67684a1092a11bc8118d6d073a21dc4ec816907761332818c03f00cd40be3bd87378eda1cda816c24f01a609da0ecc255040907460e8801703b140ae0b7817102e633b466a80ef80ea03bc0a8502984ce409e04e869b204b1d9433749b799da408c80f806d0c3611bc4f289b703f221e40a2816902ce19f43408047012a191c32683a30ce21b841c7809d05f203346af83bf1ae5408e0a9815502ae32dc64c9021808e024280fc3db07ae40766b38fd31ad9406e12c8d18a033404c68050178142028c16c501580ba0964809c1a703b5404630c85b50b4e010c0228504a01f006401681ce8cbb1ddc32e87698ed21852806c5b70b4e0cb4216500b80ea05427d2c3ef09650b4e2e88fa485a30b4c05982d08d731734194842c8cb7196c35c500985661af432a86b5052d3fce7f986ba836306c40d985bea00f172423185430bf517be21086f90bde196632c8760a00b17343145003810e0f22800c5d11fe93fae7f586ba9fff1d64354c76d0d513ff632186e707f53fee05b84b09ff33f1c0174ff78bba18da363c6c70d671de43594ff58c0e18da7f9c7790d4d3f2614686ab8c2a3f243554ff18b8217ba7f7c11905311d3e3a785a28def1d7437b4fed8de61c163bc87049fd71de43ab46578cae1adc14c4fe98de61bf63bc86fc9fcf1d743554fe58bc6114c7f1c119088916a62da85a91f613f8612982029fbf15bc19983c29fbb17ac38bc4c30eb61d7438b4fdb8b9610b27ecc5dd05860a5a7ebc0591fab035c0334399860e0e627e9c07907d20c1c1d04fd197262e6c2998b948c0718e43014fcf820e00a40ea44ab814202942554fcd856e18a27e5c0ab016200ba390c6150e423f263ae876e9f8f06ac0d685be9f8b0fac1d04fc380be17ec2f2834c9f830fcc05c4fbf8bca18027dec05900cd3eee23286029f7317243014fb78eca1b9a1ccc07907d20e627dacc6d08de31ca256c079060a3ed2254c4ad016a12a27dac3b907c20e627d9c2bb0c513ec615c86289f5f120430583890aca11cc30a87051f5b1de43b44fab8b8217b42788fa98eb21c7e3b6871e8b5716dc2d585730c513e9e3058481071211e27d2c5ed0c6a3e8e3ab8fa18ef21dda7cfc5c10baa11542f74f9d9f3a2edc2268bd49f3b114422b8baa9f3717042eb85ee9f33104c20a802e9f2f159c4c44f958c1a0a0c15f82b09f2706bc12981e29f2311f43058493082211ca2f5c5c10bd5) (q (ReplayFast.packedGroup 6 0xe7c65f8ccb03fa0e1c34b800f0e26193a548d0b715213fce668863119a9355612681da9a7f17b456bc6150eb21db43b54aab859230d2347c7490d1d1f6e3ed85a70b6e019c0218045202210cc56b8a151556071c07f8c9e97cb005401f8a2582da053a163c11b0d761f6c5128075216e42d4074814f2016054c059816f030e1fd416381290c2e186c5b790c5057a0bbc30c8c5318ba2a0c8268c5b18be08e410890c296272c4c56742c79902334462b806b017e014c163849f956e0b245f242c796de0b1c57584a115890b1e16382c9180a124c24f90250339333e3a18674977f04ac09a8c56963b333c0948c70909f185c2658cbd1a2a344c21d84bd17a51f6e42782c90fb5289608d8b6f218a0af430d86170d7e32e40948c5900b2010403380d705dd1fd605080ad12911afe02d80e7023d1aee35d8a2519721afc674818b0fea048235fcb290d7e2d22589c61b0c2e0bbc2668ae984a242ba512d0b70d762d2408d8a2501d2402c0598a91816a061c66886310b123352512c6bb216e169c2db8a25085e2a4415190c095232ca45a48461163a12a48524a25962642dc35d8c9b01fe28922f7c5c1081e116c23f85ee8cb3196437c4a83849a404a35dca8302322c7208dc6bb0236431c6708a91024632aa548cb29169203a480581870d7e355a08dd01b0d76289416887f51522046c30d8c9d02ce03ec45a4a91a13a337c823908519b91afe2508b1c8d7718145df86bb0376425450a46bb8d761afc5df8ae91a7e061416c825515220b8c4c4861b0c0a18641198a15135e171c13f81c11fe534fe54882e320122b1457582d9031a432c6744ae9a0361aee69f8bbf142a311c8638bbf15d626242d385b50c0a186413f82b30d761de4353875705160a340dd81c715ae140429890cd15d217e40938d54a19b17442f6500984b209740344c3780ea05440a6861b0052005407481cf044e05b2034c0691a091c1e3b68706977f2efc2ee8605050640225dfc2830c0a2efc61b85d72011046e85b82e3030a275c80b82d9002a0974033811b025201a4630411b823604bc62b4bbf850629cc2e389890c0a0acc35d87790d4e2efc69f901b99be061480d4bbf8b4e16d430c85b714e60a2c14681bb038e03e407f8c25177e14042fc842e8d7f2b9c61a860505060acc35f875d0d6e3f62865c4a1156d1d6e3ae875aa19319dc04e50c799c242dc663411ba18e062485b811b01ce3272863ccb9213a326a860ccc5216e337a381c7030e361dfa37ac76d0de92d1e2e3827f05192cde1d08d5096632d245948b4716622cdc59f84950a6635da5b7c2db16de43045a450c596de2bfa861c9bd14020b244d74b6fa1860afc1648b6ea1872bac1608a90a1830b0c54146378bb6125c31b50bf84fe0a2a85ec3bb1aa142ee6a883d91ab542e603a8207040a00a4059900aa16f060c07750b580ea03a40b0814ea1670a0c16482b2a1630974857c3e70b111dde3bc8777200142b666d855519c9426602190989f6b3ed462c50ab87e61622854c3e70171429e84b82d8a14b128466850a383120b62850c18505b1421612f80692142097484250a184be01a484fc25d0b11427607489d6a04302840539020a137426c63f81551905426e0ae8157193942562e39094a133016403380a50b11425e05a8588a12b09fc7f9509384be01a283fc1fd013a193434947958f2a41fc6445091831a12ca845c129199542260948cc8a0bb34947e98d2291ef04a465f4795842a083c67846618312190a325c7550cc1190e02d8120868b31b47e98c6a80d31e9412180050c9601a41a2805b03120b4416c82db015202dc12a8d03023603bc66c8171211a186c01580e7074232840b38d0f02aa15543ca88f7013a11bc3378d150c8612bc34484b503390d1600280690c9632f40b9834480d301a4036806f19b2340c0c2905c8c9702ec0638c5d00b2422a1a2c005197a01543d2908d04860274339864b0dae01548468129024604ac62e8ca11a2601041af83691f7a0dcc6868d0b0142029468b82f72112142c1a2508f8aaa343a846c3d907ba343c7e98d0ca117031c0608c5d2062321a844c443096634527f9c28b1fe60aca843c7790d75411606380c1208a40cc6295085816a0b621ddc0791fa60e7464883bb1ac5420e2858c2ca103171c1458fff0bd91a76332869d04d141fe1068c84a0fb1d9c332507ba04e09a27d6c5a30c2a3eb43a5465d8cba18da83cc5c10cba400283bc0d520eb012404850738ece1a4a838c17102ae0274040906f8cde1d94331416b8c3600fc020816aa0670f84819506d87b20f746b046538db602743298678a0d7192c834c6730139419e04e866f0ce6190c325865f0dae414e8298064a0cb02741a0867320c71d5436b506180ae3432819c0732065417e17d844306894176805825520b700a4104505987b20f7482bcd351fa634ca815c55505f611bc1ca46479fa63592002c7a5000a191a679c98903ee252a34ec7670d3925260208066923b01e41f080b88c8f40fc0ec825900ba186c168901705b2076c16d80a7016a05bc0c68185002e00b40cf81a702d20e844a4864719ba322c6798d1b1a7234d40ab846f042221e2323c05520ae2474323820d041e321248ec05519f640ac48e50578c3605a46448cf119b63494695821502ae11bc43c49498312029c0ec8949197d) (ReplayFast.packedGroup 6 0xe8401690fa83c719cc3aa86d705ea00b402981e2a1fb042484d50fb9a1602cc05681daa06f43741ee83db1af6062c81b50d587423492860c4bf177d34ee24f83fe99e7411c6a34c45a08e3312484ccf3121234c40c490fc921333cc05a80b3188a41644844c459a162c746798d1b048a334c66e82ad188a413c0b780b50166014c302809d0ce21d9c33e86930dba34ec6998fd31a6a0e348678d3d0aaa2d24594820103fe0e44316846b08e2406e0d281a30ada3eb21c6c245055a002c0068149071a080269dccd31a162c748278cf31a3609140b78053013a19cc3aa86d7016a029c8608d3b21aa0d0417a82fb2035435605a80b30a12142c86a50c199a633cc66e8d0b016a02cc05680a7218234f487d8d39031643f60948cc0a1f72c7468d82ad0c622cb42378d35074200b40ed506783d60a56029906685270a541498faca0f73f4c6b54b379a162c7468f8cd3209e02d405380530066068400781fd05ea155459b4cf38c2e186c68580b50166162400282ef163a41ec6798b7316022db40fb8d2f1a3e18c4878cd2b217b062c47b4cf3963a0b741328cf31a3d41ee6858b1d016a02cc2c4800521da185c30d82ef19a605bc0298619217a0b7483d8ce100f6055c0b4823710f942f682786a316e62c045b68579204a356a83dc0b505ba356c83d83d307b20f7485e507b85ba334c6858b1d209e05bc029907b03ca43c2836d06d1ace0f546b650f99aae062c66350f78cde027287ad0331aa143ce16e82ad136943c68098cf4a1db434c1208d1e9a1702d405985891a152be615684bf15f143a61568b24a1cf0f5c1ed8d511fa6353a685d0e90312342c86bcd1904923422685cd1921ce342c68a46478c8e35aa685d0e90312186c30b90d705de342c87890ed1a12343c682863105ba11bc5af50f199a63362685ccd31a16336286bccd321ae3362877c6d70681435e1ef80c502de014c036809d1a1643b433a87430e2219bc3b2866321d2062405980a721de43cc31890f108de349410290090416435c64950f380da02cc0538d1f040a402410590d7191943c60b784a5097a12fc8788d231a5334a41ab8d26a1e3334c059861b201205a40c988faa1df0f7c062816f00a601b404e8d0b21da19d43a187110ce21d9c36e90e9031216d42d68605067a14bc6208d091a1e18c423782fb072a2cb425384a517fe135c2a482ab088210fc25c8faca1db02d405980a7074200b41048d029a170f7c062816f00a601b404e866f0eca198c8748189016a029c876839d07420e8c8778305206601b46858c87006a055c04050efa1ce43a430b84cd014e02d40c483df02de014c036809d21da0e741d1866f0eca1b9c8778631055a2cd425f8d10a1df354c25f83f8a1db342431882ad165a11bc68750eb8aaa2ca2874c1291979439e094818b197943962aa8d1e8e9b1db43a685a2a1c70b0449950e1841607ea86fc6e707f129f653e82bf05862cb2545ca8b16be0b2457b4af589422bd286ec0b50166162286dc3bf0125435e01890d6a1b314242c650d782ae01fa86ac58d1a79208630b806f00d601c46448d2520ba40cc22184cd1a4e12fc41050d3848a08fc69850d1816a02cc1ea83d91aca35ec867c5230b1942962aa8d6aa0a70924697501f85ba09b2809c0b3015a404a80cc0b3015a4062669c129026e046c0c38185216e05bc0298cbd198e334458e80c5214a32fc0378245013a19bc33987650eaa197c36b90cf1996155466a90c120a6334c80f81eb1981433e05a80b3015a029c0298fd30742332401682f503c7078c2848340a19b14240ee5053816a02cc029858d0a4614248298cc8a19712fc1ff50c385b609e2860c0b50166145c2c6501fa16e32f458e8cbf026e046c05a80b3015a029c5418d5503c232ec01681e90742334c66585170aaa3352564c3df203d29f656482c114f942961eb83db19963f4c664509587ae0272842c24f21411936007809d0c9a1912812d02519d92c4e0d48b12a0eb1b9c1ff504d80b6062c08e5025855a34ba80dc3a11a691b463aa86d0a023092c681411f80b6047a804c073043608127dbc2510b113276837809c986f1d9c338809c977f02741ff8fb70cdd2dbe68d82ad1a612c7603b814c962701dc10c8206958b2efc58e4aab8bd20a8a548c2ad0285289623e8411092611d250ac05d150524262c48d3c8cdb02cc33648a580de07ea3eecccf01391f6e2e090cc8fb3402c074816c8d7b01d430d8015009a012451246bb8496082234bc76d0d7919b605082788cd701640208fd48c9f1bc4163c6c50cd9071634b87130cd506f603980d3044e41d20a6c1af04a6082208dc61b02361aec163814d193a059c0de82c9121203ec53941bd8c2e186c08d8b6f218a0af4177814d058e059c452909b01a6327435d89890fb604bc62c414d8c2e186c08d8b6f218a0af417782c70d76262403a8aab037a07140c3814d02da034c32787db02523152327c98902361aec16381230379127e25a84a8838b262408d86bb058e06f455581c5024632d20e2cac515d6128424f41bd95562bac1658ac5216e2dbc86282bd037a07140c38cd10c6212545898cd4838b185c30d8b6f218a0af461b82ee837b2b143ee8aeb0fb242dc03a86170c362dbc86282bd05de32ec50a81bd038a07044d7826f15220534805816d011e00ac06e821b153e))) (q (q (ReplayFast.packedGroup 6 0xe8c049501b855a31145968b291fa618c48524cf59ab6408c156820b029200240fd4cbb9a3e34ac69786310326129233cc6790139320624182ad0c0a15542378471071a2d240ff82010722313c316901a84e733442378cca8137044c68580b5016609cc0c6818b0706026c1ca8fd3219e2cde0948a9199aa0f64665439583160e521c1c383048a091c6a790cf1ab50e0e58e8d1f1a46433c829409b813609cc0c5818d0226334c6858b1d209e05bc05a80b300a6027433887670cfa1a4c1c18fd3219e42f4548814300120384100905119a92a4613990bd031a1244156902a870733246918d4f01c22a4204dc27303162cdc86e8d0b163a044c640890919a6413c05a80a100a6055c04d83d307b20eec845409b82ae026c09d813d203a408c64c83cd07160e0c10582271ae62c2c0ff8d0120961a5464dc7550c91320682e83d91a5d2cde139818b031a342c58e8b371902323e82990da990309cc6698d0b163a413c0b78053013a19c43b38693027a054c0c5890919a6342c58e904f02aa055c0948c9b190206f465d4c4582a605540ab8caf192206f48108c8f19f12cde0898d0b016a02cc867908884e709cc59b812919a12cde139846f072a3f4c845439582264222139cd0b022623dc58e813919a6413c0b780530312076c1568245013a0e5433887670cfa1a4c86e8143001207ec100820b04e635946bd8fd3214909ce6698d0b163a413c0b78053013a19d43a186c30226242405080b308de40743188273059923de05a80b30b122b246b290d120f50e560a98d0b163a044c09c818903b609141568cd3209e05bc029809d0ce219d43b387430d261b0c86e83951aca35ec7e9815502ae35ac65a8c970aaa408410581fe872b076c12282ad08de407431881910599076e6a78d571fa611bc6a84139a0ba11bc695411399a6342c58e904f02de014c86e9037022633b466d8395048e0272089c11311ee2caa089c1390226076c81b90dd19a6342c58e904f02de014c47b8b37013a43c40c78cf50f492cde08981db1212334c6858b1d209e05bc33887670cfa05140708c45198d23de08981db206e43746698d0b163a413c0b78053166e027447b90f1831a436e68f82471ab523de6858b1d19a6063c3d2824711ed2cde0ed8b3709220634815c12921f12cde0948113206e342c05a80b3015a029c668846f03c6332a089c1db206e43746698d0b163a413c0b780530226062487c8d1f1ab6091c04e86710ece1b7459b902b1aa12cde6698d0b163a413c81b816f00a6076c86e8d5b1a3e091c04e80b5016602b405381e2827304e459b4cf5848e32fc6958443179215ec5e74b37966e06244849047198b04a46624b3782a6076c81b90dd1212334c6858b1d209e05bc0298d1f1ab6091c0aa8157013a32ac6468671037a40843b38cf5041619143498b3683b740dc86e8cd31a162c74827816f00a6414c04e81db07293fce82790db165a05240708ff2a1b740941568cbf1a5618c422184a6872b40dc86e8d0b016a02cc05680a7220a078e0f183a083b7076c6698d0b163a413c81b816f00a64374829809d0cea1d0c38883951a5e349c86d90bd1a56438631884bf09490e561ca8cd31a162c74827903702de014c86e9053013a19c43b386930cfa242405080b3055a050c00481fb041609da86dc1db19a6342c58e904f206e05bc02990dd20a6027433787650dce02d40538d27217a34ac23784bf1a4a0fe4656c3a307390e566698d0b163a413c81b816f00a64374829809d0ce21d9c349867d014202cc05680a702a60e5486d909b21c20ab488681490012037c0fd8cad0416012c04850e182aa328a86dc39519a6342c58e904f206e05bc02990dd20a6027433887670cfa436c15681490016442a86dc15303b6334c6858b1d209e40dc0b7805321ba414c04e866f0eca1b9c05080a71a4e055c6448047012612e61d1819307f10e560ed8617097213340c5839502aa04a464d439583b6185c25c84cd0316342c58e8cd3209e4374829903702de014c04e86710ece1a4c09e839502ae054c0948cba897312a425c4cbb997e320465d9021191f068487044b9a1ba334c0ed813d02a60af40c7815502ae12e46598cb7196a12fc3188b348973039c0838d0b163a4374829903719a6413c0b780b3015a013c023910d191d0e568098d0a83b7334c6858b1d209e40dc0b7805321ba414c04e86750e861c4433887670dba19f430290fb220a076c6978c431a4a0bec87890db217a34ac318846f072a12945968145094e15442a484b9055603942208faca1b70bec33887670dba191433787650d9a197c81b890919a6342c58e904f0142029c029815302aa06f46518cf1008e00cc86d80931a420e8c1c7831b00ca04ec0df800e83b7437487d910519a6342c58e904f206e05bc0299053013a19c43b38693055a076c0fd820b2221076e68580b3015a067c0ed51119212443e05080b304ed442e6698d0b163a413c81b816f00a64374829809d0ce61d5436b80b3015a442a886c053013a19cc3aa86d705ee442e1a091098a120782139c2db04e5441e00b81dc96472cb4591846f0886332a882cd0b163a334c881c11b215a33b2880c5550729436e05080a721b542f66858b1d217943c66858b1d19a6336c30d8c8902d2055c87890ff8c6211bc47d5053848a414a87dc0b5014e) (ReplayFast.packedGroup 6 0x2bc01a8d01855a40dc68c4cd3860a2cde06983c88ea30f8406d846da0560e8218dc05300f2128424a833f07f20bd41d1839e806b026c01a831b163a410c68f431b806a340c18d82551a110c6e68180af006a04e4139809b1a020c6c86b824305aa34141c2c2e31a0d0c6e03c8209005a0e7c1d183a107c208141058ac902fa01b4029809d0cde1d9433186e7207a321c1de8751092a0ff468841398f4a356a01ac27300f202bc564817d00da014c30d861908da02dc11e839d07420e8c016801905ea0c1459b8b1d049a04e46908d1b19a600d40638385013a01ec33782370eca198c366808306361e5427181d2966f09cc03c846d016e0e84016823d1a06092c1038b3720a3031c0649051206634da59bc20b015e09cc03c83a1060a0e74564817d1a3218c43a89033169a01b4029809d0cde1d943318079073a0e8c09e8085190d1d4630c83c9011e4294486446d84e601e40578ac902fa01b40298d01166e017458e813920a6027423683e103c511b6236846f0a1b2c7469786310a1a2d3233bcb1d20a6430c166450d963a349c564806d02fa014c829809d0cee1c4c3a2866f0eca1b9c69786311886181415585810a1a143c2d187510e921cec61a83fb0aca1572680c079013602ec06380bd01920e14104801f01720f8469b900919292cde05782bd21ae09cc03c8ac902fa01b4029809d0cde1d943318b370c62340c1028209005a0e7c68090a5827a2d3281ec031010534061d1820b00a6027433787650cc60214643808f12192cde03c806d013634bc1028209041600b40d4839f1a020e8c81e8033010632621ddc3e31ac202c4156812107752c8e052827884e702bc2378273164634948668d5104b2343a591c0a9164509ce23780af01362cdc69290a504e543466b48617166b133425f8b34a19b11bc852cd6d055a40de3188b4c815f02bc81b90a5203540de05790a5215e40da85ec0c707aa419a81bc0af206e429612d8d14a06f40dc2c4508b879a014c17d8340a113014c1a05037815e35ac6b790371aae41ae04d82d8a06f02bc1f88d6505f602ac1e680c900da014c0bd90211a560914662c09d0ce61d5436b83410dc314242c240af8dc202bc12d8251047a02dc054846f02fa01b46628fd320660e8417a90510b061424686805307b641ac81b5051818e02f4645503780a643ba662c25b1a1d1b86057825b047a02dc054846f1a1e3f4c1ce83a107460bd46888cd31a1902be2c480af08de026c1f6827385b23542057d0af20361b84122903708de05f4057806d00a609cc6b480e101920f4404e866f0ce219cc3b287670eaa1b9c33e86930dae050c2c48d6907a2032405580b1014a0fc46b09023198a07ea370c46f188a1b8403c83ed00420e8281bd0af206d412e10790f2a06f016c05786e1048a406c2c4806d08de35a4064817d00a60f4404e86730eaa1b5c33887670d2619f433787650dce016c04d80ab014a0fc46b0902303f633140a180dd0239408e029819f001a0d048668d0e998b054c30c820b198a024404b804b078533166b483d10c320f14649807d162212541fc46e188de311480c8cc520b902be05786e104ba408c6ab46e18136408c16c8d56815f04f409f806d00a602bc37083f7206e08f4128825d04ae0e5468f90e71a6202f4018820f193a01fa815c02101711b86057806d0c3240ac03c83ed073a0e841d182f5060a0f2403d9037047a09741ca86e103b540de80d902b815e11bc04d8d511a53097416c40af88de0ab4694801f0036008405780b104124352811c2ad1a5601dc810c14d1a29406e1f685889a5311bc1568d29027201dc0a68d0f203301dc12b8209005a0fb41d04d29855a33161ed846f00da014c66283f707ce342c692838500f20e740628031074641c411e85889a170f9c67ac2570b113316237809b0c32311403c83ed073a0e841d1802d05ea0c141e4807b198a334c1c282570411334e03686e181921b82662c23d048202e410480d31a3531166928b3780ee2c8e0a68d0e960f35ec2218cd49523347c65f8d2b1a5e110c3188bce9213325c8198d6e91ef32648198d72877735b46b5863116450e566ab8d53191a11bc87a43859a563224693846f20663492089c3bd06f1026e0628d0b19a602d405981130136338c7e990cf2209026e04d811319a6342c58e904f02de02d4059805311ee06340c5838321ba0e141ca8fd3217a0eec33e87670ce22cdc04e43bb828a051c07082ad198d0e1686e88f70316063404d811319a6342c58e904f02de02d40298cc512120eec7e98a91217603841568b2d165205242bc867f203a1d540ab83cd070a192464c8d73160e412c80c43bb9ace41b41e981570775242666290dd016602d4685811311ee06341c1818b013624246698b1d209e05bc0508053013a19c43b3867d0d261b7467a8c451fa604a46638ccb071a4402622cd4f055a3112662d0bd11ef342c58e88f721ba02cc05a811307061e9412389091977411c68e48f7a1ba342c484811311ee026c6698b1d209e05bc029809d1976411c0c48cc4997719d43a187110ce21d9c36e86930cfa413c0b78cbb028e05140058d29055a353c6ad8fd322023542694c6750e861c4468f8d231a5634bc31884a5097e12f46944cbb82de02840538153197633d480d8d4f1fa605540ab8d51195632342aa80470726)) (q (ReplayFast.packedGroup 6 0x199604d80b7027600d41f2850f1aa60b541718d448a1f04ec01a83f302720fac1e5849100da014c3028665048e34ec6a180051aa2311c2358555168a30d409f809d0cde19cc3b287550dce1b5c1fd908b0752143c32e4d43806a0fcc09d81390cca091c1f583cb00da014c68785551682027409f8b449a7704ec01a83eb1a7635448238d429a7734ec09d803507e604e461d86649a770f2c036813b006a0fcc09c8665048e014c09f809d168319bc3b286e71a75199601a83f3027619945a08b1d000a347a5a0c03507e6199409d813907de0f2c2da85ad0a5e340c32f813f19fe2d0232fc65f1977090c68246658276199458e8cbb1a3d199609d803507e604e41f583ef07ca16d42d6852f0cca343c588cb091617321c1c38d029613186403d83ab078a2c2c58885771611199609d8035079602dc036809b027a35dc3328c87070e347c16a82e31a3935de01a83eb1a1d199601883ab010219943b386e9166904ee062813a9a0f0f941f78d629897017412680b8987f0ab461dc5551689068e33e86930dba068a59fc07907d6026c257839d0806344209dc0350136352c09d4b3780f20e841828021073a18641268751166e02e209dc035013604ec1e584b28fef096c86741ff85ba2bfa09dc13b048a05ec01a806d0136014c04e86710ece19f434986dd03fe1fdc0d18d068fef07fc01a809b040212ca322c24d0b1108061f783f31acd07fe01a809b096604ec122806d02f6014c04e86710ece19f434986dd0c8a068c6258b3f00ba19cc3aa86d70cde1d9437382ad006a124405b83e51ad2408c1008cff06820fec17e8fae834b029405b827683470ab4122817b00da1814238846b071a15541c882010fee07fc5a483a30ada00240d081a50346082c316814302a601f47d68c3b187e012404c4b3f8c8a04ec122806d02f6014c04e86710ece1b74349867d1a1e15d42d6833d0b6a14bc156824502f601b4302847108d60e342aa839104022cfc0ff856d034a068c2878c411f59191601a8d770c8a35b4815c3f31abb096c2c44645806a026c322805d02760914036817b00a6027433987550dae19c43b386930cde1d9437382ad006a026c6ae908b166a14241d183890756441c3fb81ff0966082c05283f3012a3262804c3f31f6d35de01a809b09660fcc68c4d5d813612cc6adc3e507e635ca59ac49f07f104ee01a8b35027533ce03c83eb013612bc1ce838120ba0f3c2018d26966b026c6a5413b806a026c1668b3519e609240bd803500da014c04e866f0eca1b9c09d8c91963a3244690c09b096532461f28d3b1a4d04ee679824902f600d4681813b1921341e7d28d6099f3026c7d28d0c992309240bd865f80da014c04e809b1a0a09cc322c0b7096509ce03b866f0eca197c0298209035233bc01981e500c904ee03b806d00a6027401a809b04962c4c1c382050412082c0cf813b1f4a358433887670c8a19bc3b2866300da014c67c8c91006609ca09dc06d00a6027433887670c8a19bc3b286631a0e00cc6878c8705f604ea683c6710ece191433787650cc601b40298cfb190a0bec018813b827601fa679c035059a053259acfa520d905366978077029a3462484c3d5079e34946858d68870b090468242cd813602be1f984b2806b02bc01a82cd166a0e1414ac90900da05ec1568294921302f40648908852b35ec1238fd31aca0f7468a8cf31a720a5467fcb4d0aee2d1214ac053013a19cc3aa86d70ce21d9c34982950682419c0f2800d05ee35dc67f81fb1aba069c27d80510416074a679cfd31af635941ee824700a6027433787650ce61d5436b8d1500ba1b9c04d824d0ea235bc6798d01a2124222679c07905ea32061cf83a307f52cd601a82cd00f2408469542cd818a0b321cac50b167d0e1e1259008859b02bc01a8d6b059a0e166ab8d1519e60012166c0af006a35ec1ec806d00a605ec124809d0ce21d9c33e86930dba0b3458e8d2b0aaa0ab464082010012050a166c0351a2909ce81e807f070e04ee09d800e806b031401a80af04e60e141668139048e01e4564817d00da014c04e866f0ce61d943aa86630dce1b5c59a80051a62076c18d8d531a020e52541c20f15052cd60578ac900da05f401a8273070a0b3409c824700a6027433987550dae19bc3b286e7013609343a88d071a42026c3a886171ab62cd218dc07900a60c6a683c09b049a1d44036817d048e04f46838d219aa6411c6a24d07849a014c04e866f0eca1a247e9809b1a42014c47bc09d0cde1d9437386730eaa1b5c03c831b87fe0fec24983a3067e0bd41cf42cd82fa01b415682cd049a4144166824d06350b3616680bd019223dc318806312990b3612281f3059a0c6e81b8ac9048a014c04e86730eaa1b5c33787650dce198c7e98d671a7a341c18d8b4c9a0f01e447b8d731a03083c1f08a83995a40f2166cac900a6027433a87430d86340431882cd05b6017430d861904f2034c541823904e9340604d87511592014c04e86750e861b0c33987550dae19bc3b286e700ba3f4c6b38d7306360b3416d910900a6027433987550dae01e484482f516460e821c2c0af006a0e146808d09049e01a21c2c0af1a0e0e140348d08870b341c1c24d5b9fa6026c18d8d419a9e0b541718d409a4312fc6904385813634241c282d48ea301e43a84d219a9e0b5416d819c9a0f) (ReplayFast.packedGroup 6 0xbfc6ae86451aae3e946a74b1990763542322cb1d006a026c315c4b3070735946958d7b1fa60ab48758d6a85ff01b40298109058e09340f18383013a19c43b386dd163a00d430286451632311c68f81391a9e3f4c17f8d5083c704241638b1d006a01b404d805303c618ac647809d0ce21d9c36e8bcf1a3e04e41808b371aa12f3e33887670dba0b1c58e809b09660a5601a806d1af634ac14a83011ad5078e08482c7049a2c7402e803500da014c3228c8f013a19c43b386dd1632347c09c83011aa201e40f14b198cea1d0c3888491006a43846a14645821218ae32282c6875312440fc90c082130b1c126809b05b20422180c2fb22010b2e5968b25092e2c62084c109059605ec0be83ef1a9d0b2e08482c7163a0b2c647803500da014c302809d0ce21d9c36e8bcf188e347c6a781391fa60fbc6a88d5705ff15548288b29180a0e4c17f8301055e18ac1d383a91f592f3e1638b1d0596323c0368053013a19d43a18711021200d481090e1179e31161568b2a979f34ac1f78d2282130b1c04d810902f605e46228cc682130b1c58e82cb191e00d40368053013a042433887670dba2f3c6ab813907d6354417d9050979f0b1c58e82cb191e01b4029809d0ce61d5436b86710ece19f4084824d00ba00d428682ad0292002c680450d963a34ac33787650dce3242084c2cb058e00d4036809b00a6027433987550dae042409c8c45198e110c5e483430aee2f3a084c06d00a6027433887670cfa0fdc19e849107ea02ac163824d00ba00d428682ad165a44340a381490c62357c0a980dd01be0c1465b839f009e0ca4084450d8cea1d0c388838107ee0b1c01a814d094e10fc2864c4580ba31146aa42cb858e2c7401a806d00a618141f983ed07e205f41658d4f1892348c6b28d61055a09145948b2d013a153c2ab862f0ce21d9c33e86930dba051c0a4838d2047408c1c7417d82f605f46ab41f987ee185c25f84cd03f10b2e1f683f307ee0b1c58e803500da014c30b84cd214a02740fc84bf1aae091469541f9964a2fdc5f881f90596347a852c2c7049a41ee3708d418ce61d5436b86710ece19f484590891a8235425f7c3f70c2e133468a84bf17ee2fc42bb8bee858f0b1c04d903d849e0b62163c2c71a1140462478fac907701dc8728834858f00d404d82c7079612cc41d4d138796026c257906d1ac601e4201839c907720ec5648d7b07ba0f6483d90a490770f2c7db42c790760b1c69083e51a2120ee16380350136344c7db8d151a22346431880db165a20ec41e80b9055a40427d7c15721fd344e1638faf21ae344c68683e31a21344e0bd806d00a6027433a87430e2200d42da85ad067a14bc68a8d111a322ffe31884a717fe10e42858d1306da345a811c48f01ca038c7d64faf858e0f9c68842c7858e342259ac7670db90b1e16383cb079e0f4c1e68fb720390b1e163809b166a12ca6bbc079073912e602984b8966b05ec163803500da014c1f783f307d6435c04e866f0ce21d943b386e70dba34346878d1905f635dc59a42c7858e3fcc7d78d089fe70f441e686469f5f3fcc16380351f6e435c852806d02f6014c04e8fd30ce21d9c36e803500da3ebc81182ad165a350c880903ca0473f4c33887670dba00d4036814d206e408a7d7c6710ece19f433787650dce05ec7d750a59aca40dc6b34ff3858e00d403680530c0a02ac05b83cb1fe6355c6238d4f02fa3f4c1f88d5121ae04e404e866f0ce21d943b386630cfa1a4c36e90510006002c00682ff060205248528d1f055e155460281fd072618ac2b690c3874e3eb2852c387040a323410583ab01054146880838f1a3e0eac1c38c8c9fe70f2c163806d00a605ec6a290d7013a3fcc686503d8c6235aa811cd6b1a560e3c1c383ab192d408633887670d2619f40bd806d203a05341c690229fe73f4c33887670dba00d47f99023204240de3188c08a0430f2c055803500da4082811c6710ece1b7433e817b07960294055803500da40740a6838f055a0e8c1d283ab028e357c64c81530096024a810d0211ad6440469544a78c62129a7f9c6710ece19f433787650dce05ec1e58faf806a01b4005814503260ffa6a2c3f11a190b1e68482c71f6e435c1e7806d00a605ec6a2809c9aef44041d58b0a9a8b19bc3b286e7079e432c68a4d4387ee185c26680351af6053436dc4bf21d112e619f82f505f6143c68742c79a120f3c19e83f700da026c029817b058e435c1fa809d09721b6c036817b00a6027433a87430e2219c43b3867d015600d409b8ff32042110c65e44b98ce61d5436b86710ece19f433787650dce05ec05583cf006a01b4029833f05ea002c1cf84b902890b1e0bd80b7016202ac1e7806d0136014c1638d43013a091468a8d030886082465e8c458052047236dc0b102410b1e1f6817b016e02ac1e7806d00a6351404e8245188a340c17d8387040a0cfc643820b0db60eac163903c9a8b014c33886730ece1d5433e86d71a820cfa6a1c3ed016e0f3c33886730ece1d5433e86d71a821b848444d4182f600d4036800b05f605241568c44806b031401a413ba13e04e201ac035013604ec259466581a6312a287c079074104ee09d803507de0fcc2878d4f0cca00146864d3b930e26242bb898e8ccb026c05b813b006a0fbc6a0850f827600d41f983e50a1e354c33280051a21)))) (q (q (q (ReplayFast.packedGroup 6 0x1d943318035028e354c09c83011aa201e481983e1150632320a3c4b901bf04ec58e8d1f021200d430d861714fa0bbc545400981c605c4036805301ca042409d8b1d21da027433887670d2619f412d82730012354c1f3858d0fee142428b8d4f20ce3562004c25b01c600d403682ad0fde05240a3800901be054c0fd820b041e08348578cb3192a33f46ae804d014a0242139c25b163a349c1f3858d0fee142428b8d2320ce34b20f1d08f1a3104ee68481e3027600d417e8d1883c704ec19e81e30a1a16b42da852f006a2ca45968b270aee34620f1cd09006a038c09d8d110b5a16d419e852f02e201b402990d7013a19d43a1871101ca346468181e31a422ffc68a41e3816e09ca09dc17103c604ec08490d301ca00d40368053013a19c43b3867d0d26342415687ef0292051c004815303f6082c107820d190e41dc67741e38276342c681413b81c63442072c10901ca04ec0028d048277039415e80e3021234dc2ba83e7027503960848d3102f6341458e82ff1a35038e07183cf07a60f347f982cd2039038e08480e301ca01a6002806882433e9469c40e581c6048401a809b01ca0a5458e82c703c640dc31541e381c60a5458e803502420b1c09b81e2852b34240908035052a0bf681b8cf91a290a560718d1881cb038c090803501ca2c7464782c702f60a52163c1391a9e347c7e982fc852b01b4029809d0cea1d0c3888b1d01c6048401a8137052a0fbc1c190e103c50a566228d2281cb342401a812101c603941f78d19206e34520f1d0250af103962da85ad03c6359a071c09b1a520484084803500da014c3028295058e2c746ae90ed07e60fb41f8817d189235846b28d4f1a460274156867116522cb43b3854f0aae18bc33e86930dba0e340a4838f01ca038c86142c79a1212e40908d450b12095c6814295821234cc1f887f71a09048608480350b6a16b419e82c70242001468c81e38a5e2cda090c2950136078c1638121163a323c01a829500da014c04e866f0ce21d943b386e70dba12bc09c8d1f060220e41fd8cad1aa112be1638121163a323c0368053013a19bc3b286e7006a0a5404d84af09730ab42bc44af9a5e30241ff8631096a12bc6954121858e0a5419e803500da014c2da85ad21ae14bc0908b410139048619e85ad0b6a14bc04d86730eaa1b5c25c84b3166e2c1c02d809b02422c1a163c295213e0a546ae809b03c60b1c2bc850d855a342217fc06d00a60424869809d0ce21d9c33e81f3006a026c5b787ed02920374070850c858f042416383851a110b1e14a806d00a60274681901904ae43646a04295821200d417f8b1d052a0014163817b02fa04e468f83eb05fb35442aa8c00858f00d408482ff163a0a540028c8f00da014c302809d0cde19cc3b287550dce1b5c1638579055a0abc09c8c47181230041ff83fb0aa6152c2bb848721120d0c2ed82fd1f5915e601a8b2a858f347c6978c09180218c42bb8d2b21160fac6924295816e026c1f98579016e026c16c83ed016e04240368053058e0fb417f8b1d016e042403680531a3e346c120829485ff0cf401a85b50b5a0bfc297865f168305ec09c8b37981230042bb8bfc8cbf02dc04d82d902120bfc41a865f00da014c04e8b371682345259bc0351633342441ecc511a3120d665d8d188cbf042405b80ab07ee0bfc6818209005a0cf40368053013a19bc3b286e719020fd432f8d1885ff02dc04d83f305fe15e616c817c85ff02dc04d82d905fd143608e8cc085ff0fb405b8d09021201b4029838505290b1e8698295a0f60272084c03501360b1c02e8b1d049a04241e582950a1a162458c813907b20bfc06d80b9107a15e441a4b19959200d404d83830c8b3e94689450d852a0f2c126833d07aa0bfc3a88fb720d90bfe59b8d68852b0f2c1e783d3079a40743fb8b371ac104260b882c7049a026c16c829502120b1c1268b1d00ba00d404d850d0b122c6432282ff179d2c666a9813901b61d4458c80b8979f34bc68f8d270c62036c41e80b88a1b341c2868bcf189a324462883829923354c1f18d4e98a30ab43188b2c989b14346b983e31acd2f3e69383e31a4514361f383f11ac50a56163824d01360b6414a44ad813a2cd4338429582120b1c1268b1d006a01b404d8053052a1624647809d0ce21d9c36e84ad179e01b402982c7163a093408482950b12323c04e805d006a026c62682ff855a2cb43f786310172036c6b9429582120b1c58e806d00a60bfc1dd8c8f013a0a546a983e51aad0a5633887670dba04241dd82c7163a00d4036850d052a0f941f58d5b060235a21ddc3f307ce35ba17fc109058e093458e803500da026c02982ff191e027433887670dba0eec256cd1f1aa604e43a883011aa10eee0368053013a19c43b386dd0d2619f42488109058e093402e80350136181462682ad16522cb48868149028e18c43178d5f0016002407280e318a235cc25681fb0776159c2ab9011071d313633a87430e2219c43b386dd02120b1c1268b1d006a01b404d8605029a349c6218631094e1d445968c05094a110421f8d25055615442a482fb071e121c7d642ff80da18141f683e71ad2354c6268d2705f60914156809d16522cb4338854f0aae18bc3b3867d0dba05248118146821305c408441e3896605f2084c109058e026c12682d882130424163809b03c6) (ReplayFast.packedGroup 6 0x53425983e5055a051c139c2731651051e83690611a32051c68842738aaa3462124c2ab08e211ac31685510a923eb2100ccd91a0634248048ae9055a185c266820103f6343a100c2cb1a2907ee2378d1483c7002462e41a39aae185c2668d53097e2fc20a4cd7b0c2e05220a6c2ad029a15545a481818c6234520a6cd7b08de20f20a4c4cd0db635ca0a3c0cd021330dc0d140c9897e2c92063cd0f1a2a11bc58c40c5819a354a04dc009019a31ba034c03f13c500ce68182451a1100362378d4680130024006809b2085002e1e583d50fee353a004c1490066002404d800b00d2017458e813b024203247e980790702002404d8053018a407482b8ce320ba031c0a8806f00560e841cf83cb07c20fac1d1809d1ac6191c33790370c621d945f486e709260ff2062c0790136014c0a6814702a2031401580e907420e7c1e583e107d60e8c084809d00de32fc4108d2a821319bc3b286e707f604220a3c0090136014c66e8cb9209e33b406383dd013a19bc33987650eaa1b9c36b81470a1e0bd419f8443096633a20a6c0090136014c85b8cdd209e33b406383dd013a19bc33987650eaa1b9c36b81470a1e00ac08e4147801233b41ee8cdd018e0f841f58ce719d20c6c81b412187da3572064cd4b006901a60058fd300f2002404d8295001601a403c809b0302054401583a105520f8468840698012026c1f682008017002c0068b1d00d201d404d815101d242dc06440e39a6a346c2aa8d3c801b038c0c0400b8016357400680e380ea026c0a880e9216e32f40928ca0801b002c6ae8180801700cc04d80ab07e2038c85b815101d2048401980b70156026c07181510052082409d80e9216e00241f9803507ce02c400681dd0a12145c005413ba1a643b468d400b801635c46938d691a6e01bc85e400d8156026c01980e302a203a485b83e70212003409d410983f63332006c3cb00660e1400483f3006a031405b800c81c700241f9803507ce03141f883cb016e33746728ce719c6090400640338012026c0198ce1218e01d40a3403381c6026c30c803303c62c741268109029a01a41fb8079073a0e846698c4a83c700cc004809b03c6080603c83a10056402c66c41e381c600cc004811b01360604084824b03c5042630d810880d300248814033806601a405b80b101c62c7417f814d8012046c04d8ce719da1d448564069806602dc04d80690ea23442034c0e3016e02ac04d8181216e054401480e904120322019c0b10156038c004809b049201a401a8201163a414c0a68032840300241248069006a038c86b827280d302dc05580090236026c1008fa507d601a42aa8d6084e702dc055809b006642dc0a8802901d208240648fd3024309cc66440c98012046c09082cd0aaa04ea019c0c9079602dc05580090236014c6718ced1fa642b46728b13070e08140388cd71906082c04e8033075641bc041424981c6092415480b105ff02ac04d814c855302dc055809b02a200a410482a907d6002408d81e383c6340a166ccd5024a32da005c0c90796002c09dc13b19950aa685b833d016e02ac04d81510052082482980e9005603241fb83cb0012014c01a83f5073e0e8c16682a9152201bc17ec09d1ffa19ba166ccd1024a32d2154d0530192014c681806f11ed092606483cb014a02dc004811b00a6181461e8ced0492060458e904f19b642b42a9854b07d600d4674809d0c6219bc33986750eca1d543a186e70dae1b0c388831b0cee129425382a9096e0b1e220843f1f590a5667190b702a233240748273824a32ba090c121197d06060048cd881c7038c0a4c009218e338403a809b028f054407481251955042603a903902a2007407481470171038e12880c50b1200241f9803507e20fb41e580b10156038c1228ae904a2026c08481810292339c85b8151199a03a40fdc12519650606004809b19c605360a880291aa90526004809b001a339485b8151199603a409dc12519610426071824500120fcc01a83f107da2ba41288d0d027604246b4413b80120fcc01a83ed0796003468740e381c62c7409d414781a605b209dc00919b642dc65f8075013605440748121824a328a071cfb704a202ac071410980e20f2c128800900a6027433987550dae003467383bb0dc242dc82f8ccc80d3002404d8ce300d2348a071c009013633646818069a0b6054201ac17f0302334485b8ce8801b1b84005c05300e2194c8454009818a0424004800b001a1e94002908c801b002c00483cb213d002e0048109006a186c30b800b00d20034090800900d22b2407190bb0272355c7e983dd1a2501a600483cb013601a487384b31aad01a6034800b021200d430d861702430ab417780e585ba2bda034c009079635740848009013601a4699905707ae048206fca7d151501a600480e302120f541ed8d35167e34e2005c00901c6026c0058ac9029a0f741ec86450c8d003682c8d3c80170024005800d20ba0f5c1668d2a801b0f6c4848cf31a55002e1e58cf480130424004806900120974835400981ca038c084803500da014c0b8813b163a43b404e86710ece19f434986dd0012037c0a38c451aa604e46a78fd31aa220ec2aa91010726002c00683a3028a07f40a9820b041e323406a8096828f037c00480e302e201b402980e5021204ec58e90ed013a19c43b386dd0cde)) (q (ReplayFast.packedGroup 6 0x2bc177803301be05241ad8033015e185c30d82ef01be03940a4817d055a04240cb807301be0ab408480d9163a186c2d385b50b5a18641b2837106de149427f80e303b608cc04a84030951076e0d381d481c716b430b85a70bf60ab41c184cb16620b7407141978c362c7430c8237055a169c2da836506e213fc0c08c3b0c36186411b8d3d0f2a43ca0c0c1a703a505f630b861b05de2c7409d8d2f06b62c7468d82dd02fa34ac06583d902f6413c6918057013a19bc3b28689030201cc17f84a88303346c02b82dd02fa34ac30d8169093e0b320bec46f032d05361e683d91ae5052601980af0c2e186c17780df163a03940a682ad02120524814816b81420294259414d8c0a346c6978c4305ba2dcc5b68b5d04922c020a4c14d02920ab469c82dd07050396019825b215e0392084c619008200fc0b5804521360f1c45888b5071222b2072c0330526096c05786170c360bbc0bd8b1d0276413c02e8d5d015602d41f980e5029a0a5415581fb0ce219cc3b387550cfa1a4c36b838d0b0a2c74149829502f614240be83411aca358c23780cf0751037e58e800918c20b2c8158108815f02bc01980090302319a057c0af001231b40c08032815f02bc0198181001231dc0048b1d01bd02be0578033049a42aa0bec3d5079a358a062c00918be026c6378c6b048a0f3402b82fb20c902be0198b1d209e0174004817d015e319c6a88d1f1aae035c1eb846f018a04e464785551062076c6a783010dba1d9c338809d017e40c464640c59aae0f5c0048c6701ae2c7402e8ae90526354c0628d4f03f2015c17d809d0ce21d9c36e838f074a35340228066815f00cc58e80af1ad6349415682a91ada18c40198b1d1a4a0024636861b0c320c6c0648c9302d208e467d8157042221fa154cd6b0c2e2ba42668d6921a212fc59284a1163502be01980af03020aa218dc0d7206902be0198b1d15d2060405742958c2e133402b8d231aca358c15684bf0fe10a4e1f887f68303186c06480d7049a2c7402e861904ee40c411c40c980863f5a057c00918be0ab40644033815e00cc6708cdd0c36185c17782dd03023382057c0af1a1106065808b7305922a4a06fcc3f18bd02be687831b0c2e186c01982ef015e06040c580df08d611c43028d0505ba431468c85510a92310465e829301be11ac2388605052a43120c0c033030234121c1caf715fe11bc2aa8d7a8637343c30b861b00660bbc0578d050636060214ac5510a9229e414a8a9686370b742598d190b6a16b41f7852f20a90bfe25a80d1007e06740a984030125060630b861b00660bbc05781810402002463b8fb518e60b740cbc63116bd060630b861b05de05a416e819705fe060440141978c0a0b7417f83d9032e313c64b8157117a22ac4618249117d0bfe6bd8c9908de055c45e4197870a05ec036846f0c622d7c0cd8197094a0274667871083ff0ab416e8b008213002463b8c5f0aaa0ab40ff40af9a1e00cc0578257212e186430d807704ae081410481a90476007c08483f3017203440f141098c2e186c17782ab03c6034405c83e7099a34440848d148557002430b8c611a72034423780b907ce133469b84bf16b62c941608bf6815f437401982ab1a4a0ab469a861b0c2e0bbc16e80af15ee2c1457a8d6a859b05ec0368d1b1912055c06082dd033a22fc45e868b07161f72072c61b0c3208dc0b482cd055a0bfc072846f2096325a17fcc8b1a72055c23788b0859b346c6448d2b02ae0b7423788bc8597002462f8c611f6a0ab407242ab9a060ab40198d050c36185c17782dd15ee11bc0578d14840300fc02c89e283f707ec69b8d6f019642520fdc3cd019a02720a6c617099a346c6958d2702130b7423784bf16b500ce66c80331a11031e6a98d510c36186464683c502d20eac0ab88ce8067343c084803306b6078a019c0330166029c0a682090052005c1c38b1303e616b410081090b4e16d430b86190b6e078c1e283610a4e14041af83550bf610b40fd80c705562c4468842ab8c3605a416490fd121907ee6b98c991afe0eac7e8414d8066080408481e306b605340fd82ad18763462154c0090c3631dc7da8c7318a2317c1c381691f5e314a0a4c46f18a20522100d0dd006507ee05080ad001240c462f414d8c3618641e281691a060ab46888c8702ae0eac45640c98c2e13340048fb518e6032463741099a12343c0848033016a3edc830806d0166029c0a68d19040207cc58982050412082c0cf8d0d197a2c2c67782fb01c2055c01c80bf001e07ec03f42018b5a16d429781e306e234346818d17055a15541ca41099a1e00cc05a8fb721ae41b4830806d02de080403d8d19161634441568555019a042459442018b5a16d4297861b0c320f140b48d191a22321c1d58b0902ae227416488d2829b00cc05a8fb70166029c0c581e3029a080468140c7818e2b9c2bb8aee8403080410440c795862b7c1c48a9c806700cc03b824b0412007c0f180d7018d0a56155862d1f5909ce06d83e50171080606b814683f7326c3334147803e031e00b80668107327404140338066031c881817b1a11031e0638ce1201200d2063d00902f900ce10091031a0600cc0a38d510272155406384b303b70024633833d03b60d6c0d141479a1e0ab40638273096607ea063c3ef018d00ce6848d0f1a0608048818033209e) (ReplayFast.packedGroup 6 0x9548504713802a073a388c04b01251c366bb850f060a0f22380c3e70b0d1be62b983c68de3142c2bf46e5814209da371c3e509611b8610081648dbb0c2c18485be846b08ac11a46db881e11ca36bc3d10c011b3e02d818901711b2e01481068d930b9c31446c78d8e0b7a362c0151f791b0e23e849e859f06341674273849e063413940bd831a02f2360c2f7067d1aee1f780de817b09747e0407f806202f403f422f87620202116c22f045a18a235bc2e50c511ac618180de8d3b010c7de469985ee0d02349c3e301bd08d61e08094846308d431382308d230cac2b785a9074d1a2e048810f013203547ef41c585ca0b4203fc07f038a07f2344c2970d0b1acc353467d80823ef233dc4a70b1a130a33bc0e70fea047233ac69d00fd020e03580828cbb181c32e40bf817e41c2339c0cf07f519c61e890ca8cdf124441046678482407a331c60720f10b4e30382d28cbf17247e14653809a3f3a324c60d216500260048fb48c8f01340e746458c0e3fda320c5c91f75019602980648abf18242af455d8c1215722adc6090ab51566304855888f7182c23d44778c1611da239c60b08e513ce2e184f2828701b40a141fd80de07f20a2c06d02890d0602b834080ff01ac03f439180e20e4219fc057067d0d0e02b8342871f01c41c7408180d60202042c06b01090a3e2e3828e851b171c14642918b8e0a42212c5c50849108e2e2842288431714210428b8b8e0a2a2f6c5c10bd918ce30386328563183415844798c1611e223ac60b08e90ad630682b48567183415945f18b8217c220fc5c5083d18d6303863489eb170c27a44ef8b8613ba278c5c309e118de02d89488c5f1d743a7462d8eba1cb2315c75d0e0118563ae86b6894b1db425246058eda1a12007c755001d180e3aa87308c031d9487b44418eca11022ffc7650e7d17f636586c88bf71b2c36045a78d961ac22d1c6cb0d21163638d87188af31c6c38645578e361be22a9c7490e7515463a4872e8a9f1d2437245498e921c8a235c77908d514363bc87348a0f1de439445058d8a1d1a281c6c50de11406389874489ff1c4c39944b98e861a2a25bc7670d9d12be3ba8614894f1dcc30a44a58ed61852251c7710c29127e3b7861488e31d4c2d1446b8e96168a007c649001d1106320800e887f01746aa44358b8e42fa219c60b144910c63038636885f1794803442d80ee3f821fec5c90c050fd62e48fbe813301cc04c409580e602521ebc5cb0a010e6e03c839a873f01e41cf41df80ba077a0eec05d03b9078602e81e0841301dc104420380ee080a102c0770409081e03b8206877717242fd43a98b9a10ba049c073012502460398090812f01cc04b411d80b604721d3c5cb09fd0e862e58506873b172c28143958b9614121c9c5cd08690e362e684308717173421643878b9a10ca1c2c5c90bf90e0e2e48600869b17242ff414b80ea052a0a7c075029d00361c0800c82f701dc35d403582f600d21a2c00906890c6e02e8f928603002463b42ff801231ca178c00918e10bae0048c6e859b002463642cb801231aa163c00918d10abe0048c608557002462f42a98012316a14ac00918ad0a4e0048c5484cf00246294249801231620ffc00918cd07ee0048c7483f315bc31441db89b60c420d1c05b136d065e3a4869882fb15cc15b823282a304c479f411b8ae608ca072c24101960b7413340df80be0d32033c2f10c420baa006c00b210a0032019c0df02350036005824f05b202d400681d90b1201c40b78189031a2c4c1c3820b00ce05f43d28033166d019e004806718ad00ce005824f05b2063482380e4801b0544006800b208e093c16c81890212063401987a502fa213c5f7836f1a2105f62da85ad0a4e0d84297400d82a2046c005824f001900ce005824f00660b620a8c00b208e093c16c80b51a3a15542c48d18801b0b640c69047001903960068cde81bf2cdc5a2813d120d031636286e280cf002462c8fb518b6314c070803902ae02fc03f81450cc61d9433d400b801603140338108818b185c30d80c505de0a72033c0e501c6016430d806713c6028406f40e581d21fd480540c581ca002c062800918ce038c02e8fd4829308e40698278818b002c072805d1aaa00a480581370236031400b80a100cd03160728b1d001600246368c5f018a155463b413b80560cea062c17500e2093458e805d00ea0a4c57480c50a1216340ee80b500520542084c00918c9039600581e31fae038e02080750c362f9206fc16d2071031e0e38faa815f015465e4033816a3eda005c033163a002c88180af19c2337416e86170c360bbc12d800918b2426466e825b163a336c30d861919ae08cc10689130b0a079c28b8cea815f002c6728033163a440c1498ce305f60f5412d8ce119b609148278ae919ce015c0ba80cd1989027612d865480d3093428b8584801700cc58e904f015e037c6a88d1f001604e42aa80690272002463385b50b5a0dc41ad8d590a4a420c6a7406981be35440198b1d1a3e413c057800b027215540048c6700ba01a4063400b84b642bc00581711a62032c58e813b0526353c02b809d0cea1d0c38886710ece1b7417d8d1f188e185c3028d531aba0fcc2668d5708de12fc0d1838f164a128c2a78557074e0abc16340df8c2e186c05782ef00662c7406f8d3503fe349206fc6170c36))) (q (q (ReplayFast.packedGroup 6 0x103c20f4ca18c663e8c7f84c9d874e206e2dd83868043124405880ad00b60164010801d052a143c80584430012206a64dc4d9074d32663af85f08d930ba43644c9783ee3e5264ac5a7052132462ea8ff0991f17b47ff828c991b234c3df400d801a0b323c3c47f0f0d1fa63f48b4699171d6435487be8d5b1ab434781ee990f13542b184f0990713641eb40bf80da02fa296c6a9052114a629685af0a5132062e8863298ef15cc04783c898eb1d64639c6a9051531c60e3843498df11f432e4c6d98da017402d801d00223ab4092810d1cdd31b602e80591b7131ae00e801108c60434635805d00b604a40978e5098d7017402c801d0022043402d8d910246367a634c5710c51319e07f842498cb103420f4c61887a3a5a62fcee103ca3c5a62ec7cf0515316e75181291b6131666df8c5182523ad2620cc51188201747998c41105204d46294c578bca31562a183ba98a7017c02d80591bb636a421e8dd898a302c405684b0989b313409a8c4d00b6313e0948ec2989b016c02c8c499ba204ac6d04c4782463682622c129025e3952621cdd31d8a04947434c41815a02c42588463188130ee2428c3a9883017402d8059003a00446e08eb7024a04347394c3f8b1214b23c0c2c30c8a0b7c2fe87808fe30aec3f84c3d8d520a3261dc40d18763fa47f24c3b81fe112a2dec5bb0b7a06e261bc38b02191b7e00c8021004e00b47cc838c8da30e3c18c86d10dbd2ffe10e827697ef0c141cd4bf183621952187c30f0b7d2fbe19c804d07292f9615d87d98fb205a2385c5d50bae2ae22a9c5530e1513962e186a70b4e11ac3b184e50bd52f3e5e780fb01fe236a5e7c89101fa29125b7ce651cce10f47274b5f8eb21c7c2774b5b8c7a3f32349c37b0d260dfa5a4c4630d712d062cf828e967f13542774b378b2616545614b318f4a09742c24b2d8ba217aa594c62702d2059c02380949613136458443b78ada01f4251854f076d2c9e15d8573011e08da190c321066200ba09dc01502752c960258098909b102c7d647bb8b8e1eea2c3c0a9004a19543c180ab00f201dc2c3884d1e263c942aa8f2e96331794589c63b07092c4637986fd08892c2e24680fd15e92c262a083a6960f08547134b0581522c06012865495ff100c267447188e2155c20f4a8389161c8a40fc1c90869203672f81571bd91fae14687e98b4e1d8c7f847d788be0e2a3e9c4f10f9f152435647cb84fa03ec14647bf84fa0a32169c5c105920b4a3ddc6ab08691ece3ac86a908691ebe26a84f08f070a8c3c187ad85722a2a3c9c38908e51e4622c8787881e10823c1c0a9004a195454187910f661e0c3c380fb0f591e1e07d87af0f7e04f43c381190f751e1e03a8e928f07008c00981070152009432a87870f0a1e0c231878f02321d943c981d5038e3a5a3d9c0230026041c541807700ea1ecc3c387890f0a0a0c14686a70d661e3c1418b048f671ecc0118013020e2a0c03980750fd6207c3d9c7910046004c083809f1f7a2a0c039807515fe04ac0c981290fae11846cc47918f661e443e587870f5a1f3c13f828d0d5e155c2468af50fa51ece3f480fd01f61eca3f4c78501fe1e2a3c8c7e91602123423f87908fd3008c0098107150601dc03a87e90f660a0c14686a70d662034582c5e302322c1414c4b018046004c083809f1f7a2a0c03b807516021e243c28283051a1a9c35786b30aae2c1c6c681190f1d2c1e1418129026a2c1414c859308412c060118013020e2a0c40f807300ea1fae57f81190fd5207e0118013020e207a57fce4d02ae378240fca830152009432a828300ee01d4580828d0d4e2bfc5828119103e04f472d4b059ca60ab47264b0180ea1efc3dd813d0232393257fc2830d66421c159813d103e2bde2f18fee95eb1034227842095bf121c24f4ac388422a5e1468a918b4e1bea545c07300ea05a2541c0a70046047253ec013004a075253cc7330ab5289630684a48caf195c3be49e38cb60a62469c5a711a5196e32d8762936f1a1414c494987123db2484c0a9013e09da3a4c749093d23de3b6841e91a71d8c2f648bd849a22f20dbc04b012906d60da81b70b7d22fe037823f219122f60d381dc916b12c4455c0a1081121fe06d84088eef1ddc3ab484f9f5217b241ec4d509e520ee1d583a51be120e614e834c82f3013408641438aaa0e42070c17901c2050a1e0c3c1081120c61ca856f0ae20262410c3dd0a160d0216ac18505a9200e115827b81a6025213ac27b014609d23fbc2c91f363e8c7fa47f1811e05b23f7ca750fdb24b429c8a6884e709cc17947dd8de63e84319427384e6133a3cac4d309e1112e206844b0841141e283871c822318ec314410b82220054085477986520e4a3bac5bb074d1dce1f9858a8ee3035404a476f877616bc1eb476d8aae129a3b5c5630e511d9e37a871f09de167420f447b894211ea15ac2c105691d9619683928ebb18f4263475584fa0b0c14c475386660e523a5c44d0e9610823a8c32d1fb51d3e26e802e88ef125423b474b8aae1d847f847498dee10823a3c5d11fe10b5612a82d48e8b12dc37447438eb23fc20fcc5cb03f11cfe26e84db005d11e623f84788e7704040af4735889a1c8a399c55309451cc6257858f1fe11cbe56b85ea8e5b06a4101472980e201bc38d472395ae3fc238dc4d50ab911e620784788e33) (ReplayFast.packedGroup 6 0x11f45d94d6581fe3592319c4a50ef618ca804c3eb0735401e30484a49fff03fc3c848a584fa3f2234ac1a1001e1a544524ffd8c3e0e826b8c45b1ae13fde26c839c8e6b175439a4a9f8c123e8a4d4c9a90ada15944d749a9953e159c4d447178e2e3fc2602c40f1f4d1c8e3048c048b2b1cc42d3828b0b3616543914ff384fa175c14b4fef805204327f6c49718753fa62e88be09fc3125c24a8bca94c30e2c30f877494b73f84530849314b53f8624b8495149d3f6e22e8a649fab24b429b8a6e998f17046634fd188a627827e4c5c71f913f3e09b81669807182c3048c028e631d8c3984d419a820f1a7e6c5d50bae2aca7e1cc350ace28125cbcb970aca159c4e64fc19866159c5014b99973215942b389ce973327fc2b68b989f7f14fc1c14fbb8ace26c2696c40b0b4234b2213c5b1084e0eea7dbc1c105153ed6205838a9a3315bc68c4d2d9a5a0e1a602c6070c1630127d7c0f902cd3e960e0830e9f47175c6a648f78c1623da1dac07d07692e5e5cb856d13f91bfe35486fe9f270c141cf462b8c561c227c1cc210ad627f279fc7db18e73eac3ac859f18e53c5e2ca8c5c99fb33f42f84f138f9e1e52770c41108e5245e0e481c7122d3a4e0e481c712413a36250849517ad3a1e13e87ea9ccb17043914be18ba617545f0472f8b821cba72fcfa90bd5394e07c87be92f307044bc4e4d8fa60a42713c48f10d128ee7138a3b091e223a713c4870912221a6f6c04d070d36a62e384a491b336a423e848311b136a65d7848911ad213e2b1884f167d35866b0902f1b51376e2b584a499f311fc67c49138392071c4894dd9891a376267cc31719f135166a285ea971311fc2458b889ae7169c6b94dd988fe12144794da98aee176431948f7881e23da3a1c27d0e9a1d0a3b3c3170ecd35ee0e18faa9ae716541454d7181fe345a4b5c1c112d535be54b84249247071c4914d21892e18ca3a7c27d0bc211aa19bc3a107ae0cdc3a74915838e24525dacd21176935b63e782909ad733942254d13881a344c3df48f78b8a23da6b4c1c918eb31d47cd4d678aae32e26b2ca9719710c3e13e828a861b0c341874c95992a12ba6b1c44d08ae2f426b0c4d70aee15626afc5a7051d2dde22b88cb8202345a462c8cb16ee231424388d896ef12242478b769197122c242848d1195357602480929ab71c9439385a70aae355c1474d17966e345a6acc4570c1217143914d578b42108a6aac0d50125354e7ff85ea9aa3071c3ca4d4f8d5e169c2ab84af0b32108a6a6c5c70e4534462078d109a971c842784c7584fa31d207ac30d01ea3f2c28743b987720f841c584130a1d35163ac87071f21350e5a3828d04fa29fa6a0c50f07c20f2216bc0b505ad34f615b81109a6f17042e18a6a9a6b215c699c841092e20a2660c5d5198134c6014802b041202dc2874d1b816602d468d4d2f805600640864d2d81f20a32694c27d051d349e07f828c9a47172431c86289a4311445d245ef81fe17ba38dc5630e35262e29c898a8c6b177416186349a23182426b85d30e9a344268fc40d179534762ab87249a370824016850e99bf337c3be4d1986562c2268bcff119971d6435486f5199534562d08420958711245614d139522108266ec60719b934463ac85ec9a1f33542104c9b8a7e326a3b6c76d084534362f285249a171a9c1454d098aee3052683c5771775340e24a8497174134062bb8a6e99fb14b43ac4cf9881e11e47f6841e99eb033c17e40c789aa14e4063474b881a1d2a679c01903a916962d2862882231724088455f89ae15dc2af4cef85822c7a676c5430a4d33ae2018ce988ca131a3a5c1010e95339e19583948e9717543a54c8b99163e6a672c6fb0b4e1efa671c33719c307341ca4cdf8eb61f6a66ec4a50eb21f6a66dc7590bd533662128cd595220a42669c36d06ae14a2668c1a903a9333e2b18bb8999b29bc2bb8a76999710842d0828c8d0f1d6c3434cc98c0e17443914cc795ae17c220ec4c1083a12f47c14cc58ba2175c50c4a738c0e1824539441d883a12f47464cc188a21c8a65dca690ac629c21dbc48f076d1fde2ee87f68d17011c3454b5f8a662d7a136c0cf04d922d61f288b48de30f74378479188fe1e421e0c0d5078108be061822e88f7104423d447788fa11da338c0cd0ce1199e0658666907b061c0a547338ac620f20c4c18920851ca6161864488971214225423581aa08d2320c6390c81053e036806f19b62c7466c405f829e00ac81c80b50a1e06140054021815a016402f82cb0162008425982fe842f187c65d419790961f0c2e387290c1215843d384a300d601bc0cb821703821e7a394c6090ac215c442287330e5132f607c82909977117c263454f834e19521dac4a30a9e0ed265cc0ff15e932de30f838b0b620d32659c24d03c132c629a81c30ad632be0f787950e3e1a32656c029002a07525dfc1a703bd025e06a809691930134087485f88fe217a43dc86b184215a45cb486b8aca158c5c9485f891a122c464485d89820ffa270c4e1005d10b60d7842c8b0b161442e8871038e21ea42ec1c1038622422c2c85d10d6072442f45838b0602dc2c247458482033c5df44b7876200ec06183cf05ee1d1436086d520c612dc375831908b20fe23a2c3b10076030c227845306321d141fc4cab8ad213ba5afc5d309a62d7c2f64ca388fe)) (q (ReplayFast.packedGroup 6 0x4256014811e9b1b04ac6c6508f80be0922846c99f168e26fa845c18b0c8541ee22f84cea04f090c813826c9e2f0d942674ebb808607540e78571074d382e31c84ce9b2f153c02180a31f7934d60f080b30c8534ce020810c9a2f0fa418380de96c707a46c848bb892e066c0c988ba9187345c5b181931185345e0cd8191120115fe2b3857e87bf0f7c1e984c299bf096c0f04c3d81fe30f2648c45b091a3992639cc730b223c5a639cc730bd93106080848d1a2d196632c8c908e87171c3a143fb879a0fea548c05103ad216e75d82111c15215e59782c9159521467cc838a9083113483d8746905f0184414ccdf1e591a162ee8684902f2624404c56512c5195e2ee86570c891f960d881de8fc7037c01681de8fa30f6c36047c9879e10f436047c780ee094c05c47b782523a8a3c6cb4708972a4422543c1865a15c4584402190520f045558020878302c405684b100b60f0408c8d351d890f0642080b1015a12c43f2805d092e3caa010c8570f8e20bc010801d0022118c08640218f8e20bc3db8857004203fc23188088043017473787c7105e1f2414e8c41108200840588059097e064c0948d970f1a0ae408883c102d91f2602e805b1ca11f1e42087d10f921f1a3e8c85110ae210402e805b0fa204643f18c41092e118c40b80ff1ca11f8e3e88119016202b4258884100b6216c1518ec48fa31f8c42087d11881214642b8841003a0044086885108c6216a428cc4110a1314e2ed86570861215e42b80b1015a12c4699882918a6016c84581291da1422e2298840a1133b146e9c1291ba5394e08087be871b394c1c642b384fe0aca843c45d20d9421614182968f93310424b87c890b7216c24b882e8fa31f4424b87e48e431c8465550838d52183413f8d2d08d541ee3ac86f518c941e62b8881b072909b6121826ca0ef023c37c45598ac6156281ac5632069376631e84cc91b3376446c4ce38ae6338a59fc563167d1d4e2b787529e7315c479c4d378b8e34da6edc5c31bb541c6240849e952f32e413f8a96a0df117c265506d81f61faa761cc330aca2e6a596ce851ba2049476147778eee2cb2835c4950c890f1e0398079078d03de2d885b301ed419e0688094a0bf136c19383a691ef11fc47b505d857205b282dc56520af121c6604fd1882a402a79cc4dd03960f5a5bac16d02d203a40bc495d92ba2dd279bc0b51aee002a779c4970cf5311e24884ca93df3f444f74c45988a311c6ca4eed84fe415a775c32708260e1a719c6311df138ae310816c960f3cdc5838eea860b01e41824e199c323ce471982111de5386670c820d042a38aa70cce19041e3bb282cc2c30582269282bc2c10565415615f8a189cb3092c102422f807608ba389c0290e253666010816902da01d45a780e9213a013c0058305860a00ba5fac39f09b60c141ca4bcd979a36640948e58979b048c0978da684ab095410441fd8aaa07f25a7c02d0052402c4eb80b5152b143c00549e39d1a2f3424b8bf48eab17743aa495d969e0afc578494d9eaa3dcc3188f768d0b0c3c3428754928f17444f187468efb1df454a4945928a253415f895c926b251c87189349a07340c76e4f1b81e616fa688c5c11a21340e82a8f1499433c6c0f58dc0928f0b0c1648946960717446504a9596060b2454a4af39a062bca82ac1e51b712ebe7cc802f02060ea25d1cf5505ba3d22579cba309422eba544c04f02192a1e57982c915111df616182c1150d185630a877c81d703ac07685be9f6b17447da4cdf99be3c523d9c7b30fb52f862f687db17c1337e0f58db8950717042268a829903337c640470da0aa1c32726c1c91c9941562268bcaa0a30fbc1be4fc588b64142386c45517410f161e2870d072e3f12829c539123d413e22d904ea0a311545d4504f88aa2eaa315c5e308220e2424084a11fc618ac239504b8652100c35c8413099e187c1e18fc509913cfe0e48f3e8abb07cc1c0855c8ab313542ac446d87da11b27f1c4a11fc5347e2078d1ea08704647614fff976612045be4fe388223f8a48ac1c9122920e631c846510713f3e50181c914e93ed62ed85dd157531562f2863908ca315257fc63908ca2bfa664c5c11f46332456e4faf84fa3ebc7d14cc18b8233027d7c449075203e47e44f179e2e13c2270c4df09c111c62eb847099330c4c7da470386460e1a222c5db02321ca4381844488673f3c2194c5d89aa158c64c4939927213c2399cc5d0e6535ee18983928f5f158c3d74c998a7235ea317c27d0bba18ba37bc6f71ffd27fe2b5856313fd193e32783f89273152464c44e58a7224e2238c5c304fa11ac23884e50eae0a2c27685ea8e87175c3a14fa9826e3eba3d7c5eb1f521eba23ac4750d4d1bfe14686ff088940e65f9847f176d11b603c846c9a13342460d4d2784fa349a491c1c9124540de2498be89247248c4d14f839f06159c2b189f4a06b13542ad503188fa2fe23e7c1c70f9d404624290108f9f0c3c3e787ae93cb182c30489e4a05f0724815cc5d0f5d154e2a985588dbb1b7406f50299a3a13d254bc0ff152d40960b38169008e043266cc0ff19b11e4613e879096231034588502381e6047a7c8c62b1f2140861f58d76a03f0f846bb44758e0a11d27f7c0171fdd3f9620884931fc91e4607f8a970f21406656389e704fa406280ec321074d40667db8976a023) (ReplayFast.packedGroup 6 0x37dc1298de9049a37ac12d8dff00aa08f445f85010b0202dc05986311bf612c4262849c8a0b094c6f4806f049a37ac12d8dff00aa08f405b80b3019e0f4c33c85050b0218c42598dfa84d30834134454f8252378229ec11d01e23c6a29dc0d70a1b04a46c044ff86be12760958df88933016406b80b885fb05d41208600848b01bc1229068828f069c6f281b3028d0b166f48de51bd608c410682c4836706cc0d78de90376035c6f58231041a0d841aa8dfd073a30fc162c1e7123109b61b98df884d7033c1ff41818a9e3792077c0ef1bc5019612180cf079e015c2ff806504da079c6f38de5202a37bc0ba818110420bd400382fb0e8a0bf46fa84bf07461a820c0c5ff00ca09b40f38de51bce40546f78175019e090c135820b079e015c831906900de1a6a032c06503ce379c6f2901505ba37ba032c5ff0a16090c06783cf00ae31e463e826900ca0d0436c906309fe1404375853b0a7a1bc42c0857f0ce60ffc2438ddb0ed21dec286876b20d20b1424e900080cb090c06785ff04d2142c1e78057000e01941a186d920c613fc28086eb20d214f42c0857f0ce60ffc162849d090e198a032c0070486033c2ff82690a160f3c02b8c7900ca1bac3a090690ce60ffc2c0857f090e12642ed82c50cb9019617b8df10006090c06785ff04d2082c285864b0c06019429d8d811bce138c02281811bca083434dc42d1bd117fe2858243019e0f3c34f869b0d4a418c2ff850310420d0c2c0867307fe0bd417d8497074637d4350d0091bf5039607282dd02ea1a82406c92f101925765478b43057e2b924aacadd16ce0afc59e4927924e2a341648afa924f0b0c1608a7e91bb2a3c16182c11501224e44989a7136a0b244e44893a0b226cc15f89c08efb1df44ae48759f362b72438c8710422083470348719c02083c74d486990d221d407f887090d303ec07e899890c7218c74583af1bed218e1d883a51be921761e7885c9093014419d410f808e043a417c3a507f615541c8c6e9166a0e42416c04f021d0fee1d283fa90470fc406f48119e5a3b740f48db88fff237407f88928ffb38946c281eb1c3d1fee07f80fd11311fce3f9819b0326218a3f9c955032221a2011ce75004636423e2cda50f8a361c6d547e7955e2c5c15f8b548fc3249c48989568f8b36940f381e91b6d1f0615c810a8f6304046ab8fc88f430d3c1d3479989ce3eb23c7c5d515051e2e0dd8c948f13121c3048cc08f0b122c6a64775881a11342104587820242b2009c0130f8901d62b780748aa73e6c7f58f9481570cb43ba87d680eb0ccc1e340138026154c2c3807300ea03e40b280aa8b0f004c2c385a70ec63e6c3f04587968e1fea2a9c455105902ae07d8798804f117c3b2401b871215942a984728027215400d80ab004e004c06f40a980e601dc30f86210471008e0f58e6c802714c400987831631004e2f280230026161c21784630c4202a45458107075216ec3d045878b0e01cc011801300ea04340b288d90f0a1ec43ff87fd152e1f9a3c2c07300ea004c011810d02ca1e143c481950fe6204454b88228f131e3c3c58a970f111e16039807502ca1f040ca87848f432c1467640a9815602a42c44587803602ac013885518aa037a053c5731f65027e2f18119136d006e42488550036161c14e401b8036029c055809f01522c042c385310152027c13c882f0f41161e29887831632161a6c3c1eb03d23b6a6c1cd871b5e360c1068d889b5f083c1088dae987f37942768df09093212404f80131f79212661f884921993716164865c909302a4055858b015200940ee8dc50a16212261fcc3f10a936b68318340987f14c42f280ab01522c1461f4d879b0e36b410a8dc6a19b02a401286551b750cde2b783368d5b1ab414750cb88c61de2864c56f074d206e199881b0ea5431e3048565091e12923e7c5630f9d397e72f8b3e9e3b14e478e50c596920ca42098d4099c315c419c8ce081a7034c04950c389ba072c3a9499d8ae20ccc0478c7720ee0ee46a0836d20bd25e62b48c7291a7175c469830e925724ac53181c31339245e48b897913d1412682489708b3f167c14550a58ad6429285ec6d30d991c461bd837d217a0efc38850c18592195a470c8e101fe225a42bc857182542fe29c8bdaa17b0354068837ca04f033c81350bb838e1eca859c5e10a2542b62468fc8a15717347d950a5839231ca850c0470131207e7f3881e9e3b071c6394ee98ae20f5a6e1c3330715196e16485d70a6e421432d87da9b4b370c77481e51e39014e0298da49e3f091c11f8f1e9b4b015402b8da4833b12fc0ce50678c4e05a279fc5d10ad63cfa7eec5d509263f724dcc03f20cd26560248770922326e44ca81c71221427e027838a85630b2414182b09cb710443c94e1187e6427a5b5c56f074124be0ae892e95fb05740aa8e0c951f2dac57e82c9151d095e12b82089b633cb476e81e71e2933be2e2848d0949313e31c8461077529ae5ac8cef17d126b66f381571cb524be0aa8e108a6714cc627898c9243260c49781c91241264e0e081c314d514ce6d885331301261e4c38a11038226b24c3c1c70386264a299c533130d36c629b8539183d313e6138535185d2c0658080b88d43067425c86a09893312409a8c4e8f6f36c409a87b69b6336c40958d9ca13303ac0835097857205a2101c1b50405))))) (q (q (q (ReplayFast.packedGroup 6 0x464333467186fe1ac41be46698a862c62333c2c90506314a331c28315ed03ce07380f3075109ce31e82b904e60b1232ec5732155194624587668c97170466e411786262c2208ac117022a1932301c5cb18d1180622a90428bff30bc2bb8c328b3f135c2bb851282eb05dc0ba87768b2f07040e18a688b27116c5d6458180de41fa281c50310e238122bfc119053515d66b687948ad73ab40948db88a9f03ec45245498b8a1d2229ec5d70a77170469f44a3838e128a278c60d05061d32251c5c7094612bc2a485a709e1148e2b581c90e3e1aa4278c59f09e1148607f89d08a3b06c4144451788be0432286c0fb01fe22e2284c51719bd14161958b6a80cb0f64032450380f621c474c82151d71140603d820f160d13fe3ff80fd01f6291a264c0b5115513161d384db1a811276074814a8933011c6aa441f808e024a1ffc9e318390fee22b872e83a700a400a81d287e71cfc1ce43ed8e3e1aa45a084f087cf0f9c1f68ee7097e3b8a1f6c1e91b8212fc6de43e79e6212fc79a43d5862e32aa1e6c5971f550ef62c9858f091a1d221c8c02b0032041a1c7c38f01fa03fc44a438f91be03ec52443498692235c07d8a42869303f407f888c81df03bc71a8e1b041a38b21a1c90b01f629d21a0c40307910c2e5f98fe118110c160c3900a85f72cb417d8e550266368217dc12d024e3652162c63d05720bb2136c27d20d909ae2b8839484d316c43a8425395a22f5460d85cf08aa1d1c3ab86fd1fc62fca122c2c90506046422a8946847b07dc15841fd8a7225c20d9c40d062e122c20f418184fa30f43ac8f9e828b06342584143877a3e4a062ce9502ae3822061c2b905dd000e1e880c3075611bc0a286830d020314334838f00060202077c0ef1e76084477a40ef842a083c77740bd819a1b5a032c2f90285007e58e8a150471001e003853b1b01001e0778509000e007c0d98dea803f001c0328dff04da37f40098059017a007c6fb83e70172096c6f3401f800e03bc28484ff1be601946ff826d1bfa004c02c80bd079e379c12d80b907da0f346fa86eb05f636b2003c26d1bfa028c06b8deb1bce001c0f38180800f03bc0328dff1bce148428e80bd18fe31ec003853d1bc1001e6f380d71bd603646fb84ff1be60f3c05d80ef0a12015c02c825302e607f413586eb0dde1b9c831865106820f541a18667000e0bec6f88def0c0237d4022801f060907f606c8df7014a02f425a84bf096237ea077c0ef1bcd06ce27f8df300ca37fc1368dfd0026016405e823f04a212646fb80b91bea03341e783f305f637ec1a084bf20c61bac1fc883b028f01147de40ef80ca337c6ff406584da37f4009805904a60194284850b1bce37cc18d8de906b637dc06683d301de379402181a7005e0bd418183071be220bc6fa40ef84da37f4032850b1be6379c28480ef014606cc0ee40ef84da37f403285090a1637cc1ad8df707a603346f3831b1bd2091c00980bd06aa0d7c6f88df909820ffc1c886ef07d219446258deb03ce09a2032cde700ca0c6c6f4826d1bfa32cc5df8deb046237940f3820d123501960a38df307ba09b40328df706ca37c417b834120c6015c2ba8253017a14a4077811d1bc2285458e901502e637ac6f48def01960912077c57504da051c29480651bee0d947fb8b1d04da37f40328df706ca30fc6f281471be60f746f882f706821b5483980d9002602f46f482c50342312c12683e11bea09dc10581fc80cb03bc6fc81471be609b46fe80651bd603341b48df107aa12748318dfb0dd6131418540ef8692211c0a38df304da37f406683dd00ae004c42e86eb0a06418c1a0834305f610e421e8df51bf6378407783eb047a19e21a4c1471be609b46fe80651bd6035c06683dd0aea004c05e852918960d246f883691bf22174375906306820d0c17d84390a0237d21a4c1471be615d413685291bfa004c05e80651bd6035c62580cd07aa12748318dfb0dd60fac185c3fb1be9051e0a38349028e0f8c6fb83ef1bf612fc60a835f0991051e1368dfd0026016412981470a0a37ac0f38de71bca010c0d3802f06060c2c75d450584da37f400980bd0a09051e1368dfd002602f46f381471bd6035c62541479bce051c3d18def02ea0b741ad8df707a637dc3cf879d204d09b62918de1025609b224cc3ed04a21262077c0bd02e203ba1eac3cf0d310f361e783f31bf612fc135423f81b608fa129c02b0a1a37cc12983cb07a9094e6f383cd0a9e09346f580cb0a46378412c8def02fe094a1eac3d50a1e37d22a7c02903bd13fe29184ff1bc114ee291854e8a1b148c6f084ff0a19148e05e8642879b00a432a439187a60fdc6fa8863079a155417c8390893b37cc29185090a1637f46f38373117a37e46f2849d0ce1148e6f982f7079e0d0483186eb0ce1131603c80bd07d61314282c0d71896379a262cd810252422c6f043cd819a0fdc6fa8863079a0fe211fc251215107f612381fc847b02f411e8243093237aa05ec0bd1bcd06d60da8208817b02f405984c4835f146c0ee40bd8166195405080171f7a14346f0401f835e37a40168025003e091c6ff823f017a37ec2218df30a46208a11fc23f0a7637aa280c3eb1bf5131684a8654893b00f417b83cf00ae1bac83187c90d820d046f084390a1237ec18d818b1bd201bc0d0800f01ba0472129c5090a0a) (q (ReplayFast.packedGroup 6 0x3f622a9c1f70aa51e1613e85d70c1231043f5890301f21fc45c9886b0f0928be2eb827d01fe116c3f547558f7e048c3aa4a2b945e121c5154dc78576180a5bbc0e920cd0c9619290c88e973f545bb853717ba2eec3a5890494a325bc29b8bba90bf217c5284dc5917a29c26e1c049009a05b25d3c9510a6e2e9a6e0cdbd0a6e205a6decc2d0aca2e526dbc33321912dae0dd8da0960314c42b78b2d16d6040c5804daf8c7a3ec26d6ca3d14e20e2452f4dab899e101c33e495989162e2a4a9c0ed151125464b7844d12e5253e4ac894f12a21e3c4a94da592f625bc36a886c9b430e742dd838a96ef36845bb48718ae221c25bbcb7712dd36866cc85371776121460a4d9992f612144b74d959f2e247a6c4cc2d0ace27ea5bbc97b125a2ddc4364d85814602dc20446b7986a15945ce42e185c21ada19cc01506723614580c53120be172c00983a70b7616d42d78b009b0f02943384d85802614c41d083d706721cfa6c1cdd1025e3a123c7c6090f1d360622a845b17492c9659289b906fd2e9e22d8455174d35c618f8bae9ac7121c7324bb5892e1c5a4b4c48f16f12596197837f00820e4a0fec1fd12ca14e45da496592ca11444b441fd9ac6113422b81fc9adb08041bc4d579d8204a46e74d558466293411b4d4fa13e0ea269fc48b1ae12c0635283868b272c042c94d21891a35c21dec0fd0779347622e845517a9342e128852888eb104424184748e9712343a54cf988261aea67ac6070c123092676c2bb19d7023c0b44c538232314a637c49518dd337608c84a10cad336e31e80c299ab040464742738f5a09cc3a24cc19d9a04a46eb4cab8b9a3ec264ec1191d8d1b5e13f86d69907320c64e83ab074a38ea64ecf5d076238f2641ce3f1ed60ebc7af4c7f9d7a3a740f28da098fb1dc42674c7b854630fa63cc7bf18db03e43f84c6b862631a669687428dff178c37f4c6588fa3f720a0c2bb028105260a48232989742dc0b340eb830a059a008c01101d52a360088a8c8d4b00443524871802221c2270c01109c109ce008827287e700441f9491d8022247211fc011047d1cfe008873e90a300444284baf80222eba19bc011066d0c8600883208173004405c402f802200ba605c0111f31193666a8cb887ab15cc69e43238ca2336a0d9c1c709a609f43a78d0a828315cc0478238827f04fc0a0864c821f0f5468e81b281630044039810f005e3e64056c3230715008606d8c4a8023302c01080110e8a02c405684b2981731ac605431985ee0c62627c27d01f2323a626c40d0a9130fe31e82b905e5302e60580209847172c2b88b5a98170a8c626845f18d92eb61b68dd88dff046413e86fe96cf04d45aac12b1b3d04b66c18e19025a140a5a0cc4f08c216c41d44011853a004253fc5712155246e13e8d648e43182c838465994fe3b3a086c27d1235016e15d808f0ae608ea02cc44d0cb212345a0401d8ad2134c390401180b6016400e8011021a313422f8020821b04346224b438bca0d325a0c44d18c92cf60f28dbe966b29fc766493f8ba6175c49f48e78942125409e88e6941f0a0c13f8a0e965b15bc1998c9c8edb0cac86446ef8dde0a342cd85a10ed929862a2832d08c629841dd4a5d8a8a3ff42a283bb0b5e0e723a8c5b108c61d42075c5cd01d610ac3524a5b89ba069c1eb492b922e24aa480c8f311ce1284480493194b624c452e4b19800a2a5258bc20d1c292c1603580711c252c062268bc295f728141328b7295cb0e2467c4add84ca280a547c06f00d601c47144a5194a2237a546cf99070d2a0e17b80c4950323fc7f0890c94ff29fc221843b1ef929fe7bf843d1f01031602b83dd20c9000e74a8ebf1c123b1406281710005294642f848f16f92326483856511a120b6464882d0729293602481d49497121c7134a4783222dc2521cc0f17b627fe24b8c289393342460b472f8e5e23442448b8e9263299c2508a509247248c49881c3038e268a1e9c3d319e926de377828c8bff17fc61c49b5887210ec76549a7830e0fac805802b0a1d266604785731a8125c64ff89f70ace308a4aac1c718e214d47894947882a041a497cdc30b761d4a493c3710791246e2eb8c8e9233354c5a348e38a82320a470cbbd0aca2df2465c4d7216522fe46080fb146522f62b28a3c8ff71fec47180fb149922e65a28565161922de5868569167122ae3858c8e90e33ce480e47a186b21e8223ac13d08ea2d1a431c8e101fa03ec525485da0aa28a2397c487091e23fa060c27f0e5d020e060808290770dbc1e4482f962a22dc0808a26904730d42b18c2890432b642b18ae68fff023408347d1920629a45dc88cb184d1f26493895488630b2421847c79f6a178c578479f93c6302a328c5690ca1167e2ec859e8f3b176c69047778902396a3b3c53921751d2622f904a8c5f181c317473b891a1cea3a2c63d09951b061e786c08ccb01cc332474188721f4202ec05d0f8d1cd631c8cea8e63171439a472f8ac640aa2cac5c70b291bc62e087308ddf17146a746eb8c36366236cc5db1fc51b5e2b3902e8c5f171c31746d5891a2dda352c04d1ff11a86267861f078519d60608674898f118431c84c689c3041408184e08d3f15bc201832b07851a6e12c81e08d33130c23983f707020f0a341c2bf0cc51a062f090848cf3077445e84dd07ad19ce24b8dc48ccf) (ReplayFast.packedGroup 6 0x45c10b8b79145e1fba13dc22704f5045e38581171a32413c7f887570d6614145568bab1492046413e829a8a0b141451785379a7e2a82282ca7114ae22f43c78a3c822f294408b8a2f1fa913ae4b185391725139685f897288e3120c563437588be158443d8403065214141ba40f381e6047a134c45b1559085e5dc853912dd07f65928c0e80b3085c7ea821703fa01642f485310fde136423885cb08be009c806826912ca4262238c2170bd21fbc68c84e514e2292468c88bd0c121cc210bc2170a6211c40fe80591bce117c19483751fa61a8210bc1fd08e2117c02c85e90a6213ac29980ab004e0cb410b83910d760dd2275c1fd0e1614c4238845f00b22594391853716f213ac43d87ff1f0514de22f85cd004e13648068269213114167e983c289d7153c732447188e2294429b811702022e9c645447188e2346442f850509d6237c0c088ee89d711c468c850509d62ef44708609071e2292275c4710bd20a8c282827d02160e3c7298ca70d5e155c3ba84ea8a0b2ab469088a689d7161c68c8c9688e311c45bc827d0c2618445da853910da12344b7447196f213ac29c898912de182426a847112e513ae5dc89030202394c35785570eea2f6a238c44d081a11c21dacad9177206045ed41fd80b2170427583b50a0a1b540fe8a710c1222f456b8a171fb63e6a0fec05909d60ed428281fd0dab0cb42988d190ade3f7c52583c883fb13ac1da8505065a07f46e085310daa1c8c1db46d5822e07f627583b50a0a0f045cb832d0a623fdc0dd81fd0b29141627583b50daa141453284eb14e222f450b85d71ab22922282c4eb076a1b5428246b795a2115c55645059f3a1d2c27583b50b821c2c2828c751fe206ec3ac88e30ac221ac2524505955a229c5508ae7157204042b28609189913ae6f8870b1bde1adc532826d11fd0ed62f487ef1bea37cc2758b791f461bc430485a706731f2c48341fd865a1c8c1db8de280b307f41da832b0a62432426e85050ade016419c81fd076a100c36a43b59bce0ed2272c4e51112122c44344e5891a123c51b43b78b821e621dac1fd076e1c8c02c8b9707ee1704272899f147a22546d683b489cb1c8c196853109ca1c8c19685c10a62117c0138da101f21e2a272c5c109ca1e662578fa304fa169c2248b6b05150ede02c8723172e170425383b70f322924398c73114ad1e665cb85c10e4612bc2d38fa30f32237c22688ee8f33394c4ea8fa512a10ede2ab8a17155a229c0808775157107f62f481fd109a07f402c898b1f060fdc2018329076e1adc6f98df11bde29946b48def13d91ade6f78ad0876f1c2c2e084e5076e29dc5328a571fb63bca1dbc5c1095e169c1db827d061e34b43cc44e58b822b445778ab91bc63bca1dbc7d1199107f64c580591f060fdc1db840303f90ede42f85c1076e13944cf8a3d14d21adc52444e58b8212bc2d384a70aae09f41878bb5039213b443e87b113a90ede56c85c11362139445383b715411ade1db889480b32a7c46285310ae202ac201870b1bce016229bc86d0a6e241208bc7e71285016635b884114ae292444a8fd5022e0162420c7231b4a237c477890d10da210429b8313161224126d2c5c11cca129c2578ba70aae169c58488e3062606ec3d8830f15591ade3098dc111c21adc58483131082325a5dacbb90b0e240a54fc8c5153e100c2f4884d8fde1c2c4c5887b16f221345c98903176a123c2a7484d84fa170429c898910da258c26a848f10992ed65c98cc91763123c4814b7995b214e44a14b2d88aa295a2a7c4550a9e23ba426c84d1f5d2bf622a8ab8953f23142018afc918b2ed42b885310e16231419683c107423f540dd8d1d1fe21d643548a9f197a2cb254fc70b0e46370468e8b78918b2ed436a8bb50a6236148578bb11faa23147ce8a9f0a6e369254fca6f1b7a2a7a5dacbb51beb1f4429c897b08a225ca6f1cad1185b114455c4bb587ee1c2c6f9898b185a299452b8a771bde2ed2616c53909d6378c6f7897a953f30b454f8ae09be7303c0c989029be337c447f848317e537c6228848911dd37be23e8deb891223e26b6c45d182d1f4622e8c0e8dab34643a541fd91b207f43e8886b1cca175c2728a1715a21b544534a878baa175c55a486b8c122b9c5de886b14e11f9e29b8ae085832c543f382c1150d325e5c2856517c52c9629c897a95fb217c5928afc97633ce426c85710caa1e8429447ff865215cc35c8779082610543ff8d40971309f45424b798e5e3992592c455170a295c69f8baa95fb1c2c43d898b1cc91f462f48cbb0fa213ae275856318ea2b9a554ce5315a1292e68b8d6c943b0ca41e4495d820e00bc18f8a8c91bb23744ae4a0b94e228b450e899b192e282a4d6cafd135925a65c48b7909022ec2466c8cd12d11e4e207879292d325a446d43398672073a4afcacd08ae2aa244ec89d0912123c54d48659496257c2448864919b123424588cc876f0c5c1db4aeb88aa2c6a44ec89d090e228a553c6070c122baa4dbc27d02020c5c4db4097812e2c924c5c6070c12262c67a44e589ca2a9a580c333160135be24681011add37a62b990049bcf379c468848111f1379e24784831715379682b8ab89bc71c2c7324de194e2267c513823d14ed376e60b8b6115a227b42a98b329baf042c003486b8bae3e8c74386090202241a3f5c6a70d66))) (q (q (ReplayFast.packedGroup 6 0x60457383b5030201642eb85eb0eb21aa419c8a70876b0ed402c85d70bd61d64354818114e2349c1de88bf1f4a25b21dec0590bae17ac3ac86a9030229c418781bb077a1efc07c881b076a1d6c2e08b9708323e944fe43bd876a01642eb85eb0eb21aa40c08a710f1625fc7d289f2876b060453880590bae17ac3ac86a90302349c5de80590bae17ac3ac86a9077a01642eb85eb0eb21aa41da87570d6606042338ff306ea0b0c612446780b2175c2f587590d5231e40c0887b0eb6170420cc9610e4225d21dac18116d90dd60e3830e83030dd40c08a93142e01644a189b103e317c43af868f04ca07040f8812f19f90dd61da837503020644453437583020dd42f78a1686eb0dd40c084190aca119a20cc37503021064233c99d1541106602c85f10eb606042e08721158d0dd602c81811286285c1ba8ad8876b0604549437589aa158c0e38938842f06443ff41fd84ca277a0c0c18103fa01642eb85eb0eae1bf435987590d52085c53b8a570db2297a10bcd270c6906060c081fd88ce10641ba85e9054a07f402c85d70bd61d5c7d087590d520ed410b8275133e099422f8f48842f0f0410b4467883207f402c85d70bd61d6435483b512590ef618787bf037603e41de441986ea07f420c819b14c9106602c85d70bd61d64354830f0f7e06ec07c83bd0336376a1dec32d20f10dd60fe837500b2175c2f587590d5228cc1dac7bf01f2009a1bac95b03fa01642eb85eb0eb21aa45198fa5138e0dd444787bf061e0ccc07c81bb20f10dd65198b6103fa01642eb85eb0eb21aa43048fa30f7e0c3c24380f90376206c5a841fd83fa0dd402c85d70bd61d6435489030f9629a20fec3bd00b20dd42eb85eb0eb21aa438f8c870c02158c3048a4903fa22521bac37508320ed21bac375083217a415286d4883301642eb85eb0eb21c7c64385630832070c78e83bd0bd61d6439b899f0f0a29221dec0590bd20a941ba85d70bd61d6438f8b3f0d5218241de84e88833016439f896f083224b21dbc40b0fad0dd602c8375076e37cc3f985631e3a1e221dbc5d70bd61d64354875486eb1b843508375076e3e0c2a98f1d08cd0ede28283b71492333c78e43758d421b8402c85d70bd61d5c35987590d2e1c7c1ba85531042321c62e868312210dd62eb83750336303a1bac0590bd61d6439b85631e3a21ac1ba4785864621ac51e46a18f0a3664350896e8f0b01644c0873f8f0a24b2370c0590bae17ac3ac871f0d5223144258b648ca30414081873e8aa7154c0cd8b2e8c03071c20c87cb10cd119e2eb80590bd61d6432885e908ce1802328c5630ca22902300c5e9054a180442690b70d7e1b82462c8c512ae270c7d28a30918b321c460c9130fc2070c4cb484b80b2175c2f587590e6e1d6c304856310d614ec515884b0f9e253a2f7c70b155a17bc56348bf9a4e274a3aaca33117e1efa31aca490eaa2f0a10bc2170c6a29da447c56516a110662b18f9b0eae18242eb827d083235322a9c553033627a2435c56310d5221e2b28aa090d71ebc26a8e5f03760c4c2ae46518e6e1a5c02c87af09aa397c32881bb062628e42ae8a0a830306045a9484d8c021afc6c1484b8ac618242e087851456127a3c4c1910f11210652987cb11d1208602c878514151ffe460819b11fd09b6136890689d3295c63a831309d231a23f6c5c7218d1f1e2ea87c685fb163c17e47e788a231920cec0cd03390cde19283368f7718f4267442b8856254a192c4db06491ec60368b048e07104c38147998c3618640bdc23b02f608e201fc61b007e01040b6469988fa1a6233cc5c72105045602a81148a03182453c43fb890a0fea1e9c24307a513161268678879b15bc26242fd8c1e0f32136c5d704d9097e12f850082ef032c17e40bd82ee02f2072c0cb01c9006e240801a8e9f171c3a7419d82ee06723c7c60d0f751e2e02c85f10eae1acc852878b138915760a0855d20ed1e2e4d789dd0d0626f23c4c19b111d1e162f887590d521c7c30484d518d62cfa046cd7b167d013e00c808d009e35023bac2570a510cee027833a8833170426a884f083211aa3a5c8d509062e82244c47d091223d23a1c4830a791cc6663853b08ba3f32378d05d01d2425a1dac3b514d11b5656c83bd17b513ae22f84e7854609ca1dec45f01e618021dbcc2117721e1453441fd8b820ef464841178c3e188411940ab88fe256202cc0ab076e01645688ae710421174304870b1cca11f45634059876e02ac02c8d1d022e32ec43d8f8318da322a08bc723022e07f419485d7015634747f887590d520edc73287ed18ea34b43a184e72062303a0fec7230156175c68e8e65076e07f424384ea83fb0edc05581fc876f02ac02c811716020edc5688ae715422ae4304905a876f016408b832d015634745808531076e29c45328a57147a182445e9056876f322c63a80f903760e1c2dd839c86eb29c45328a570f1228f2055c1170a621d2438580ab06ea0edc5738aa10c122bf47328481158d0ede08b845f015603cc2f484e505461802055c5e9022e1d2422f8531065a02ac3eb80f3054615842098723073e0edc5738aa115fa252456343b78c022e145e58a5709020eda282cf9d0d42121428246a18b823e6c517875914e232ec8034181830228ca2a7c84b0ed62112282ca2f14c9085e6668a70830306045ac41178bd2) (ReplayFast.packedGroup 6 0x17ac3ab86b307f615c45fa838d14fe02a419684d184d6194483c43fb8bae17ac3ad887313ca2e5c2e089ed15be273217dc08d001e0a1c136c2fb04da15c4046800f0b960fec13585b51b5e3e721fdc72301560bec224826d0ae20234007828304fa01642e583b711c60fec470853c87f7115c60b8bf31a2230521dbc63d1b5e1eec78b836303f50bee13682830e4601642eb85eb0eb215c413e85c105f60c4c13584d109b21d3402c85d70bd61d7c2a883fb081e0edc5e143fb9812300419c8bfc85f701642eb85eb0eb21bd417d875f0aa20edc6518c010672238c5fe43b780b2175c2f5875f0aa22ef419c88e317750e3600582bd1fe50bee6048ca3178509b6141805904da0bec7ce887285f709b45cb85d700b2279415fc9d507f627b2136c28300b209b47d288730b4e1d8c3ed859284db003c13684490e8a12442eb80590bda1d6438389fd139a27544f380ab0f2509b6046800f05720a0c2eb80590bd621cc3ac86f50e0e27f44e689d504da279a141c283057e3f6c51e85d705060afc53888bd14e218246b18a64857f023400782878bd213aa141c05914e222f430485d7147a2924245853a84db30147d4878684d30b2483541b582022cdc66585ea811b06d402c885f011a2ab450b88a702021c2c13485eb0eb21aa437a884a811b06d442f805904da2ef4470808c84db175c02c826d0bda1d6435488c91ca63712136c26d036a217c02c864b14ed09b60da885f04da0164141426d84da241a141c5d705f509b602c808c836b09b402c82bf065a06d42a08c2d050d06d62eb83b7065a09b422482bf00b217b43ac86a905060e342eb85ed0eb21aa47d28b97036a279429d42838bae016451d8a7114e60a0a1dbc26d08920cb42a082bf00b224fc2f68759125a1fb4354832d00b221941c6c26b0b760e32136c2bf00b209b444e83b715cd09b62eb886104da1824420872f198d218651d8a710c1222f466347ed926e21843f689408a8315047fb48658bae2e5c432853b0acb182c3048974850f170454d886b159e17b42b2828690e7175c6a98fa490d7174c2eb8acc857f016419687d70e16379c2dd872304d60afa433cefd1ba207947a4484d991e323413f8a8490971efc1468d1515592106443856504fa41b4468455394e229245328a170c12154a143c75b0e421d6430490c7050e1292306c60d116120ee0c380b89043267c43e87cb1361116e5d687448647116c19147f390223f5c6d847b588aa2fa23c2c7851319152e2a589888f3f0da43cf47a38ade339a244c48913dd1e7e313820110751e2e10080c9046d1e2662f8dba8f0b2b745b8477582322ab213dccb301850126024827a8dab1b5466346e18dc2260236ac6d50a751d565ca8569183d1cfe39f88d50822235a150c31505411d0e22e8aea8e7f103c20688e48e371bcc359829a803b0c5c00e46e58ad22a82370c56912c51b6636c8abb0bbe2b8a36cc5e10bc62f7a244c45d08aa276214cc489053118d68288670893305145d1441f883e126405286348cff303c2b48b8e8b23164433f4127824e0f0a238c471114d1b562e985d712bd126e808903887bf0f7c24d8b028da32c743ba46a1826a04ac6d1469588fe123447242d7816e0b5a347cbc31a0e2ef2341c683184d18ce30386328d0715a45cd467f8b86352a27ac4f50f2a0c5c5ca463581be0dda300c5ff1ef517be2ff8b308b3b37540948ec6872f0e5c18843ff93c60ffc3cf849317d5156622a845d1701154e2eb83fa82e705c40b98249216e0a522a5c5631301091659c8c2915b209145ed45058c762d0a277cf230a163cba21fc43f0f460bba274cf19167a3b92235c25d214d119e1f284ca86173e3c7a085551f0d0bce179830a87b30464569430b97aa306c250830a85e73f8481b830a849f0bcc176903d049e1b92055c0ab1ffd092e5bf8483118d035640d8075066615bc7758d4100922a348618091014a03542878fde836b06d4247848110f106d643984831395050602d8141049606d217cc71b206a0be41ec86d088333bb40aa8b46877b2abc24688a8876f18244438cc6876b167421142d385a6152c158433989ae15dc85942fb84fa335215fcb970a750a863b585590e36091c34a429997da120c47e4287890e23ca142c567133d0a0e45e853a830322542418a5e824f345c1bb40e18c1213542778c9908d5003e0c0800f01c2115455b40e18302116c22a800f0bae112402c85e9175203cc2f687590d5211241508a710f7e03e4093839305f60dac763400f8302003c57e408d8bae182429d400f801e413c0c0400f8302115422e800f011a01640708b1b0bae17b43ac86a905090236007818108ba115402c8b570bae009c07c85ed0eb21aa43df8a2c801f01640c08449011a115414181530bd20a84007408d830201640464285804e03e43df8a568507175c2f687590d5218244208563109e0c4c1c980f90f7e222c3a18a4e81c3175c2f687570d660a0c15f812b0531003e3a485d700b20ed40078a5305060ce2007c87b0bae01642f687590e0e03cc1da8a5314721ed43dc84d50672213c7d585a1050e0a14189803d062a1f5c0078413149e19fc1cf83891f4e038475f43b58bae09f419c8bda811b117422a85d70bda1d64354871f08923f6c5e887bf01f2023219cc5ed0eb218242e084d5109e1d3418983b68303)) (q (ReplayFast.packedGroup 6 0x151c29981fa88d7260413289f4872f122423587d6866f3ce401781cd066d0d2e1a58396891315c426e81cb072911ae2dd8ce1181510c619984d0880b0cb43eb41d783ae2a446f643df969e40921dcc5c50b8e292219ac97d032621ba191c265133d0c6618c903b123d0c660e181c912590bf626188bb11850be61c88702803b170c245801c85db02b45d78335020a0e4a174c4c11e110afe27188c0856734045384277a17a0c62129cd7110a107de35c89470ef106fe35486970565056e02d800e82831014801405b80b2016a075c87705d9016e0df82bf0652031c15f81bf01d617a463b87f120ee0ee41b78429011e425c85b81030f5a17341b3835703f619740a085e70b3a0ba4593805b03521b420a0c1411f8e1a94144830c81d717a4075864d018d03ae07582bf018e0ae42f485ab0eb21d5c38f8fa102b607dc59f83130ce60a8c887806683ef29c429189eb137a27744d7843105f9056e0df85ab0eb21cdc354871f09c63e0c391870b057e105c1d180f9091218ac6438b3f007a094c0ad83df0e621efc23e89a3145207dc17c42538eb21aa42a0908c81d7031c15c81bf057e094c07583290ce5094e2f4870b091217ac3ac871f01f218ac59f8313018e0afc15c87ad06461ebc0dd827704a61c2c2718f830e461cc423e884d14bd09de2708105020611ac0ec90170cc21734293825905b206140b482770a3a10a41518201189109de12c82770009147628e85be8a4f149c29786630b7a302a331c35d07150c8e06382b9057a1c2c24485eb0cc60afc2718f8316be0c4c19180f901d619ca191c70b09120c8c2f546738ce6059a244c5e90e8635b424486d71fb50c8e3ab86b30eb21aa48468523142e0c8c52b46638eae1acc3ac86e1142629543318a228dc31a5c3548523056626ea339cfd1070d18ae5388523123226f22d5c7db0be217b42eb85aa857f031c0df82bf011e15cc3f8909701d2154e6978a891a810d9e1b3836d18ed0afe31584e31f061c8c3858553214a0afa328c0d9200516962d685a48c57031c0df8651011e425c315818717c91946063863d057217a4127464d8c7a0ae4127c2a3049d18ae2018dd8837f03140dd862b018a06ec0df8cc51f561354538460d805a33ca159cb471f520aca1efc3df14cd17461168b7482b7056c50c45ab95aa114455e40c7801e01640634593880641ea063c0c714ee2bbc46981c7131d11c6305860c85fb4294500415ba14a26ca063c0c70ba2193442783130b261f6c17e85630eb21a5c35486070c9633bc0ad8539056e18f42d5838b070e112407c8471191606020adcb1514922ab4324815b168d031e3268563018e2252326ca710fb61d643548ae706ea26222c9c5930fb61d6435488208b27174479f8a7118ba24b22a0c7db0eb21a5c79f8de1142d14e629c847d090623fa29ccdeb17e50bf62a0853905fa258a2a0c5930a8206ec315c8d30a8206ec3728c728b270bf451e459185b6003a17ec05905f915ee13f8b8885fb15ec24785690a8206ec17e457b80b222542a081bb12f1006e250801a88470c5c2114541818a003a223c48f0ad226da1f6ca6311fa1f2c56543dfa14a27c2191c663144d0c5622f863d031a133c20084b2840f03fc32640ad882602b2071c75114c101167de803f0402010c00b8799008216dc0228387193e21a41038cf119ee006430c8d41073e33ec64283af01c6335c0ac88cf03ee22b2143c6170952133c201901f00161004848413f80da04fa139c5db0ce502c602380b08367171c0d94269a13a05b20dfc56914790666852891e82eb09f413f89328037104400d40c580b206640ba80c5037e3c744c741bf8ad22e720ccc175011a30a20bac0c5011a06fc18a817504e606644b14175818a06fc0ba8b330ece25ea0dfc08d172606fc24381750fb61d5c04682690c9506fe0ba808d181d05d60ba82870fb61d6438f80c5011a21ec19181bf12c6071c64383ed01fe2dea0dfc0c50646023443d87db0eb61d6430381bf0b823c7439089668647023443d85d10c0e25a429d41bf891606fa18ac56903321b820bac0c5011a21ec0ba83151e3a258a063c5d110da031c48343159e3a192c247886c82eb2e4c5d88174837f15a46d441998ece2c320bac5d10c0e21ec29d41158e32419a062ca77011a17a43f78541064629c451e87db0eb21c7c59f8c87007a1cdc3b587610b1a1d5c37e8fa10ba20c54532892d090e06fc22e8a5707be1e7424b85770af605d40cc8115018a111a191c5410fb61d64383863d147a0c8c538906f14ae12443bb8a5e864717441918a4884d33e8433f88b715b209a45fc4541811a29a217ec2fd0b2214ea29ed05313e914de12e82ee88cf070477843fb88ce133a1dbc5bb0ca20e1a1c6c39506d60f5a17dc00b05c60422135ce6b1cfe07946cd40a997ea002a046c0a90bd20234135800f04da13ac5538aa11bca2b42139c4870c9509b64438ae684d702a45568537142d02a6054826b0bae0164391826d102e14ea136c97b090e258a135c08d04d611240078aab04e509ae04680590b9609b42b8800f16b616d41358ee906ce0eda136c0590bae17ac3ac808d001e09b415c86a90bd21efc07c905d02ce26e485b828385463112136ca5f147a29dc538862b14ad02a602c828304da02a422485d7189e1d92054c2fb011a09b414185d700b2) (ReplayFast.packedGroup 6 0xc2093c40307920804093415d8cc20bba060c8e9111622bc06088ec82af233444888e911662a5c46d4155844a0014301414d9c663bfa09ec4ef1e5904e64c38925121e072449e4121924626144fc81c114d9046e24681b4820f18fc85540fd8d7e408c1c340f58d7e312a077cb11197101d66db833300ea0eda076c8631bad032e07e80fb141101ee02c8a71144e01ec5248a5f081e170407688bd0196225409e8cc50bda1d6438384790a9a13c450b40ed80f6292452f847f0c160336385853a817f0164427407b965a297c03d8a3d0902182c3858dc51cc901ee05f807b019a29da03dcb2d0e16016403d86870bd501ee0c08a5f01aa03e4199856f112a0be46a0807b02be04f451340d18baa01643f3845107ee0e047ef40cd80f2267c02c87db0eb21a5c5388a27047a285a065ca71197601e414240bf82b629a205dc9290386266a057c1d1015e27d453482a7017d02be06580bb063202bc4cf88d3136102be05d80cb019a0c640e8827501a228cc19180ae81a302ec06590a4819b066449640cb8176074429e87ef053e2de405f8d6908aa139205fc27508d6119c4c040bb84ea1e140e88721015f0a9c778409d82ea0a32044c089013a377c0f28f10813b07ac0f38db481133d446e581e91ded004e009807300ee242407787a8810b174c3a140839f0a392c1d78f8a810308540f382430ce901a613e87eb0f7d0196360803b076209da02ac3ff006f056c52140318216041c076838a800300040188db9006e3ab4091867d1cdd00de85b80311b72000401b8e6f02623ca436283691e423b547378155209a3cac1b7835f1e4e122406684bf010608047104037806236e40008636806301840978e6f0d7e15aa000c0a100ca05ac79580551e4e12fc1e880bb00d602241fc86e90dce1bb483e84b9006e06740408001007200c405e8edd1b72032478a8261010900de01b8e6f014201a2044c0551e4e0ec40448f20806f0154793816b1e5612fc1e880bb006e05740418f210112193c040408980aa3c9c05283a307562fdc79240659c42034403240838762193c117406982a6055c24e8ed480ab03646dc80a100a901966dc80558ad604bc0d18e6e80a7296c04e40338c761514348402183161b8a006c5e5077500162da8571000a0cac1d3400580f20e8c2b8820b000a2c7400681cb043213ec10f825504ae1be41e490d707023f4c1b8834520c20b1c84782af04ce0c041ee803b02e2020a006c5b90b6a16b42db832b072900162da8ce30c3601e42b8820b000a08e4418811b02860efc1b5800b001a0aac16682a9013605cc15e818900d206840a68139052a155412380550b01001630d857109f60f1c0198005046e1be41e483e106e200840f14005811216d467180bf00f215c42da8ce300660224029800509f60f0c03280af1f7a078a057c1211b2e0c02032c1bd09f60f0c1c080af00ca365c163908f055607fc04d8345055a33fc37040af855e365c682400589f60f0c0de80af000a34143d28065017f3ef40b940af84ba11b2032c4fb07863f4c830805f029e0e8c7de83d305d5014e0de903306e2002c858800503c500ce2b884fb078e01e402f814f074602cc05080b502de00cc0158d41152a143c0de818d0d9e0f0c1b890b1058e0aac157829505fe0b341808b19106a01940658055159212b2019c16f016615c427d83c7039614c42da8ce300f2017c0a7861b07461bd405f81bd01ea014c17790a3202a063405784cd1a3215144ae8b310bfe2364416868f00663fa42f68d090ec210742c682f309860f4c69c40f5816616d42db903306e20c440d781e280a713ec0de80b5014202cc1e3805f029e0f0c1c0830700a612a407a86cf0cb2423c15582af03fe0bfc17582dd15f103d602f84a905a2063a029c0b3074612d426784cd06e6062c1678345055e07fc02982eb01360f3c0bb90de817f13ec30d8079074615c411b86f907922ba41c083710602099c1a282c7211e0aac02b83dd0076091c05f407980f20c9427d90770396073415d87f119d603a407a8367186d0cde68d900a80f301e421887f1057633ac074808f0ae2154a192c32500f301e43774325864a0aec19b87f101d233aa377c32b20ed13ce2e286ee876b17741648c6e851f0a3c6ad86af09e6155c1da443388fa129c2bc84328ba31c9c13e8d5e8b97171c51243958b960e5430c85be87bf32b46e185d107be07522e8c5d103a11d363be815b0f911d0e2f085d915e116ae2d584e88a83150459a46cb802e1b2a390c7211241073e6e181ce8e63041460547218e42264c74989a08e43260c4c989f68e0717947df4657895e35cc29d46458232311c32b46158bba0a5c30a86448dfb0b24629468185921a02235c46b16c910662d385fb08311bd60e681cb005d1b86037824715051b5e0b6816901d234ca15fc2bf0fc228c40e089c28da318ec06142178ffe064c10b8b608d4b27444b58a4488a311446a246a18b8e3252339c45f0ef1198e2018a1c8cbb047c32180150cb302847de45ab8b5619643c4843d1b3d196662f81e518c118ae5e68131026a3632300c9d504ca2d4a2d5c789087a3aaa2cec6a1198115064da86588a5f2d9c2744527926a25120fec97303fa2d62291c0b71645147658e8cb3046113861798c4289bb206c04644d18b0612a41ff860089133c8c1ed8f2a83f7)))) (q (q (q (ReplayFast.packedGroup 6 0x57207bc63b0a8a0eec2d7807707ae189c2b0806314ba0cc42e780e3021618ac7de8f1701ae0bbc15e83b904cd01de03180e30216025c025807714ae23bc5c280fb000e01f44ef40778c7615141dd80e3177e018c0858077071e0a7a03bc571056e16bc32e878b019201dc17788710e3203da04bc63b012e02b62a281cd0775025e03180970ca6074465682b70ae6047c315804319a21e2a04bc09700c202b4096818917b905f6085804103ed04b652a899b1962294a056c0970cba012c03182b70ae608ec3358aff0ef223bc05680c183262992056c0fb051e071c8248ab5174a1e445e340978096025c03180ad204642dc35f8b49135a222c45088eb11d21cfc23881b2815b02b415b863b059a2b146f440ad80c604b457f818b059a0ca405686930a6207bc0c98585018104b60258097025a1afc121412d809614bc04bc31b03be2efc0f08cb30392005c01480a3023e3ef409689de8097018c31d8201012e012c18d81df177e078465980170146024c0be8090812f15141dd87110b5e1db404b85711dd21e846c38d5c80970804031804b0133194c656811f0c55012e1008063009602641668779008e07da166c0630543042c31540998cc2047c32180150056028405a8091152a0f52025c0630c76012c08f82cd002a0adc04c404b8402018c150804b01a614ba150c20100c60a8431542cd823e057400a80d285430e4420f429f9b2204d473840cb8196227c07f8880851f399c0958e4e84f704c46df42618916071c2b48317051d090e2748131048508c65708c1f17761d540e380ff0ba213d2031c0630462150c5ee423180c618ec1dd85e517b902ee05f80bb14a502fe0e380be83df29945598bd30f9e2f420f6c69b04f5018e52b806303da15140c441ed94ae18ec1dd85b10b9e2ae45f481ef046a0b2458f418997d23e0c0c4417f8f8a1a6c36841279a5e1a4c19d8a8916ee0f5a08ac23b022a08c2092c1c7155a2df42f0827d0249018e14f85450a62082c52b82db17d217643038ab91056209c5ed812704fa134c0e3840b03de14b4356868d0d6a1cac03181ed052e0a6c289824102fe15f435141ef81f203fc13041258ad21e5438e87270d66168c2d3829b03de0494694429f94ae0a7c2b0857117d2062655c8bdb17c614d40e381890f290a7e31d83bb0b5a0ae408842858c1a212434942819572114c568427f8716126a13bc5b1186d06f618b90290379099e5f48bd518de2f2a130c3a91755092e282800104331a6c6598066824f25cc0d98bda81c329a461d8ad8819b185c14384ca817f07044ed404d9a3a1ed4224904f009a08640dd80590bd21f6c3ac86a9004e03e41488184809b013422a8bda809b013422a8be2809b158c304804d00b20332026c15b009a09843a480bf09020134224805901c208643b281bb01f2049c46982910b4e1d8c2f685d51531049e22a8a3881c302fc2408b92817f09840268749024e0164385804d049602fc2f687590e3e321c01e83130b8211243ab80e109aa1cdc22a8a4f16fe2064852867905020eb4150424b88aa2f22093c04d00b2049c22a8bc6824f1c2c2f687590d52112410c81bb0eca03e41488455149d0136386848108fe2df40268261089236042b7832b1a32049a026cfc500b2013420d870b109d013605584d5009a184c02c824b175617542f680bf1f561d6418981bb0e6e1572125c05913aa429403d404d818e1124133827704fe23944748481009a092a13fc277091e120c5bf804d178d09de34a874a84cf1124226826709062ecc2418de7009a2fe2133c8df1bce013448142618a72126c22e844900b211545e284810ab202b41948779133203e453289d91666429413f87d1191e3464435425d968e2cca12bc49311f5090e7368d9103ca398211cc26513d908de13e82c30c2908d613e86890f7d08be23286390a8a0a747dc404d86660354497804d0061089602c85ec843f134c1ba81c70a6a1f4a018c03107250866497808c842b15a424384a2839f340c04e41cd8b5e1db204ec94b12e602744bd892d04fe263c37e894280a7142402941cb89be0d2a0e4cbbf0a39070e1968396837b122c21141b588fe1b6a0cecfe90db1061603d8a7482ab017c30d8617169e073c11387d9030a1af40ea81551e6d03862b180e0813f291c485409d931e02744ad819d1285027604e892d0392117c4b7409d813a139c0da409d813a11844b781c9125902764b981b5125a07244b78175168203e44c7892d128609f44a5809d0592027a0bac7450f76422c2e482b906e218ac5628103020a0c140b4831502e906d6496886d12ee120c0de81b5128603e42b281c3114907260e5898d03922bfc4b141cb838601644c7864b08fe25da0e4c48b128609f46b289728387152c0e189891b2a001440441c3984636520dec86d131a24b407d894300b204320dac94310da24b44b9863d0f961abc2ab8b0b12de118407983931e2e18aa0cec19d12e506be62985a108890676161897719ba09f449641998a7e3fda0c6c5c10cad001630b80048317443c32141898a0e0ce20c0cafb131d05de538817703022cfc510418194e216740bb8b3f14220b2453641778e3a3e845328a7714ae0acc3ce41758f7636bc11a8cda82e71434442417187b22f5a0b7cf911fc905ae0dd80f909b9003629f800c82bf0cb4013845f009a) (ReplayFast.packedGroup 6 0x114c62c4051813218ec21383a91a9e014433590410185014604e8099002218ec1dd85e5084e0ea40818d4f063e01440bf80990c76109c6a782b9077616942d785b3002202fc019818901b62a2c20481a5175e08740dc4051813218ec15c83bb0b4a17942d785b300220274338837d016e02947e581b703722ffc3e2401181320ae431d801100a20e2c27e84fb0b4a0eea028c011013218ec2d885b7077613e46554011813218ec2e48cad03a200441c585b7195608b4114863b01320e2c2db82b919560bbc4eb90668023092c53e860d03a2026402582b901ea18ec2e4805103aa06b403f85f506d60d4c0568011045a05b203fc63b0c1a00cc0288c5703aa069c0d4819f013217240e8820b0572054c05f809d077616b42d2822d0452034c3fe807f116a18d203fc583073e035c179830b1e82377478f807e81af0bcc65040d38132014415c81d5034e03d405f869d09560bcc75b812b1e65026631d80d30132010c071865300620ea41b584268133034c06b80f309f60262079c0d301ae18ec1dd84270b5a0ea436586530c8e13f469e40d781a6038c329839281a7034c1c980d30316038c02586bf013a05f406b87b701e6071c07c80bf00661cbc67a8a431e66114c568867f114903ce36580bf0c7610fc0ab82b7001a0b3a06bc0bf0096299449884531da204640c9888081a702fc019824b02fa1cbc04e804b0c76172406b80f30312038c19780d302660a040e680f90d92158439187b7040a299449884531e6508162e381c70d56350a0e6c0d70c7600cc0798189065e034c025817d017e18ac099d0b70d7e26b40998901092e095a099cf331ce604cc13d418998ae32ca079c0d7049605f431d80f3031207342fa8c5700960a042e487e5085618aa0e6c63b0776109c2f281df0d960ea20dbc0fb0bca146c1dd418981e6035c04e804b0f8a0d4c2d540d78c76080432e835506ca051c62b80e30146028406b81e102fa02fc025863b05b20bbc2a082b7040a06dc0c481cd16662b4416481190a0627c20e6c4bd05d106de147892a8317010401841899e663a8c2218f0482fb02fc25440cb8196046475a8eb11d5e380c25b8eb2825b0e3c01140bf817e18ec0c48c55025a18ec0c5815783da1b2c0ef4127867618aa05fc12702fa18ec26584cf080e012c0c48c550066027403082011b561a747de83711682417400b801503be21ec05f883d135a055c0e38894824f18ec2678407024e3c5c34e8a5c824f18ec26582871846038c0c481270e2605d60bc862a824f00cc31d84cf080e132c1438c230a8a05d462a8693036e0eec2d780e3031218ac093810a82eb18ec267840700323ef40c48175063e34bc3154175803218ec26784071f7a05f41bd818b072205d4697418b8c760624315417d8c76133c0c4817d06b60d3c0158019061230dc315417d98aa18ec12180df08021d7207dc1e1016e1f8a05fcb6f09fe03ec5e7403395fe00ca04bc20120b900ce254817d057200cc100816d046a062c35c4033839a012c04b8a6508a605f401981d1057203d404e863b0f6e261c05f826798ae07b20bec09714ca073413386bf02161b2c323892f02fa1edc147c1930b09099e025809714ca114c133865d12623a3c0918ed084cf012c04b8a6508a6099c3bc82a084cf047c3218029016624c432a8f32839b012c04b81cd14ca114c1ea8931095235d20e6c4030c76133a04bcaff012d062684584ca815b0bc414a843d0595025e31d828f012e02b40e840978c76315c1478267012e0b340c48cb300960b3c14f8ee483130a3c1338189012e012c14f81cc859b15bc2a2876e839b027402582cd038221a473e81e71d2215140e642cf8b0a064c48b42cd871e399a15ecb1d196608ca14fc44f08a62eda147c573056e099c0c48097013a012c31d83d50b4a12a400283bb051e0a7c14982a9038e2f3a14fc57304020dac493428f8c1a32b408f828104020dac6a0428185fe0bc421d829484cf06243f8809d012e00cc0258189057203d4133828103a203fc5db84530eea3a8a140c1c1038e1482133c1d1039a399c727843b095239a2121c3ef0d76150c32f4189812e042c0198d2f0b9218ec0c482430f8208d4025809d01f2073435f87b6848718ec2e480a7011e1bac4cc4235821607be10086d6839b07040e3891712221e344e84189821605e43898cad000a029a04bc09d0096038c3bc86b901f216dc1ea81d1012e0ae40c581cd03120a0469486a70d6609f40ecc5e30afd07360e081c713e9062e10087f51fa205a20c4c6bf18b5025e07186b90b6e0f540e887790d7e18ec217809d02fa025c0c489870502316a0c4c04b0d7e1b2c0ef8453009602fe08c8c511b4d025e07181d112561eda03bc49b0326246c5db406383b23964368404b813a012c31d8c5680972f74031809700ee012c04c81bb00c221ec07d8bda80972f7405f80f900ee025c52b804b15322ad42b480f7838e14d42ba404b94ae02fc07c80770c761784025866b03120adc17782bd0469012e03180bf0d96077c025807701ee04b60968b551b7d04b609a8c50817f02fc52b40fb8a6a32ba05fc063009601dc07b80bf01f623ba05fc28f017e0724738812b1ca103de33090b70d7e047c01481df135a22bc44588a111d223c40e382c91dbd01de31d8545077616bc03b8ee907ae189c07b8643221e)) (q (ReplayFast.packedGroup 6 0x23e4060819116b9030606080f3180e031c5fc40f38182301c52f8ac711f2016413e810d02022eca060c01108c61194604810b09360d2425480c101e604a40c1818b021e23ca0c5c49b002211243038497189a32d42b08d3c830700442318465018203cc1a4849b08922ac447287cb0d5e155c68f842082530044231846501823024224809d01e60d2409481830316103437f8abe81830304446418b869203cc6b580cb038226aa0c1cbc503262392094c49b12622bcc5408bcb021f064c087401d8c0e2e2c5fe801d1765039e00c8fd68183004423280c081c313b461340518c4a173402881ef0b920a8c070812880a3173408586250c3a172431180e705460142073c5cd071d038663186250c3a1734311818b025e060c02880e701c104a60948c628317062c66141298c4a1874311812f025201440d18cc2831704a46314189984215dc614417f84fa0a34354817e830f36cc0948ea482ff0b0c35a8af682d70b0c322414d829a3c02086c8d302d604320bec2751de105e66e28435117105de63a89a90b2905d60d9860f043d04b608580110bf204b404e40e5960e039458b8e2e813301342f887590d5217a404c416f857209a484b415d84a214da04cc09900f5055e24d8bb702a72a5c59941518c161b0a0a7cfc90b4215220a3c41303b500160028c22817b06342c7859b2101003600680bc828b0034220413b801a1a8a09acbbf057904ce12c824d00cd02a62b880050151049e16b8144824b151419590c90b5e0e0a08ac4610021040608088aa821f246c55f40f3954a235c03b8ba081cb2c1c12f82111de10386812810a81b720a404e40998af60262065c44b0521030e3d1808c80fb066c5db407187ca20ea037c49b0f1d01b6047905c80bb28fc44b807d134100360068591001a0174035c70b04490176400805d001a016c422405d8eb21aa430287c30fbe01743d38fa501390176006806d00d60c3c3df81bb01f2023403c881b0f2e1cec409400d801a01743cd80c303222012006c0cb1086003406d873c801b214c31c806d00e201bc07080e50abe153c423800d106e118423c881281cb01b4038883308f62092070c70f01b717ec06180da819703840ca80ca81c301743cb40db80da01bc3fc82b51001032e061880080bb214c061805d0195036607f8bb681a705e40b640cb80da01c4421880110b220dc23b84950af21dfc39487de80bb030c036807100de036c15d80d31a46017411180e11dae058473c815101a60aec31c80ca80bb172431c80d3014e017454786392042407c674405d8576034c31c805d01971184065405d8c72132c035807101c21ec415d80d31a46088470b821d1c62082c31c82d51c821ec40c3806b00e212d40a98e2307f6133c072805d03ca03646c540e18576034c2e48639014e408480f84c70195034e038806b00de053c0708c8901a6324a070c14f169e023c07082550412002c05b8d7681c3053c85b807100de32fc692866f134e34aa06dc63900e201ac03780db029e42e46448d252066269c26640db88ca382c06d8aff080e119431c84cb16520384074816101e601041b8836504ee0eea079d02100e201ac72381351b15038623284071652189c0b689b90ee2005431c84cb030e047431540db95fe119431c8d231c16100426580db030e12ca06dc63908ca132c06d816313721dc400a904d0c55036e036806b00de383c2168e0c8187030c42980d788ca0042069cd31066d032e2e48d23014e065c409848b100d030e42188530186032c008807108c6202c0b787cc8197032c03887b902de1eaa065c07100da11e437b8708818720743de80110186118c40740c3890a32e437d85a71a4e1f5205fc25d14c902b656d8c1117f630ac1da8b3a81330a2c0c240978c1a05ea03fc31913e9018e7a382dd1ea501466528ca90c51012e7da87c717d5004631d8c57002100ce0d38a4c8023012c05f8011053e014432e8201006618ec03f867d1f7a051c00b801903be018c12188b5012e032c738409780a201fc33e809680c7012c05f805100220a7c03f8fbd002e077c031407f8146078402580bf00220a7c255806385e63cca028c0510a8a00440318a4914d2018c537804b00c602fc008829f0066014429884d3021e28f2031c04b013a00cc05f801100a214c424d809900fe134c056840d1972018c379860f0e9e1b92056c011013a00cc02885310132049403fc0111772012c04e8033017e0044028853100fe27fc0704099813a00cc00880510a6208c203fca65176e19fc206807f181a2e340e380ff037901fe33f849b0bbe018c5658cb904fa046438d4063893635446b3872480a3004405f8033013a092c31d805100c60a143e282e700fe026443f83e306f604ec544862a813318ec1258033017e00440288063013a0a143e282e700fe0df41bf8303024d014631d80bf00660144031c1b703c236141be4051806602fc04c8063013a01443e24063834a018a04cc63b077616b42b88d3c80ff02fc019863b0c86057405a806390fe19c2028c0110e26047c0ba40118c76315c008809900a20e2c1c9810505722a2c428863b03da16f42db8cab00c60874111811505dd0146028863b04ce0262028c63b18ae092c028836b0a620c4c008809900960ae407a80bf013a18ec1a980ad0b5632ac17184f70f6e05dc0e3859d10ae) (ReplayFast.packedGroup 6 0x2ae02c80ab0eb217b42eb83bc815718447e1890d19de2f0a04dc08f000a046c03c8025009a17a45e1890d18820612047c11b011a06ec002805900f6013438585eb0eb21aa41878aee800b001402c87db0eb21aa404e807b011e0a440e0908c811f023c08d80f9004e0e3a002c11b001e001404681bb011e01643ed87590d52181c0bc808d037601ec6f3818c811f023c027800e811f026c08d8079003a00942b78059013a01ec34f8d1906560d0420183811fa6023c24884a11bb208041bb844916b207c44ef409b823601ec02c808d03761f6c3ac86a9013632f4013409b80f6016408d808d03762e5c05580bc811f01643ed87590e0e03540da868e80e3180416f8b5280cf2aa447f4035806a186415c80670476080401a86190572019c1198b1d03c5019e01a82b900ce09bc01a804f011e080410d82ab040203141548071216a42dc1498123052901c617f81a1003a0924004846f1aee40cc0a1901b073e0d141e582eb01360b1c18082f500ae12fc01e8247027e2cca033c61902f62d3c0b44035806a032430b82b905de08040b7403585720b6c03381ff001600d415c822702aa05a201ac381068a015c10582af048241140388d7720420f2c01a813a80e300940478b271a62034a033d01503c5013e0278079184615c406b806711c602342f780a880cf013c3d681c3184602c4100822700cd013e31e804f04021bc482e8dab0082145a027c04f01ae31ea033ccdb0c7a0ae4157909302ba38448578dd8809f035c027826f00ce16b42da81fb00e203146ec845b06ae42bc29240c5a0420bea038c2870e89019e13782710f5a0ae4033822b02d203143dd80710e89031615c8067045605a400e81370452035c027844908be03146138bc118662b945cd40eb8d8e2bda070c5c70ed1035602c8c8081a315cc03340bf8a2a146401740b9804607ac0f390151b1d02c615d8b7480a301441ef40ad80a20b82053c0511b5d025e0288202810f0144053407580a21b72034c0510d91019e0288b5a80b701440d8405580a22fc201bc0510c5100be02885be804b00942318011053a0094231802f065203f48658105196e05047de8c4880631a844528138805f00942318011065200bc14e8cb6805f00948658b49082a118c36580b12189009600e8025005e00dc02a8d1900b200c40ce84490bd61d6435480d501f202fc068818519161fa453d4055805e00dc0ad8a87004a0a643e8801d0c160ca402a8ff11cca1d642b08128806315bc012832907161de401885bb17dd00de01780251216064c60c402f805e187c2c9402f8ce6198c023845f03ee00963a4832901fa00941c9802f00ea0a8c1b984a909c100be1948025070e12a402a8037057205b4047840b0726112400e8d37005e056c02d87590ec21d6c383858d00ce05442b0869880cf29940348aca805f34dc00e8971015a00bc5998a0f02e22b4c8608c1c805f182c219815114b22c8440f89e0804b019c028802f004a0ca407e8d190ade0edc3a985e702820a8c34e81ab021216fc2148c4880cf015425482a300ce15cc0e88eff02361c82033c32901fa0a8c762810502823ef46e9403785a20402017c329006e019c1e382ed143a0db41e681050892040c1fb802f010e0aec04b40879a6e046c7c1810f1831019e07c857300cd00de07c808f006e019e2b0856f1a6e0074305811b01e602b201bc105020601cc01782ed0e620a24194803701c20b441db84df0b520b9408d84d0806f01440478163095211240b08073065203f40758617006e16fc18683b709be0f0c69b8f830b06046c1fb83ff0bfe043c0b88ed2806f0584043808f00e60ca407e84a90bce063c68c8347039602e408d8d1909520ca407e83ff02020a8c03380370266342a080c2a50e9a3d5a075d0050952063c07582a5001e0402070c0730206023c39882ed02c60a24168824f00a212a419480fd0c2e07142df85e71a32075c01b811b07fe3d847bc80e11dfd00de2548373021a00dc84441298d521c1c3e883ed0e2e0fdc1e1838108e63b842d08a53210e23a2075c2a301d5046e0ad8244821f007423e860b07fe19ea086c4a903a20ffc390818682030ffc6a340f3830a30647e7847d0d4103be48a86a4818f3fa42f5875f0aa217a40c2811b120e24142cf890c818317a40c28c41114d01b65c18119153901a6354830f0d2e304c4f48b33056219243fb821308d2172a02dc74710e9013e028863d056e15cc03680a7011e33b40278b4f03aa05ea00ec06900b61194008801c80d330240348a4f14ca28343338a1e80d32b1c02d801d0022118c6048bcb00d2125c0ab40698bba126c02d8011089201a45db811901dd01a67f68bb2803b2d7452f801d18122b1c13e82c318a62f2a00ecac7003a302402d827d05862fcc31c84610c8a2f2a00ecbb3003a01a40e0893b01fe30240bf8bca80d303fc60482910d4e1acc563827d05862bdc5e5401d83362fcc4f3806900b618e46048465003a2b040798bc6803b016c06080c7003903ce13e816a803b016c16d88390b62119462a8c09053a190429880f306c61f5c00e40f39c16016a063c08f0ae61cd420183c480d30b6c02d822f00b6302456380e303362edc07f806880b7301c0078c0700b6297c6038c0900b21f6c3ac86a917f240640608c0700f202340dd8a5f181201643d98b2a8183))) (q (q (ReplayFast.packedGroup 6 0xaec0c28013009604dc7fa81bf0ef5009e00e84a102190016012815d02a2009c0c280c9011e00142e18133095e127c7f3841901890096012807a804f004c0814019815e004e00e8019030a043400980bd0942045200cc07b0102004e03d8025003a004c0638079003206141e0800509aa171c0b18133004d00660638163013604cc0c285c7095e1da400c85fb0e0a0e2477080aa804f127c05e810d00e21044317401b803a026c2548d46803302c407980d3020209cc04c4013803601ec0608013009e15c40ad813b0032417c03d832d018e135c012807902660cf4042853106ba1444013872a8033004c03d804f0276160c012815b010a006400e4027830a171c03d841304fe129200dc5830182004c027807b004a056c09d801d00f2031c03d8085013600640a3838101ed006603c803a8027030403d832d002614c400c863d08be009c20284131b561a4a00cc15b0026030403d832d0a6204ec2c1802502aa021402b839d09b600f2009c13b0b06004c03d815b010a030400d80490032009431e845f004e011c63e401980f600940aa803d00f6009400c8147012a02946bb404980e601ec012815501820cb468b835906ba0194024802d0056006436f82530d15006e009807b004a0554060832d00ba006c1ac835d00ca0124209838a809301240ad4065880a33e43ae405d80f6009406084f900ae0334053805c80af056c807807b004a0554024c085007b007401dc0c7073e026c25481631f1235e431983890161006e03d802502b6031c26b803b0186023407e801b003900ee0ad807b0182031c26b8013004a0554042803b0ab61ce4316851280770cb4271841703e607d401d8e1d1c86391401e820d00ae0bdc18e8e370d9a443c0d286d3028a03742598e4907b60cfc221811d10b500ee19684e3082e08441078f031e0e3bdc01d805705ee443c0d2831d0d9a1b4c0a280dd00923c343a084b31e1d012620b845f06da12c408e8f0b1e1e3aa42218064802701ec012815501820cb40ad80c70b0604ec26b8d7d01120124009839d1e2216ec1db838702ba4284280806b0422392a024c07b004a403c0688f51034a01241cd808301a903467c2807b004a03441cd8f8b0212020c1d289951f1904260b0807a81a301ec01280b7014a02d43968f4301a2265448e80831c96083c07e40d18d3a0de2044c07b065a04ec2c18f85004a0e647c58089201e037c1f18f8d074a0352044c07b065a04ec2c180131b420e74084845f06be0edc0d2808902ad030605e860701a214cc0c2800500f6030404e821502c3009406a40cd88be03320afc0b31ff505662ed87dd15e901ee0c2807b011e058454b810c82870ae401b413f9aaa069c08b41059c7e3b640ac8e82818b31c406240f98902035207bcd61017903b60b48f6a8153053c2cc8d0e80bb06ec07c813302be03b40aa815d00b9013e31e80d1009e0adc30180a902762cc2027c0d1009e03e42c1815f021604ec1518e8881a303dc2a38533020a034409d85831afd0416299815b000a03e40a1810481ef00140a8809d02b603e407b8184820b134c082410981be1ac4015801907e504160358e4d030902ae084808d015608f4082411581f203240478475021903e607c8115071d03e607c82b902ce417406b90b704020a0a08ac11501f204fc82e8c3f058a013c8164115822a0a8a09fc115027d05ae0918ec082d33dc42378ed880bb1a8402e411b88a6125c16181ae8137046c04d84930155058e23e848101a5020608a84ea807300e40404147864e051a083c571020d058623f801c82bb0584012815c82c3035424780c882bb01ec24680c8800b0014613405d800a0172025c0050095004e002801281db0014076415b800a30ba0abc005066905560028b9882a300143414143800a25c204fc005013d04fe0028342827700142ff4137800a1df2099c005180504a60028fc082370014746410f800a2152086c00517cd04260028aba820b00145904103800a2dc2080c005154503f600289ce81e700145c340d5800a2e6a069c00517210326002890a818f001461940c5800a2642061c005140d03060028c18817b001461c40b1800a2e7a055c00517d5026e0028c1c81330014587408f800a2d2a046c00513c101ee0028bc080f300147614071800a2bb2035c0051405019e0c48c1e80b30b04038404d93f609945b4400f96720b2456c400582360014012808d0376016404c40058bd2061408d8005001e01342b888e30376126c02c80bd11a609b455686b700f20302026c11b001e001403384d9018601340dd8d19093605dc53840678c12001424d805900ce192c3ed87590d2e159c4df82d31f75019e002849b00b21c2c7e1853a801f001424d80590e4601ac0078d890da9003e007800502360164033406b801e001408d8059013a01ec033c07900d62f843ac86a900cd01ee02c8be10ebe1d5c2a886b3011e27f403d89b10d022812047c7231fd2126c02c808f168a14ec7e1865b15cd023e24d808e801f0014007811a811f159c36a407b93820ce44d2400f80b22f843ac87230b82126c354800e80cf016403d80c708ae019a035caad00b22f843af85510d1e2ef44658bba801f02340dd817909490016002809b0bd219340074005811e0094002809b1f8602742e080ab00d61d6435484a50b3618245008fb714e5) (ReplayFast.packedGroup 6 0x419c05281410956014c00e403d800a001c2318031040219dc85b8e8302ca0414027819b02e500d6030812f1aae1afc7414031800a11947b781311d061afc0958ec08047001c14e4011800e06040be400b800e06445a94009842e001e0028055001209f4003804901ae126c018801108920e3c0328d6f084a01a44774009801201ba003c06f00a2001c004c031008d001e00286070022008c1b780650cba080402480310216015413e8009071e001c005803507660ec42c38e57023223ba01ac00501ae00c402a804911a201dc5c2400b800a035c0054009800a181c02f801100ca012406b849b006217e40048055071e00d41ea8058806b00c402a8fed0079008e1898023006a0124018838f000a017c01880d7008a18ec177800500be0124018810b013a00442fc9015009609ac05c8d92806b00140188049142a32cc0cc8065071e01bc0c9805d11dd008e01a802300cb001406b8049176e00c40324023800a017c01880d7008a0124085809d002217e4004863b071e008c0dd80710c0600140248031071e01b406b849b00aa01ac3504071800a004402f85f900120744114811080df001406b803100aa012447f8bd500ee2b42028c00501ae00c402a8049121a2bbc03b8be8808f064c453403d91de2f6c2238b84806b0014024805f006204b2005c0310ade002a018c00501ae001415c801100be17e40048055009218ec24d803d03f200d47c1803100e21e3c58a4031800a004402f85f9001200f431d8723006a0ae40fc8f8300aa012424d80ff006100f60248055007a1bec2d38047155a03fc5a38a84808f001404e8055007a1bec2d38fa50022017c2fc8009009218ec02380511b8e2752028cd2700a9011e04e8055007a09f4039804701fe09840348bda808f027402a803d0df6169c0248375177100f6024849b00e601e4037807b1772011c01e805100aa09f402a809d038e01243998bbc80a300140248bab02322ee415c863b06260e941d880f500a2001402a809d038e017c00885f91d3e3804100839906f1011e0028049093601cc03c806f00f62ee45d5811900aa02740e388150022017c2fc80090bee0dbc6c284c906ae190c03e8ea71b3a07ac74b8e9b047e011a03ec005009201f201ec049093601cc03c806f00f62ee45db8bab0232015404e81c705720204002809d0022017c2fc80090bee3a8432e908b204600f41f34081800a0124037807d857218ec028407b80aa01e413e809d01fe2bd41308bda80f301540248aad01fe2bd455c406f800a004402f85f9001218ec6e380490936015403c806f13aa03fc57a89de80f301540248b1501fe2bd458f406f813a01540e080730ada012403740738092126c02a8b7d01fe01cc57a8b8480e70154550804916fa03fc672407180aa0124077400b800a004402f85f90012002a036c0050c22166c2cc805515860042035c0050ac2004402f85f9001218ec0a18b97001704443cf800a80d31bcc35981d880bf000402f821880cb064c46f405f8cd2001202ec09d00aa35ac06581c715b1016e24b8c1480b33e0c01840578a8a0012001c58b073604f4641806d0005015600280d714ca295c5138a170cce29da01ac0050c7600d40434053873603b2027c0d914c9012e030826b017207a47314045800a00442fc86270015008e73a8b631cc1002e0028009015a01a469e800b0046064c5994023808a1e0c024810b013a008c025804f04d607ac0f38d8e809f2efc0e88713034e0c84584404b80462c7473f8d931cf639dc0f482ad1cc6397438990130295002e005804580920e3a005c0490936002c0228a651106222c3338898808b012413e87bf0d4e1acc02281d911a9011600287bf0d5e155c35386b304fa00442248b37084210344578297059223c2005c89f1102226c451878d1141002600280490022007423284a90012042c00582ff211e0a4c41788e70ff5002e002800900be16b458986190092042c00885b506de0da410083a70792426c0059047202e40fc2c280448017001430d863b00160bbc073839e8013186c02481ef000a186c07a801d002211942548049052a048c1498d2f0096002c84e80088097186c287839f016a0f841f481130fb1012600284630021011e00281e100aa16ec686403d800a18ec02d843e804b00140128047009e01241dc849b0a6200ec29a803d0096158430f85711f720e1439184490b5e014c25784a7073a17f42ab831318ce0162025c0050a620094023804f007614d401e80490936015c2d7838300a60e84189833106d2012c3f981e703d213146e4405787ae0e9c0dd83130095014e5df80008097014c5a9804b1755014e22c8cd8809f14c4023849b004a009c01e8049038e013c0cd8b58809f012c5a98b731fda2a4a025c2071786046c556404994ae28cc53b811b142d011e00280250a62011c01d846307e9011e002853501c600f60cd8b64807730c45b48bdd02362b82013c0050bca0e1430f83f509b2326c1a8852b00a63432012ca6516c2306c5ea8ad104fa0b0c08c80eb03ce1a1200dcdcd1df207947a2401980fa2d4a009c7c90a6a149a002c07b000a0064009810f0385004e0128013000a01ec00c8107054e006a012c013013d006600e8129004a03e40c28025021a006425080bc8033182c0708705018e1ddc06a4005817a009c04780050032)) (q (ReplayFast.packedGroup 6 0xa432180b3000a004403b8661016a2a5407886bf001a07742c58075001d0046001811f005600a432180b50166198435f800d00aa01cc0ee858b01be003e09e80891b9a04bc740400d8cba000a004c0030cba000c08f80290c8602cc0048cad013619540e740098012000c02b86431e7202cc32e809b0caa036a004c003000a002402f837300ae01640e88d35039d00267c18b970006190c05a80b3023e00ac0148d1903ba037c2c5813d1b11001e5db849b009e29940028449001e02a4279814f09da3522001c00d000a00240018073000e01c402f802700aa027400886210026005c4148811044e2dd200bc6210c3e2c7409f824d142a02ba009c05903a224ac0588ef0800f066c003401184020094715400780ba000c0068011000e0272008c05f193a00f2001c00d000a000c03880130022005c01e806f00ba006c0348667008d006e61d805c802f0034001801303360046002807109362edc00f809d0022013c00b89c902b10046559801117b1004e006800500e2126c0018013176e006c00f809d0042004455940218942007200fca6502a600f200dcbd9002f00140388a65176e126c48d8ad48027000c009800500e2066c01e806f00ba01a413e85e3023230f435a829a8027125c01e809d1572004616180110001000e0048201000638ac0098fd700b200fc01b4013800a0dcc009801703be010c05c4013800a00347de837306be028c05281e10b1604f401d4003800a0dbc018820106d20024006804100e20dcc1af8fbd1a663fbc69780a3014a12ac06e80e903be419c328800280231a6c6598bbf003500260068008801f2b2c6898bd0801b01f4002c00f0022020c02b81d1000a0dc41ac802d00c20274009805b001a340c77d8d35087a31fa008c02d000a003c024801100ae0d641b881d1013a00340098efb087a10e463f80211dfd004e2cb807e802300040198049002210e421e806103c234d40af8ec4802301ec30f8061001e004401a801f000207840ef869b01f6337c0af8a5b010e3dfc0098f66806b00b40308035000900ce0168061000a003c5ee80ad1e9a00cc01acf4701f60d6c2c188291a763d3a019c02d00c2142c0008cdf1e9d00b60078058803f013404e400580c200d4002400d801e074402c80bb015a3bc2002c031005a003c02c80490066015c002807b00a60df4006861f0b5e0e3400f8d970b0604f404e804d09523d2a019c02d0066003c0e88011008a0c6477f815f03c23b72022c0ab15b21e04036402d801e016407d802d01be403c04e8db106c2340a016c3f107de023c07d800f00b2011402b807b00a6187c2d783a706aa20a401640458092003c00881d1029a04e4042892b058612ec7ab4033801e07440248059097624ac77d80651de1007e21c8044801f000400f8b1d0096003c039809900a200cc08b400f803e012c58e80110d362efc07d8cdf1a6a045c03d802d00ce003c7bb8efd00c63d52033c02d00223da477d8f5300c70acc0e380570115003e016801100c60acc0078ef9038e0312007c089011a15dc21b8057001e05d457340639eb6018c764402d9a7600b2025c09b014e199200fcb1d039201cc04c80510c3e188400f813e805b027c7ad401180c230c406180b7005a01ec029861f0b5e00441d383d70d622efc2c1813c802300b403d86210c3e004409a8000805b00040618259016e077c016825b013a037c69a805700963da47ad8ec91eee018e21e808c8097019c53b8b4d10462552008c1d102420042022c4bb17a90036006803100c222d47b28049097a361438089c91ed1003602484c1013a3d1c0258263107e033c031800d008a3d92006c3d1001a41d2032c43901590126024806180be020202dcf29177e219a024c05b1ee612ac0af80c100d63ddc05e8f3d00c201240328f6d0aaa30d2030c05b1ee612ac0af806b01823ddc05e8f3d00c201947b682b3046e155457340c580ae019a05ec31b000101961f5849880c3016c7b980c11eee01842bb806480b702f45ee805b186102f60628f75017a142479440bd89223ca405e869b129902f60628f7500ae02747bb869b177e3d540338efd038e02f2062c0c50b063ddc2858f630fc60002062c0b701870784000403b80763052060c15f0ee5021e7b486311ea500e601c80e5010e3d1201cc0e5010e3be47ac8f5b007238e205ec85d00d102e66d8809c801717142e3800a816308e402540258c4208d2003c007004900ee003803a8033001c00c4013800e004a057c00702910136003804c800b049400240ad800e07f2055c00708d5029e0038522813f001c293409b800e19b204cc7030009025600382fc811f001c16b408d800e29aa045c0070f91022600388dc810f001c4494085800e0afa041c3fd000902061fa800480fb1194002407b9f72001203cc639000901de2f9800480e71794002407188c60012037c00716a501b60038b6480d7001c13c4069800e28d2032c00716d901860038b6880bf150c002405d800e2a4a02cc00704e901561c2800480a70e0c0024051869a0012025c00716c101260038b72808f001c50d40378576021c0b680370116200a022c007024d00f60038b58806b382c002400b80162222018c031006a373a018c0311ede04ac0988ec10cee3a0a018c005006208041b48463007a05ac74180411a6634bc0858fbd01d2) (ReplayFast.packedGroup 3 0x11800320461984321811f016602d4014802b01e22a540028001017e0772002c003023e00ac32180b5002a028405980050022187c31080f5001e162428780130126001c294835119a60f0a003c00f0006047c078802b0cc2190c05a8a95000a408c0088077005e147c26c862101ea00743058079001a002422480710936002c00384a50e2a02541fb8379062623dc00c40138006047c01580290c8602cc00280110c4203c433080b5152a408c03b802f001e42dc35f80f509b21624009861f195a05ea009c02b002a000c05980b5152a0284811910f0122025c0e9880d0071003e001811f0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28483 : (runProg 6 (evenMask 217) (s28483,get4 s28483 0) p28483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h19 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4459 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1049,(R (R Z5309 u117 117) u127 127),Z1049,Z1049⟩,⟨(R u100 Z2061 100),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3121,Z6903,Z3121,Z3121⟩⟩,⟨⟨Z269,(R (R Z4937 u90 90) u91 91),Z269,Z269⟩,⟨(R u57 Z1245 57),(R (R Z5426 u91 91) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2356 62),Z6036,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7128 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z459,(R Z5041 u127 127),Z459,Z459⟩,⟨(R u1 Z1678 1),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2608,Z6400,Z2608,Z2608⟩,⟨Z3719,(R Z7530 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5718 u107 107),Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z6713,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3886,Z7791,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4595 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R (R Z5334 u90 90) u93 93),Z1109,Z1109⟩,⟨Z2159,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2159,Z2159⟩,⟨(R u126 Z3203 126),(R (R Z6961 u19 19) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4957 u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5461 u56 56) u91 91) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2413,(R Z6120 u19 19),Z2413,Z2413⟩,⟨Z3548,Z7210,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5071 u84 84),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1741 100),(R (R Z5557 u93 93) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2657,Z6464,Z2657,Z2657⟩,⟨Z3778,(R (R Z7589 u19 19) u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R Z5206 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5753 u107 107) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4662 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2206,(R Z5902 u19 19),Z2206,Z2206⟩,⟨Z3317,Z7003,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4988 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R (R Z5482 u91 91) u109 109),Z1557,Z1557⟩,⟨(R u16 Z2472 16),Z6192,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3596,(R Z7252 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z618,(R (R (R Z5098 u84 84) u91 91) u117 117),Z618,Z618⟩,⟨(R Z1788 u36 36),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2695 100),(R Z6544 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3821,Z7685,Z3821,Z3821⟩⟩,⟨⟨Z875,(R (R Z5234 u93 93) u127 127),Z875,Z875⟩,⟨Z1966,(R (R Z5786 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6815 u19 19),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4906 u84 84) u91 91),Z141,Z141⟩,⟨Z1184,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1184,Z1184⟩,⟨Z2280,Z5988,Z2280,Z2280⟩,⟨Z3353,(R Z7082 u19 19),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),Z5019,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1633,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z7494 u19 19),Z3666,Z3666⟩⟩,⟨⟨Z683,(R (R Z5144 u84 84) u117 117),Z683,Z683⟩,⟨(R u100 Z1854 100),(R (R Z5635 u56 56) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2772,Z6632,Z2772,Z2772⟩,⟨Z3863,(R Z7745 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5283 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2007 71),(R (R Z5810 u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z6884,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4554 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5317 u90 90) u91 91),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z289,(R Z4942 u90 90),Z289,Z289⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5433 u91 91),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u62 Z2364 62),Z6056,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R Z7136 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5053 u117 117) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5537 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6416 u19 19),Z2613,Z2613⟩,⟨Z3737,Z7558,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,(R Z5726 u109 109),Z1879,Z1879⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6720,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4068 u93 93),Z7841,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1115,Z1115⟩,⟨Z2166,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2166,Z2166⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6976,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4965 u91 91) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1458,(R Z5468 u91 91),Z1458,Z1458⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6132 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3564,Z7214,Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u100 Z1749 100),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2662,Z6480,Z2662,Z2662⟩,⟨Z3784,(R (R Z7593 u19 19) u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),(R Z5211 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,(R (R Z5757 u107 107) u117 117),Z1927,Z1927⟩,⟨(R u121 Z2951 121),Z6761,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4700 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z5926,Z2242,Z2242⟩,⟨Z3321,Z7035,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R Z5004 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1566,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1566,Z1566⟩,⟨(R (R Z2502 u80 80) u110 110),Z6208,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3619,(R Z7256 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z625,(R (R (R Z5111 u84 84) u93 93) u117 117),Z625,Z625⟩,⟨(R u100 Z1797 100),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2722,(R Z6563 u28 28),Z2722,Z2722⟩,⟨Z3830,(R Z7693 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z882,(R Z5246 u127 127),Z882,Z882⟩,⟨(R Z1976 u110 110),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4914 u84 84),Z194,Z194⟩,⟨(R Z1205 u56 56),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2299,Z6000,Z2299,Z2299⟩,⟨Z3376,Z7092,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R Z5023 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1650,(R (R Z5504 u91 91) u117 117),Z1650,Z1650⟩,⟨Z2570,Z6284,Z2570,Z2570⟩,⟨Z3690,(R Z7499 u19 19),Z3690,Z3690⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5150 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u100 Z1859 100),(R (R Z5644 u56 56) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2789 62),Z6656,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7753 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z986,Z5292,Z986,Z986⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6889,Z3071,Z3071⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R (R Z5321 u90 90) u91 91),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),(R Z6922 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z294,(R Z4946 u90 90),Z294,Z294⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5439 u91 91) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3515,Z7168,Z3515,Z3515⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1706,(R (R Z5541 u93 93) u127 127),Z1706,Z1706⟩,⟨Z2634,(R Z6432 u19 19),Z2634,Z2634⟩,⟨Z3754,Z7566,Z3754,Z3754⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R Z5192 u84 84) u127 127),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6735 u19 19),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4633 u109 109) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R Z5346 u90 90),Z1123,Z1123⟩,⟨Z2186,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2186,Z2186⟩,⟨Z3231,Z6986,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4971 u93 93) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5473 u91 91) u107 107) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6148,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,(R Z7220 u19 19),Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R u100 Z1754 100),(R (R Z5568 u93 93) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2666,Z6500,Z2666,Z2666⟩,⟨Z3795,(R Z7625 u19 19),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z5762 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4722 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z5950,Z2248,Z2248⟩,⟨Z3326,(R Z7040 u19 19),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5009 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2507,Z6224,Z2507,Z2507⟩,⟨Z3635,Z7287,Z3635,Z3635⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5117 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u100 Z1846 100),(R (R Z5605 u56 56) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2731,Z6580,Z2731,Z2731⟩,⟨Z3839,Z7732,Z3839,Z3839⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5271,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5796 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z6844 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1222,Z1222⟩,⟨Z2313,Z6016,Z2313,Z2313⟩,⟨Z3384,(R Z7103 u19 19),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5028 u107 107) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1657 u80 80),(R (R Z5508 u91 91) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2582,Z6356,Z2582,Z2582⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5158 u84 84) u107 107),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u100 Z1863 100),(R (R Z5650 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u126 Z2816 126),Z6684,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,(R Z7760 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R Z996 u28 28),(R Z5297 u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2022 71),(R (R Z5819 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6893,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4589 u107 107) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1103,Z1103⟩,⟨Z2141,(R (R Z5850 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u126 Z3197 126),Z6955,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z298,(R (R Z4951 u90 90) u127 127),Z298,Z298⟩,⟨(R Z1364 u28 28),(R (R Z5455 u91 91) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,Z6100,Z2408,Z2408⟩,⟨Z3531,Z7203,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z503 12),(R Z5067 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1734 u36 36),(R (R (R Z5551 u93 93) u107 107) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2648,(R Z6448 u19 19),Z2648,Z2648⟩,⟨Z3762,(R Z7584 u19 19),Z3762,Z3762⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5198 u90 90),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R Z1919 u109 109),(R Z5748 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2943 57),Z6744,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5364 u90 90) u107 107),Z1127,Z1127⟩,⟨Z2194,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2194,Z2194⟩,⟨(R u126 Z3302 126),(R Z6992 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4981,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u16 Z2458 16),Z6172,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩,⟨⟨Z605,(R (R Z5092 u84 84) u91 91),Z605,Z605⟩,⟨Z1758,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1758,Z1758⟩,⟨Z2681,Z6524,Z2681,Z2681⟩,⟨Z3805,Z7639,Z3805,Z3805⟩⟩,⟨⟨Z859,(R Z5229 u93 93),Z859,Z859⟩,⟨Z1951,(R (R Z5776 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2960 121),(R (R Z6808 u19 19) u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2255 12),Z5968,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,Z7049,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),Z5014,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6244 u19 19),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z7357 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z657,(R (R Z5123 u84 84) u117 117),Z657,Z657⟩,⟨(R u100 Z1850 100),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2740,Z6596,Z2740,Z2740⟩,⟨Z3859,(R Z7739 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5278 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5801 u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6866,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4353 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4929 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5418 u91 91) u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2320,Z6029,Z2320,Z2320⟩,⟨Z3390,Z7112,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R (R Z5033 u56 56) u109 109) u120 120),Z440,Z440⟩,⟨(R u1 Z1666 1),(R Z5514 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z6376,Z2599,Z2599⟩,⟨Z3713,(R Z7522 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),(R Z5172 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1867 100),Z5711,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2839,Z6705,Z2839,Z2839⟩,⟨Z3881,(R Z7766 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z1038,(R Z5302 u127 127),Z1038,Z1038⟩,⟨(R Z2052 u36 36),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3117,Z6897,Z3117,Z3117⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4465 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R (R Z5310 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u100 Z2067 100),(R (R Z5833 u109 109) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3123,(R Z6904 u19 19),Z3123,Z3123⟩⟩,⟨⟨Z270,(R (R Z4938 u90 90) u93 93),Z270,Z270⟩,⟨(R u57 Z1248 57),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),Z6040,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3449,(R Z7132 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z473,(R (R Z5044 u56 56) u120 120),Z473,Z473⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z6404 u19 19),Z2610,Z2610⟩,⟨Z3722,Z7545,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),(R Z5181 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1873,(R Z5720 u107 107),Z1873,Z1873⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6717,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4052 u84 84),Z7809,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4596 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R (R Z5335 u90 90) u93 93),Z1112,Z1112⟩,⟨Z2161,(R Z5858 u117 117),Z2161,Z2161⟩,⟨(R u126 Z3204 126),(R Z6965 u19 19),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4959 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5462 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2423,Z6124,Z2423,Z2423⟩,⟨Z3550,Z7211,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z5072 u84 84) u127 127),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1743,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1743,Z1743⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3780,(R (R Z7590 u19 19) u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5207 u90 90) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,(R Z5754 u107 107),Z1924,Z1924⟩,⟨(R u57 Z2948 57),Z6755,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4663 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5906,Z2207,Z2207⟩,⟨Z3318,Z7015,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z4990 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,(R (R Z5483 u91 91) u109 109),Z1560,Z1560⟩,⟨(R Z2475 u64 64),(R Z6194 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,(R Z7253 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z620,Z620⟩,⟨(R Z1790 u36 36),(R (R Z5580 u93 93) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2700 100),(R Z6548 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3823,Z7687,Z3823,Z3823⟩⟩,⟨⟨Z877,Z5241,Z877,Z877⟩,⟨(R Z1971 u110 110),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6816 u19 19),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4908 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1187,(R Z5397 u90 90),Z1187,Z1187⟩,⟨(R u100 Z2282 100),(R Z5990 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,Z7084,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z404 1),(R Z5020 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1637,(R Z5501 u91 91),Z1637,Z1637⟩,⟨Z2560,Z6268,Z2560,Z2560⟩,⟨Z3670,(R Z7496 u19 19),Z3670,Z3670⟩⟩,⟨⟨Z695,(R (R (R Z5145 u56 56) u84 84) u120 120),Z695,Z695⟩,⟨(R u100 Z1856 100),(R Z5637 u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 Z2777 62),Z6636,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R Z7750 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5284 u107 107) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z6885,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4555 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1076,Z1076⟩,⟨Z2083,(R (R Z5837 u109 109) u127 127),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6916,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z290,(R (R Z4943 u90 90) u107 107),Z290,Z290⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5435 u91 91) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z6060,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z7158,Z3472,Z3472⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5054 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6420 u19 19),Z2619,Z2619⟩,⟨Z3738,Z7560,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),Z6725,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4084,Z7842,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z5341 u90 90),Z1118,Z1118⟩,⟨Z2171,(R Z5862 u127 127),Z2171,Z2171⟩,⟨Z3228,Z6978,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z326 71),(R Z4966 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1459,(R (R Z5469 u91 91) u117 117),Z1459,Z1459⟩,⟨(R (R Z2449 u107 107) u109 109),Z6136,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3566,(R Z7216 u19 19),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z5081 u84 84) u90 90),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u100 Z1750 100),(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2663,Z6484,Z2663,Z2663⟩,⟨Z3786,(R (R Z7594 u19 19) u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5214 u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z6793 u19 19),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z5380 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,Z5930,Z2243,Z2243⟩,⟨Z3322,Z7036,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z5005,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1568,(R Z5488 u91 91),Z1568,Z1568⟩,⟨(R (R Z2503 u80 80) u110 110),Z6212,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3620,Z7258,Z3620,Z3620⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1803,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1803,Z1803⟩,⟨Z2723,(R Z6568 u28 28),Z2723,Z2723⟩,⟨Z3833,(R Z7694 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z897,(R Z5260 u109 109),Z897,Z897⟩,⟨Z1977,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6838,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4316 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5406 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2304,Z6004,Z2304,Z2304⟩,⟨Z3378,Z7093,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R Z5024 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1653 u80 80),(R (R (R Z5505 u91 91) u117 117) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2573,Z6288,Z2573,Z2573⟩,⟨Z3691,(R Z7502 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z703 u110 110),(R Z5151 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u100 Z1860 100),(R Z5646 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2790 62),Z6664,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,(R Z7754 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z989,(R Z5294 u117 117),Z989,Z989⟩,⟨(R u71 Z2018 71),(R (R Z5816 u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3092 u64 64),Z6890,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4388 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4579 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1083,(R (R Z5322 u90 90) u91 91),Z1083,Z1083⟩,⟨(R u121 Z2117 121),(R Z5842 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),Z6926,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z295,(R Z4947 u90 90),Z295,Z295⟩,⟨Z1353,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1353,Z1353⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3519,(R Z7175 u19 19),Z3519,Z3519⟩⟩,⟨⟨Z493,(R Z5060 u84 84),Z493,Z493⟩,⟨Z1712,(R (R Z5547 u93 93) u117 117),Z1712,Z1712⟩,⟨(R Z2635 u19 19),(R Z6436 u19 19),(R Z2635 u19 19),(R Z2635 u19 19)⟩,⟨Z3756,(R (R Z7568 u19 19) u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5193 u90 90) u91 91),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1895,(R (R Z5740 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6737,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4635 u109 109) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1124,Z1124⟩,⟨(R Z2187 u110 110),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3232 u64 64),Z6988,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4973 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),(R (R Z5474 u91 91) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6152,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3572,(R Z7222 u19 19),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5088 u84 84) u91 91) u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1755,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1755,Z1755⟩,⟨Z2668,Z6508,Z2668,Z2668⟩,⟨Z3799,(R Z7627 u19 19),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5221 u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1943,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1943,Z1943⟩,⟨(R u121 Z2957 121),Z6803,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2249 12),Z5956,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3328,Z7041,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z363 71),(R Z5011 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5492 u91 91),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6228,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7291,Z3642,Z3642⟩⟩,⟨⟨Z652,(R (R Z5118 u84 84) u107 107),Z652,Z652⟩,⟨(R u100 Z1847 100),(R (R Z5614 u56 56) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2732,Z6584,Z2732,Z2732⟩,⟨Z3840,(R Z7734 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z913 u84 84),(R Z5273 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z6845 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4926,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,Z6020,Z2316,Z2316⟩,⟨Z3385,(R Z7104 u19 19),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R Z5029 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1658 u80 80),(R Z5511 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2585,Z6360,Z2585,Z2585⟩,⟨Z3707,Z7518,Z3707,Z3707⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u100 Z1864 100),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2818 126),Z6688,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3878,(R Z7763 u28 28),Z3878,Z3878⟩⟩,⟨⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3103,Z6894,Z3103,Z3103⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4590 u107 107) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R (R Z5327 u90 90) u93 93),Z1105,Z1105⟩,⟨Z2147,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2147,Z2147⟩,⟨(R u126 Z3199 126),Z6957,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4952 u91 91) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1365 u19 19) u28 28),(R Z5457 u91 91),(R (R Z1365 u19 19) u28 28),(R (R Z1365 u19 19) u28 28)⟩,⟨Z2409,Z6104,Z2409,Z2409⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5068 u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1735 u36 36),(R (R Z5552 u93 93) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2649,Z6452,Z2649,Z2649⟩,⟨Z3763,(R Z7585 u19 19),Z3763,Z3763⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5199 u90 90) u107 107),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1920 u117 117),(R (R Z5750 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2944 57),Z6746,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4646 u109 109) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5366 u90 90),Z1128,Z1128⟩,⟨Z2196,Z5878,Z2196,Z2196⟩,⟨(R u126 Z3303 126),(R Z6993 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R Z4982 u107 107),Z334,Z334⟩,⟨(R u126 Z1546 126),(R (R Z5479 u91 91) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6180,Z2459,Z2459⟩,⟨Z3589,Z7237,Z3589,Z3589⟩⟩,⟨⟨Z606,(R (R (R Z5094 u84 84) u91 91) u109 109),Z606,Z606⟩,⟨Z1763,(R Z5575 u93 93),Z1763,Z1763⟩,⟨(R (R Z2689 u36 36) u56 56),Z6528,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3806,Z7641,Z3806,Z3806⟩⟩,⟨⟨Z864,(R Z5230 u93 93),Z864,Z864⟩,⟨Z1954,(R (R Z5780 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z6811 u19 19),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2258 12),Z5976,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3339,(R Z7055 u19 19),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z370 71),Z5015,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1606,(R Z5497 u91 91),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7490 u19 19),Z3651,Z3651⟩⟩,⟨⟨Z659,(R (R (R Z5124 u56 56) u84 84) u120 120),Z659,Z659⟩,⟨(R u100 Z1851 100),(R Z5625 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2741,Z6600,Z2741,Z2741⟩,⟨Z3860,(R Z7740 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5279 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z6878,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4354 u91 91) u117 117)⟩⟩,⟨⟨⟨Z247,Z4931,Z247,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5422 u91 91) u93 93) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2321,Z6030,Z2321,Z2321⟩,⟨Z3441,Z7119,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5035 u109 109) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u1 Z1672 1),(R Z5515 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z6380,Z2602,Z2602⟩,⟨Z3715,(R Z7524 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1868 100),(R Z5713 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2840,Z6708,Z2840,Z2840⟩,⟨Z3882,(R Z7767 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z1044,(R (R Z5304 u56 56) u120 120),Z1044,Z1044⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5826 u109 109),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3118,Z6898,Z3118,Z3118⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4467 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u100 Z2069 100),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3124,Z6905,Z3124,Z3124⟩⟩,⟨⟨Z271,(R Z4939 u90 90),Z271,Z271⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5428 u56 56) u91 91) u93 93) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2360 62),Z6048,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3452,(R Z7133 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z484,(R (R Z5048 u56 56) u120 120),Z484,Z484⟩,⟨(R u65 Z1692 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6408 u19 19),Z2611,Z2611⟩,⟨Z3733,Z7548,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5182 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1874,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1874,Z1874⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6718 u19 19),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4060 u90 90),Z7817,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4607 u107 107) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1113,Z1113⟩,⟨Z2162,(R (R Z5859 u117 117) u127 127),Z2162,Z2162⟩,⟨(R u126 Z3206 126),(R Z6969 u19 19),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4962 u91 91) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5465 u91 91) u109 109),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2425,(R Z6130 u28 28),Z2425,Z2425⟩,⟨Z3551,Z7212,Z3551,Z3551⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1744,(R (R Z5559 u93 93) u109 109),Z1744,Z1744⟩,⟨Z2660,Z6472,Z2660,Z2660⟩,⟨Z3782,(R (R Z7591 u19 19) u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5208 u91 91) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,(R Z5755 u107 107),Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6757,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4683 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R Z5376 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z5910,Z2212,Z2212⟩,⟨Z3319,Z7021,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z5002,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1563,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1563,Z1563⟩,⟨Z2485,(R Z6196 u28 28),Z2485,Z2485⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z621,(R (R (R Z5101 u84 84) u91 91) u127 127),Z621,Z621⟩,⟨Z1791,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1791,Z1791⟩,⟨(R u100 Z2706 100),(R Z6552 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3824,(R Z7688 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z878,(R Z5243 u117 117),Z878,Z878⟩,⟨(R Z1974 u110 110),(R (R Z5789 u107 107) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6817 u19 19),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4910 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1193,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R u100 Z2285 100),(R Z5992 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7088,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5021 u107 107) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1639,(R (R Z5502 u91 91) u127 127),Z1639,Z1639⟩,⟨Z2563,Z6272,Z2563,Z2563⟩,⟨Z3675,(R Z7497 u19 19),Z3675,Z3675⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5148 u84 84) u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u100 Z1857 100),(R (R Z5640 u56 56) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 Z2780 62),Z6644,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R Z7751 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z982,(R (R Z5288 u109 109) u117 117),Z982,Z982⟩,⟨(R u71 Z2012 71),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z6887,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4556 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6919 u19 19),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z292,(R (R Z4944 u90 90) u109 109),Z292,Z292⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5437 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),Z6068,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3509,Z7164,Z3509,Z3509⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,(R Z6424 u19 19),Z2625,Z2625⟩,⟨Z3739,Z7563,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1888,Z5733,Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),Z6731,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4086 u107 107),Z7848,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,(R (R Z5343 u90 90) u107 107),Z1119,Z1119⟩,⟨(R Z2183 u110 110),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3229,Z6980,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z327 71),(R Z4968 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1461,Z1461⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6140,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3568,(R (R Z7217 u19 19) u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1752 100),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2664,Z6488,Z2664,Z2664⟩,⟨Z3787,(R (R Z7595 u19 19) u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z847 65),(R Z5216 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1929,(R (R Z5760 u107 107) u127 127),Z1929,Z1929⟩,⟨(R u121 Z2954 121),Z6794,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R (R Z5381 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z5934,Z2245,Z2245⟩,⟨Z3324,Z7037,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z5006,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1577,(R Z5489 u91 91),Z1577,Z1577⟩,⟨(R (R Z2504 u80 80) u110 110),Z6216,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3632,Z7261,Z3632,Z3632⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2725,Z6572,Z2725,Z2725⟩,⟨Z3835,(R Z7695 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z909,(R (R Z5265 u56 56) u120 120),Z909,Z909⟩,⟨(R u7 Z1981 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5407 u90 90) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2308,Z6008,Z2308,Z2308⟩,⟨Z3380,(R Z7096 u19 19),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5025 u107 107) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1655 u80 80),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2576,Z6292,Z2576,Z2576⟩,⟨Z3692,Z7508,Z3692,Z3692⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5153 u84 84) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u100 Z1861 100),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 Z2792 62),Z6672,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R Z7755 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R Z992 u19 19) u28 28),(R (R Z5295 u56 56) u120 120),(R (R Z992 u19 19) u28 28),(R (R Z992 u19 19) u28 28)⟩,⟨(R u71 Z2019 71),(R Z5817 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6891 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4580 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6949 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4949 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨Z1360,(R Z5441 u91 91),Z1360,Z1360⟩,⟨Z2404,Z6084,Z2404,Z2404⟩,⟨Z3521,(R Z7178 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z497 12),(R Z5063 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1718,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1718,Z1718⟩,⟨Z2643,(R Z6440 u19 19),Z2643,Z2643⟩,⟨Z3759,(R (R Z7578 u19 19) u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z5194 u90 90) u93 93),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1897,(R (R Z5744 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4636 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R (R Z5351 u90 90) u127 127),Z1125,Z1125⟩,⟨(R Z2188 u110 110),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3233 u64 64),Z6990,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4975 u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),(R (R Z5475 u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,Z6160,Z2454,Z2454⟩,⟨Z3574,(R Z7223 u19 19),Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R (R Z5089 u84 84) u91 91),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1756,(R (R Z5571 u93 93) u127 127),Z1756,Z1756⟩,⟨Z2670,Z6512,Z2670,Z2670⟩,⟨Z3801,(R Z7630 u19 19),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R Z5222 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1948,Z5768,Z1948,Z1948⟩,⟨(R u121 Z2958 121),Z6805,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4277 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2252 12),Z5960,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3331,(R Z7043 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z364 71),(R Z5012 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5493 u91 91) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R (R Z7322 u19 19) u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u16 Z653 16),(R Z5120 u84 84),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u100 Z1848 100),(R Z5616 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,⟨Z3854,(R Z7737 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5274 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z6846 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4339 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4927,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2318,Z6024,Z2318,Z2318⟩,⟨Z3386,(R Z7105 u19 19),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R Z5030 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R (R Z5512 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2586,Z6368,Z2586,Z2586⟩,⟨Z3708,Z7520,Z3708,Z3708⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u100 Z1865 100),(R Z5652 u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2825,Z6692,Z2825,Z2825⟩,⟨Z3879,(R Z7764 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z1030,(R (R Z5300 u56 56) u120 120),Z1030,Z1030⟩,⟨Z2024,(R Z5821 u109 109),Z2024,Z2024⟩,⟨Z3106,Z6895,Z3106,Z3106⟩,(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4591 u107 107) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1106,Z1106⟩,⟨Z2151,(R Z5852 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3200 126),Z6958,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4955 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5459 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2411,Z6108,Z2411,Z2411⟩,⟨Z3546,(R Z7205 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5069 u84 84) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1736 u36 36),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,(R Z6456 u28 28),Z2652,Z2652⟩,⟨Z3775,(R Z7586 u19 19),Z3775,Z3775⟩⟩,⟨⟨(R u16 Z782 16),(R Z5201 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4648 u109 109) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨Z2198,Z5890,Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R Z6995 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4983 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1553,Z1553⟩,⟨(R u16 Z2461 16),(R Z6184 u19 19),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3591,(R Z7238 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z609,(R (R Z5096 u84 84) u91 91),Z609,Z609⟩,⟨Z1765,(R (R Z5576 u93 93) u127 127),Z1765,Z1765⟩,⟨(R (R Z2691 u36 36) u56 56),Z6532,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3809,(R Z7648 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z866,(R (R Z5231 u93 93) u117 117),Z866,Z866⟩,⟨Z1957,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6813 u19 19),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5390 u90 90) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),(R Z5980 u19 19),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3341,Z7057,Z3341,Z3341⟩⟩,⟨⟨Z387,Z5016,Z387,Z387⟩,⟨(R u16 Z1614 16),(R (R Z5498 u91 91) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R (R Z7491 u19 19) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z5126 u84 84) u127 127),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u100 Z1852 100),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2744,Z6620,Z2744,Z2744⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5281 u107 107) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6881,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4355 u91 91) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z4934 u56 56) u120 120),Z267,Z267⟩,⟨(R u57 Z1239 57),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2351 62),Z6031,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z7124,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z453 12),Z5036,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1674 1),(R Z5516 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2605,Z6384,Z2605,Z2605⟩,⟨Z3716,(R Z7527 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),(R Z5176 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1869 100),(R (R Z5714 u56 56) u120 120),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2842,Z6709,Z2842,Z2842⟩,⟨Z3883,Z7778,Z3883,Z3883⟩⟩,⟨⟨Z1046,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1046,Z1046⟩,⟨(R Z2054 u56 56),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3119,Z6899,Z3119,Z3119⟩,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4543 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5312 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u100 Z2074 100),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6906,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z288,(R Z4941 u90 90),Z288,Z288⟩,⟨(R u57 Z1251 57),(R (R Z5429 u91 91) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2362 62),(R Z6052 u19 19),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,(R Z7134 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2612,(R (R Z6412 u19 19) u28 28),Z2612,Z2612⟩,⟨Z3735,Z7551,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,(R Z5723 u107 107),Z1876,Z1876⟩,⟨(R (R Z2874 u117 117) u120 120),Z6719,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4064 u91 91),Z7840,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4609 u56 56) u107 107) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1114,Z1114⟩,⟨Z2164,(R (R Z5860 u56 56) u120 120),Z2164,Z2164⟩,⟨(R u126 Z3208 126),(R Z6972 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5467 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2427,(R Z6131 u28 28),Z2427,Z2427⟩,⟨Z3563,Z7213,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5075 u84 84) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1746,(R (R Z5561 u93 93) u109 109),Z1746,Z1746⟩,⟨Z2661,Z6476,Z2661,Z2661⟩,⟨Z3783,(R (R Z7592 u19 19) u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z840 65),(R Z5209 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,(R Z5756 u107 107),Z1926,Z1926⟩,⟨(R u121 Z2950 121),Z6760,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4699 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R Z5377 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2214,Z5918,Z2214,Z2214⟩,⟨Z3320,Z7023,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R Z5003 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1564,(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),Z1564,Z1564⟩,⟨(R Z2501 u110 110),Z6200,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3614,(R Z7255 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z623,(R (R Z5102 u84 84) u93 93),Z623,Z623⟩,⟨(R u100 Z1794 100),(R (R Z5582 u93 93) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6560 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3825,(R Z7690 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z879,(R (R Z5244 u56 56) u120 120),Z879,Z879⟩,⟨(R Z1975 u110 110),(R (R Z5790 u107 107) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6818,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4911 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1203,(R (R Z5402 u90 90) u127 127),Z1203,Z1203⟩,⟨(R (R Z2291 u76 76) u107 107),Z5996,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z5022 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1643,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z1643,Z1643⟩,⟨Z2564,Z6276,Z2564,Z2564⟩,⟨Z3689,(R Z7498 u19 19),Z3689,Z3689⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5149 u84 84) u109 109),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u100 Z1858 100),(R Z5642 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2781 62),Z6652,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R Z7752 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z983,(R (R (R Z5289 u56 56) u109 109) u120 120),Z983,Z983⟩,⟨(R u71 Z2013 71),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6888 u19 19),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4559 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z5320 u90 90) u91 91),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R (R Z5840 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z6920,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z293,(R Z4945 u90 90),Z293,Z293⟩,⟨(R Z1312 u28 28),(R Z5438 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),Z6072,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3512,Z7167,Z3512,Z3512⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5058 u84 84) u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1704 65),(R Z5540 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,(R Z6428 u19 19),Z2630,Z2630⟩,⟨Z3741,Z7565,Z3741,Z3741⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1893,(R (R Z5735 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6734,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4088 u107 107),Z7852,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4614 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R Z5345 u90 90),Z1121,Z1121⟩,⟨(R Z2185 u110 110),(R (R Z5866 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3230,(R Z6982 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4970 u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1464,(R (R Z5472 u91 91) u127 127),Z1464,Z1464⟩,⟨(R (R Z2451 u109 109) u127 127),Z6144,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3569,(R Z7219 u19 19),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z5086 u84 84) u90 90),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u100 Z1753 100),(R Z5566 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2665,Z6492,Z2665,Z2665⟩,⟨Z3789,(R (R Z7596 u19 19) u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5218 u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5761 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4718 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2246 12),Z5942,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3325,Z7039,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z344 7),(R Z5008 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5490 u91 91) u117 117),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6220,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3633,Z7262,Z3633,Z3633⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5116 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u100 Z1845 100),(R (R Z5586 u93 93) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2729,Z6576,Z2729,Z2729⟩,⟨Z3837,(R Z7696 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5266,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z6843 u28 28),Z3018,Z3018⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1210,Z1210⟩,⟨Z2310,Z6012,Z2310,Z2310⟩,⟨Z3382,(R (R Z7097 u19 19) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1656 u80 80),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2581,(R Z6352 u19 19),Z2581,Z2581⟩,⟨Z3694,Z7510,Z3694,Z3694⟩⟩,⟨⟨Z705,(R (R (R Z5154 u56 56) u84 84) u120 120),Z705,Z705⟩,⟨(R u100 Z1862 100),(R (R Z5649 u117 117) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2815 126),Z6680,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,(R Z7759 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R (R Z994 u19 19) u28 28),Z5296,(R (R Z994 u19 19) u28 28),(R (R Z994 u19 19) u28 28)⟩,⟨(R u71 Z2021 71),(R Z5818 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6892,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4586 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z6953,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z297,(R Z4950 u90 90),Z297,Z297⟩,⟨(R (R Z1363 u19 19) u28 28),(R (R Z5442 u91 91) u127 127),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨Z2407,Z6092,Z2407,Z2407⟩,⟨Z3524,(R Z7202 u19 19),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z500 12),(R Z5066 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1729,(R (R Z5550 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2646,(R Z6444 u19 19),Z2646,Z2646⟩,⟨Z3760,(R Z7581 u19 19),Z3760,Z3760⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5195 u90 90),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1898,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨(R u57 Z2942 57),Z6743,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R Z5363 u90 90),Z1126,Z1126⟩,⟨Z2191,(R (R Z5871 u117 117) u127 127),Z2191,Z2191⟩,⟨(R Z3234 u64 64),Z6991,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2456,Z6168,Z2456,Z2456⟩,⟨Z3575,(R Z7224 u19 19),Z3575,Z3575⟩⟩,⟨⟨Z599,(R (R Z5091 u84 84) u91 91),Z599,Z599⟩,⟨Z1757,(R (R Z5573 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2675,Z6516,Z2675,Z2675⟩,⟨Z3803,(R Z7633 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5227 u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1950,(R (R Z5771 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u121 Z2959 121),(R Z6807 u19 19),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z5964,Z2254,Z2254⟩,⟨Z3333,Z7048,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z5013 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5495 u91 91) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7337,Z3645,Z3645⟩⟩,⟨⟨(R u16 Z654 16),(R Z5121 u84 84),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u100 Z1849 100),(R Z5618 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2738,Z6592,Z2738,Z2738⟩,⟨Z3858,(R Z7738 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5277 u107 107) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R Z5800 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6852,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4928 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z5032 u109 109) u117 117),Z436,Z436⟩,⟨(R u1 Z1663 1),(R (R Z5513 u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6372,Z2598,Z2598⟩,⟨Z3710,Z7521,Z3710,Z3710⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u100 Z1866 100),Z5710,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2836,Z6704,Z2836,Z2836⟩,⟨Z3880,(R Z7765 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z1032,Z5301,Z1032,Z1032⟩,⟨Z2030,(R (R Z5822 u109 109) u127 127),Z2030,Z2030⟩,⟨Z3107,Z6896,Z3107,Z3107⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4592 u107 107) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R (R Z5332 u90 90) u93 93) u109 109),Z1108,Z1108⟩,⟨Z2157,(R (R Z5854 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u126 Z3201 126),(R Z6960 u19 19),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4956 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5460 u91 91) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2412,Z6116,Z2412,Z2412⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2655,Z6460,Z2655,Z2655⟩,⟨Z3776,(R Z7587 u19 19),Z3776,Z3776⟩⟩,⟨⟨Z811,(R (R (R Z5205 u56 56) u90 90) u120 120),Z811,Z811⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5752 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6751 u19 19),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4661 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5371 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,Z5898,Z2200,Z2200⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6996 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4987 u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1554,(R (R Z5481 u91 91) u109 109),Z1554,Z1554⟩,⟨(R u16 Z2463 16),Z6188,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3593,(R Z7251 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z615,(R (R Z5097 u84 84) u91 91),Z615,Z615⟩,⟨(R Z1787 u36 36),(R (R Z5577 u93 93) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2694,(R Z6536 u28 28),Z2694,Z2694⟩,⟨Z3818,Z7674,Z3818,Z3818⟩⟩,⟨⟨Z868,(R (R (R Z5232 u56 56) u93 93) u120 120),Z868,Z868⟩,⟨Z1963,(R (R Z5785 u117 117) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2964 121),(R Z6814 u19 19),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4284 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1182,Z1182⟩,⟨(R u100 Z2279 100),Z5984,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3351,(R Z7058 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5018 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5499 u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7492 u19 19),Z3665,Z3665⟩⟩,⟨⟨(R Z677 u30 30),(R Z5141 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u100 Z1853 100),(R (R Z5631 u109 109) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2745,Z6628,Z2745,Z2745⟩,⟨Z3862,(R Z7743 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R Z5809 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z6883,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z4936 u127 127),Z268,Z268⟩,⟨(R u57 Z1242 57),(R (R Z5425 u91 91) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2354 62),Z6032,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z7126,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5039 u56 56) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u1 Z1677 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2607,Z6392,Z2607,Z2607⟩,⟨Z3718,(R Z7528 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5179 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1870 100),(R (R Z5717 u107 107) u109 109),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2848 u56 56),Z6712,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3885,Z7779,Z3885,Z3885⟩⟩,⟨⟨Z1047,(R Z5308 u117 117),Z1047,Z1047⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5831 u109 109) u127 127),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3120,Z6900,Z3120,Z3120⟩,(R Z4436 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28483 ok28483)
